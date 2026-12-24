use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::ops::Range;
use std::path::Path;
use std::process::Command;

type Result<T> = std::result::Result<T, String>;

pub const ET_REL: u16 = 1;
const ET_EXEC: u16 = 2;
const C_FLAGS: &[&str] = &[
    "-O3",
    "-m64",
    "-march=x86-64",
    "-fPIC",
    "-ffreestanding",
    "-fno-builtin",
    "-fno-stack-protector",
    "-fno-asynchronous-unwind-tables",
    "-fno-unwind-tables",
    "-fno-jump-tables",
    "-fno-tree-vectorize",
    "-fno-plt",
    "-ffixed-r15",
    "-ffixed-r13",
    "-mno-red-zone",
    "-mgeneral-regs-only",
    "-Wall",
    "-Wextra",
    "-Werror",
    "-Wstack-usage=1024",
];

pub fn command(variable: &str, default: &str) -> Command {
    let mut command = Command::new(env::var_os(variable).unwrap_or_else(|| default.into()));
    command.env("LC_ALL", "C");
    command
}

fn output(command: &mut Command) -> Result<String> {
    let result = command
        .output()
        .map_err(|e| format!("cannot run {:?}: {e}", command.get_program()))?;
    if !result.status.success() {
        return Err(format!(
            "{command:?}: {}\n{}",
            result.status,
            String::from_utf8_lossy(&result.stderr)
        ));
    }
    String::from_utf8(result.stdout).map_err(|e| e.to_string())
}

fn artifact(command: &mut Command, path: &Path) -> Result<Vec<u8>> {
    if let Err(e) = fs::remove_file(path)
        && e.kind() != std::io::ErrorKind::NotFound
    {
        return Err(format!("cannot remove {}: {e}", path.display()));
    }
    output(command.arg(path))?;
    fs::read(path).map_err(|e| {
        format!(
            "cannot read {} produced by {:?}: {e}",
            path.display(),
            command.get_program()
        )
    })
}

pub fn elf_artifact(command: &mut Command, path: &Path, kind: u16) -> Result<Vec<u8>> {
    let bytes = artifact(command, path)?;
    if bytes.len() < 64
        || &bytes[..7] != b"\x7fELF\x02\x01\x01"
        || bytes[16..18] != kind.to_le_bytes()
        || bytes[18..20] != 62u16.to_le_bytes()
        || bytes[20..24] != 1u32.to_le_bytes()
        || bytes[52..54] != 64u16.to_le_bytes()
    {
        return Err(format!(
            "{:?} produced an incompatible ELF at {}",
            command.get_program(),
            path.display()
        ));
    }
    Ok(bytes)
}

pub const LABELS: &[&str] = &[
    "vm_enter",
    "vm_context_ready",
    "vm_cold_enter",
    "vm_cold_arena_cfa",
    "vm_cold_arena_call",
    "vm_cold_arena_restored",
    "vm_cold_enter_end",
    "vm_native_enter",
    "vm_native_restored",
    "vm_native_leave",
    "vm_arena_native_leave",
    "vm_finish",
    "vm_finish_restored",
    "vm_return",
    "vm_tail",
    "vm_tail_restored",
    "vm_tail_jump",
    "vm_cold_tail_enter",
    "vm_cold_tail",
    "vm_cold_tail_restored",
    "vm_cold_tail_jump",
    "vm_abort",
    "vm_run",
    "vm_owner_key",
    "vm_owner_ops",
    "vm_owner_key_code",
];

#[derive(Clone, Debug)]
pub struct RuntimeOffsets {
    pub destroy: Range<usize>,
    pub enter: Range<usize>,
    pub record: Range<usize>,
    pub find: Range<usize>,
}

impl RuntimeOffsets {
    pub fn validate(&self, mut end: usize, size: usize) -> Result<()> {
        for range in [&self.destroy, &self.enter, &self.record, &self.find] {
            if range.is_empty() || range.start < end || range.end > size {
                return Err("invalid VM arena function bounds".into());
            }
            end = range.end;
        }
        Ok(())
    }
}

pub struct Artifact {
    pub bytes: Vec<u8>,
    pub labels: Vec<usize>,
    pub runs: [Range<usize>; 2],
    pub offsets: RuntimeOffsets,
}

impl Artifact {
    pub fn check_assembly(&self, expected: &[usize]) -> Result<()> {
        if self.labels != expected {
            return Err("VM assembly layout changed".into());
        }
        Ok(())
    }
}

pub fn compile(src: &Path, out: &Path, function: Option<(u64, &[u8; 32])>) -> Result<Artifact> {
    let objects = [out.join("vm_runtime_c0.o"), out.join("vm_runtime_c1.o")];
    for (variant, object) in objects.iter().enumerate() {
        let mut cc = command("CC", "gcc");
        cc.arg(format!("-DVM_VARIANT={variant}"))
            .arg(format!("-Dvm_run=vm_run_{variant}"));
        if let Some((key, allowed)) = function {
            cc.arg(format!("-DVM_FUNCTION_KEY=0x{key:016x}ULL"));
            for (i, word) in allowed[..16].chunks_exact(8).enumerate() {
                let bits = u64::from_le_bytes(word.try_into().unwrap());
                cc.arg(format!("-DVM_OPS_{i}=0x{bits:016x}ULL"));
            }
        }
        compile_c(&mut cc, src, object)?;
    }
    let asm = out.join("vm_runtime_asm.o");
    elf_artifact(
        command("CC", "gcc")
            .args(["-m64", "-c"])
            .arg(src.join("vm_runtime.S"))
            .arg("-o"),
        &asm,
        ET_REL,
    )?;
    let full = link(out, "vm_runtime", &[&asm, &objects[0], &objects[1]], None)?;
    if function.is_none() && full.bytes[full.runs[0].clone()] == full.bytes[full.runs[1].clone()] {
        return Err("VM implementations are identical".into());
    }
    Ok(full)
}

pub fn compile_c(cc: &mut Command, src: &Path, object: &Path) -> Result<()> {
    elf_artifact(
        cc.args(C_FLAGS)
            .arg("-c")
            .arg(src.join("vm_runtime.c"))
            .arg("-o"),
        object,
        ET_REL,
    )?;
    Ok(())
}

pub fn link(out: &Path, name: &str, objects: &[&Path], variant: Option<usize>) -> Result<Artifact> {
    let script = out.join("vm_runtime.ld");
    let elf = out.join(format!("{name}.elf"));
    let binary = out.join(format!("{name}.bin"));
    fs::write(
        &script,
        "SECTIONS {
        . = 0;
        .vmruntime : { *(.vmruntime) *(.text .text.*) *(.rodata .rodata.*) }
        /DISCARD/ : { *(.eh_frame*) *(.note*) *(.comment) *(.gnu*) }
    }",
    )
    .map_err(|e| format!("cannot write {}: {e}", script.display()))?;
    let bytes = elf_artifact(
        command("LD", "ld")
            .args(["-nostdlib", "--no-undefined", "-T"])
            .arg(&script)
            .args(objects)
            .arg("-o"),
        &elf,
        ET_EXEC,
    )?;
    let relocations = output(command("READELF", "readelf").arg("-r").arg(&elf))?;
    if !relocations.contains("There are no relocations") {
        return Err("VM runtime contains relocations".into());
    }
    let sections = output(command("READELF", "readelf").args(["-SW"]).arg(&elf))?;
    let mut runtime = None;
    for line in sections.lines() {
        let Some((_, fields)) = line.split_once(']') else {
            continue;
        };
        let fields: Vec<_> = fields.split_whitespace().collect();
        if fields.len() < 7 || !fields[6].contains('A') {
            continue;
        }
        if fields[0] != ".vmruntime"
            || fields[1] != "PROGBITS"
            || fields[6] != "AX"
            || runtime.is_some()
        {
            return Err(format!("unexpected allocated VM section: {line}"));
        }
        let address = usize::from_str_radix(fields[2], 16).map_err(|e| e.to_string())?;
        let offset = usize::from_str_radix(fields[3], 16).map_err(|e| e.to_string())?;
        let size = usize::from_str_radix(fields[4], 16).map_err(|e| e.to_string())?;
        let end = offset.checked_add(size).ok_or("VM section size overflow")?;
        if address != 0 || size == 0 || size > i32::MAX as usize || end > bytes.len() {
            return Err("VM code section has invalid bounds".into());
        }
        runtime = Some(offset..end);
    }
    let runtime = runtime.ok_or("VM code section missing")?;
    let extracted = artifact(
        command("OBJCOPY", "objcopy")
            .args(["-O", "binary", "--only-section=.vmruntime"])
            .arg(&elf),
        &binary,
    )?;
    if extracted != bytes[runtime] {
        return Err("extracted VM runtime differs from its ELF section".into());
    }
    let symbols = output(command("NM", "nm").args(["-n", "-S"]).arg(&elf))?;
    parse_symbols(extracted, &symbols, variant)
}

fn parse_symbols(bytes: Vec<u8>, text: &str, variant: Option<usize>) -> Result<Artifact> {
    let mut symbols = BTreeMap::new();
    for line in text.lines() {
        let fields: Vec<_> = line.split_whitespace().collect();
        let Some(&name) = fields.last().filter(|name| name.starts_with("vm_")) else {
            continue;
        };
        let (address, size, kind) = match fields.as_slice() {
            [addr, kind, _] => (addr, "0", kind),
            [addr, size, kind, _] => (addr, *size, kind),
            _ => return Err(format!("invalid VM symbol {name}")),
        };
        let start = usize::from_str_radix(address, 16).map_err(|_| "invalid VM address")?;
        let size = usize::from_str_radix(size, 16).map_err(|_| "invalid VM function size")?;
        let end = start.checked_add(size).ok_or("VM symbol overflow")?;
        if start >= bytes.len()
            || end > bytes.len()
            || symbols.insert(name, (start..end, *kind)).is_some()
        {
            return Err(format!("invalid or duplicate VM symbol {name}"));
        }
    }
    let symbol = |name: &str| -> Result<Range<usize>> {
        let (range, kind) = symbols
            .get(name)
            .ok_or_else(|| format!("missing VM symbol {name}"))?;
        let expected = if name == "vm_arena_destroy" { "t" } else { "T" };
        if *kind != expected {
            return Err(format!("invalid VM code symbol {name}"));
        }
        Ok(range.clone())
    };
    let labels: Vec<_> = LABELS
        .iter()
        .map(|name| symbol(name).map(|s| s.start))
        .collect::<Result<_>>()?;
    if labels[0] != 0 || labels.windows(2).any(|w| w[0] >= w[1]) {
        return Err("invalid VM assembly symbol order".into());
    }
    let key = symbol("vm_owner_key_code")?;
    if symbol("vm_owner_key")?.start + 8 != symbol("vm_owner_ops")?.start
        || symbol("vm_owner_ops")?.start + 32 != key.start
        || bytes[key.clone()]
            != [
                0xf3, 0x0f, 0x1e, 0xfa, 0x48, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
            ]
    {
        return Err("invalid VM owner layout".into());
    }
    let runs = [symbol("vm_run_0")?, symbol("vm_run_1")?];
    let first = variant.unwrap_or(0);
    if runs.iter().any(Range::is_empty)
        || runs[first].start < key.end
        || runs[first].end > runs[1 - first].start
    {
        return Err("invalid interpreter function bounds".into());
    }
    let offsets = RuntimeOffsets {
        destroy: symbol("vm_arena_destroy")?,
        enter: symbol("vm_arena_enter")?,
        record: symbol("vm_arena_record")?,
        find: symbol("vm_arena_find")?,
    };
    offsets.validate(runs[1 - first].end, bytes.len())?;
    let call = symbol("vm_cold_arena_call")?.start;
    let end = call + 5;
    if end > symbol("vm_cold_enter_end")?.start
        || bytes[call] != 0xe8
        || bytes[call + 1..end] != ((offsets.enter.start as i32) - (end as i32)).to_le_bytes()
    {
        return Err("invalid VM arena call target".into());
    }
    Ok(Artifact {
        bytes,
        labels,
        runs,
        offsets,
    })
}
