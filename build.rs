#[path = "src/runtime.rs"]
mod runtime;

use std::env;
use std::fs;
use std::path::{Path, PathBuf};

use runtime::{LABELS, command};

fn build() -> Result<(), String> {
    let host = env::var("HOST").map_err(|e| e.to_string())?;
    let target = env::var("TARGET").map_err(|e| e.to_string())?;
    if host != target || target != "x86_64-unknown-linux-gnu" {
        return Err(
            "the VM runtime requires a native x86_64-unknown-linux-gnu build with GCC and binutils"
                .into(),
        );
    }
    for variable in ["CC", "LD", "NM", "OBJCOPY", "READELF"] {
        println!("cargo:rerun-if-env-changed={variable}");
    }
    for path in [
        "src/runtime.rs",
        "src/vm_runtime.c",
        "src/vm_runtime.S",
        "src/vm_abi.h",
    ] {
        println!("cargo:rerun-if-changed={path}");
    }
    let out = PathBuf::from(env::var_os("OUT_DIR").ok_or("OUT_DIR is unset")?);
    let header =
        fs::read_to_string("src/vm_abi.h").map_err(|e| format!("cannot read src/vm_abi.h: {e}"))?;
    let mut constants = String::new();
    let mut opcode = false;
    for line in header.lines() {
        let words: Vec<_> = line.split_whitespace().collect();
        if words.len() != 3 || words[0] != "#define" {
            return Err("invalid VM ABI definition".into());
        }
        let value: usize = words[2].parse().map_err(|_| "invalid VM ABI value")?;
        opcode |= words[1] == "VM_PUSH_REG";
        let ty = if opcode { "u8" } else { "usize" };
        constants.push_str(&format!(
            "#[allow(dead_code)]\nconst {}: {ty} = {value};\n",
            words[1]
        ));
    }
    let abi = out.join("vm_abi.rs");
    fs::write(&abi, constants).map_err(|e| format!("cannot write {}: {e}", abi.display()))?;
    let src = Path::new("src");
    let full = runtime::compile(src, &out, None)?;
    let mut constants = String::new();
    let mut offsets = Vec::new();
    for (name, address) in LABELS.iter().zip(&full.labels) {
        let name = format!("{}_OFF", name.to_uppercase());
        constants.push_str(&format!("const {name}: usize = {address};\n"));
        offsets.push(name);
    }
    constants.push_str(&format!(
        "const ASSEMBLY_OFFSETS: &[usize] = &[{}];\n",
        offsets.join(", ")
    ));
    constants.push_str(&format!(
        "const RUN_RANGES: [std::ops::Range<usize>; 2] = {:?};\n",
        full.runs
    ));
    constants.push_str(&format!(
        "const FULL_OFFSETS: RuntimeOffsets = {:?};\n",
        full.offsets
    ));
    let arena = out.join("vm_runtime_arena.o");
    runtime::compile_c(
        command("CC", "gcc").args(["-DVM_VARIANT=0", "-DVM_ARENA_ONLY"]),
        src,
        &arena,
    )?;
    constants.push_str("const SPECIALIZED_OFFSETS: [RuntimeOffsets; 2] = [\n");
    for variant in 0..=1 {
        let selected = out.join(format!("vm_runtime_c{variant}.o"));
        let asm = out.join("vm_runtime_asm.o");
        let stub = out.join(format!("vm_runtime_stub_{variant}.o"));
        runtime::elf_artifact(
            command("CC", "gcc")
                .arg(format!("-DVM_STUB=vm_run_{}", 1 - variant))
                .args(["-m64", "-c", "src/vm_runtime.S", "-o"]),
            &stub,
            runtime::ET_REL,
        )?;
        let mut objects = vec![asm.as_path(), &selected];
        if variant == 1 {
            objects.push(&arena);
        }
        objects.push(&stub);
        let artifact = runtime::link(
            &out,
            &format!("vm_runtime_v{variant}"),
            &objects,
            Some(variant),
        )?;
        artifact.check_assembly(&full.labels)?;
        constants.push_str(&format!("{:?},\n", artifact.offsets));
    }
    constants.push_str("];\n");
    let offsets = out.join("vm_runtime_offsets.rs");
    fs::write(&offsets, constants)
        .map_err(|e| format!("cannot write {}: {e}", offsets.display()))?;
    Ok(())
}

fn main() {
    if let Err(error) = build() {
        eprintln!("elfscatter runtime build: {error}");
        std::process::exit(1);
    }
}
