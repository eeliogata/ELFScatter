# ELFScatter

Post-link rewriter for dynamically linked Linux x86-64 executables.

```sh
cargo build --release
./target/release/elfscatter INPUT OUTPUT
```

By default, each VM function has its own interpreter. Generated code is decoded at startup. See `--help` for options.

Unsupported functions use native routes. Rewritten binaries can be larger and slower. The encoding is reversible.
