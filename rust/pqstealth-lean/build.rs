use std::{env, fs, os::unix::fs::symlink, path::PathBuf};

fn main() {
    println!("cargo:rerun-if-env-changed=PQSTEALTH_FFI_DIR");
    let dir = match env::var_os("PQSTEALTH_FFI_DIR") {
        Some(dir) => PathBuf::from(dir),
        None => PathBuf::from(env::var_os("CARGO_MANIFEST_DIR").unwrap())
            .join("../../lean/.lake/build/ffi"),
    };
    let lib = dir.join("libpqstealth_ffi.so");
    println!("cargo:rerun-if-changed={}", lib.display());
    let lib = lib.canonicalize().unwrap_or_else(|_| {
        panic!(
            "libpqstealth_ffi.so not found in {}. Build it with `bash scripts/build_ffi.sh` in \
             lean/ (devcontainer: `pqsync bash scripts/build_ffi.sh`) and set PQSTEALTH_FFI_DIR \
             to the directory printed on its last line.",
            dir.display()
        )
    });
    // Cargo puts link-search paths inside `target/` on `LD_LIBRARY_PATH` for `cargo test`, of this
    // crate and of its dependents, so the library is linked through OUT_DIR.
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let link = out.join("libpqstealth_ffi.so");
    let _ = fs::remove_file(&link);
    symlink(&lib, &link).expect("link libpqstealth_ffi.so into OUT_DIR");
    println!("cargo:rustc-link-search=native={}", out.display());
    println!("cargo:rustc-link-lib=dylib=pqstealth_ffi");
}
