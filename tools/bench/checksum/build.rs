//! Compiles Linux's and DPDK's original C, which this repository does not
//! hold: `FICTIONET_BENCH_CSRC` names a folder with Linux v7.3.5's files
//! under `linux-v7.3.5/` and DPDK v26.07's under `dpdk-v26.07/`, at their
//! paths in those trees. Unset, the C rows are left out and the benchmark
//! compares the Rust alone.
//!
//! The C is compiled with clang (and, on x86-64 Linux, again with GCC),
//! each project at its own optimization level (the kernel's -O2, DPDK's
//! -O3), for the target the Rust is built for.
//!
//! With `FICTIONET_BENCH_C_LTO=1` the C is compiled to LTO bitcode
//! (`-flto`, full LTO like the workspace's `lto = "fat"`), for a build with
//! `-C linker-plugin-lto`, so the linker can inline the C into the
//! benchmark as rustc inlines the Rust.

use std::env;
use std::process::Command;

fn main() {
    println!("cargo:rerun-if-changed=c");
    println!("cargo:rerun-if-env-changed=FICTIONET_BENCH_CSRC");
    println!("cargo:rerun-if-env-changed=FICTIONET_BENCH_C_LTO");
    println!("cargo::rustc-check-cfg=cfg(fictionet_bench_c, fictionet_bench_gcc)");
    let Some(csrc) = env::var_os("FICTIONET_BENCH_CSRC") else {
        return;
    };
    let csrc = csrc.to_string_lossy().into_owned();
    println!("cargo:rerun-if-changed={csrc}");
    let arch = env::var("CARGO_CFG_TARGET_ARCH").unwrap_or_default();
    let lto = env::var("FICTIONET_BENCH_C_LTO").is_ok_and(|value| value == "1");
    // The Rust's own target: x86-64-v3 when it is built with AVX2 (the
    // release target), the x86-64 baseline otherwise, apple-m1 on aarch64
    // (the aarch64-apple-darwin default).
    let features = env::var("CARGO_CFG_TARGET_FEATURE").unwrap_or_default();
    let cpu = match arch.as_str() {
        "x86_64" if features.split(',').any(|feature| feature == "avx2") => "-march=x86-64-v3",
        "x86_64" => "-march=x86-64",
        "aarch64" => "-mcpu=apple-m1",
        _ => return,
    };
    let build = |opt: u32| {
        let mut build = cc::Build::new();
        build.compiler("clang").opt_level(opt).flag(cpu);
        if lto {
            build.flag("-flto");
        }
        build
    };

    // Linux v7.3.5: csum_partial and ip_compute_csum on x86-64; do_csum and
    // lib/checksum.c's ip_compute_csum on arm64. The kernel builds with
    // -fno-strict-aliasing, which do_csum's u64 and u128 reads rely on.
    let linux = format!("{csrc}/linux-v7.3.5");
    let dpdk = format!("{csrc}/dpdk-v26.07/lib/net");
    let mut kernel = build(2);
    kernel
        .flag("-fno-strict-aliasing")
        .include("c/shim")
        .include(format!("{linux}/include"));
    if arch == "x86_64" {
        kernel
            .include(format!("{linux}/arch/x86/include"))
            .file(format!("{linux}/arch/x86/lib/csum-partial_64.c"));
    } else {
        kernel
            .include(format!("{linux}/arch/arm64/include"))
            .file(format!("{linux}/arch/arm64/lib/csum.c"))
            .file(format!("{linux}/lib/checksum.c"));
    }
    kernel.compile("linux_checksum");

    // DPDK v26.07: rte_raw_cksum, through c/dpdk.c.
    build(3)
        .include("c/shim/dpdk")
        .include(&dpdk)
        .file("c/dpdk.c")
        .compile("dpdk_checksum");
    println!("cargo::rustc-cfg=fictionet_bench_c");

    let os = env::var("CARGO_CFG_TARGET_OS").unwrap_or_default();
    if arch == "x86_64" && os == "linux" {
        with_gcc(&linux, &dpdk, cpu);
    }
}

/// Both projects build with GCC by default on Linux, and GCC vectorizes
/// DPDK's loop where clang does not. So on x86-64 Linux, when gcc is there,
/// the same files again with GCC at the same flags (no LTO: GCC's bitcode
/// does not join rustc's), their symbols renamed with -D.
fn with_gcc(linux: &str, dpdk: &str, cpu: &str) {
    let gcc = Command::new("gcc")
        .arg("--version")
        .output()
        .is_ok_and(|out| out.status.success());
    if !gcc {
        return;
    }
    println!("cargo::rustc-cfg=fictionet_bench_gcc");
    cc::Build::new()
        .compiler("gcc")
        .opt_level(2)
        .flag(cpu)
        .flag("-fno-strict-aliasing")
        .define("csum_partial", "gcc_csum_partial")
        .define("ip_compute_csum", "gcc_ip_compute_csum")
        .include("c/shim")
        .include(format!("{linux}/include"))
        .include(format!("{linux}/arch/x86/include"))
        .file(format!("{linux}/arch/x86/lib/csum-partial_64.c"))
        .compile("linux_checksum_gcc");
    cc::Build::new()
        .compiler("gcc")
        .opt_level(3)
        .flag(cpu)
        .define("fictionet_bench_dpdk", "fictionet_bench_dpdk_gcc")
        .include("c/shim/dpdk")
        .include(dpdk)
        .file("c/dpdk.c")
        .compile("dpdk_checksum_gcc");
}
