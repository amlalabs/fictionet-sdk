//! Finds the linker script, and builds lwIP 2.1.3 and its program (`lwip/`)
//! with clang when the feature `lwip` is on.

fn main() {
    println!("cargo:rustc-link-search={}", env!("CARGO_MANIFEST_DIR"));
    println!("cargo:rerun-if-changed=arm.x");
    println!("cargo:rerun-if-changed=lwip");
    println!("cargo:rerun-if-env-changed=LWIP_SRC");
    #[cfg(feature = "lwip")]
    lwip();
}

#[cfg(feature = "lwip")]
fn lwip() {
    let src = std::env::var("LWIP_SRC").expect("LWIP_SRC: the directory of the lwIP 2.1.3 release")
        + "/src";
    let mut build = cc::Build::new();
    build
        .compiler("clang")
        .warnings(false)
        .flag("-ffunction-sections")
        .flag("-fdata-sections")
        .include("lwip")
        .include(format!("{src}/include"))
        .file("lwip/echo.c")
        .file(format!("{src}/netif/ethernet.c"));
    if std::env::var("CARGO_CFG_TARGET_OS").unwrap() == "none" {
        build.flag("-ffreestanding").include("lwip/libc");
    }
    for dir in ["core", "core/ipv4", "core/ipv6"] {
        let files = std::fs::read_dir(format!("{src}/{dir}")).unwrap();
        let mut files: Vec<_> = files.map(|file| file.unwrap().path()).collect();
        // The order decides the layout of the program.
        files.sort();
        build.files(
            files
                .iter()
                .filter(|f| f.extension().is_some_and(|e| e == "c")),
        );
    }
    build.compile("lwip_echo");
}
