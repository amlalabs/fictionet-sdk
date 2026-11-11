//! Build the ngtcp2 peer against the system's ngtcp2, nghttp3 and OpenSSL.
//!
//! Without them the crate builds no peer and no tests, and says why: the
//! tests are compiled only under `cfg(ngtcp2)`, which this script sets once
//! every library is found.

const LIBRARIES: [&str; 5] = [
    "libngtcp2",
    "libngtcp2_crypto_ossl",
    "libnghttp3",
    "libssl",
    "libcrypto",
];

fn main() {
    println!("cargo::rerun-if-changed=peer.c");
    println!("cargo::rustc-check-cfg=cfg(ngtcp2)");
    if std::env::var("CARGO_CFG_TARGET_ARCH").as_deref() == Ok("wasm32") {
        return;
    }
    let mut found = Vec::new();
    for library in LIBRARIES {
        let Ok(probed) = pkg_config::Config::new()
            .cargo_metadata(false)
            .probe(library)
        else {
            println!(
                "cargo::warning=skipping the ngtcp2 interop tests: pkg-config cannot find {library}"
            );
            return;
        };
        found.push(probed);
    }
    let mut build = cc::Build::new();
    for library in &found {
        build.includes(&library.include_paths);
    }
    build
        .file("peer.c")
        .std("c11")
        .define("_DEFAULT_SOURCE", None)
        .warnings_into_errors(true)
        .compile("fictionet_ngtcp2_peer");
    // The libraries follow the peer on the link line, which needs them.
    for library in LIBRARIES {
        pkg_config::Config::new()
            .probe(library)
            .expect("found above");
    }
    println!("cargo::rustc-cfg=ngtcp2");
}
