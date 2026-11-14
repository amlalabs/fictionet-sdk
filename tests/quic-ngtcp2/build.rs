//! Build the ngtcp2 peer against the system's ngtcp2, nghttp3 and OpenSSL.
//!
//! Native builds require every library so missing interop coverage is a
//! build error. The peer cannot run on WebAssembly.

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
        let probed = pkg_config::Config::new()
            .cargo_metadata(false)
            .probe(library)
            .unwrap_or_else(|error| panic!("ngtcp2 interop requires {library}: {error}"));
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
