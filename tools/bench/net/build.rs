//! With the `bench-lwip` feature: compiles lwIP 2.1.3's IPv4 core and the
//! lwIP programs of the `against` and `goodput` benches (`benches/lwip/`)
//! into a static library for each, which that bench links. `LWIP_SRC` names the lwIP release's top directory (the
//! one with `src/`). Without the feature it does nothing.

fn main() {
    println!("cargo:rerun-if-env-changed=LWIP_SRC");
    println!("cargo:rerun-if-changed=benches/lwip");
    #[cfg(feature = "bench-lwip")]
    lwip::build();
}

#[cfg(feature = "bench-lwip")]
mod lwip {
    use std::path::PathBuf;

    /// lwIP's core and IPv4 files, as its `src/Filelists.mk` lists them
    /// (COREFILES, CORE4FILES), and its Ethernet layer.
    const FILES: &[&str] = &[
        "core/init.c",
        "core/def.c",
        "core/dns.c",
        "core/inet_chksum.c",
        "core/ip.c",
        "core/mem.c",
        "core/memp.c",
        "core/netif.c",
        "core/pbuf.c",
        "core/raw.c",
        "core/stats.c",
        "core/sys.c",
        "core/tcp.c",
        "core/tcp_in.c",
        "core/tcp_out.c",
        "core/timeouts.c",
        "core/udp.c",
        "core/ipv4/autoip.c",
        "core/ipv4/dhcp.c",
        "core/ipv4/etharp.c",
        "core/ipv4/icmp.c",
        "core/ipv4/igmp.c",
        "core/ipv4/ip4_frag.c",
        "core/ipv4/ip4.c",
        "core/ipv4/ip4_addr.c",
        "netif/ethernet.c",
    ];

    pub fn build() {
        let Some(root) = std::env::var_os("LWIP_SRC").map(PathBuf::from) else {
            panic!("the bench-lwip feature needs LWIP_SRC: the lwIP 2.1.3 release's directory");
        };
        let src = root.join("src");
        let mut build = cc::Build::new();
        build
            .include("benches/lwip")
            .include(src.join("include"))
            .file("benches/lwip/bench.c")
            .warnings(false);
        for file in FILES {
            build.file(src.join(file));
        }
        // Each bench names the library it links. `goodput` has larger buffers.
        build.cargo_metadata(false);
        build.clone().compile("lwip_against");
        build.define("BENCH_GOODPUT", None).compile("lwip_goodput");
        println!(
            "cargo:rustc-link-search=native={}",
            std::env::var("OUT_DIR").unwrap()
        );
    }
}
