//! With the `lwip` feature: compiles lwIP 2.1.3's core (IPv4, IPv6, TCP,
//! UDP, ARP, ND, DHCP, DNS, Ethernet) and the shim in `lwip/` into a static
//! library. `LWIP_SRC` names the lwIP release's top directory (the one with
//! `src/`). Without the feature it does nothing.

fn main() {
    println!("cargo:rerun-if-env-changed=LWIP_SRC");
    println!("cargo:rerun-if-changed=lwip");
    #[cfg(feature = "lwip")]
    lwip::build();
}

#[cfg(feature = "lwip")]
mod lwip {
    use std::path::PathBuf;

    /// lwIP's core files, as its `src/Filelists.mk` lists them (COREFILES,
    /// CORE4FILES, CORE6FILES), and its Ethernet layer.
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
        "core/ipv6/dhcp6.c",
        "core/ipv6/ethip6.c",
        "core/ipv6/icmp6.c",
        "core/ipv6/inet6.c",
        "core/ipv6/ip6.c",
        "core/ipv6/ip6_addr.c",
        "core/ipv6/ip6_frag.c",
        "core/ipv6/mld6.c",
        "core/ipv6/nd6.c",
        "netif/ethernet.c",
    ];

    pub fn build() {
        let Some(root) = std::env::var_os("LWIP_SRC").map(PathBuf::from) else {
            panic!("the lwip feature needs LWIP_SRC: the lwIP 2.1.3 release's directory");
        };
        let src = root.join("src");
        let mut build = cc::Build::new();
        build
            .include("lwip")
            .include(src.join("include"))
            .file("lwip/shim.c")
            .opt_level(2)
            .warnings(false);
        for file in FILES {
            build.file(src.join(file));
        }
        build.compile("lwip_difftest");
    }
}
