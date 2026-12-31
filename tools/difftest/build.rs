//! With the `lwip` feature: compiles lwIP's core (IPv4, IPv6, TCP,
//! UDP, ARP, ND, DHCP, DNS, Ethernet) and the shim in `lwip/` into a shared
//! library, which `src/lwip.rs` loads afresh for every host. `LWIP_SRC` names
//! the lwIP release's top directory (the one with `src/`). Without the
//! feature it does nothing. With `lwip-noassert` too, lwIP is built with
//! `LWIP_NOASSERT` (its `LWIP_ASSERT` checks compiled out).
//!
//! With the `freertos` feature: compiles release 11.1.0 of the `FreeRTOS` kernel
//! (`FREERTOS_KERNEL_SRC`), release 4.4.2 of `FreeRTOS-Plus-TCP` (`FREERTOS_TCP_SRC`, IPv4,
//! IPv6, TCP, UDP, ARP, ND) and the port and shim in `freertos/` into a
//! shared library, which `src/freertos.rs` loads afresh for every host.
//!
//! With the `gvisor` feature: builds `gvisor-peer/` (gVisor's netstack, the
//! release its `go.mod` pins) with the installed Go toolchain into
//! `OUT_DIR`; `src/gvisor.rs` runs one copy of it per host. Go's caches go
//! under `GVISOR_PEER_CACHE`, or the target directory's `go/`.
//!
//! With the `rattle` feature: links rattle-network's C library
//! (`librattle_network.so`), built elsewhere, from the directory
//! `RATTLE_NETWORK_DIR` names, where the programs also look for it when they
//! run; `src/rattle.rs` calls it.
//!
//! With the `formal-tcpip` feature: compiles the single-threaded build of
//! Formal-TCPIP from the source tree `FORMAL_TCPIP_SRC` names, and the shim
//! in `formal-tcpip/`, into the binary; `src/formal_tcpip.rs` calls it.
//!
//! With the `smollet` feature: compiles the RFC 9293 specification of
//! smollet from the source tree `SMOLLET_SRC` names, as it stands there, and
//! the two files in `smollet/` that read a run against it, into a program in
//! `OUT_DIR`; `src/second_judge.rs` runs it.

fn main() {
    println!("cargo:rerun-if-env-changed=LWIP_SRC");
    println!("cargo:rerun-if-changed=lwip");
    println!("cargo:rerun-if-env-changed=FREERTOS_KERNEL_SRC");
    println!("cargo:rerun-if-env-changed=FREERTOS_TCP_SRC");
    println!("cargo:rerun-if-changed=freertos");
    #[cfg(feature = "lwip")]
    lwip::build();
    #[cfg(feature = "freertos")]
    freertos::build();
    println!("cargo:rerun-if-env-changed=GVISOR_PEER_CACHE");
    println!("cargo:rerun-if-changed=gvisor-peer");
    #[cfg(feature = "gvisor")]
    gvisor();
    println!("cargo:rerun-if-env-changed=RATTLE_NETWORK_DIR");
    #[cfg(feature = "rattle")]
    rattle();
    println!("cargo:rerun-if-env-changed=FORMAL_TCPIP_SRC");
    println!("cargo:rerun-if-changed=formal-tcpip");
    #[cfg(feature = "formal-tcpip")]
    formal_tcpip();
    println!("cargo:rerun-if-env-changed=SMOLLET_SRC");
    println!("cargo:rerun-if-changed=smollet");
    #[cfg(feature = "smollet")]
    smollet();
}

/// The files of smollet's specification, each with its git hash in commit
/// 6e68b93.
#[cfg(feature = "smollet")]
const SPECIFICATION: [(&str, &str); 3] = [
    ("Smollet/Seq", "42ccde5576a4523df0d5fb23aa1c32800d08c4f8"),
    ("Smollet/Time", "00a20a3faab1dc71b6143fd0fcd9564bca2103fb"),
    (
        "Smollet/Spec/Rfc9293",
        "a5f15ac806b41991d85af4f72d0495bb5c8baba9",
    ),
];

/// Builds the second judge with the Lean toolchain the repository pins.
///
/// # Panics
///
/// When a file of the specification is not the one of commit 6e68b93.
#[cfg(feature = "smollet")]
fn smollet() {
    use std::path::PathBuf;
    use std::process::Command;
    let Some(root) = std::env::var_os("SMOLLET_SRC").map(PathBuf::from) else {
        panic!("the smollet feature needs SMOLLET_SRC: the source tree of smollet");
    };
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    let here = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"));
    // In here, elan picks the repository's toolchain.
    let run = |command: &mut Command| {
        let output = command
            .current_dir(&here)
            .output()
            .unwrap_or_else(|e| panic!("{command:?}: {e}"));
        let said = String::from_utf8_lossy(&output.stdout).into_owned();
        assert!(
            output.status.success(),
            "{command:?}: {said}{}",
            String::from_utf8_lossy(&output.stderr)
        );
        said.trim().to_owned()
    };
    for (module, hash) in SPECIFICATION {
        let source = root.join(module).with_extension("lean");
        let found = run(Command::new("git")
            .arg("hash-object")
            .arg("--no-filters")
            .arg(&source));
        assert_eq!(
            found,
            hash,
            "{} is not that of commit 6e68b93",
            source.display()
        );
    }
    let ours = here.join("smollet");
    let modules = SPECIFICATION
        .iter()
        .map(|(module, _)| (*module, &root))
        .chain([("Departures", &ours), ("Judge", &ours)]);
    let lean = out.join("smollet");
    std::fs::create_dir_all(lean.join("Smollet/Spec")).expect("a folder in OUT_DIR");
    let program = out.join("second-judge");
    let mut link = Command::new("leanc");
    link.args(["-O3", "-DNDEBUG", "-o"]).arg(&program);
    for (module, folder) in modules {
        let source = folder.join(module).with_extension("lean");
        println!("cargo:rerun-if-changed={}", source.display());
        let c = lean.join(module).with_extension("c");
        run(Command::new("lean")
            .env("LEAN_PATH", &lean)
            .arg("-R")
            .arg(folder)
            .arg("-o")
            .arg(lean.join(module).with_extension("olean"))
            .arg("-c")
            .arg(&c)
            .arg(&source));
        link.arg(&c);
    }
    run(&mut link);
    println!("cargo:rustc-env=SMOLLET_JUDGE={}", program.display());
}

/// Compiles Formal-TCPIP: the files of its `CMake` target `tcpip_stack_nosys`
/// but for its sockets and mDNS, which nothing here calls.
#[cfg(feature = "formal-tcpip")]
fn formal_tcpip() {
    let Some(root) = std::env::var_os("FORMAL_TCPIP_SRC").map(std::path::PathBuf::from) else {
        panic!("the formal-tcpip feature needs FORMAL_TCPIP_SRC: the Formal-TCPIP source tree");
    };
    let code = root.join("code");
    let stack = code.join("generated/stack");
    let mut build = cc::Build::new();
    build
        .std("c99")
        .include(code.join("include"))
        .include(&stack)
        .define("FSA_HOST_NO_SYS", "1")
        // More places than its 12 and 16, so that a scenario's sockets fit,
        // and room for the longest datagram it puts together.
        .define("TCPIP_STACK_CAP_TCP_CONNECTION", "256")
        .define("TCPIP_STACK_CAP_UDP_ENDPOINT", "64")
        .define("FSA_HOST_UDP_MAX_PAYLOAD", "6600")
        .file("formal-tcpip/shim.c")
        .file(code.join("src/host_runtime.c"))
        .file(code.join("ports/nosys/tcpip_os_port_nosys.c"))
        .file(stack.join("tcpip_stack.c"));
    for module in [
        "sys_port",
        "frame_pool",
        "stack_actor",
        "eth_ip",
        "arp",
        "udp",
        "tcp",
        "reass",
        "ip6",
        "ndp",
        "reass6",
        "dhcp",
        "dns",
        "igmp",
        "mldv2",
        "dhcp6",
        "autoip",
        "sntp",
    ] {
        build.file(stack.join(format!("fsa_{module}.c")));
    }
    build.opt_level(2).warnings(false).compile("formal_tcpip");
}

/// Links rattle-network's library.
#[cfg(feature = "rattle")]
fn rattle() {
    let Ok(directory) = std::env::var("RATTLE_NETWORK_DIR") else {
        panic!(
            "the rattle feature needs RATTLE_NETWORK_DIR: the directory of librattle_network.so (see README.md)"
        );
    };
    println!("cargo:rustc-link-search=native={directory}");
    println!("cargo:rustc-link-lib=dylib=rattle_network");
    println!("cargo:rustc-link-arg=-Wl,-rpath,{directory}");
}

/// Builds the gVisor peer program.
#[cfg(feature = "gvisor")]
fn gvisor() {
    use std::path::PathBuf;
    let out = PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    // OUT_DIR is <target>/<profile>/build/<package>-<hash>/out.
    let cache = std::env::var_os("GVISOR_PEER_CACHE").map_or_else(
        || {
            out.ancestors()
                .nth(4)
                .expect("OUT_DIR is inside the target directory")
                .join("go")
        },
        PathBuf::from,
    );
    let here = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").expect("cargo sets it"));
    let binary = out.join("gvisor-peer");
    let status = std::process::Command::new("go")
        .current_dir(here.join("gvisor-peer"))
        .env("GOCACHE", cache.join("cache"))
        .env("GOMODCACHE", cache.join("mod"))
        .env("GOPATH", cache.join("path"))
        .env("GOFLAGS", "-modcacherw")
        .env("GOTOOLCHAIN", "local")
        .args(["build", "-trimpath", "-o"])
        .arg(&binary)
        .arg(".")
        .status()
        .expect("the gvisor feature needs the go command on PATH");
    assert!(status.success(), "building gvisor-peer failed");
    println!("cargo:rustc-env=GVISOR_PEER_BINARY={}", binary.display());
}

/// Links `build`'s objects into a shared library (`lib<name>.so`, or
/// `lib<name>.dylib` on Apple targets) in `OUT_DIR`, not into the binary: its
/// globals are one host's whole state, and loading it again starts a new
/// host. The binary finds it through the environment variable `variable`.
///
/// # Panics
///
/// On a target that is not Unix: `src/library.rs` loads the library with
/// `dlopen`.
#[cfg(any(feature = "lwip", feature = "freertos"))]
fn shared_library(build: &mut cc::Build, name: &str, variable: &str) {
    let family = std::env::var("CARGO_CFG_TARGET_FAMILY").unwrap_or_default();
    assert!(
        family.split(',').any(|f| f == "unix"),
        "the lwip and freertos features need a Unix target: each host loads its stack with dlopen"
    );
    // Apple's linker takes -dynamiclib and -undefined error; the ELF linkers
    // (GNU ld, gold, lld) take -shared and --no-undefined.
    let apple = std::env::var("CARGO_CFG_TARGET_VENDOR").is_ok_and(|v| v == "apple");
    let (kind, defined, extension) = if apple {
        ("-dynamiclib", "-Wl,-undefined,error", "dylib")
    } else {
        ("-shared", "-Wl,--no-undefined", "so")
    };
    build.pic(true);
    let objects = build.compile_intermediates();
    let out = std::path::PathBuf::from(std::env::var_os("OUT_DIR").expect("cargo sets OUT_DIR"));
    let library = out.join(format!("lib{name}.{extension}"));
    let status = build
        .get_compiler()
        .to_command()
        .arg(kind)
        .arg(defined)
        .arg("-o")
        .arg(&library)
        .args(&objects)
        .status()
        .expect("the C compiler runs");
    assert!(status.success(), "linking {} failed", library.display());
    println!("cargo:rustc-env={variable}={}", library.display());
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
        "core/ipv4/acd.c",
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
            panic!("the lwip feature needs LWIP_SRC: the lwIP source tree (see README.md)");
        };
        let src = root.join("src");
        let mut build = cc::Build::new();
        build
            .include("lwip")
            .include(src.join("include"))
            .file("lwip/shim.c")
            .opt_level(2)
            .warnings(false);
        if cfg!(feature = "lwip-noassert") {
            build.define("LWIP_NOASSERT", None);
        }
        for file in FILES {
            build.file(src.join(file));
        }
        super::shared_library(&mut build, "lwip_difftest", "LWIP_DIFFTEST_LIBRARY");
    }
}

#[cfg(feature = "freertos")]
mod freertos {
    use std::path::PathBuf;

    /// The kernel files `FreeRTOS-Plus-TCP` needs (no software timers, no
    /// stream buffers), and the heap that takes its memory from the host
    /// (`heap_5.c`, one region).
    const KERNEL: &[&str] = &[
        "tasks.c",
        "queue.c",
        "list.c",
        "event_groups.c",
        "portable/MemMang/heap_5.c",
    ];

    /// `FreeRTOS-Plus-TCP`'s sources, as its `source/CMakeLists.txt` lists
    /// them, and the buffer allocation scheme that takes buffers from the
    /// heap.
    const TCP: &[&str] = &[
        "FreeRTOS_ARP.c",
        "FreeRTOS_BitConfig.c",
        "FreeRTOS_DHCP.c",
        "FreeRTOS_DHCPv6.c",
        "FreeRTOS_DNS.c",
        "FreeRTOS_DNS_Cache.c",
        "FreeRTOS_DNS_Callback.c",
        "FreeRTOS_DNS_Networking.c",
        "FreeRTOS_DNS_Parser.c",
        "FreeRTOS_ICMP.c",
        "FreeRTOS_IP.c",
        "FreeRTOS_IP_Timers.c",
        "FreeRTOS_IP_Utils.c",
        "FreeRTOS_IPv4.c",
        "FreeRTOS_IPv4_Sockets.c",
        "FreeRTOS_IPv4_Utils.c",
        "FreeRTOS_IPv6.c",
        "FreeRTOS_IPv6_Sockets.c",
        "FreeRTOS_IPv6_Utils.c",
        "FreeRTOS_ND.c",
        "FreeRTOS_RA.c",
        "FreeRTOS_Routing.c",
        "FreeRTOS_Sockets.c",
        "FreeRTOS_Stream_Buffer.c",
        "FreeRTOS_TCP_IP.c",
        "FreeRTOS_TCP_IP_IPv4.c",
        "FreeRTOS_TCP_IP_IPv6.c",
        "FreeRTOS_TCP_Reception.c",
        "FreeRTOS_TCP_State_Handling.c",
        "FreeRTOS_TCP_State_Handling_IPv4.c",
        "FreeRTOS_TCP_State_Handling_IPv6.c",
        "FreeRTOS_TCP_Transmission.c",
        "FreeRTOS_TCP_Transmission_IPv4.c",
        "FreeRTOS_TCP_Transmission_IPv6.c",
        "FreeRTOS_TCP_Utils.c",
        "FreeRTOS_TCP_Utils_IPv4.c",
        "FreeRTOS_TCP_Utils_IPv6.c",
        "FreeRTOS_TCP_WIN.c",
        "FreeRTOS_Tiny_TCP.c",
        "FreeRTOS_UDP_IP.c",
        "FreeRTOS_UDP_IPv4.c",
        "FreeRTOS_UDP_IPv6.c",
        "portable/BufferManagement/BufferAllocation_2.c",
    ];

    fn directory(variable: &str, what: &str) -> PathBuf {
        std::env::var_os(variable)
            .map(PathBuf::from)
            .unwrap_or_else(|| panic!("the freertos feature needs {variable}: {what}"))
    }

    pub fn build() {
        let kernel = directory(
            "FREERTOS_KERNEL_SRC",
            "the FreeRTOS kernel V11.1.0 release's directory",
        );
        let tcp = directory(
            "FREERTOS_TCP_SRC",
            "the FreeRTOS-Plus-TCP V4.4.2 release's directory",
        );
        let source = tcp.join("source");
        let mut build = cc::Build::new();
        build
            .include("freertos")
            .include(kernel.join("include"))
            .include(source.join("include"))
            .include(source.join("portable/Compiler/GCC"))
            .file("freertos/port.c")
            .file("freertos/shim.c")
            .flag("-fvisibility=hidden")
            .opt_level(2)
            .warnings(false);
        for file in KERNEL {
            build.file(kernel.join(file));
        }
        for file in TCP {
            build.file(source.join(file));
        }
        super::shared_library(&mut build, "freertos_difftest", "FREERTOS_DIFFTEST_LIBRARY");
    }
}
