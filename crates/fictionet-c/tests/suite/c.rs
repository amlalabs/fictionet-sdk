//! The C side: the header against the library, and the examples built
//! with the system's C compiler against the static library and run.
//!
//! The static library is built the way a C program's build builds it
//! (`cargo rustc --crate-type staticlib`, `panic = "abort"`, the
//! `fictionet_c_staticlib` configuration), without Rust's standard
//! library: it would not link otherwise, its panic handler clashing with
//! the standard library's.

use std::fmt::Write as _;
use std::mem::{offset_of, size_of};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::{env, fs};

use fictionet_c::Code;
use fictionet_c::types::{
    Allocator, BootstrapSocket, Capacity, Cidr, Config, DF_DO, DF_DONT, DF_WANT, Device, Endpoint,
    FAMILY_IPV4, FAMILY_IPV6, FAMILY_NONE, Ip, Limits, MEDIUM_ETHERNET, MEDIUM_IP, TcpBuffers,
    TcpGroup, TcpListener, TcpOptions, TcpStatus, TcpStream, UdpBuffers, UdpError, UdpGroup,
    UdpOptions, UdpSocket, UdpStatus,
};

/// The crate's folder.
fn root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

/// A scratch folder of this test run.
fn scratch() -> PathBuf {
    PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("fictionet-c")
}

/// The static library. Each test that links it asks cargo for it; cargo's
/// lock on the target folder makes the tests wait for the first build, and
/// the later ones find it up to date.
fn staticlib() -> PathBuf {
    let target = scratch().join("staticlib");
    let cargo = env::var("CARGO").unwrap_or_else(|_| "cargo".into());
    let status = Command::new(cargo)
        .args([
            "rustc",
            "--release",
            "--locked",
            "--crate-type",
            "staticlib",
        ])
        .args(["--config", "profile.release.panic=\"abort\""])
        .arg("--manifest-path")
        .arg(root().join("Cargo.toml"))
        .arg("--target-dir")
        .arg(&target)
        .args(["--", "--cfg", "fictionet_c_staticlib"])
        .env_remove("RUSTFLAGS")
        .env_remove("CARGO_ENCODED_RUSTFLAGS")
        .status()
        .expect("cargo runs");
    assert!(status.success(), "the static library builds");
    target.join("release").join("libfictionet_c.a")
}

/// The C compiler: `$CC`, or `cc`.
fn cc() -> Command {
    Command::new(env::var("CC").unwrap_or_else(|_| "cc".into()))
}

/// Compiles `sources` with the header against the static library into
/// `name`, warnings as errors.
fn build(name: &str, sources: &[PathBuf]) -> PathBuf {
    let out = scratch().join(name);
    fs::create_dir_all(scratch()).unwrap();
    let status = cc()
        .args(["-std=c11", "-Wall", "-Wextra", "-Werror", "-pedantic"])
        .arg("-I")
        .arg(root().join("include"))
        .args(sources)
        .arg(staticlib())
        .arg("-Wl,--gc-sections")
        .arg("-o")
        .arg(&out)
        .status()
        .expect("the C compiler runs");
    assert!(status.success(), "{name} compiles and links");
    out
}

/// The source of the example `name`.
fn source(name: &str) -> PathBuf {
    root().join("examples").join(format!("{name}.c"))
}

/// Builds and runs the example `name`; its output.
fn example(name: &str) -> String {
    let exe = build(name, &[source(name)]);
    let out = Command::new(exe).output().unwrap();
    assert!(
        out.status.success(),
        "{name} failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn echo_server_example() {
    assert_eq!(example("echo_server"), "echoed: hello\n");
}

#[test]
fn udp_client_example() {
    assert_eq!(example("udp_client"), "reply: ping\n");
}

#[test]
fn heap_example() {
    assert_eq!(example("heap"), "received: hello\nevery block came back\n");
}

/// A network's code is compiled once for each kind of memory, and a program
/// that makes one kind has no code of the other: only its `poll` is there.
#[test]
fn a_program_links_the_network_it_makes() {
    for (name, own, other) in [
        ("udp_client", "Borrowed", "CAllocator"),
        ("heap", "CAllocator", "Borrowed"),
    ] {
        let exe = build(&format!("linked_{name}"), &[source(name)]);
        let exe = fs::read(exe).unwrap();
        let symbols = String::from_utf8_lossy(&exe);
        let polls = |kind| {
            symbols
                .split('\0')
                .any(|s| s.contains(kind) && s.contains("7Network4poll"))
        };
        assert!(polls(own), "{name} polls its network");
        assert!(!polls(other), "{name} has a poll for {other}");
    }
}

/// The names of the functions the library exports.
fn exported() -> Vec<String> {
    let mut names = Vec::new();
    for entry in fs::read_dir(root().join("src")).unwrap() {
        let text = fs::read_to_string(entry.unwrap().path()).unwrap();
        for line in text.lines() {
            if let Some(rest) = line.split("extern \"C\" fn ").nth(1)
                && line.trim_start().starts_with("pub")
            {
                let name: String = rest
                    .chars()
                    .take_while(|c| *c == '_' || c.is_ascii_alphanumeric())
                    .collect();
                names.push(name);
            }
        }
    }
    names.sort();
    names
}

/// The names of the functions the header declares.
fn declared() -> Vec<String> {
    let header = fs::read_to_string(root().join("include/fictionet.h")).unwrap();
    let mut names = Vec::new();
    for line in header.lines() {
        if line.starts_with("fnet_err_t fnet_") || line.starts_with("const char *fnet_") {
            let head = line.split('(').next().unwrap();
            names.push(head.rsplit([' ', '*']).next().unwrap().to_string());
        }
    }
    names.sort();
    names
}

#[test]
fn the_header_declares_every_export() {
    let exported = exported();
    assert!(exported.len() > 40, "{exported:?}");
    assert_eq!(declared(), exported);
}

#[test]
fn every_export_is_called_by_a_test() {
    let mut tests = String::new();
    for file in ["heap.rs", "net.rs", "tcp.rs", "udp.rs"] {
        let path = root().join("tests").join("suite").join(file);
        tests.push_str(&fs::read_to_string(path).unwrap());
    }
    for name in exported() {
        assert!(tests.contains(&format!("{name}(")), "no test calls {name}");
    }
}

/// `name`'s size and each field's offset, as static assertions.
macro_rules! layout {
    ($out:ident, $c:literal, $t:ty { $($field:ident),* }) => {
        writeln!($out, "_Static_assert(sizeof({}) == {}, \"{} size\");", $c, size_of::<$t>(), $c).unwrap();
        $(writeln!(
            $out,
            "_Static_assert(offsetof({}, {}) == {}, \"{}.{}\");",
            $c, stringify!($field), offset_of!($t, $field), $c, stringify!($field)
        ).unwrap();)*
    };
}

/// A constant's value, as a static assertion.
fn constant(out: &mut String, name: &str, value: i64) {
    writeln!(out, "_Static_assert({name} == {value}, \"{name}\");").unwrap();
}

/// Static assertions of the network's structs: sizes and field offsets.
fn layouts(c: &mut String) {
    layout!(c, "fnet_ip_t", Ip { family, bytes });
    layout!(c, "fnet_endpoint_t", Endpoint { addr, port });
    layout!(c, "fnet_cidr_t", Cidr { addr, prefix_len });
    layout!(
        c,
        "fnet_config_t",
        Config {
            tcp_sequence_numbers,
            tcp_ports,
            udp_ports,
            neighbor_times,
            duplicate_address_nonces,
            ipv4_identifications,
            cookie_key,
            mac,
            has_cookie_key
        }
    );
    layout!(
        c,
        "fnet_capacity_t",
        Capacity {
            tcp_sockets,
            udp_sockets,
            tcp_resets,
            neighbors,
            packet_bytes,
            icmp_messages
        }
    );
    layout!(
        c,
        "fnet_limits_t",
        Limits {
            tcp,
            tcp_len,
            udp,
            udp_len,
            tcp_resets,
            neighbors,
            packet_bytes,
            icmp_messages
        }
    );
    layout!(
        c,
        "fnet_allocator_t",
        Allocator {
            user,
            alloc,
            realloc,
            free
        }
    );
    layout!(
        c,
        "fnet_device_t",
        Device {
            user,
            medium,
            loopback,
            mtu,
            receive,
            release,
            transmit,
            send
        }
    );
}

/// Static assertions of TCP's structs and handles.
fn tcp_layouts(c: &mut String) {
    layout!(
        c,
        "fnet_tcp_buffers_t",
        TcpBuffers {
            receive_bytes,
            send_bytes
        }
    );
    layout!(c, "fnet_tcp_group_t", TcpGroup { count, buffers });
    layout!(
        c,
        "fnet_tcp_status_t",
        TcpStatus {
            state,
            is_open,
            is_listening,
            is_active,
            may_send,
            may_recv,
            can_send,
            can_recv,
            recv_capacity,
            send_capacity,
            recv_queue,
            send_queue,
            local,
            remote,
            listen
        }
    );
    layout!(
        c,
        "fnet_tcp_options_t",
        TcpOptions {
            timeout_us,
            keep_alive_us,
            ack_delay_us,
            nagle,
            hop_limit,
            tos,
            congestion,
            timestamps
        }
    );
    layout!(c, "fnet_tcp_listener_t", TcpListener { index, serial });
    layout!(c, "fnet_tcp_stream_t", TcpStream { index, serial });
}

/// Static assertions of UDP's structs and handles.
fn udp_layouts(c: &mut String) {
    layout!(c, "fnet_udp_t", UdpSocket { index, serial });
    layout!(c, "fnet_bootstrap_t", BootstrapSocket { index, serial });
    layout!(c, "fnet_udp_buffers_t", UdpBuffers { datagrams, bytes });
    layout!(c, "fnet_udp_group_t", UdpGroup { count, buffers });
    layout!(
        c,
        "fnet_udp_status_t",
        UdpStatus {
            endpoint,
            is_open,
            can_send,
            can_recv,
            packet_recv_capacity,
            packet_send_capacity,
            payload_recv_capacity,
            payload_send_capacity,
            send_queue,
            recv_queue
        }
    );
    layout!(
        c,
        "fnet_udp_options_t",
        UdpOptions {
            hop_limit,
            df_mode,
            ip_options_len,
            ip_options
        }
    );
    layout!(
        c,
        "fnet_udp_error_t",
        UdpError {
            kind,
            icmp_type,
            icmp_code,
            icmp_rest,
            most
        }
    );
}

/// Static assertions of every constant's value.
fn constants(c: &mut String) {
    let codes = [
        ("FNET_OK", Code::Ok),
        ("FNET_ERR_FULL", Code::Full),
        ("FNET_ERR_INVALID_HANDLE", Code::InvalidHandle),
        ("FNET_ERR_INVALID_STATE", Code::InvalidState),
        ("FNET_ERR_UNADDRESSABLE", Code::Unaddressable),
        ("FNET_ERR_WOULD_BLOCK", Code::WouldBlock),
        ("FNET_ERR_FINISHED", Code::Finished),
        ("FNET_ERR_RESET", Code::Reset),
        ("FNET_ERR_REFUSED", Code::Refused),
        ("FNET_ERR_TIMED_OUT", Code::TimedOut),
        ("FNET_ERR_INVALID_COUNT", Code::InvalidCount),
        ("FNET_ERR_TRUNCATED", Code::Truncated),
        ("FNET_ERR_TOO_LARGE", Code::TooLarge),
        ("FNET_ERR_INVALID_OPTION", Code::InvalidOption),
        ("FNET_ERR_PORT_SHARED", Code::PortShared),
        ("FNET_ERR_IN_USE", Code::InUse),
        ("FNET_ERR_NOT_LOCAL", Code::NotLocal),
        ("FNET_ERR_NOT_BOUND", Code::NotBound),
        ("FNET_ERR_NOT_ANY_IPV4", Code::NotAnyIpv4),
        ("FNET_ERR_NOT_ACQUIRING", Code::NotAcquiring),
        ("FNET_ERR_LAYOUT", Code::Layout),
        ("FNET_ERR_DEVICE", Code::Device),
        ("FNET_ERR_HARDWARE_ADDRESS", Code::HardwareAddress),
        ("FNET_ERR_ADDRESS", Code::Address),
        ("FNET_ERR_ROUTES", Code::Routes),
        ("FNET_ERR_ROUTER", Code::Router),
        ("FNET_ERR_PREFIX_TOO_LONG", Code::PrefixTooLong),
        ("FNET_ERR_MEMORY", Code::Memory),
        ("FNET_ERR_NULL", Code::Null),
        ("FNET_ERR_ARGUMENT", Code::Argument),
        ("FNET_ERR_BUSY", Code::Busy),
        ("FNET_ERR_ALLOCATION", Code::Allocation),
    ];
    for (name, code) in codes {
        constant(c, name, i64::from(code as i32));
    }
    let header = fs::read_to_string(root().join("include/fictionet.h")).unwrap();
    assert_eq!(
        header.matches("#define FNET_ERR_").count() + 1,
        codes.len(),
        "every code is checked"
    );
    for (name, value) in [
        ("FNET_FAMILY_NONE", FAMILY_NONE),
        ("FNET_IPV4", FAMILY_IPV4),
        ("FNET_IPV6", FAMILY_IPV6),
        ("FNET_MEDIUM_IP", MEDIUM_IP),
        ("FNET_MEDIUM_ETHERNET", MEDIUM_ETHERNET),
        ("FNET_RENO", fictionet_c::RENO),
        ("FNET_CUBIC", fictionet_c::CUBIC),
        ("FNET_DF_WANT", DF_WANT),
        ("FNET_DF_DONT", DF_DONT),
        ("FNET_DF_DO", DF_DO),
        ("FNET_UDP_ERROR_NONE", fictionet_c::UDP_ERROR_NONE),
        ("FNET_UDP_ERROR_ICMP", fictionet_c::UDP_ERROR_ICMP),
        ("FNET_UDP_ERROR_ARGUMENTS", fictionet_c::UDP_ERROR_ARGUMENTS),
        ("FNET_UDP_ERROR_NO_ROUTE", fictionet_c::UDP_ERROR_NO_ROUTE),
        ("FNET_UDP_ERROR_TOO_LARGE", fictionet_c::UDP_ERROR_TOO_LARGE),
        (
            "FNET_UDP_ERROR_LOCAL_NETWORK",
            fictionet_c::UDP_ERROR_LOCAL_NETWORK,
        ),
    ] {
        constant(c, name, i64::from(value));
    }
}

#[test]
fn the_header_matches_the_library() {
    let mut c = String::from("#include <stddef.h>\n#include \"fictionet.h\"\n");
    layouts(&mut c);
    tcp_layouts(&mut c);
    udp_layouts(&mut c);
    constants(&mut c);
    // Every function the header declares is in the library: the program
    // takes each one's address and links.
    c.push_str("typedef void (*any_fn)(void);\nint main(void) {\n    any_fn all[] = {\n");
    for name in declared() {
        writeln!(c, "        (any_fn){name},").unwrap();
    }
    c.push_str("    };\n    return all[0] == 0;\n}\n");
    fs::create_dir_all(scratch()).unwrap();
    let source = scratch().join("layout.c");
    fs::write(&source, c).unwrap();
    let exe = build("layout", &[source]);
    assert!(Command::new(exe).status().unwrap().success());
}
