//! The industrial device servers of `services::ot` against independent
//! clients: nmap's NSE scripts and Python client libraries, over real TCP
//! sockets.
//!
//! ```text
//! cargo test --features tokio --test ot_diff -- --nocapture
//! ```
//!
//! `cargo xtask ot-verify diff` runs it, with `OT_DIFF_PYTHON` naming a
//! Python that has the client libraries (pymodbus, fins, pymcprotocol). nmap must be on the
//! path.
//!
//! Each test serves one device from a host of a world network. A port on
//! 127.0.0.1 carries each connection to a sandbox's connection to the
//! host, so every byte crosses the world's network. The test then compares
//! what the independent client decoded with what the device holds: the
//! meaning, never the bytes.

use std::net::{Ipv4Addr, SocketAddr};
use std::process::Command;

use fictionet::stdlib::layer::Discard;
use fictionet::stdlib::network::{DatagramSocketExt, tcp};
use fictionet::stdlib::protocols::fins;
use fictionet::stdlib::protocols::modbus::{Category, Exception, Identification, ObjectId};
use fictionet::stdlib::protocols::slmp;
use fictionet::stdlib::services::ot::fins as ot_fins;
use fictionet::stdlib::services::ot::modbus;
use fictionet::stdlib::services::ot::slmp as ot_slmp;
use fictionet::stdlib::world::net::{Host, Net, Pools};
use fictionet::tokio::ConnectionTokioExt;
use fictionet_extras::world_thread::WorldThread;
use fictionet_test_support::sandbox;

/// The device's address in the world.
const DEVICE: Ipv4Addr = Ipv4Addr::new(198, 51, 100, 10);

/// A world serving one host, reached from local ports.
struct World {
    /// The local port that reaches each of the host's TCP ports, in order.
    ports: Vec<u16>,
    /// The local UDP port that reaches each of the host's UDP ports.
    udp_ports: Vec<u16>,
    /// The run, taken when the world stops.
    run: Option<WorldThread>,
    /// Runs the bridges' tokio work while the world runs.
    _runtime: tokio::runtime::Runtime,
}

impl World {
    /// Starts a world whose one host is built by `host` and reached at
    /// each of `tcp_ports` and `udp_ports`.
    fn start(
        host: impl FnOnce(Host) -> Host + Send + 'static,
        tcp_ports: &[u16],
        udp_ports: &[u16],
    ) -> World {
        let listeners: Vec<(std::net::TcpListener, u16)> = tcp_ports
            .iter()
            .map(|&port| (std::net::TcpListener::bind("127.0.0.1:0").unwrap(), port))
            .collect();
        let ports = listeners
            .iter()
            .map(|(l, _)| l.local_addr().unwrap().port())
            .collect();
        let sockets: Vec<(std::net::UdpSocket, u16)> = udp_ports
            .iter()
            .map(|&port| (std::net::UdpSocket::bind("127.0.0.1:0").unwrap(), port))
            .collect();
        let udp_ports = sockets
            .iter()
            .map(|(s, _)| s.local_addr().unwrap().port())
            .collect();
        let runtime = tokio::runtime::Builder::new_multi_thread()
            .enable_all()
            .build()
            .unwrap();
        let run = serve(runtime.handle().clone(), host, listeners, sockets);
        World {
            ports,
            udp_ports,
            run: Some(run),
            _runtime: runtime,
        }
    }
}

impl Drop for World {
    fn drop(&mut self) {
        if let Some(run) = self.run.take() {
            run.stop();
            let result = run.join();
            if !std::thread::panicking() {
                result.unwrap();
            }
        }
    }
}

/// Starts the world on a thread of its own, with `runtime` entered. It runs
/// until it is stopped.
fn serve(
    runtime: tokio::runtime::Handle,
    host: impl FnOnce(Host) -> Host + Send + 'static,
    listeners: Vec<(std::net::TcpListener, u16)>,
    sockets: Vec<(std::net::UdpSocket, u16)>,
) -> WorldThread {
    WorldThread::spawn_on(
        runtime,
        fictionet::Seed::from_u64(1),
        move |fcx| async move {
            let (attacher, attachments) = fictionet::attachments();
            Net::new(Pools::NONE)
                .ipv4_only()
                .host("device", move |h| host(h.at(DEVICE)))
                .start(&fcx, attachments)?;
            let machine =
                sandbox::machine(&fcx, attacher.attach("client")?, Ipv4Addr::new(10, 0, 0, 2));
            for (listener, port) in listeners {
                bridge(&fcx, listener, machine.tcp.clone(), port)?;
            }
            for (socket, port) in sockets {
                bridge_udp(&fcx, socket, machine.udp.clone(), port)?;
            }
            Ok(())
        },
    )
    .unwrap()
}

/// Copies each connection to `listener` to and from a new connection
/// from the sandbox to the device's `port`.
fn bridge(
    fcx: &fictionet::Cx,
    listener: std::net::TcpListener,
    tcp: tcp::Endpoint,
    port: u16,
) -> fictionet::Result {
    listener.set_nonblocking(true)?;
    let listener = tokio::net::TcpListener::from_std(listener)?;
    fcx.spawn(move |fcx| async move {
        while let Ok(accepted) = fcx.race(None, listener.accept()).await {
            let (mut outside, _) = accepted?;
            let tcp = tcp.clone();
            fcx.spawn(move |fcx| async move {
                match fcx.run(tcp
                    .connect(&fcx, SocketAddr::new(DEVICE.into(), port)))
                    .await
                {
                    Ok(conn) => {
                        let mut world = conn.into_tokio(&fcx);
                        let _ = tokio::io::copy_bidirectional(&mut outside, &mut world).await;
                    }
                    Err(error) => eprintln!("connecting to the device's port {port}: {error}"),
                }
                Ok(())
            });
        }
        Ok(())
    });
    Ok(())
}

/// Carries each outside peer's datagrams to the device's UDP `port` from
/// a sandbox socket of the peer's own, and the device's answers back.
fn bridge_udp(
    fcx: &fictionet::Cx,
    socket: std::net::UdpSocket,
    udp: fictionet::stdlib::network::udp::Endpoint,
    port: u16,
) -> fictionet::Result {
    socket.set_nonblocking(true)?;
    let outside = std::sync::Arc::new(tokio::net::UdpSocket::from_std(socket)?);
    let device = SocketAddr::new(DEVICE.into(), port);
    fcx.spawn(move |fcx| async move {
        let mut peers: std::collections::HashMap<
            SocketAddr,
            tokio::sync::mpsc::UnboundedSender<Vec<u8>>,
        > = std::collections::HashMap::new();
        let mut buffer = vec![0u8; 65536];
        while let Ok(received) = fcx.race(None, outside.recv_from(&mut buffer)).await {
            let (n, peer) = received?;
            let datagram = buffer[..n].to_vec();
            let sender = peers.entry(peer).or_insert_with(|| {
                let (tx, mut rx) = tokio::sync::mpsc::unbounded_channel::<Vec<u8>>();
                let mut world = udp.bind(0).expect("a sandbox port for the peer");
                let outside = outside.clone();
                fcx.spawn(move |fcx| async move {
                    loop {
                        tokio::select! {
                            next = rx.recv() => match next {
                                Some(datagram) => world.send_to(&datagram, device),
                                None => break,
                            },
                            answer = fcx.until_cancelled(world.recv()) => match answer {
                                Ok((answer, _)) => {
                                    let _ = outside.send_to(&answer, peer).await;
                                }
                                Err(_) => break,
                            },
                        }
                    }
                    Ok(())
                });
                tx
            });
            let _ = sender.send(datagram);
        }
        Ok(())
    });
    Ok(())
}

/// Runs `command` and returns what it printed, failing on a bad exit.
fn output(command: &mut Command) -> String {
    let out = command
        .output()
        .unwrap_or_else(|e| panic!("{command:?}: {e}"));
    assert!(
        out.status.success(),
        "{command:?} exited with {}: {}",
        out.status,
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

/// The Python with the client libraries.
fn python() -> Command {
    let python = std::env::var_os("OT_DIFF_PYTHON")
        .expect("OT_DIFF_PYTHON names a Python with the client libraries (cargo xtask ot-verify diff sets it)");
    let mut command = Command::new(python);
    command.arg("-I");
    command
}

/// The path of a client script in tests/ot_diff.
fn script(name: &str) -> std::path::PathBuf {
    std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests")
        .join("ot_diff")
        .join(name)
}

/// Runs nmap's `script` against `port` on 127.0.0.1 whatever its port
/// rule says, and returns nmap's normal output.
fn nmap(script: &str, port: u16, args: &[&str]) -> String {
    let mut command = Command::new("nmap");
    command
        .args(["-Pn", "-n", "-sT", "-p"])
        .arg(port.to_string())
        .arg("--script")
        .arg(format!("+{script}"))
        .args(args)
        .arg("127.0.0.1");
    let text = output(&mut command);
    println!("nmap {script}\n{text}");
    text
}

// ---------------------------------------------------------------------
// Modbus

/// Sixty-four coils and registers, and identification objects in every
/// category, whose extended ones take two responses to stream.
struct Table {
    coils: [bool; 64],
    registers: [u16; 64],
    identification: Identification,
}

fn modbus_identification() -> Identification {
    Identification::new("Acme Controls", "AC-100", "V1.02")
        .unwrap()
        .vendor_url("http://acme.example")
        .unwrap()
        .model_name("AC-100 Process Controller")
        .unwrap()
        .extended(0x80, vec![b'e'; 200])
        .unwrap()
        .extended(0x81, vec![b'f'; 120])
        .unwrap()
}

fn range<T>(table: &mut [T], address: u16, n: usize) -> Result<&mut [T], Exception> {
    let start = usize::from(address);
    table
        .get_mut(start..start + n)
        .ok_or(Exception::IllegalDataAddress)
}

impl modbus::Device for Table {
    fn read_coils(&mut self, address: u16, out: &mut [bool]) -> Result<(), Exception> {
        out.copy_from_slice(range(&mut self.coils, address, out.len())?);
        Ok(())
    }
    fn read_holding_registers(&mut self, address: u16, out: &mut [u16]) -> Result<(), Exception> {
        out.copy_from_slice(range(&mut self.registers, address, out.len())?);
        Ok(())
    }
    fn write_coils(&mut self, address: u16, values: &[bool]) -> Result<(), Exception> {
        range(&mut self.coils, address, values.len())?.copy_from_slice(values);
        Ok(())
    }
    fn write_registers(&mut self, address: u16, values: &[u16]) -> Result<(), Exception> {
        range(&mut self.registers, address, values.len())?.copy_from_slice(values);
        Ok(())
    }
    fn identification(&self) -> Option<&Identification> {
        Some(&self.identification)
    }
}

fn modbus_world() -> World {
    World::start(
        |host| {
            host.tcp_stack(502, Discard, |_| {
                modbus::stack(Table {
                    coils: [false; 64],
                    registers: [0; 64],
                    identification: modbus_identification(),
                })
            })
        },
        &[502],
        &[],
    )
}

fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|b| format!("{b:02x}")).collect()
}

/// pymodbus streams every code to its end, reads single objects, writes
/// and reads registers and coils, and gets the exceptions the device
/// answers with; each decoded value is what the device holds.
#[test]
fn modbus_against_pymodbus() {
    let world = modbus_world();
    let text = output(
        python()
            .arg(script("modbus.py"))
            .arg("127.0.0.1")
            .arg(world.ports[0].to_string()),
    );
    println!("pymodbus: {text}");
    let got: serde_json::Value = serde_json::from_str(&text).unwrap();
    let device = modbus_identification();
    let conformity = device.conformity().code();
    for (code, top) in [
        (1, Category::Basic),
        (2, Category::Regular),
        (3, Category::Extended),
    ] {
        let stream = &got["streams"][code.to_string()];
        let expected: serde_json::Map<String, serde_json::Value> = device
            .objects()
            .iter()
            .filter(|o| o.id.category() <= top)
            .map(|o| (o.id.0.to_string(), hex(&o.value).into()))
            .collect();
        assert_eq!(
            stream["objects"],
            serde_json::Value::Object(expected),
            "code {code}"
        );
        assert_eq!(stream["conformity"], conformity, "code {code}");
    }
    assert!(
        got["streams"]["3"]["responses"].as_u64().unwrap() > 1,
        "the extended objects take more than one response"
    );
    for (id, single) in got["individual"].as_object().unwrap() {
        let id: u8 = id.parse().unwrap();
        match device.get(ObjectId(id)) {
            Some(value) => assert_eq!(single["objects"][id.to_string()], hex(value), "object {id}"),
            None => assert_eq!(
                single["error"],
                Exception::IllegalDataAddress.code(),
                "object {id}"
            ),
        }
    }
    assert_eq!(
        got["registers"],
        serde_json::json!([0, 0, 1, 2, 3, 0xffff, 0x1234, 0, 0])
    );
    assert_eq!(
        got["coils"],
        serde_json::json!([
            false, false, false, true, false, true, true, false, false, true, false, false
        ])
    );
    assert_eq!(got["past_the_end"], Exception::IllegalDataAddress.code());
    assert_eq!(got["unsupported"], Exception::IllegalFunction.code());
}

/// nmap's modbus-discover reads the basic objects and prints them joined
/// by spaces.
#[test]
fn modbus_against_nmap_modbus_discover() {
    let world = modbus_world();
    let text = nmap("modbus-discover", world.ports[0], &[]);
    let device = modbus_identification();
    let basic: Vec<String> = device
        .objects()
        .iter()
        .filter(|o| o.id.category() == Category::Basic)
        .map(|o| String::from_utf8(o.value.clone()).unwrap())
        .collect();
    let line = format!("Device identification: {}", basic.join(" "));
    assert!(text.contains(&line), "nmap did not print {line:?}");
}

// ---------------------------------------------------------------------
// FINS

/// A CJ2M with 1,024 DM words, whose writes need PROGRAM or MONITOR mode.
struct Cj2m {
    dm: Vec<u16>,
    mode: fins::Mode,
    identity: fins::ControllerIdentity,
    configuration: fins::ControllerConfiguration,
}

fn cj2m() -> Cj2m {
    Cj2m {
        dm: vec![0; 1024],
        mode: fins::Mode::Run,
        identity: fins::ControllerIdentity::new(
            b"CJ2M-CPU32",
            b"02.01",
            fins::AreaData {
                program_area: 20,
                iom: 23,
                dm_words: 32768,
                timer_counter: 8,
                em_banks: 1,
                unused: 0,
                memory_card: 0,
                memory_card_size: 0,
            },
        )
        .unwrap(),
        configuration: fins::ControllerConfiguration {
            bus_units: [0; 16],
            reserved: [0; 32],
            bus_masters: 0,
            racks: 1,
        },
    }
}

impl Cj2m {
    fn words(
        &mut self,
        area: fins::Area,
        address: fins::MemoryAddress,
        n: usize,
    ) -> Result<&mut [u16], fins::EndCode> {
        if area != fins::Area::DmWord {
            return Err(fins::EndCode::AREA_MISSING);
        }
        let start = usize::from(address.word);
        self.dm
            .get_mut(start..start + n)
            .ok_or(fins::EndCode::ADDRESS_RANGE_EXCEEDED)
    }
}

impl ot_fins::Controller for Cj2m {
    fn read(
        &mut self,
        area: fins::Area,
        address: fins::MemoryAddress,
        out: &mut [u8],
    ) -> Result<(), fins::EndCode> {
        let words = self.words(area, address, out.len() / 2)?;
        for (chunk, word) in out.as_chunks_mut::<2>().0.iter_mut().zip(words.iter()) {
            chunk.copy_from_slice(&word.to_be_bytes());
        }
        Ok(())
    }
    fn write(
        &mut self,
        area: fins::Area,
        address: fins::MemoryAddress,
        data: &[u8],
    ) -> Result<(), fins::EndCode> {
        if self.mode == fins::Mode::Run {
            return Err(fins::EndCode::WRONG_MODE_RUNNING);
        }
        let words = self.words(area, address, data.len() / 2)?;
        for (word, chunk) in words.iter_mut().zip(data.as_chunks::<2>().0) {
            *word = u16::from_be_bytes(*chunk);
        }
        Ok(())
    }
    fn run(&mut self, mode: fins::RunMode) -> Result<(), fins::EndCode> {
        self.mode = match mode {
            fins::RunMode::Monitor => fins::Mode::Monitor,
            fins::RunMode::Run => fins::Mode::Run,
        };
        Ok(())
    }
    fn stop(&mut self) -> Result<(), fins::EndCode> {
        self.mode = fins::Mode::Program;
        Ok(())
    }
    fn identity(&self) -> &fins::ControllerIdentity {
        &self.identity
    }
    fn configuration(&self) -> &fins::ControllerConfiguration {
        &self.configuration
    }
    fn status(&self) -> fins::ControllerStatus {
        fins::ControllerStatus::new(self.mode)
    }
    fn node(&self) -> u8 {
        1
    }
}

fn fins_world() -> World {
    World::start(
        |host| {
            host.tcp_stack(fins::PORT, Discard, |_| ot_fins::tcp_stack(cj2m()))
                .udp_stack(
                    fins::PORT,
                    fictionet::stdlib::layer::Budget::new(1 << 20),
                    Discard,
                    |_| ot_fins::udp(cj2m()),
                )
        },
        &[fins::PORT],
        &[fins::PORT],
    )
}

/// What nmap's omron-info printed for `key`.
fn field<'a>(text: &'a str, key: &str) -> Option<&'a str> {
    text.lines().find_map(|line| {
        line.trim_start_matches(['|', '_', ' '])
            .strip_prefix(&format!("{key}: "))
    })
}

/// nmap's omron-info reads CPU UNIT DATA READ over TCP, after the node
/// address exchange; each field it prints is the controller's. (Its UDP
/// form needs nmap's UDP scan, which needs root; the fins library covers
/// FINS/UDP below.)
#[test]
fn fins_against_nmap_omron_info() {
    let world = fins_world();
    let device = cj2m();
    let model = String::from_utf8(device.identity.model.to_vec()).unwrap();
    let version = String::from_utf8(device.identity.version.to_vec()).unwrap();
    let area = device.identity.area;
    {
        let text = nmap("omron-info", world.ports[0], &[]);
        assert_eq!(
            field(&text, "Response Code"),
            Some("Normal completion (0x0000)")
        );
        // The model is padded with spaces and has no NUL, so nmap reads the
        // version into it, as it does on a real CJ2M.
        let read = field(&text, "Controller Model").unwrap();
        assert_eq!(
            read,
            format!("{model}{}", version.trim_end_matches('\0')).trim_end()
        );
        assert_eq!(
            field(&text, "Controller Version"),
            Some(version.trim_end_matches('\0'))
        );
        for (key, value) in [
            ("Program Area Size", area.program_area.to_string()),
            ("IOM size", area.iom.to_string()),
            ("No. DM Words", area.dm_words.to_string()),
            ("Timer/Counter", area.timer_counter.to_string()),
            ("Expansion DM Size", area.em_banks.to_string()),
            ("Kind of Memory Card", "No Memory Card".to_string()),
            ("Memory Card Size", area.memory_card_size.to_string()),
        ] {
            assert_eq!(field(&text, key), Some(value.as_str()), "{key}");
        }
    }
}

/// The fins client library opens a FINS/TCP connection, and over TCP and
/// UDP reads and writes DM words, stops the controller and starts it
/// again; what it decodes is what the controller holds.
#[test]
fn fins_against_the_fins_library() {
    let world = fins_world();
    let text = output(
        python()
            .arg(script("fins.py"))
            .arg("127.0.0.1")
            .arg(world.ports[0].to_string())
            .arg(world.udp_ports[0].to_string()),
    );
    println!("fins: {text}");
    let got: serde_json::Value = serde_json::from_str(&text).unwrap();
    for transport in ["tcp", "udp"] {
        let run = &got[transport];
        assert_eq!(
            run["write_in_run"],
            fins::EndCode::WRONG_MODE_RUNNING.0,
            "{transport}"
        );
        assert_eq!(run["stop"], fins::EndCode::NORMAL.0, "{transport}");
        assert_eq!(run["write"], fins::EndCode::NORMAL.0, "{transport}");
        assert_eq!(
            run["read"],
            serde_json::json!([0, 1000, 65535, 4660, 0]),
            "{transport}"
        );
        assert_eq!(run["dint"], 0x1234_5678, "{transport}");
        assert_eq!(run["run"], fins::EndCode::NORMAL.0, "{transport}");
        assert_eq!(
            run["undefined"],
            fins::EndCode::UNDEFINED_COMMAND.0,
            "{transport}"
        );
        assert_eq!(run["service"], run["sent_service"], "{transport}");
    }
    // The server's node comes back in the opening.
    assert_eq!(got["tcp"]["server_node"], 1);
}

// ---------------------------------------------------------------------
// MELSEC MC protocol

/// An R08CPU with 1,024 data registers and internal relays.
struct R08 {
    d: Vec<u16>,
    m: Vec<bool>,
}

impl R08 {
    fn span(len: usize, head: u32, n: usize) -> Result<std::ops::Range<usize>, slmp::EndCode> {
        let start = head as usize;
        if start + n > len {
            return Err(slmp::EndCode::ADDRESS);
        }
        Ok(start..start + n)
    }
}

impl ot_slmp::Station for R08 {
    fn read_words(
        &mut self,
        device: slmp::Device,
        head: u32,
        out: &mut [u16],
    ) -> Result<(), slmp::EndCode> {
        match device {
            slmp::Device::DataRegister => {
                out.copy_from_slice(&self.d[Self::span(self.d.len(), head, out.len())?])
            }
            slmp::Device::InternalRelay => {
                let bits = &self.m[Self::span(self.m.len(), head, 16 * out.len())?];
                for (word, chunk) in out.iter_mut().zip(bits.chunks(16)) {
                    *word = chunk
                        .iter()
                        .enumerate()
                        .map(|(i, &b)| u16::from(b) << i)
                        .sum();
                }
            }
            _ => return Err(slmp::EndCode::REQUEST),
        }
        Ok(())
    }
    fn read_bits(
        &mut self,
        device: slmp::Device,
        head: u32,
        out: &mut [bool],
    ) -> Result<(), slmp::EndCode> {
        if device != slmp::Device::InternalRelay {
            return Err(slmp::EndCode::REQUEST);
        }
        out.copy_from_slice(&self.m[Self::span(self.m.len(), head, out.len())?]);
        Ok(())
    }
    fn write_words(
        &mut self,
        device: slmp::Device,
        head: u32,
        values: &[u16],
    ) -> Result<(), slmp::EndCode> {
        if device != slmp::Device::DataRegister {
            return Err(slmp::EndCode::REQUEST);
        }
        let range = Self::span(self.d.len(), head, values.len())?;
        self.d[range].copy_from_slice(values);
        Ok(())
    }
    fn write_bits(
        &mut self,
        device: slmp::Device,
        head: u32,
        values: &[bool],
    ) -> Result<(), slmp::EndCode> {
        if device != slmp::Device::InternalRelay {
            return Err(slmp::EndCode::REQUEST);
        }
        let range = Self::span(self.m.len(), head, values.len())?;
        self.m[range].copy_from_slice(values);
        Ok(())
    }
    fn cpu_model(&self) -> slmp::CpuModel {
        slmp::CpuModel::new(b"R08CPU", 0x4801).unwrap()
    }
    fn run(&mut self, _: bool, _: slmp::Clear) -> Result<(), slmp::EndCode> {
        Ok(())
    }
    fn stop(&mut self) -> Result<(), slmp::EndCode> {
        Ok(())
    }
}

/// pymcprotocol reads the CPU model, writes and reads words and bits,
/// reads bits as words, and gets the end codes the station answers with;
/// each decoded value is what the station holds.
#[test]
fn slmp_against_pymcprotocol() {
    let world = World::start(
        |host| {
            host.tcp_stack(slmp::PORT, Discard, |_| {
                ot_slmp::stack(R08 {
                    d: vec![0; 1024],
                    m: vec![false; 1024],
                })
            })
        },
        &[slmp::PORT],
        &[],
    );
    let text = output(
        python()
            .arg(script("slmp.py"))
            .arg("127.0.0.1")
            .arg(world.ports[0].to_string()),
    );
    println!("pymcprotocol: {text}");
    let got: serde_json::Value = serde_json::from_str(&text).unwrap();
    assert_eq!(got["cpu"], serde_json::json!(["R08CPU", "4801"]));
    // pymcprotocol reads words as signed.
    assert_eq!(got["words"], serde_json::json!([0, 1, -1, 0x1234, 0]));
    assert_eq!(got["bits"], serde_json::json!([0, 0, 0, 1, 0, 1, 1, 0, 0]));
    assert_eq!(got["bit_words"], serde_json::json!([0b1101 << 3]));
    assert_eq!(got["past_the_end"], slmp::EndCode::ADDRESS.0);
    assert_eq!(got["stop"], 0);
    assert_eq!(got["run"], 0);
}
