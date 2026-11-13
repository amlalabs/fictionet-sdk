//! S7comm against independent implementations, over real TCP sockets.
//!
//! ```text
//! S7_PYTHON=<python with python-snap7 2.x> cargo test --features tokio --test s7_diff
//! ```
//!
//! `cargo xtask s7-verify diff` runs it. python-snap7 2.x bundles the snap7
//! C library; `S7_PYTHON` names a Python that has it installed. nmap is
//! found on the path.
//!
//! Three comparisons, each of decoded meaning, never of bytes this SDK
//! wrote:
//!
//! - snap7's client against Fictionet's server, a host in a world reached
//!   from 127.0.0.1 through a sandbox: every value snap7 decodes (memory,
//!   the system status lists, CPU and order code, protection, block lists
//!   and info, an upload, the run state across stop and start, the codes of
//!   what is refused) is compared with what the world's PLC holds, and a
//!   block snap7 downloads with what the PLC received.
//! - nmap's `s7-info` script against the same server: the module, the
//!   hardware, the version, the system name, the module type, the serial
//!   number, the plant identification and the copyright it prints are the
//!   PLC's identity records.
//! - Fictionet's client against snap7's server: the bytes it reads from
//!   snap7's data block and flags are the ones the script registered, what
//!   it writes is what snap7's memory holds after, and the system status
//!   lists it decodes are the ones snap7's own client decodes.

use std::collections::BTreeMap;
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Ipv4Addr, SocketAddr, TcpStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::{Arc, Mutex};

use fictionet::InterfaceExt;
use fictionet::stdlib::network::tcp;
use fictionet::stdlib::protocols::s7comm::{
    self, Area, Block, BlockCounts, BlockEntry, BlockFile, BlockInfo, BlockType, Client,
    ClientEvent, ComponentIdentification, ErrorCode, Identity, Item, Language, Message, Mode,
    ModeStatus, ModuleIdentification, Plc, ReadRequest, Reply, ReturnCode, Settings, Setup,
    SetupRequest, Station, Szl, SzlId, SzlList, TransportSettings, UserdataReply, UserdataRequest,
    WriteRequest, component, module,
};
use fictionet::stdlib::world::net::{Net, Pools};
use fictionet::tokio::ConnectionTokioExt;
use fictionet_test_support::sandbox;
use serde_json::Value;

const SITE: Ipv4Addr = Ipv4Addr::new(10, 41, 0, 10);

/// What the world's PLC holds, shared by its connections and the test.
struct State {
    db1: Vec<u8>,
    flags: Vec<u8>,
    inputs: Vec<u8>,
    blocks: BTreeMap<Block, Vec<u8>>,
    identity: Identity,
    mode: Mode,
    downloaded: Vec<(BlockFile, Vec<u8>)>,
}

/// A block in load memory form, as snap7's upload and download read it:
/// the 36-byte compact header, the code and the 56-byte footer.
fn s7_block(subblock: u8, number: u16, code: &[u8]) -> Vec<u8> {
    let total = 36 + code.len() + 56;
    let mut b = vec![0x70, 0x70, 1, 1, 1, subblock];
    b.extend_from_slice(&number.to_be_bytes());
    b.extend_from_slice(&(total as u32).to_be_bytes());
    b.extend_from_slice(&[0; 22]);
    b.extend_from_slice(&(code.len() as u16).to_be_bytes());
    b.extend_from_slice(code);
    b.extend_from_slice(&[0; 20]);
    b.extend_from_slice(b"AUTHOR\0\0FAMILY\0\0NAME\0\0\0\0");
    b.extend_from_slice(&[0x11, 0, 0, 0]);
    b.extend_from_slice(&[0; 8]);
    b
}

impl State {
    fn new() -> State {
        let mut blocks = BTreeMap::new();
        let ob1: Vec<u8> = (0..900u32).map(|i| (i * 13 % 256) as u8).collect();
        blocks.insert(
            Block {
                kind: BlockType::Ob,
                number: 1,
            },
            s7_block(0x08, 1, &ob1),
        );
        for n in [1u16, 2, 5, 40] {
            blocks.insert(
                Block {
                    kind: BlockType::Db,
                    number: n,
                },
                s7_block(0x0a, n, &[n as u8; 20]),
            );
        }
        let text = |i, s: &str| ComponentIdentification::new(i, s);
        State {
            db1: (0..128u8).map(|i| i.wrapping_mul(5)).collect(),
            flags: vec![0; 16],
            inputs: (100..116).collect(),
            blocks,
            identity: Identity {
                modules: vec![
                    ModuleIdentification::new(
                        module::MODULE,
                        "TEST 100-0AB00-0AB0",
                        0x00c0,
                        [0, 3, 0, 1],
                    ),
                    ModuleIdentification::new(
                        module::BASIC_HARDWARE,
                        "TEST 100-0AB00-0HW0",
                        0x00c0,
                        [0, 3, 0, 1],
                    ),
                    ModuleIdentification::new(module::BASIC_FIRMWARE, "", 0, [b'V', 4, 7, 2]),
                ],
                components: vec![
                    text(component::AUTOMATION_SYSTEM, "Pump station"),
                    text(component::MODULE_NAME, "CPU of line 2"),
                    text(component::PLANT_DESIGNATION, "Plant north"),
                    text(component::COPYRIGHT, "Test copyright"),
                    text(component::SERIAL_NUMBER, "S T-12345678"),
                    text(component::MODULE_TYPE_NAME, "TEST CPU 100"),
                ],
            },
            mode: Mode::Run,
            downloaded: Vec::new(),
        }
    }
}

/// One connection's handle on the shared PLC.
#[derive(Clone)]
struct Shared(Arc<Mutex<State>>);

impl Shared {
    fn area<'a>(state: &'a mut State, area: Area) -> Result<&'a mut Vec<u8>, ReturnCode> {
        match area {
            Area::DataBlock(1) => Ok(&mut state.db1),
            Area::Flags => Ok(&mut state.flags),
            Area::Inputs | Area::Peripheral => Ok(&mut state.inputs),
            _ => Err(ReturnCode::OBJECT_MISSING),
        }
    }
}

impl Plc for Shared {
    fn read(&mut self, item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
        let mut state = self.0.lock().unwrap();
        let area = Shared::area(&mut state, item.area)?;
        let at = item.byte_offset() as usize;
        out.copy_from_slice(
            area.get(at..at + out.len())
                .ok_or(ReturnCode::INVALID_ADDRESS)?,
        );
        Ok(())
    }

    fn write(&mut self, item: &Item, data: &[u8]) -> Result<(), ReturnCode> {
        let mut state = self.0.lock().unwrap();
        let area = Shared::area(&mut state, item.area)?;
        let at = item.byte_offset() as usize;
        area.get_mut(at..at + data.len())
            .ok_or(ReturnCode::INVALID_ADDRESS)?
            .copy_from_slice(data);
        Ok(())
    }

    fn identity(&self) -> Identity {
        self.0.lock().unwrap().identity.clone()
    }

    fn mode(&self) -> ModeStatus {
        ModeStatus::of(self.0.lock().unwrap().mode)
    }

    fn block_counts(&self) -> BlockCounts {
        let state = self.0.lock().unwrap();
        let mut counts = BlockCounts::default();
        for kind in BlockType::ALL {
            counts.set(
                kind,
                state.blocks.keys().filter(|b| b.kind == kind).count() as u16,
            );
        }
        counts
    }

    fn blocks(&self, kind: BlockType) -> Vec<BlockEntry> {
        let state = self.0.lock().unwrap();
        state
            .blocks
            .keys()
            .filter(|b| b.kind == kind)
            .map(|b| BlockEntry {
                number: b.number,
                flags: 0x22,
                language: Language::DB,
            })
            .collect()
    }

    fn block_info(&self, block: Block) -> Result<BlockInfo, ErrorCode> {
        let state = self.0.lock().unwrap();
        let bytes = state.blocks.get(&block).ok_or(ErrorCode::BLOCK_NOT_FOUND)?;
        let mc7 = u16::from_be_bytes([bytes[34], bytes[35]]);
        Ok(BlockInfo {
            load_len: bytes.len() as u32,
            ..BlockInfo::new(block, Language::DB, mc7)
        })
    }

    fn block_len(&mut self, block: Block) -> Result<usize, ErrorCode> {
        let state = self.0.lock().unwrap();
        state
            .blocks
            .get(&block)
            .map(Vec::len)
            .ok_or(ErrorCode::BLOCK_NOT_FOUND)
    }

    fn upload(&mut self, block: Block, offset: usize, out: &mut [u8]) -> Result<(), ErrorCode> {
        let state = self.0.lock().unwrap();
        let bytes = state.blocks.get(&block).ok_or(ErrorCode::BLOCK_NOT_FOUND)?;
        out.copy_from_slice(&bytes[offset..offset + out.len()]);
        Ok(())
    }

    fn download(&mut self, file: BlockFile, bytes: &[u8]) -> Result<(), ErrorCode> {
        self.0
            .lock()
            .unwrap()
            .downloaded
            .push((file, bytes.to_vec()));
        Ok(())
    }

    fn control(&mut self, service: &s7comm::Control<'_>) -> Result<(), ErrorCode> {
        let mut state = self.0.lock().unwrap();
        match service {
            s7comm::Control::Start(_) => {
                state.mode = Mode::Run;
                Ok(())
            }
            s7comm::Control::Insert(_) => Ok(()),
            _ => Err(ErrorCode::NOT_IMPLEMENTED),
        }
    }

    fn stop(&mut self) -> Result<(), ErrorCode> {
        self.0.lock().unwrap().mode = Mode::Stop;
        Ok(())
    }
}

fn python() -> PathBuf {
    PathBuf::from(
        std::env::var_os("S7_PYTHON").expect("S7_PYTHON names a Python with python-snap7 2.x"),
    )
}

fn script(name: &str) -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("tests/s7_diff")
        .join(name)
}

/// Serves the world with the S7 server on port 102 of [`SITE`], bridged to
/// `listener`, until `stopped` closes.
fn serve(
    listener: std::net::TcpListener,
    plc: Shared,
    mut stopped: fictionet::End,
) -> fictionet::Result {
    let runtime = tokio::runtime::Builder::new_multi_thread()
        .enable_all()
        .build()?;
    let _entered = runtime.enter();
    fictionet::block_on(fictionet::run(
        fictionet::Seed::from_u64(102),
        move |fcx| async move {
            let (attacher, attachments) = fictionet::attachments();
            let settings = Settings {
                most: Setup {
                    amq_calling: 4,
                    amq_called: 4,
                    pdu: 480,
                },
                station: Some(Station { rack: 0, slot: 2 }),
            };
            Net::new(Pools::NONE)
                .ipv4_only()
                .host("plc", move |host| {
                    host.at(SITE).tcp_stack(
                        s7comm::PORT,
                        fictionet::stdlib::layer::Discard,
                        move |_| s7comm::stack(plc.clone(), settings, TransportSettings::default()),
                    )
                })
                .start(&fcx, attachments)?;
            let machine = sandbox::machine(
                &fcx,
                attacher.attach("scanner")?,
                Ipv4Addr::new(10, 0, 0, 2),
            );
            bridge(&fcx, listener, machine.tcp.clone())?;
            let _ = stopped.recv(&fcx).await;
            fcx.cancel();
            Ok(())
        },
    ))
}

/// Copies each connection to `listener` to and from a new connection from
/// the sandbox to the PLC.
fn bridge(
    fcx: &fictionet::Cx,
    listener: std::net::TcpListener,
    tcp: tcp::Endpoint,
) -> fictionet::Result {
    listener.set_nonblocking(true)?;
    let listener = tokio::net::TcpListener::from_std(listener)?;
    fcx.spawn(move |fcx| async move {
        while let Ok(accepted) = fcx.race(None, listener.accept()).await {
            let (mut host, _) = accepted?;
            let tcp = tcp.clone();
            fcx.spawn(move |fcx| async move {
                if let Ok(conn) = tcp
                    .connect(&fcx, SocketAddr::new(SITE.into(), s7comm::PORT))
                    .await
                {
                    let mut world = conn.into_tokio(&fcx);
                    let _ = tokio::io::copy_bidirectional(&mut host, &mut world).await;
                }
                Ok(())
            });
        }
        Ok(())
    });
    Ok(())
}

fn hex(v: &Value) -> Vec<u8> {
    let s = v.as_str().unwrap_or_else(|| panic!("hex, not {v}"));
    (0..s.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&s[i..i + 2], 16).unwrap())
        .collect()
}

fn bytes(v: &Value) -> Vec<u8> {
    v.as_array()
        .unwrap_or_else(|| panic!("a list of bytes, not {v}"))
        .iter()
        .map(|b| b.as_u64().unwrap() as u8)
        .collect()
}

/// A text field of a record, up to its first zero or its end, spaces trimmed.
fn text(field: &[u8]) -> String {
    let end = field.iter().position(|b| *b == 0).unwrap_or(field.len());
    String::from_utf8_lossy(&field[..end])
        .trim_end()
        .to_string()
}

#[test]
fn snap7_and_nmap_against_the_server_and_the_client_against_snap7() {
    let state = Arc::new(Mutex::new(State::new()));
    let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
    let port = listener.local_addr().unwrap().port();
    let (stop, stopped) = fictionet::pair();
    let world = {
        let plc = Shared(state.clone());
        std::thread::spawn(move || serve(listener, plc, stopped))
    };

    let mut failures = Vec::new();
    snap7_client(port, &state, &mut failures);
    nmap(port, &state, &mut failures);
    drop(stop);
    world.join().unwrap().unwrap();
    client_against_snap7(&mut failures);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

macro_rules! check {
    ($failures:expr, $what:expr, $got:expr, $want:expr) => {{
        let (got, want) = ($got, $want);
        println!("{}: {:?}", $what, got);
        if got != want {
            $failures.push(format!("{}: got {:?}, want {:?}", $what, got, want));
        }
    }};
}

/// snap7's client against the world's server.
fn snap7_client(port: u16, state: &Arc<Mutex<State>>, failures: &mut Vec<String>) {
    let before = State::new();
    let output = Command::new(python())
        .arg("-I")
        .arg(script("snap7_client.py"))
        .arg(port.to_string())
        .output()
        .unwrap();
    assert!(
        output.status.success(),
        "snap7 client: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    let out: Value = serde_json::from_slice(&output.stdout).unwrap();
    let after = state.lock().unwrap();
    check!(failures, "snap7 pdu", out["pdu"].as_u64(), Some(480));
    check!(
        failures,
        "snap7 db1 head",
        bytes(&out["db1_head"]),
        before.db1[..16].to_vec()
    );
    check!(
        failures,
        "snap7 db1 written",
        bytes(&out["db1_back"]),
        (0..10).collect::<Vec<u8>>()
    );
    check!(
        failures,
        "PLC db1 written",
        after.db1[100..110].to_vec(),
        (0..10).collect::<Vec<u8>>()
    );
    check!(
        failures,
        "snap7 db missing is an error",
        out["db_missing"].get("error").is_some(),
        true
    );
    check!(
        failures,
        "snap7 flags",
        bytes(&out["flags"]),
        after.flags[..8].to_vec()
    );
    check!(failures, "PLC flag written", after.flags[4], 0x55);
    check!(
        failures,
        "snap7 inputs",
        bytes(&out["inputs"]),
        before.inputs[..8].to_vec()
    );

    for (key, id, want) in [
        (
            "szl_0011",
            SzlId::MODULES,
            Szl::Modules(before.identity.modules.clone()),
        ),
        (
            "szl_001c",
            SzlId::COMPONENTS,
            Szl::Components(before.identity.components.clone()),
        ),
    ] {
        let data = hex(&out[key]["data"]);
        let mut list = id.0.to_be_bytes().to_vec();
        list.extend_from_slice(&[0, 0]);
        list.extend_from_slice(&(out[key]["len"].as_u64().unwrap() as u16).to_be_bytes());
        list.extend_from_slice(&(out[key]["count"].as_u64().unwrap() as u16).to_be_bytes());
        list.extend_from_slice(&data);
        check!(
            failures,
            format!("snap7 {key}"),
            SzlList::parse(&list).and_then(|l| l.records()),
            Some(want)
        );
    }
    check!(
        failures,
        "snap7 missing SZL is an error",
        out["szl_missing"].get("error").is_some(),
        true
    );

    let component = |index| {
        text(
            &before
                .identity
                .components
                .iter()
                .find(|c| c.index == index)
                .unwrap()
                .text,
        )
    };
    let info = &out["cpu_info"];
    check!(
        failures,
        "snap7 AS name",
        info["ASName"].as_str().map(str::to_string),
        Some(component(component::AUTOMATION_SYSTEM))
    );
    check!(
        failures,
        "snap7 module name",
        info["ModuleName"].as_str().map(str::to_string),
        Some(component(component::MODULE_NAME))
    );
    check!(
        failures,
        "snap7 copyright",
        info["Copyright"].as_str().map(str::to_string),
        Some(component(component::COPYRIGHT))
    );
    check!(
        failures,
        "snap7 serial number",
        info["SerialNumber"].as_str().map(str::to_string),
        Some(component(component::SERIAL_NUMBER))
    );
    check!(
        failures,
        "snap7 module type",
        info["ModuleTypeName"].as_str().map(str::to_string),
        Some(component(component::MODULE_TYPE_NAME))
    );
    let order = &out["order_code"];
    check!(
        failures,
        "snap7 order code",
        order["code"].as_str().map(|s| s.trim_end().to_string()),
        Some(text(&before.identity.modules[0].order_number))
    );
    let firmware = before.identity.modules[2].version;
    check!(
        failures,
        "snap7 version",
        bytes(&order["version"]),
        firmware[1..].to_vec()
    );
    check!(
        failures,
        "snap7 state",
        out["state"].as_str(),
        Some("S7CpuStatusRun")
    );
    let p = s7comm::Protection::default();
    check!(
        failures,
        "snap7 protection",
        out["protection"].as_array().map(|a| a
            .iter()
            .map(|v| v.as_u64().unwrap() as u16)
            .collect::<Vec<_>>()),
        Some(vec![
            p.switch_level,
            p.password_level,
            p.level,
            p.mode_switch,
            p.startup_switch
        ])
    );
    let counts = &out["blocks"];
    let count = |kind| before.blocks.keys().filter(|b| b.kind == kind).count() as u64;
    check!(
        failures,
        "snap7 OB count",
        counts["OBCount"].as_u64(),
        Some(count(BlockType::Ob))
    );
    check!(
        failures,
        "snap7 DB count",
        counts["DBCount"].as_u64(),
        Some(count(BlockType::Db))
    );
    check!(
        failures,
        "snap7 FC count",
        counts["FCCount"].as_u64(),
        Some(0)
    );
    let dbs: Vec<u64> = before
        .blocks
        .keys()
        .filter(|b| b.kind == BlockType::Db)
        .map(|b| u64::from(b.number))
        .collect();
    check!(
        failures,
        "snap7 DB list",
        out["dbs"]
            .as_array()
            .map(|a| a.iter().map(|v| v.as_u64().unwrap()).collect::<Vec<_>>()),
        Some(dbs)
    );
    let db1 = &before.blocks[&Block {
        kind: BlockType::Db,
        number: 1,
    }];
    check!(
        failures,
        "snap7 block info number",
        out["block_info"]["number"].as_u64(),
        Some(1)
    );
    check!(
        failures,
        "snap7 block info load size",
        out["block_info"]["load"].as_u64(),
        Some(db1.len() as u64)
    );
    check!(
        failures,
        "snap7 block info MC7 size",
        out["block_info"]["mc7"].as_u64(),
        Some(20)
    );
    check!(
        failures,
        "snap7 missing block info is an error",
        out["block_info_missing"].get("error").is_some(),
        true
    );
    check!(
        failures,
        "snap7 upload",
        hex(&out["upload"]),
        before.blocks[&Block {
            kind: BlockType::Ob,
            number: 1
        }]
            .clone()
    );
    check!(
        failures,
        "snap7 download",
        out["download"].as_u64(),
        Some(0)
    );
    let sent = hex(&out["download_sent"]);
    let file = BlockFile {
        block: Block {
            kind: BlockType::Db,
            number: 7,
        },
        filesystem: s7comm::Filesystem::Passive,
    };
    check!(
        failures,
        "PLC download",
        after.downloaded.clone(),
        vec![(file, sent)]
    );
    check!(failures, "snap7 stop", out["stop"].as_u64(), Some(0));
    check!(
        failures,
        "snap7 state after stop",
        out["state_stopped"].as_str(),
        Some("S7CpuStatusStop")
    );
    check!(failures, "snap7 start", out["start"].as_u64(), Some(0));
    check!(
        failures,
        "snap7 state after start",
        out["state_started"].as_str(),
        Some("S7CpuStatusRun")
    );
    check!(
        failures,
        "snap7 delete refused",
        out["delete"].as_u64().is_some_and(|c| c != 0),
        true
    );
}

/// nmap's s7-info against the world's server.
fn nmap(port: u16, state: &Arc<Mutex<State>>, failures: &mut Vec<String>) {
    let output = Command::new("nmap")
        .args(["-Pn", "-n", "-sT", "--script", "+s7-info", "-p"])
        .arg(port.to_string())
        .arg("127.0.0.1")
        .output()
        .unwrap();
    let text_out = String::from_utf8_lossy(&output.stdout).to_string();
    println!("{text_out}");
    let field = |name: &str| {
        text_out
            .lines()
            .find_map(|l| {
                l.trim_start_matches(['|', '_', ' '])
                    .strip_prefix(&format!("{name}: "))
            })
            .map(|v| v.trim_end().to_string())
    };
    let state = state.lock().unwrap();
    let component = |index| {
        Some(text(
            &state
                .identity
                .components
                .iter()
                .find(|c| c.index == index)
                .unwrap()
                .text,
        ))
    };
    let modules = &state.identity.modules;
    check!(
        failures,
        "nmap module",
        field("Module"),
        Some(text(&modules[0].order_number))
    );
    check!(
        failures,
        "nmap basic hardware",
        field("Basic Hardware"),
        Some(text(&modules[1].order_number))
    );
    let v = modules[2].version;
    check!(
        failures,
        "nmap version",
        field("Version"),
        Some(format!("{}.{}.{}", v[1], v[2], v[3]))
    );
    check!(
        failures,
        "nmap system name",
        field("System Name"),
        component(component::AUTOMATION_SYSTEM)
    );
    check!(
        failures,
        "nmap module type",
        field("Module Type"),
        component(component::MODULE_NAME)
    );
    check!(
        failures,
        "nmap serial number",
        field("Serial Number"),
        component(component::SERIAL_NUMBER)
    );
    check!(
        failures,
        "nmap plant identification",
        field("Plant Identification"),
        component(component::PLANT_DESIGNATION)
    );
    check!(
        failures,
        "nmap copyright",
        field("Copyright"),
        component(component::COPYRIGHT)
    );
}

/// Sends `bytes` and reads until `n` messages or a disconnect came.
fn exchange(
    stream: &mut TcpStream,
    client: &mut Client,
    bytes: &[u8],
    n: usize,
) -> Vec<ClientEvent> {
    stream.write_all(bytes).unwrap();
    let mut events = Vec::new();
    let mut buf = [0u8; 4096];
    while events.len() < n {
        let got = stream.read(&mut buf).unwrap();
        assert!(got > 0, "snap7's server closed the connection");
        events.extend(client.push(&buf[..got]).unwrap());
    }
    events
}

fn message(events: Vec<ClientEvent>) -> Vec<u8> {
    match events.as_slice() {
        [ClientEvent::Message(m)] => m.clone(),
        other => panic!("one message answers, not {other:?}"),
    }
}

/// Fictionet's client against snap7's server.
fn client_against_snap7(failures: &mut Vec<String>) {
    let port = {
        let probe = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        probe.local_addr().unwrap().port()
    };
    let mut server = Command::new(python())
        .arg("-I")
        .arg(script("snap7_server.py"))
        .arg(port.to_string())
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()
        .unwrap();
    let mut lines = BufReader::new(server.stdout.take().unwrap()).lines();
    assert_eq!(lines.next().unwrap().unwrap(), "ready");

    let mut stream = TcpStream::connect(("127.0.0.1", port)).unwrap();
    let mut client = Client::new();
    let cr = client.connect(&[1, 0], &[1, 2], 1024);
    let events = exchange(&mut stream, &mut client, &cr, 1);
    check!(
        failures,
        "snap7 server confirms",
        matches!(events.as_slice(), [ClientEvent::Confirmed { .. }]),
        true
    );
    let (_, setup) = client.job(&SetupRequest(Setup {
        amq_calling: 1,
        amq_called: 1,
        pdu: 480,
    }));
    let m = message(exchange(&mut stream, &mut client, &setup, 1));
    let settled = Reply::parse(&Message::parse(&m).unwrap());
    check!(
        failures,
        "snap7 server settles",
        matches!(settled, Ok(Reply::Setup(s)) if s.pdu >= s7comm::MIN_PDU),
        true
    );

    let read = |stream: &mut TcpStream, client: &mut Client, items: &[Item]| {
        let (_, job) = client.job(&ReadRequest(items));
        let m = message(exchange(stream, client, &job, 1));
        match Reply::parse(&Message::parse(&m).unwrap()) {
            Ok(Reply::Read(results)) => results
                .iter()
                .map(|r| r.map(|(_, b)| b.to_vec()))
                .collect::<Vec<_>>(),
            other => panic!("a read answer, not {other:?}"),
        }
    };
    let db1_pattern: Vec<u8> = (0..64u32).map(|i| (i * 3 % 256) as u8).collect();
    let got = read(
        &mut stream,
        &mut client,
        &[
            Item::bytes(Area::DataBlock(1), 4, 20),
            Item::bytes(Area::Flags, 0, 8),
        ],
    );
    check!(
        failures,
        "client reads snap7 db1",
        got[0].clone(),
        Ok(db1_pattern[4..24].to_vec())
    );
    check!(
        failures,
        "client reads snap7 flags",
        got[1].clone(),
        Ok((0..8).collect::<Vec<u8>>())
    );
    let got = read(
        &mut stream,
        &mut client,
        &[Item::bytes(Area::DataBlock(9), 0, 2)],
    );
    check!(
        failures,
        "client reads a missing db of snap7",
        got[0].is_err(),
        true
    );

    let (_, write) = client.job(&WriteRequest(&[
        (Item::bytes(Area::DataBlock(1), 40, 3), b"abc"),
        (Item::bytes(Area::Flags, 10, 1), &[0xaa]),
    ]));
    let m = message(exchange(&mut stream, &mut client, &write, 1));
    let codes = match Reply::parse(&Message::parse(&m).unwrap()) {
        Ok(Reply::Write(r)) => r.iter().collect::<Vec<_>>(),
        other => panic!("a write answer, not {other:?}"),
    };
    check!(
        failures,
        "client writes to snap7",
        codes,
        vec![ReturnCode::SUCCESS, ReturnCode::SUCCESS]
    );

    let mut lists = BTreeMap::new();
    for id in [SzlId::MODULES, SzlId::COMPONENTS] {
        let (_, request) = client.userdata(&UserdataRequest::ReadSzl { id, index: 0 });
        let mut joined = Vec::new();
        let mut next = request;
        loop {
            let m = message(exchange(&mut stream, &mut client, &next, 1));
            let reply = UserdataReply::parse(&Message::parse(&m).unwrap()).unwrap();
            joined.extend_from_slice(reply.result.unwrap().bytes().unwrap());
            if !reply.more {
                break;
            }
            next = client
                .userdata(&UserdataRequest::Next(s7comm::Listing::Szl, reply.sequence))
                .1;
        }
        lists.insert(id, joined);
    }
    drop(stream);

    server.stdin.as_mut().unwrap().write_all(b"\n").unwrap();
    let report: Value = serde_json::from_str(&lines.next().unwrap().unwrap()).unwrap();
    server.wait().unwrap();
    let mut db1_after = db1_pattern.clone();
    db1_after[40..43].copy_from_slice(b"abc");
    check!(
        failures,
        "snap7 db1 after the client wrote",
        bytes(&report["db1"]),
        db1_after
    );
    check!(
        failures,
        "snap7 flag after the client wrote",
        bytes(&report["flags"])[10],
        0xaa
    );
    for (id, key) in [(SzlId::MODULES, "0011"), (SzlId::COMPONENTS, "001c")] {
        let ours = SzlList::parse(&lists[&id]).unwrap_or_else(|| panic!("SZL {key} reads"));
        let theirs = &report["szl"][key];
        check!(
            failures,
            format!("SZL {key} record length"),
            u64::from(ours.record_len),
            theirs["len"].as_u64().unwrap()
        );
        check!(
            failures,
            format!("SZL {key} count"),
            u64::from(ours.count),
            theirs["count"].as_u64().unwrap()
        );
        check!(
            failures,
            format!("SZL {key} records"),
            ours.records.to_vec(),
            hex(&theirs["data"])
        );
        check!(
            failures,
            format!("SZL {key} decodes"),
            ours.records().is_some(),
            true
        );
    }
}
