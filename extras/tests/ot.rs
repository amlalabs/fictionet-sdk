//! Vendor device profiles through a running world: clients read each
//! profile's identity over real connections, and raw probes see each
//! profile's stack.

use std::future::Future;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::sync::Arc;
use std::time::Duration;

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::devices::identity::{Device, Version};
use fictionet::stdlib::devices::memory::Area;
use fictionet::stdlib::devices::modbus::Client;
use fictionet::stdlib::devices::plc::{Controller, Plc, Scan};
use fictionet::stdlib::devices::process::{Shared, Tank, shared};
use fictionet::stdlib::network::ConnectionExt;
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::ip::{self, Fields, packet_with, transport_checksum};
use fictionet::stdlib::network::tcp::{Mss, TcpConnection};
use fictionet::stdlib::protocols::enip::{self, Command, Cpf, Packet as EnipPacket, item};
use fictionet::stdlib::protocols::modbus::{Exception, Frame, Request, Response};
use fictionet::stdlib::world::net::{Endpoints, Host, Net, Pools};
use fictionet::{Cx, Interface, InterfaceExt, Packet};
use fictionet_extras::ot::stack::Stack;
use fictionet_extras::ot::{Unit, omron, rockwell, schneider, sel, wago};
use fictionet_test_support::timeout;
use fictionet_test_support::world::world;
use tokio::sync::mpsc;

const DEVICE: Ipv4Addr = Ipv4Addr::new(192, 168, 50, 10);
const CLIENT: Ipv4Addr = Ipv4Addr::new(192, 168, 50, 100);

fn unit() -> Unit {
    Unit {
        serial: "00c0ffee".into(),
        nic: [0x12, 0x34, 0x56],
        station: "Pump station 4".into(),
        location: "Lift station".into(),
        firmware: Some(Version {
            major: 1,
            minor: 6,
            patch: 2,
        }),
    }
}

fn controller(config: fictionet::stdlib::devices::plc::Config) -> Shared<Plc<Tank>> {
    shared(Plc::new(config, |_: &mut Scan<'_>| {}, ()))
}

/// Runs `client` once on a host at `CLIENT`, and returns what it sends.
fn client_host<T, F, Fut>(tx: mpsc::UnboundedSender<T>, client: F) -> Host
where
    T: Send + 'static,
    F: Fn(Cx, Endpoints) -> Fut + Send + Sync + 'static,
    Fut: Future<Output = T> + Send + 'static,
{
    let client = Arc::new(client);
    Host::new("client")
        .at(CLIENT)
        .program(move |fcx: Cx, machine: Endpoints| {
            let (tx, client) = (tx.clone(), client.clone());
            async move {
                let _ = tx.send(client(fcx, machine).await);
                Ok(())
            }
        })
}

async fn from_client<T>(fcx: &Cx, rx: &mut mpsc::UnboundedReceiver<T>) -> T {
    timeout(fcx, Duration::from_secs(30), rx.recv())
        .await
        .flatten()
        .expect("the client sent nothing")
}

async fn modbus_call(
    fcx: &Cx,
    conn: &mut TcpConnection,
    client: &mut Client,
    request: &Request,
) -> Response {
    let frame = client.send(request).unwrap();
    conn.write_all(fcx, &frame.to_bytes().unwrap())
        .await
        .unwrap();
    let mut received = Vec::new();
    loop {
        if let Some((frame, used)) = Frame::parse_prefix(&received).unwrap() {
            assert_eq!(used, received.len());
            return client.receive(&frame).unwrap();
        }
        let mut buf = [0u8; 512];
        let n = conn.read(fcx, &mut buf).await.unwrap();
        assert!(n > 0, "the server closed the connection");
        received.extend_from_slice(&buf[..n]);
    }
}

async fn list_identity(fcx: &Cx, machine: &Endpoints) -> enip::Identity {
    let to = SocketAddr::new(DEVICE.into(), enip::PORT);
    let mut conn = machine.tcp.connect(fcx, to).await.unwrap();
    let request = EnipPacket {
        command: Command::ListIdentity,
        session_handle: 0,
        status: 0,
        sender_context: *b"profiles",
        options: 0,
        data: Vec::new(),
    };
    conn.write_all(fcx, &request.to_bytes().unwrap())
        .await
        .unwrap();
    let mut received = Vec::new();
    let reply = loop {
        if received.len() >= enip::HEADER_LEN {
            let len = usize::from(u16::from_le_bytes([received[2], received[3]]));
            if received.len() >= enip::HEADER_LEN + len {
                break EnipPacket::parse(&received[..enip::HEADER_LEN + len]).unwrap();
            }
        }
        let mut buf = [0u8; 512];
        let n = conn.read(fcx, &mut buf).await.unwrap();
        assert!(n > 0, "the server closed the connection");
        received.extend_from_slice(&buf[..n]);
    };
    let items = Cpf::parse(&reply.data).unwrap().items;
    assert_eq!(items[0].type_id, item::LIST_IDENTITY_RESPONSE);
    enip::Identity::parse(&items[0].data).unwrap()
}

fn network() -> Net {
    Net::new(Pools::NONE).ipv4_only()
}

#[test]
fn an_m221_answers_modbus_and_list_identity_with_its_profile() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let model = schneider::M221::Ce16T;
        let plc = controller(model.config(&unit));
        let station = model.station(&fcx, &unit, plc.clone());
        let (tx, mut rx) = mpsc::unbounded_channel();
        let client = client_host(tx, |fcx: Cx, machine: Endpoints| async move {
            let to = SocketAddr::new(DEVICE.into(), 502);
            let mut conn = machine.tcp.connect(&fcx, to).await.unwrap();
            let mut client = Client::new(1);
            let id = Request::Other {
                function: 0x2b,
                data: vec![0x0e, 1, 0],
            };
            let id = modbus_call(&fcx, &mut conn, &mut client, &id).await;
            let write = Request::WriteSingleRegister {
                address: 7999,
                value: 0x4242,
            };
            let write = modbus_call(&fcx, &mut conn, &mut client, &write).await;
            let past = Request::ReadHoldingRegisters {
                address: 8000,
                quantity: 1,
            };
            let past = modbus_call(&fcx, &mut conn, &mut client, &past).await;
            let listed = list_identity(&fcx, &machine).await;
            (id, write, past, listed)
        });
        let (_attacher, attachments) = fictionet::attachments();
        network()
            .add_host(station.host(Host::new("m221").at(DEVICE)))
            .add_host(client)
            .start(&fcx, attachments)?;
        let (id, write, past, listed) = from_client(&fcx, &mut rx).await;
        let identity = plc.lock().identity().clone();
        // Device identification's basic objects, as the client parsed them.
        let Response::Other(data) = id else {
            panic!("not device identification: {id:?}");
        };
        let objects = objects(&data);
        assert_eq!(objects[0], (0, identity.vendor.as_bytes().to_vec()));
        assert_eq!(objects[1], (1, identity.order_number.as_bytes().to_vec()));
        // The last holding register is %MW7999, the last word of the
        // markers; the one after it is past the profile's 8000.
        assert!(matches!(write, Response::WriteSingleRegister { .. }));
        let markers = plc.lock().memory().area(Area::Markers).unwrap().clone();
        assert_eq!(markers.word(7999 * 2), Ok(0x4242));
        assert!(matches!(
            past,
            Response::Exception(Exception::IllegalDataAddress)
        ));
        let cip = model.cip(&unit);
        assert_eq!(listed.vendor_id, cip.vendor_id);
        assert_eq!(listed.device_type, cip.device_type);
        assert_eq!(listed.product_code, cip.product_code);
        assert_eq!(listed.serial_number, cip.serial_number);
        assert_eq!(listed.product_name, identity.product.as_bytes());
        assert_eq!(
            listed.revision,
            [identity.firmware.major, identity.firmware.minor]
        );
        Ok(())
    });
}

/// The objects of a Read Device Identification reply's data, after the
/// MEI type: each object's id and value.
fn objects(data: &[u8]) -> Vec<(u8, Vec<u8>)> {
    let count = usize::from(data[5]);
    let mut at = 6;
    let mut out = Vec::new();
    for _ in 0..count {
        let (id, len) = (data[at], usize::from(data[at + 1]));
        out.push((id, data[at + 2..at + 2 + len].to_vec()));
        at += 2 + len;
    }
    out
}

#[test]
fn a_compactlogix_lists_the_status_of_its_keyswitch() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let model = rockwell::CompactLogix::L33ER;
        let plc = controller(model.config(&unit));
        let device: Shared<dyn Device> = plc.clone();
        let station = model.station(&fcx, &unit, device, rockwell::Keyswitch::Remote);
        let (tx, mut rx) = mpsc::unbounded_channel();
        let client = client_host(tx, |fcx: Cx, machine: Endpoints| async move {
            list_identity(&fcx, &machine).await
        });
        let (_attacher, attachments) = fictionet::attachments();
        network()
            .add_host(station.host(Host::new("plc").at(DEVICE)))
            .add_host(client)
            .start(&fcx, attachments)?;
        let listed = from_client(&fcx, &mut rx).await;
        let cip = model.cip(&unit, rockwell::Keyswitch::Remote, true);
        assert_eq!(listed.status, cip.status);
        assert_eq!(
            listed.status,
            rockwell::status(rockwell::Keyswitch::Remote, true)
        );
        assert_eq!(listed.product_code, cip.product_code);
        assert_eq!(listed.serial_number, 0x00c0_ffee);
        assert_eq!(
            listed.product_name,
            model.identity(&unit).product.as_bytes()
        );
        Ok(())
    });
}

#[test]
fn a_wago_serves_its_register_map() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let model = wago::Wago::Controller750_881;
        let plc = controller(model.config(&unit));
        plc.lock()
            .memory_mut()
            .area_mut(Area::Inputs)
            .unwrap()
            .set_word(2 * 3, 0x0bad)
            .unwrap();
        let station = model.station(&fcx, plc.clone());
        let (tx, mut rx) = mpsc::unbounded_channel();
        let client = client_host(tx, |fcx: Cx, machine: Endpoints| async move {
            let to = SocketAddr::new(DEVICE.into(), 502);
            let mut conn = machine.tcp.connect(&fcx, to).await.unwrap();
            let mut client = Client::new(1);
            let mut call =
                async |request| modbus_call(&fcx, &mut conn, &mut client, &request).await;
            let input = call(Request::ReadInputRegisters {
                address: 3,
                quantity: 1,
            })
            .await;
            let write = call(Request::WriteMultipleRegisters {
                address: 0x3000 + 10,
                values: vec![1, 2],
            })
            .await;
            let info = call(Request::ReadHoldingRegisters {
                address: 0x2012,
                quantity: 3,
            })
            .await;
            let inputs_read_only = call(Request::WriteSingleRegister {
                address: 3,
                value: 9,
            })
            .await;
            let hole = call(Request::ReadHoldingRegisters {
                address: 0x6000,
                quantity: 1,
            })
            .await;
            (input, write, info, inputs_read_only, hole)
        });
        let (_attacher, attachments) = fictionet::attachments();
        network()
            .add_host(station.host(Host::new("wago").at(DEVICE)))
            .add_host(client)
            .start(&fcx, attachments)?;
        let (input, write, info, inputs_read_only, hole) = from_client(&fcx, &mut rx).await;
        assert_eq!(input, Response::Registers(vec![0x0bad]));
        assert!(matches!(write, Response::WriteMultiple { quantity: 2, .. }));
        let markers = plc.lock().memory().area(Area::Markers).unwrap().clone();
        assert_eq!((markers.word(20), markers.word(22)), (Ok(1), Ok(2)));
        // The item number and the firmware the controller reports.
        let firmware = unit.firmware.unwrap();
        assert_eq!(
            info,
            Response::Registers(vec![
                881,
                u16::from(firmware.major),
                u16::from(firmware.minor)
            ])
        );
        let illegal =
            |r: &Response| matches!(r, Response::Exception(Exception::IllegalDataAddress));
        assert!(illegal(&inputs_read_only), "{inputs_read_only:?}");
        assert!(illegal(&hole), "{hole:?}");
        Ok(())
    });
}

/// A raw IPv4 TCP SYN from the sandbox to `port` of the device, offering
/// MSS `mss`, window scale and SACK.
fn syn(from: Ipv4Addr, port: u16, mss: u16) -> Packet {
    let mut t = vec![0u8; 32];
    t[0..2].copy_from_slice(&40000u16.to_be_bytes());
    t[2..4].copy_from_slice(&port.to_be_bytes());
    t[4..8].copy_from_slice(&1000u32.to_be_bytes());
    t[12] = 8 << 4;
    t[13] = 0x02;
    t[14..16].copy_from_slice(&65535u16.to_be_bytes());
    // MSS, NOP, window scale 7, SACK permitted, NOP, NOP.
    t[20..32].copy_from_slice(&[2, 4, (mss >> 8) as u8, mss as u8, 1, 3, 3, 7, 4, 2, 1, 1]);
    let sum = transport_checksum(from.into(), DEVICE.into(), ip::protocol::TCP, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    let fields = Fields {
        id: 1,
        ..Fields::default()
    };
    packet_with(from.into(), DEVICE.into(), ip::protocol::TCP, fields, &t)
}

/// A raw ICMP echo request from the sandbox to the device.
fn ping(from: Ipv4Addr) -> Packet {
    let mut message = vec![8, 0, 0, 0, 0x12, 0x34, 0, 1, b'p', b'i', b'n', b'g'];
    let sum = ip::checksum(&message);
    message[2..4].copy_from_slice(&sum.to_be_bytes());
    packet_with(
        from.into(),
        DEVICE.into(),
        ip::protocol::ICMP,
        Fields::default(),
        &message,
    )
}

/// What a probe's reply shows of the stack: TTL, Don't Fragment, TCP
/// flags, window and MSS option.
#[derive(Debug, PartialEq, Eq)]
struct Seen {
    protocol: u8,
    ttl: u8,
    dont_fragment: bool,
    flags: u8,
    window: u16,
    options: Vec<u8>,
}

fn seen(packet: &[u8]) -> Seen {
    let header = Header::parse_whole(packet).expect("an IP packet");
    let t = header.payload(packet);
    let tcp = header.protocol == ip::protocol::TCP;
    let len = if tcp { usize::from(t[12] >> 4) * 4 } else { 0 };
    Seen {
        protocol: header.protocol,
        ttl: packet[8],
        dont_fragment: packet[6] & 0x40 != 0,
        flags: if tcp { t[13] } else { 0 },
        window: if tcp {
            u16::from_be_bytes([t[14], t[15]])
        } else {
            0
        },
        options: if tcp { t[20..len].to_vec() } else { Vec::new() },
    }
}

/// The first packet the device sends the sandbox.
async fn next(fcx: &Cx, wire: &mut fictionet::End) -> Packet {
    loop {
        let packet = timeout(fcx, Duration::from_secs(10), wire.recv(fcx))
            .await
            .expect("the device sent nothing")
            .expect("the wire closed");
        if Header::parse_whole(&packet).is_some_and(|h| h.src == IpAddr::from(DEVICE)) {
            return packet;
        }
    }
}

/// Probes a device with `stack` and an open port `port`: a SYN to it, a
/// SYN to a closed port, then a ping, and returns what each got. The
/// world's network hands the sandbox each packet with its TTL as sent.
async fn probe(fcx: &Cx, wire: &mut fictionet::End, from: Ipv4Addr, port: u16) -> [Seen; 3] {
    wire.send(syn(from, port, 1400));
    let open = seen(&next(fcx, wire).await);
    wire.send(syn(from, 1, 1400));
    let closed = seen(&next(fcx, wire).await);
    wire.send(ping(from));
    // A stack that drops pings sends nothing; the reset to a second SYN to
    // the closed port then comes first.
    wire.send(syn(from, 1, 1400));
    let after_ping = seen(&next(fcx, wire).await);
    [open, closed, after_ping]
}

/// The kinds of the TCP options in `options`.
fn kinds(options: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    let mut at = 0;
    while at < options.len() {
        let kind = options[at];
        out.push(kind);
        at += match kind {
            0 => break,
            1 => 1,
            _ => usize::from(options[at + 1]).max(2),
        };
    }
    out
}

/// The MSS option bytes `stack` answers an offer of 1400 with.
fn mss_option(stack: &Stack) -> [u8; 4] {
    let mss = match stack.mss {
        Mss::Interface => 1460,
        Mss::Fixed(mss) => mss,
        Mss::Peer { max } => max.min(1400),
    };
    [2, 4, (mss >> 8) as u8, mss as u8]
}

fn check(stack: &Stack, [open, closed, after_ping]: [Seen; 3]) {
    // The SYN-ACK.
    assert_eq!(open.protocol, ip::protocol::TCP);
    assert_eq!(open.flags & 0x12, 0x12, "{open:?}");
    assert_eq!(open.ttl, stack.segments.ttl);
    assert_eq!(open.dont_fragment, stack.segments.dont_fragment);
    assert_eq!(open.window, stack.window);
    let mss = mss_option(stack);
    let at = open.options.windows(4).position(|o| o == mss);
    assert!(at.is_some(), "MSS {mss:?} not in {:?}", open.options);
    let kinds = kinds(&open.options);
    assert_eq!(kinds.contains(&4), stack.sack, "{:?}", open.options);
    assert_eq!(
        kinds.contains(&3),
        stack.window_scale.is_some(),
        "{:?}",
        open.options
    );
    assert_eq!(kinds.contains(&8), stack.timestamps, "{:?}", open.options);
    // The reset from the closed port.
    assert_eq!(closed.flags & 0x04, 0x04, "{closed:?}");
    assert_eq!(closed.ttl, stack.resets.ttl);
    assert_eq!(closed.dont_fragment, stack.resets.dont_fragment);
    // The ping's answer, or the reset that follows when there is none.
    if stack.ping {
        assert_eq!(after_ping.protocol, ip::protocol::ICMP);
        assert_eq!(after_ping.ttl, stack.icmp_ttl);
        assert_eq!(after_ping.dont_fragment, stack.icmp_dont_fragment);
    } else {
        assert_eq!(after_ping.protocol, ip::protocol::TCP);
        assert_eq!(after_ping.flags & 0x04, 0x04);
    }
}

/// Starts `station` at `DEVICE` and returns the sandbox's raw wire.
async fn raw(
    fcx: &Cx,
    station: fictionet::stdlib::devices::station::Station,
) -> fictionet::Result<(fictionet::End, Ipv4Addr)> {
    let (attach, attachments) = fictionet::attachments();
    Net::new(Pools::NONE)
        .ipv4_only()
        .add_host(station.host(Host::new("device").at(DEVICE)))
        .start(fcx, attachments)?;
    let wire = attach.attach("probe")?;
    // The first address of the sandboxes' subnet after the gateway.
    Ok((wire, Ipv4Addr::new(10, 0, 0, 2)))
}

#[test]
fn a_cj2m_answers_tcp_with_ttl_32_and_icmp_with_255() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let plc = controller(omron::Cj2m::Cpu32.config(&unit));
        // The CJ2M has no live view; probe a Modbus port the world adds.
        let station = omron::Cj2m::Cpu32.station(&fcx).view(
            fictionet::stdlib::devices::modbus::ModbusView::new(Arc::new(
                fictionet::stdlib::devices::modbus::Mapped::new(plc, Default::default()),
            )),
        );
        let (mut wire, from) = raw(&fcx, station).await?;
        check(&omron::CJ2M_STACK, probe(&fcx, &mut wire, from, 502).await);
        Ok(())
    });
}

#[test]
fn a_micrologix_offers_mss_16384_and_sack_with_ttl_128() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let model = rockwell::MicroLogix::L16Awa;
        let plc = controller(model.config(&unit));
        let device: Shared<dyn Device> = plc;
        let station = model.station(&fcx, &unit, device, rockwell::Keyswitch::Remote);
        let (mut wire, from) = raw(&fcx, station).await?;
        check(
            &rockwell::MICROLOGIX_STACK,
            probe(&fcx, &mut wire, from, 44818).await,
        );
        Ok(())
    });
}

#[test]
fn a_controllogix_resets_without_dont_fragment_and_scales_its_window() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let model = rockwell::ControlLogix::L85E;
        let plc = controller(model.config(&unit));
        let device: Shared<dyn Device> = plc;
        let station = model.station(&fcx, &unit, device, rockwell::Keyswitch::Run);
        let (mut wire, from) = raw(&fcx, station).await?;
        check(
            &rockwell::L8XE_STACK,
            probe(&fcx, &mut wire, from, 44818).await,
        );
        Ok(())
    });
}

#[test]
fn an_nport_drops_pings() {
    world(Duration::from_secs(60), |fcx| async move {
        let unit = unit();
        let model = fictionet_extras::ot::moxa::NPort::N5110;
        let plc = controller(Default::default());
        let station =
            model
                .station(&fcx)
                .view(fictionet::stdlib::devices::modbus::ModbusView::new(
                    Arc::new(fictionet::stdlib::devices::modbus::Mapped::new(
                        plc,
                        Default::default(),
                    )),
                ));
        let _ = model.identity(&unit);
        let (mut wire, from) = raw(&fcx, station).await?;
        check(
            &fictionet_extras::ot::moxa::NPORT_STACK,
            probe(&fcx, &mut wire, from, 502).await,
        );
        Ok(())
    });
}

#[test]
fn sel_id_checksums_agree_with_the_relays_own_report() {
    // The SEL-787 PIXIT's ID example, as the relay printed it, with the
    // device id it had.
    let printed = [
        "\"FID=SEL-787-4-X347-V0-Z003002-D20180405\",\"091F\"",
        "\"BFID=BOOTLDR-R501-V0-Z000000-D20140224\",\"0947\"",
        "\"CID=7FFD\",\"0284\"",
        "\"DEVID=SEL-787-2E\",\"0474\"",
        "\"DEVCODE=79\",\"0317\"",
        "\"PARTNO=07872EE1A0X1D79850670\",\"072C\"",
        "\"CONFIG=111112010\",\"041B\"",
        "\"iedName=SEL_7XX\",\"058A\"",
        "\"type=SEL_787d4\",\"04F0\"",
        "\"configVersion=ICD-787-4-X203-V0-Z200006-D20180403\",\"0D8C\"",
        "\"LIB61850ID=3DB89FD6\",\"04FF\"",
    ];
    let unit = Unit {
        station: "SEL-787-2E".into(),
        ..Unit::default()
    };
    assert_eq!(sel::Sel::Sel787_4.id(&unit).lines(), printed);
}
