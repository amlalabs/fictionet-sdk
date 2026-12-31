//! Serve one HTTP request over a loopback Net.
//!
//! The stream and HTTP engine share each buffer. Cutting a segment
//! clones the handle and leaves the octets in place.
//!
//! ```sh
//! cargo run -p fictionet-net --example http1
//! ```

use std::rc::Rc;

use fictionet_codec::parse::Span;
use fictionet_core::{Address, Cidr, Time};
use fictionet_engine_http1::{Command, Config, Event, Head, Http1, NoClock, ResponseContext};
use fictionet_interface_byte_stream::socket::{MakeBuffer, SocketStream};
use fictionet_interface_byte_stream::{Refused, Segment};
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::RecvError;
use fictionet_net::phy::{Loopback, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, Secrets, TcpStream};
use fictionet_proto_http1::http1::{self, BodyKind, Field, Known, Version};

type Engine = Http1<Buffer, NoContent, 1024, 64, 1, 8, 6, Known, NoClock>;
type Transport = SocketStream<Buffer, 8>;
/// The largest segment between the engine and the stream.
const SEGMENT: Segment = Segment {
    bytes: 512,
    backing_bytes: 1024,
};
const REQUEST: &[u8] = b"GET / HTTP/1.1\r\nHost: localhost\r\nConnection: close\r\n\r\n";

#[derive(Clone)]
struct Buffer(Rc<[u8]>);

impl Buffer {
    fn new(len: usize) -> Self {
        Self(vec![0; len].into())
    }
}

impl AsRef<[u8]> for Buffer {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buffer {
    fn as_mut(&mut self) -> &mut [u8] {
        Rc::make_mut(&mut self.0)
    }
}

struct Buffers;

impl MakeBuffer<Buffer> for Buffers {
    fn alloc(&mut self, len: usize) -> Option<Buffer> {
        Some(Buffer::new(len))
    }
}

struct NoContent;

impl Head for NoContent {
    fn octets(&self) -> &[u8] {
        b"No Content"
    }

    fn fields(&self) -> usize {
        0
    }

    fn field(&self, _: usize) -> Option<Field> {
        None
    }
}

fn server(now: Time) -> Engine {
    let limits = http1::Limits {
        max_target: 256,
        max_header: 128,
        max_method: 16,
        max_trailer: 128,
        max_field_line: 256,
        max_status_line: 282,
    };
    let config = Config {
        decoder: http1::Config {
            limits,
            max_content: 4096,
        },
        idle_timeout: Some(5000),
        continue_wait: 1000,
        peer_known_11: false,
        user_octets: 4096,
        transport_octets: 4096,
        piece: 512,
        stream_segment: SEGMENT.bytes,
        stream_backing: SEGMENT.backing_bytes,
        failed_pipeline: false,
    };
    Engine::new(now, config, true, Known, NoClock).expect("HTTP config")
}

fn serve(
    net: &mut OwnedNet,
    tcp: &TcpStream,
    transport: &mut Transport,
    http: &mut Engine,
    now: Time,
) -> Result<(), Refused<Buffer>> {
    let _ = transport.drive(&mut net.tcp_mut(tcp), &mut Buffers);
    while http.room_below() {
        let Some(event) = transport.give() else { break };
        assert!(http.take_below(now, event).is_ok());
    }
    http.step(now);
    while let Some(event) = http.give_above() {
        if matches!(event, Event::EndMessage { .. }) {
            assert!(http.room_above());
            assert!(
                http.take_above(
                    now,
                    Command::Response {
                        head: NoContent,
                        context: ResponseContext {
                            get_length: None,
                            upgrade_acceptable: Span { start: 0, end: 0 },
                            client_needs_downgrade: false,
                        },
                        version: Version::HTTP_11,
                        status: 204,
                        reason: Span { start: 0, end: 10 },
                        room: Buffer::new(512),
                        kind: BodyKind::None,
                        drain: true,
                    },
                )
                .is_ok()
            );
        }
    }
    while transport.command_room() {
        let Some(command) = http.give_below() else {
            break;
        };
        transport.take(command)?;
    }
    Ok(())
}

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut device = Loopback::new(Medium::Ip);
    // Fixed for the example. Use randomness from the platform in a real program.
    let secrets = Secrets {
        tcp_sequence_numbers: [1; 32],
        tcp_ports: [2; 32],
        udp_ports: [3; 32],
        ipv4_identifications: [4; 32],
        neighbor_times: [5; 32],
        duplicate_address_nonces: [6; 32],
    };
    let mut net = Net::builder(HardwareAddress::Ip, secrets)
        .tcp_capacity(3)
        .build(&mut device, Instant::ZERO)?;
    let address = Address::V4([10, 0, 0, 1]);
    net.set_ip_addrs(&[Cidr::new(address, 24)?])?;
    let mut listener = net.listen(80, 1, TcpBuffers::new(), TcpOptions::new())?;
    let client = net.connect(
        (address, 80),
        LocalPort::Any,
        TcpBuffers::new(),
        TcpOptions::new(),
    )?;
    let mut tcp = None;
    let mut http = server(Time(0));
    let mut transport = Transport::builder(SEGMENT).build()?;
    let mut sent = 0;
    let mut response = Vec::new();

    for ms in 0_u32..5000 {
        net.poll(Instant::from_millis(i64::from(ms)), &mut device);
        if tcp.is_none() {
            tcp = net.accept(&mut listener)?;
        }
        if let Some(stream) = &tcp {
            serve(
                &mut net,
                stream,
                &mut transport,
                &mut http,
                Time(u64::from(ms)),
            )?;
        }
        if sent < REQUEST.len() && net.tcp(&client).status()?.may_send {
            sent += net.tcp_mut(&client).send(&REQUEST[sent..])?;
        }
        let mut chunk = [0; 256];
        match net.tcp_mut(&client).recv(&mut chunk) {
            Ok(n) => response.extend_from_slice(&chunk[..n]),
            Err(RecvError::WouldBlock) => {}
            Err(RecvError::Finished) => {
                assert!(response.starts_with(b"HTTP/1.1 204 No Content\r\n"));
                print!("{}", String::from_utf8_lossy(&response));
                net.close(client)?;
                net.close(tcp.expect("connection was accepted"))?;
                net.close(listener)?;
                return Ok(());
            }
            Err(error) => return Err(error.into()),
        }
    }
    panic!("client did not receive the response");
}

#[test]
fn cutting_a_segment_shares_its_octets() {
    use fictionet_core::byte_stream::octets::Octets;

    let segment = Octets::new(Buffers.alloc(SEGMENT.bytes).unwrap());
    for cut in 1..segment.len() {
        let left = segment.part(0, cut);
        let right = segment.part(cut, segment.len());
        assert!(std::ptr::eq(left.bytes(), &segment.bytes()[..cut]));
        assert!(std::ptr::eq(right.bytes(), &segment.bytes()[cut..]));
    }
}
