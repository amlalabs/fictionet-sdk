//! A listener's [`Answer`] on a machine: what it adds to the SYN-ACK and
//! its IPv4 header, the SYNs and ACKs it refuses or drops, and the options
//! the connections it takes carry, as the engine's listener answers them.

use fictionet::stdlib::network::ip::{Ipv4Option, Ipv4Reply};
use fictionet::stdlib::network::tcp::{
    self, AckAnswer, Handshake, Received, SegmentVerdict, Segments, Sent, SynAnswer, TcpOption,
};

use super::*;

/// An option no stack knows, with `n` as its data.
fn mark(n: u8) -> TcpOption {
    TcpOption::Unknown {
        kind: 253,
        data: vec![n],
    }
}

/// An answer that says the same of every handshake, and keeps each
/// handshake it was asked about at a SYN-ACK sent again and at the ACK.
pub(super) struct Says {
    syn: SynAnswer,
    ipv4: Option<Ipv4Reply>,
    /// The IPv4 options of a SYN-ACK sent again.
    again: Option<Vec<Ipv4Option>>,
    ack: AckAnswer,
    /// The connections it takes carry [`mark`]`(7)` on their segments.
    stamp: bool,
    /// The handshakes it was asked about at each SYN-ACK sent again.
    resent: Vec<Handshake>,
    /// The handshakes it was asked about at the ACK that completed them.
    acked: Vec<Handshake>,
}

impl Says {
    /// Takes every handshake, and adds nothing.
    fn takes() -> Says {
        Says {
            syn: SynAnswer::Accept(Vec::new()),
            ipv4: Some(Ipv4Reply::default()),
            again: None,
            ack: AckAnswer::Accept,
            stamp: false,
            resent: Vec::new(),
            acked: Vec::new(),
        }
    }
}

/// The answer the program of `world` listens with, which its listener
/// owns.
fn answer_of(world: &World<Web, Proc<Kinds>>) -> &Says {
    let port = Port {
        machine: world.state().server,
        protocol: Protocol::Tcp,
        number: WEB,
    };
    world
        .state()
        .listeners
        .get(&port)
        .and_then(|listened| listened.listener().answer.as_ref())
        .expect("the program listens with an answer")
}

impl tcp::Answer for Says {
    type Segments = Stamp;
    type Work = fictionet::stdlib::services::tls::AtOnce<tcp::Reply<Stamp>>;

    fn answer(
        &mut self,
        request: tcp::Request,
    ) -> fictionet::stdlib::services::tls::Pick<tcp::Reply<Stamp>, Self::Work> {
        use fictionet::stdlib::services::tls::Pick;
        Pick::Now(match request.question {
            tcp::Question::Syn(_) => tcp::Reply::Syn {
                answer: self.syn.clone(),
                ipv4: self.ipv4.clone(),
            },
            tcp::Question::Ack { handshake, .. } => {
                self.acked.push(handshake);
                tcp::Reply::Ack {
                    answer: self.ack.clone(),
                    segments: self.stamp.then_some(Stamp),
                    kept: None,
                }
            }
        })
    }

    fn retransmit_ipv4_options(&mut self, handshake: &Handshake) -> Option<Vec<Ipv4Option>> {
        self.resent.push(handshake.clone());
        self.again.clone()
    }
}

/// Puts [`mark`]`(7)` on every segment.
#[derive(Clone, Copy, Debug, fictionet_buf::Audit)]
pub(super) struct Stamp;

/// A world that forks forks its answers' options with each connection.
impl fictionet_buf::Fork for Stamp {
    fn fork(&self) -> Stamp {
        *self
    }
}

impl Segments for Stamp {
    fn room(&self) -> usize {
        4
    }

    fn sent(&mut self, _: &Sent<'_>) -> Vec<TcpOption> {
        vec![mark(7)]
    }

    fn received(&mut self, _: &Received<'_>) -> SegmentVerdict {
        SegmentVerdict::Take
    }
}

/// A TCP segment the server sent, as read off the wire.
#[derive(Debug)]
struct Segment {
    flags: u8,
    seq: u32,
    ack: u32,
    /// Its data bytes.
    data: usize,
    options: Vec<TcpOption>,
    ipv4: Vec<Ipv4Option>,
}

impl Segment {
    fn is(&self, flags: u8) -> bool {
        self.flags & 0x17 == flags
    }
}

/// The TCP segments among `packets` that came from the server, in order.
fn from_server(packets: &[Packet]) -> Vec<Segment> {
    packets
        .iter()
        .filter_map(|packet| {
            let ip = Header::parse_whole(packet)?;
            if ip.protocol != protocol::TCP || ip.src != SERVER {
                return None;
            }
            let t = packet.get(ip.payload)?;
            Some(Segment {
                flags: t[13],
                seq: u32::from_be_bytes([t[4], t[5], t[6], t[7]]),
                ack: u32::from_be_bytes([t[8], t[9], t[10], t[11]]),
                data: t.len() - usize::from(t[12] >> 4) * 4,
                options: tcp::options(t).expect("a whole TCP header"),
                ipv4: ip::ipv4_options(packet).expect("a whole IPv4 header"),
            })
        })
        .collect()
}

/// The scanner's port for each test, and the server's end.
fn ends(port: u16) -> (SocketAddr, SocketAddr) {
    (SocketAddr::new(SCANNER, port), SocketAddr::new(SERVER, WEB))
}

#[test]
fn an_answer_puts_its_options_on_the_syn_ack_and_refreshes_the_ipv4_ones_it_sends_again() {
    let says = Says {
        syn: SynAnswer::Accept(vec![mark(1)]),
        ipv4: Some(Ipv4Reply {
            options: vec![Ipv4Option::RouterAlert(0)],
            destination: None,
        }),
        again: Some(vec![Ipv4Option::StreamId(7)]),
        ..Says::takes()
    };
    let mut world = answering(Some(says));
    let (from, to) = ends(50_100);
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    // The scanner never answers, so the server sends its SYN-ACK again.
    let until = world.now() + Duration::from_secs(8);
    run_until(&mut world, until);
    let syn_acks = from_server(&world.state().stray);
    assert!(syn_acks.len() >= 2, "a SYN-ACK and one sent again");
    assert!(syn_acks.iter().all(|s| s.is(0x12) && s.ack == 1001));
    // Every SYN-ACK carries what the answer added, after the socket's own.
    for syn_ack in &syn_acks {
        assert_eq!(syn_ack.options.last(), Some(&mark(1)));
        assert!(matches!(
            syn_ack.options.first(),
            Some(TcpOption::MaxSegmentSize(_))
        ));
    }
    assert_eq!(syn_acks[0].ipv4, [Ipv4Option::RouterAlert(0)]);
    for again in &syn_acks[1..] {
        assert_eq!(again.ipv4, [Ipv4Option::StreamId(7)]);
    }
    // The answer saw the handshake as it was each time it was asked.
    let asked = answer_of(&world).resent.clone();
    assert_eq!(asked.len(), syn_acks.len() - 1);
    for handshake in asked {
        assert_eq!(handshake.irs, 1000);
        assert_eq!(handshake.iss, syn_acks[0].seq);
        assert_eq!(handshake.syn_ack.as_deref(), Some(&[mark(1)][..]));
        assert_eq!(
            handshake.syn_ack_ipv4.as_deref(),
            Some(&[Ipv4Option::RouterAlert(0)][..])
        );
        assert_eq!(handshake.syn_ipv4.as_deref(), Some(&[][..]));
    }
}

#[test]
fn an_answer_that_refuses_a_syn_resets_it_with_its_options() {
    let says = Says {
        syn: SynAnswer::Refuse(vec![mark(2)]),
        ..Says::takes()
    };
    let mut world = answering(Some(says));
    let before = world.live();
    let (from, to) = ends(50_101);
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    let sent = from_server(&world.state().stray);
    assert_eq!(sent.len(), 1, "one RST and nothing else");
    assert!(sent[0].is(0x14), "a RST that acknowledges the SYN");
    assert_eq!(sent[0].ack, 1001);
    assert_eq!(sent[0].options, [mark(2)]);
    assert_eq!(
        world
            .state()
            .network
            .connection(&scanned(&world, from.port())),
        None
    );
    assert_eq!(world.live(), before);
}

#[test]
fn a_syn_ack_too_full_for_the_answers_options_is_a_plain_reset() {
    let says = Says {
        syn: SynAnswer::Accept(vec![TcpOption::Unknown {
            kind: 253,
            data: vec![0; 40],
        }]),
        ..Says::takes()
    };
    let mut world = answering(Some(says));
    let (from, to) = ends(50_102);
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    let sent = from_server(&world.state().stray);
    assert_eq!(sent.len(), 1);
    assert!(sent[0].is(0x14));
    assert!(sent[0].options.is_empty());
    assert_eq!(
        world
            .state()
            .network
            .connection(&scanned(&world, from.port())),
        None
    );
}

#[test]
fn an_answer_with_no_ipv4_reply_drops_the_syn() {
    let says = Says {
        ipv4: None,
        ..Says::takes()
    };
    let mut world = answering(Some(says));
    let before = world.live();
    let (from, to) = ends(50_103);
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    assert!(world.state().stray.is_empty(), "nothing answers the SYN");
    assert_eq!(
        world
            .state()
            .network
            .connection(&scanned(&world, from.port())),
        None
    );
    assert_eq!(world.live(), before);
}

/// A world whose program listens with `says`, after the scanner from
/// `port` sent a SYN and the ACK of its SYN-ACK; the ACK's acknowledgment
/// number; and how many procs the world had before the SYN.
fn handshake(says: Says, port: u16) -> (World<Web, Proc<Kinds>>, u32, usize) {
    let mut world = answering(Some(says));
    let before = world.live();
    let (from, to) = ends(port);
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    let syn_ack = from_server(&world.state().stray)
        .into_iter()
        .find(|s| s.is(0x12))
        .expect("a SYN-ACK");
    let ack = syn_ack.seq.wrapping_add(1);
    world.state_mut().stray.clear();
    send(&mut world, vec![acking(from, to, 1001, ack, 0x10)]);
    (world, ack, before)
}

#[test]
fn an_answer_that_refuses_the_ack_resets_it_with_its_options_and_the_program_never_hears() {
    let says = Says {
        ack: AckAnswer::Refuse(vec![mark(3)]),
        ..Says::takes()
    };
    let (world, ack, before) = handshake(says, 50_104);
    let sent = from_server(&world.state().stray);
    assert_eq!(sent.len(), 1, "one RST and nothing else");
    assert!(sent[0].is(0x04), "a RST in answer to an ACK");
    assert_eq!(sent[0].seq, ack);
    assert_eq!(sent[0].options, [mark(3)]);
    assert_eq!(
        world.state().network.connection(&scanned(&world, 50_104)),
        None
    );
    assert!(world.state().accepted.is_empty());
    assert_eq!(world.live(), before, "the connection's proc ended");
    let asked = answer_of(&world).acked.clone();
    assert_eq!(asked.len(), 1);
    assert_eq!((asked[0].irs, asked[0].iss), (1000, ack.wrapping_sub(1)));
    assert_eq!(asked[0].ack_payload, 0);
}

#[test]
fn an_answer_that_drops_the_ack_forgets_the_connection_without_a_word() {
    let says = Says {
        ack: AckAnswer::Drop,
        ..Says::takes()
    };
    let (world, _, before) = handshake(says, 50_105);
    assert!(world.state().stray.is_empty(), "nothing answers the ACK");
    assert_eq!(
        world.state().network.connection(&scanned(&world, 50_105)),
        None
    );
    assert!(world.state().accepted.is_empty());
    assert_eq!(world.live(), before);
    assert_eq!(
        answer_of(&world).acked.len(),
        1,
        "the answer was asked at the ACK"
    );
}

#[test]
fn a_connection_an_answer_takes_carries_its_options_from_the_handshake_on() {
    let says = Says {
        syn: SynAnswer::Accept(vec![mark(1)]),
        stamp: true,
        ..Says::takes()
    };
    let world = dial_into(answering(Some(says)), WEB);
    let heard = &client(&world)
        .expect("the client keeps its connection")
        .heard;
    let response = http1::Response::parse_for(heard, "GET").expect("one whole HTTP response");
    assert_eq!(response.body, b"/hello");
    assert_eq!(world.state().accepted.len(), 1);
    let sent = from_server(&world.state().returned);
    let (syn_ack, rest) = sent.split_first().expect("the server sent segments");
    assert!(syn_ack.is(0x12));
    assert_eq!(syn_ack.options.last(), Some(&mark(1)));
    assert!(!syn_ack.options.contains(&mark(7)));
    assert!(rest.iter().any(|s| s.data > 0), "data was sent");
    for segment in rest.iter().filter(|s| s.flags & 0x04 == 0) {
        assert!(segment.options.contains(&mark(7)), "{segment:?}");
    }
    let asked = answer_of(&world).acked.clone();
    assert_eq!(asked.len(), 1);
    assert_eq!(asked[0].iss, syn_ack.seq);
    assert_eq!(asked[0].syn_ack.as_deref(), Some(&[mark(1)][..]));
}

/// A world whose program listens with `says`, after the scanner from
/// `port` sent a SYN and the server answered it; the SYN-ACK's sequence
/// number, and how many procs the world had before the SYN.
fn syn_acked(says: Says, port: u16) -> (World<Web, Proc<Kinds>>, u32, usize) {
    let mut world = answering(Some(says));
    let before = world.live();
    let (from, to) = ends(port);
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    let syn_ack = from_server(&world.state().stray)
        .into_iter()
        .find(|s| s.is(0x12))
        .expect("a SYN-ACK");
    world.state_mut().stray.clear();
    (world, syn_ack.seq, before)
}

/// The program of `world` stops listening: the end that holds its port
/// closes.
fn stop_listening(world: &mut World<Web, Proc<Kinds>>) {
    let (_, held) = world.state().program.expect("the program listens");
    world.close(held);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
}

/// Another program on the server listens on the port with `says`.
fn listen_with(world: &mut World<Web, Proc<Kinds>>, says: Says) {
    let (node, _) = world.state().program.expect("a program listened");
    world.state_mut().answer = Some(says);
    let machine = world.state().server;
    world.spawn(
        None,
        Proc::Own(Own::Program {
            machine,
            node,
            inbox: None,
            port: None,
        }),
    );
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
}

/// Sends the scanner's ACK of the SYN-ACK whose sequence number is `iss`,
/// from `port`, and gives what the server sent back.
fn ack(world: &mut World<Web, Proc<Kinds>>, port: u16, iss: u32) -> Vec<Segment> {
    let (from, to) = ends(port);
    send(
        world,
        vec![acking(from, to, 1001, iss.wrapping_add(1), 0x10)],
    );
    from_server(&world.state().stray)
}

/// A TCP segment from `from` to `to` with sequence number `seq`, `ack`,
/// `flags` and `payload`.
fn carrying(
    from: SocketAddr,
    to: SocketAddr,
    seq: u32,
    ack: u32,
    flags: u8,
    payload: &[u8],
) -> Packet {
    let mut t = vec![0; 20];
    t[0..2].copy_from_slice(&from.port().to_be_bytes());
    t[2..4].copy_from_slice(&to.port().to_be_bytes());
    t[4..8].copy_from_slice(&seq.to_be_bytes());
    t[8..12].copy_from_slice(&ack.to_be_bytes());
    t[12] = 5 << 4;
    t[13] = flags;
    t[14..16].copy_from_slice(&1024u16.to_be_bytes());
    t.extend_from_slice(payload);
    let sum = ip::transport_checksum(from.ip(), to.ip(), protocol::TCP, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    ip::packet(from.ip(), to.ip(), protocol::TCP, &t)
}

/// Sends the scanner's ACK of the SYN-ACK whose sequence number is `iss`,
/// from `port`, carrying data out of order: past a gap after the SYN, so
/// the socket would acknowledge it at once. Gives what the server sent
/// back.
fn ack_out_of_order(world: &mut World<Web, Proc<Kinds>>, port: u16, iss: u32) -> Vec<Segment> {
    let (from, to) = ends(port);
    let late = carrying(from, to, 1011, iss.wrapping_add(1), 0x18, b"later");
    send(world, vec![late]);
    from_server(&world.state().stray)
}

#[test]
fn an_answer_that_drops_an_ack_with_data_out_of_order_sends_nothing() {
    let (mut world, iss, _) = syn_acked(
        Says {
            ack: AckAnswer::Drop,
            ..Says::takes()
        },
        50_109,
    );
    let sent = ack_out_of_order(&mut world, 50_109, iss);
    assert!(sent.is_empty(), "nothing answers the ACK: {sent:?}");
    assert_eq!(answer_of(&world).acked.len(), 1, "the answer was asked");
    assert!(world.state().accepted.is_empty());
}

#[test]
fn an_answer_that_refuses_an_ack_with_data_out_of_order_sends_only_a_reset() {
    let (mut world, iss, _) = syn_acked(
        Says {
            ack: AckAnswer::Refuse(vec![mark(3)]),
            ..Says::takes()
        },
        50_110,
    );
    let sent = ack_out_of_order(&mut world, 50_110, iss);
    assert_eq!(sent.len(), 1, "one RST and nothing else: {sent:?}");
    assert!(sent[0].is(0x04), "a RST in answer to the ACK");
    assert_eq!(sent[0].options, [mark(3)]);
    assert!(world.state().accepted.is_empty());
}

#[test]
fn a_handshake_whose_listener_stopped_is_reset_and_never_taken() {
    let (mut world, iss, before) = syn_acked(Says::takes(), 50_106);
    stop_listening(&mut world);
    let sent = ack(&mut world, 50_106, iss);
    assert_eq!(sent.len(), 1, "one RST and nothing else");
    assert!(sent[0].is(0x04), "a RST in answer to the ACK");
    assert_eq!(sent[0].seq, iss.wrapping_add(1));
    assert!(sent[0].options.is_empty(), "as a closed port answers");
    assert_eq!(
        world.state().network.connection(&scanned(&world, 50_106)),
        None
    );
    assert!(world.state().accepted.is_empty());
    assert!(world.live() <= before, "the connection's proc ended");
}

#[test]
fn a_handshake_whose_listener_stopped_and_whose_peer_never_acks_ends_by_its_timer() {
    let (mut world, _, before) = syn_acked(Says::takes(), 50_108);
    stop_listening(&mut world);
    let flow = scanned(&world, 50_108);
    assert!(world.state().network.connection(&flow).is_some());
    // The scanner never answers the SYN-ACK, and its resends run out well
    // within ten minutes.
    let until = world.now() + Duration::from_secs(600);
    run_until(&mut world, until);
    assert_eq!(world.state().network.connection(&flow), None);
    assert_eq!(
        world.state_mut().network.established(&flow),
        None,
        "the handshake left the table of those that wait"
    );
    assert!(world.state().accepted.is_empty());
    assert!(world.live() <= before, "the connection's proc ended");
}

#[test]
fn another_listener_on_the_port_never_answers_a_handshake_it_did_not_start() {
    let (mut world, iss, _) = syn_acked(Says::takes(), 50_107);
    stop_listening(&mut world);
    listen_with(&mut world, Says::takes());
    let sent = ack(&mut world, 50_107, iss);
    assert_eq!(sent.len(), 1, "one RST and nothing else");
    assert!(sent[0].is(0x04), "a RST in answer to the ACK");
    assert_eq!(sent[0].seq, iss.wrapping_add(1));
    assert!(
        answer_of(&world).acked.is_empty(),
        "the new listener's answer was not asked"
    );
    assert!(world.state().accepted.is_empty());
    assert_eq!(
        world.state().network.connection(&scanned(&world, 50_107)),
        None
    );
}

/// The options a world's own answer gives are its own type, so a
/// connection that carries them forks with the world.
#[test]
fn the_options_of_a_world_s_own_answer_fork() {
    fn forks<T: fictionet_buf::Fork>(options: &T) -> T {
        options.fork()
    }
    let mut answer = Says {
        stamp: true,
        ..Says::takes()
    };
    let world = answering(None);
    let owner = world.state().program_proc.expect("the listener program");
    let reply = tcp::Answer::answer(
        &mut answer,
        tcp::Request {
            listener: owner,
            connection: owner,
            question: tcp::Question::Ack {
                from: ends(50_108).0,
                handshake: Handshake::default(),
            },
        },
    );
    let fictionet::stdlib::services::tls::Pick::Now(tcp::Reply::Ack {
        segments: Some(stamp),
        ..
    }) = reply
    else {
        panic!("the immediate answer stamps the connection");
    };
    let mut options =
        tcp::Answered::<_, fictionet::stdlib::services::tls::AtOnce<tcp::Reply<Stamp>>>::new(stamp);
    let mut forked = forks(&options);
    let sent = Sent {
        seq: 1,
        payload: &[],
        fin: false,
        ack: None,
    };
    assert_eq!(
        forked.0.sent(&sent),
        options.0.sent(&sent),
        "the fork stamps as the original does"
    );
}
