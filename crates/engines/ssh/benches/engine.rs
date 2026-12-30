//! What a channel-data message costs through the engine:
//! `engine <workload> <iterations>`, or `engine sizes` for the engine's and each
//! queued item's size in bytes.
//!
//! Measure under `perf stat -e instructions:u` at R and 2R iterations and
//! divide the difference by R: setup (key exchange, login, channel open)
//! cancels out.
//!
//! Workloads, each for one message of `n` octets on an open session
//! channel:
//! - `receive-<n>`: CHANNEL_DATA received, processed, read in full and the
//!   data notice drained.
//! - `flood-<n>`: sixteen CHANNEL_DATA messages received, processed by one
//!   `process_all`, each read in full and its notice drained.
//! - `send-<n>`: data sent, flushed, the packet drained and its transmitted
//!   size reported. `n` is at most 32755: the peer's maximum packet is
//!   32768 and a data message encodes in its length plus 13 octets.
//!   Long sends include each rekey due after a gigabyte.
//!
//! Every step is checked: a refused command, a missing packet or notice, or
//! a payload of the wrong length stops the run. `iterations` times `n` must
//! fit in the 2^32 - 1 octet windows, which nothing grows.
//!
//! The world is a stand-in. It measures messages and handles the test
//! exchanges. A message's bytes stay in shared ranges of a buffer.

use fictionet_core::Time;
use std::hint::black_box;
use std::rc::Rc;

use fictionet_engine_ssh::{
    Accounts, AuthMethod, AuthRequest, Below, Bytes, ChanReq, ChanType, Command, Field, Forward,
    Group, HashAlg, Ident, KexInit, Method, Msg, Negotiated, Notice, Ordered, Settings, Ssh,
    TerminalMode, TransportOutput, World,
};

#[derive(Clone)]
struct Buf {
    data: Rc<[u8]>,
    start: usize,
    until: usize,
}

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.data[self.start..self.until]
    }
}

impl Bytes for Buf {
    fn empty() -> Self {
        b(b"")
    }
    fn part(&self, start: usize, until: usize) -> Self {
        Buf {
            data: self.data.clone(),
            start: self.start + start,
            until: self.start + until,
        }
    }
}

fn b(bytes: &[u8]) -> Buf {
    Buf {
        data: Rc::from(bytes),
        start: 0,
        until: bytes.len(),
    }
}

fn names(list: &[&[u8]]) -> Vec<Buf> {
    list.iter().map(|x| b(x)).collect()
}

fn offer() -> KexInit<Buf> {
    KexInit {
        cookie: b(&[0; 16]),
        kex: names(&[b"diffie-hellman-group14-sha1"]),
        host_key: names(&[b"ssh-rsa"]),
        enc_c2s: names(&[b"aes128-cbc"]),
        enc_s2c: names(&[b"aes128-cbc"]),
        mac_c2s: names(&[b"hmac-sha1"]),
        mac_s2c: names(&[b"hmac-sha1"]),
        comp_c2s: names(&[b"none"]),
        comp_s2c: names(&[b"none"]),
        lang_c2s: Vec::new(),
        lang_s2c: Vec::new(),
        first_kex_follows: false,
        reserved: 0,
    }
}

struct Stand {
    plans: Vec<Vec<Method>>,
}

impl World<Buf> for Stand {
    type Num = u64;
    type Material = Rc<Negotiated<Buf>>;
    fn identification(&self) -> Ident<Buf> {
        Ident {
            proto: b(b"2.0"),
            software: b(b"bench"),
            comments: None,
        }
    }
    fn ident_valid(&self, _: &Ident<Buf>) -> bool {
        true
    }
    fn ident_body(&self, v: &Ident<Buf>) -> Buf {
        v.software.clone()
    }
    fn offer(&self, _: u64) -> KexInit<Buf> {
        offer()
    }
    fn cookie(&self, _: u64) -> Buf {
        b(&[7; 16])
    }
    fn kex_payload(&self, k: &KexInit<Buf>) -> Buf {
        k.cookie.clone()
    }
    fn host_key(&self, _: u64, alg: &Buf) -> Buf {
        alg.clone()
    }
    fn dh_public(&self, _: Group, draw: u64) -> u64 {
        draw + 2
    }
    fn dh_shared(&self, _: Group, draw: u64, e: &u64) -> u64 {
        e ^ draw
    }
    fn dh_in_range(&self, _: Group, x: &u64) -> bool {
        *x > 1
    }
    fn hash(&self, alg: HashAlg, _: &[Field<Buf, u64>]) -> Buf {
        match alg {
            HashAlg::Sha1 => b(&[1; 20]),
            HashAlg::Sha256 => b(&[1; 32]),
        }
    }
    fn sign(&self, _: &Buf, _: &Buf, h: &Buf) -> Buf {
        h.clone()
    }
    fn material(
        &self,
        _: HashAlg,
        n: &Negotiated<Buf>,
        _: &u64,
        _: &Buf,
        _: &Buf,
    ) -> Rc<Negotiated<Buf>> {
        Rc::new(n.clone())
    }
    fn clone_num(&self, n: &u64) -> u64 {
        *n
    }
    fn clone_material(&self, m: &Rc<Negotiated<Buf>>) -> Rc<Negotiated<Buf>> {
        m.clone()
    }
    fn negotiated(&self, m: &Rc<Negotiated<Buf>>) -> Negotiated<Buf> {
        (**m).clone()
    }
    fn verify(&self, _: &Buf, _: &Buf, _: &[Field<Buf, u64>], _: &Buf) -> bool {
        false
    }
    fn service_available(&self, _: &Buf) -> bool {
        true
    }
    fn plans(&self, _: &Buf, _: &Buf) -> &[Vec<Method>] {
        &self.plans
    }
    fn normalize_user(&self, user: &Buf) -> Buf {
        user.clone()
    }
    fn normalize_password(&self, password: &Buf) -> Buf {
        password.clone()
    }
    fn password_acceptable(&self, _: &Buf) -> bool {
        true
    }
    fn password_change_supported(&self) -> bool {
        false
    }
    fn hostbased_supported(&self) -> bool {
        false
    }
    fn host_key_belongs(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }
    fn host_login_allowed(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }
    fn host_address_matches(&self, _: &Buf) -> bool {
        false
    }
    fn host_address_check_possible(&self) -> bool {
        false
    }
    fn auth_algorithm(&self, _: &Buf) -> bool {
        false
    }
    fn change_prompt(&self) -> Buf {
        b(b"")
    }
    fn fake_x11_cookie(&self, _: u64) -> Buf {
        b(b"00")
    }
    fn transport_service_permitted(&self, _: &Buf) -> bool {
        true
    }
    fn supported_channel(&self, _: &ChanType<Buf>) -> bool {
        true
    }
    fn authorize_open(&self, _: &Buf, _: &ChanType<Buf>) -> bool {
        true
    }
    fn authorize_request(&self, _: &Buf, _: &ChanReq<Buf>) -> bool {
        true
    }
    fn terminal_modes(&self, _: &Buf) -> Vec<TerminalMode> {
        Vec::new()
    }
    fn filter_display(&self, text: &Buf) -> Buf {
        text.clone()
    }
    fn environment_allowed(&self, _: &Buf) -> bool {
        false
    }
    fn privileges_dropped(&self) -> bool {
        false
    }
    fn signals_supported(&self) -> bool {
        false
    }
    fn authorize_forward(&self, _: &Buf, _: &Buf, _: u32) -> bool {
        false
    }
    fn listener_matches(&self, _: &Buf, _: &Buf) -> bool {
        false
    }
    fn port_available(&self, _: &Ordered<Forward<Buf>>, _: &Buf, _: u32) -> bool {
        false
    }
    fn send_valid(&self, _: &Msg<Buf, u64>) -> bool {
        true
    }
    fn encoded_size(&self, m: &Msg<Buf, u64>) -> u64 {
        match m {
            Msg::ChannelData { data, .. } => 9 + data.as_ref().len() as u64,
            _ => 64,
        }
    }
    fn send_payload_limit(&self, _: &Option<Rc<Negotiated<Buf>>>) -> u64 {
        32768
    }
    fn bound_port_data(&self, _: u32) -> Buf {
        b(b"")
    }
    fn parse_bound_port(&self, _: &Buf) -> Option<u32> {
        None
    }
}

struct Store;

impl Accounts<Buf> for Store {
    fn known(&self, _: &Buf) -> bool {
        true
    }
    fn expired(&self, _: &Buf) -> bool {
        false
    }
    fn privileged(&self, _: &Buf) -> bool {
        false
    }
    fn password_is(&self, _: &Buf, _: &Buf) -> bool {
        true
    }
    fn key_authorized(&self, _: &Buf, _: &Buf, _: &Buf) -> bool {
        false
    }
    fn set_password(&mut self, _: &Buf, _: Buf) {}
}

type Engine = Ssh<Buf, Stand, Store>;

fn taken(e: &mut Engine, command: Command<Buf, u64>) {
    assert!(e.take_above(e.now(), command).is_ok());
}

/// Reads one whole buffered segment of `size` octets on channel `id` and
/// drains its data notice.
fn drain_data(e: &mut Engine, id: u32, size: usize) {
    taken(e, Command::Read { id, bytes: size });
    match e.give_above() {
        Some(Notice::Data {
            id: seen,
            code: None,
            bytes,
        }) => {
            assert_eq!(seen, id);
            assert_eq!(black_box(bytes).as_ref().len(), size);
        }
        _ => panic!("expected one application DATA notice"),
    }
}

/// Sends everything that may be sent, drains it and reports its size.
fn flush(e: &mut Engine) {
    loop {
        let did = e.step(e.now());
        while let Some(out) = e.give_below() {
            if let TransportOutput::Packet(p) = out {
                assert!(
                    e.take_below(
                        e.now(),
                        Below::Transmitted {
                            epoch: p.epoch,
                            bytes: 64,
                        }
                    )
                    .is_ok()
                );
            }
        }
        if !did {
            return;
        }
    }
}

fn receive(e: &mut Engine, message: Msg<Buf, u64>) {
    assert!(e.take_below(e.now(), (message, b(b""))).is_ok());
    assert!(e.step(e.now()));
}

fn drain_notices(e: &mut Engine) {
    while e.give_above().is_some() {}
}

/// The adapter and peer complete the initial exchange or a later rekey.
fn exchange(e: &mut Engine) {
    let epoch = e.send_epoch();
    assert!(
        e.take_below(e.now(), (Msg::Kexinit(Box::new(offer())), b(b"")))
            .is_ok()
    );
    flush(e);
    assert!(
        e.take_below(e.now(), (Msg::KexdhInit { e: 5 }, b(b"")))
            .is_ok()
    );
    flush(e);
    assert!(e.take_below(e.now(), (Msg::Newkeys, b(b""))).is_ok());
    flush(e);
    assert!(e.exchange().is_none());
    assert_eq!(e.send_epoch(), epoch + 1);
}

/// A logged-in connection with one open session channel: its number.
fn setup(e: &mut Engine) -> u32 {
    taken(e, Command::Identify);
    assert!(
        e.take_below(
            e.now(),
            Below::PeerIdentification(Ident {
                proto: b(b"2.0"),
                software: b(b"client"),
                comments: None,
            })
        )
        .is_ok()
    );
    exchange(e);
    receive(
        e,
        Msg::ServiceRequest {
            label: b(b"ssh-userauth"),
        },
    );
    flush(e);
    receive(
        e,
        Msg::UserauthRequest(Box::new(AuthRequest {
            user: b(b"bench"),
            service: b(b"ssh-connection"),
            method: AuthMethod::Password { password: b(b"pw") },
        })),
    );
    flush(e);
    receive(
        e,
        Msg::ChannelOpen {
            sender: 3,
            window: u32::MAX,
            max_packet: 32768,
            kind: Box::new(ChanType::Session),
        },
    );
    let mut id = 0;
    while let Some(n) = e.give_above() {
        if let Notice::OpenRequested { id: opened, .. } = n {
            id = opened;
        }
    }
    taken(
        e,
        Command::AnswerOpen {
            id,
            accepted: true,
            reason: 1,
        },
    );
    flush(e);
    drain_notices(e);
    id
}

/// The engine's and each queued item's size in bytes, with this benchmark's
/// byte handle and world.
fn sizes() {
    use std::mem::size_of;
    println!("Ssh: {}", size_of::<Ssh<Buf, Stand, Store>>());
    println!("Msg: {}", size_of::<Msg<Buf, u64>>());
    println!("Command: {}", size_of::<Command<Buf, u64>>());
    println!("Below: {}", size_of::<Below<Buf, u64>>());
    println!("Notice: {}", size_of::<Notice<Buf>>());
    println!(
        "TransportOutput: {}",
        size_of::<TransportOutput<Buf, u64, u64>>()
    );
    println!(
        "Inbound: {}",
        size_of::<fictionet_engine_ssh::Inbound<Buf, u64>>()
    );
    println!(
        "Arrival: {}",
        size_of::<fictionet_engine_ssh::Arrival<Buf>>()
    );
    println!(
        "Channel: {}",
        size_of::<fictionet_engine_ssh::Channel<Buf>>()
    );
    println!(
        "Opening: {}",
        size_of::<fictionet_engine_ssh::Opening<Buf>>()
    );
    println!(
        "Segment: {}",
        size_of::<fictionet_engine_ssh::Segment<Buf>>()
    );
    // The boxed message parts: inline, each would set the size of every
    // message slot on the data path.
    println!("ChanReq: {}", size_of::<ChanReq<Buf>>());
    println!("ChanType: {}", size_of::<ChanType<Buf>>());
    println!(
        "GlobalReq: {}",
        size_of::<fictionet_engine_ssh::GlobalReq<Buf>>()
    );
    println!("AuthRequest: {}", size_of::<AuthRequest<Buf>>());
    println!("KexInit: {}", size_of::<KexInit<Buf>>());
    println!("Buf: {}", size_of::<Buf>());
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(String::as_str) == Some("sizes") {
        sizes();
        return;
    }
    let workload = args.get(1).map(String::as_str).unwrap_or("receive-1460");
    let iterations: u64 = args.get(2).and_then(|n| n.parse().ok()).unwrap_or(100_000);
    let (kind, size) = workload.split_once('-').expect("workload-size");
    let size: usize = size.parse().expect("size");
    let settings = Settings {
        auth_timeout: u64::MAX,
        max_failures: 20,
        receive_window: u32::MAX,
        receive_max_packet: 32768,
        inbox_limit: 32,
        kept_limit: 32,
        inbox_payload_limit: 1_048_576,
        notice_limit: 32,
        transport_limit: 32,
        output_limit: 32,
        ready_limit: 64,
        held_limit: 64,
        global_limit: 32,
        request_limit: 32,
        channel_limit: 32,
        buffer_limit: 32,
    };
    let stand = Stand {
        plans: vec![vec![Method::Password]],
    };
    let mut e = Ssh::new(Time(0), settings, stand, Store).expect("valid settings");
    let id = setup(&mut e);
    // Both windows (ours and the peer's) start at 2^32 - 1 and nothing
    // grants more, so every message measured must fit in them: otherwise
    // the engine would refuse the later ones and the run would count work
    // it did not do.
    assert!(
        iterations * size as u64 <= u64::from(u32::MAX),
        "iterations times size passes the 2^32 - 1 window: use fewer iterations"
    );
    let data = b(&vec![0x5a; size]);
    let arrive = |e: &mut Engine| {
        let message = Msg::ChannelData {
            recipient: id,
            data: data.clone(),
        };
        assert!(e.take_below(e.now(), (message, data.clone())).is_ok());
    };
    match kind {
        "receive" => {
            for _ in 0..iterations {
                arrive(&mut e);
                assert!(e.step(e.now()));
                drain_data(&mut e, id, size);
            }
        }
        "flood" => {
            // Up to sixteen messages received back to back, processed in
            // one `process_all`, then read and their notices drained;
            // `iterations` counts messages.
            const BATCH: u64 = 16;
            let mut left = iterations;
            while left != 0 {
                let batch = left.min(BATCH);
                for _ in 0..batch {
                    arrive(&mut e);
                }
                assert_eq!(e.process_all() as u64, batch);
                for _ in 0..batch {
                    drain_data(&mut e, id, size);
                }
                left -= batch;
            }
        }
        "send" => {
            for _ in 0..iterations {
                taken(
                    &mut e,
                    Command::SendData {
                        id,
                        code: None,
                        bytes: data.clone(),
                    },
                );
                assert!(e.step(e.now()));
                let p = match e.give_below() {
                    Some(TransportOutput::Packet(p)) => p,
                    _ => panic!("expected one packet"),
                };
                match &p.message {
                    // The peer's channel number is 3 (`setup`).
                    Msg::ChannelData { recipient: 3, data } => {
                        assert_eq!(black_box(data).as_ref().len(), size);
                    }
                    _ => panic!("expected the CHANNEL_DATA just sent"),
                }
                assert!(
                    e.take_below(
                        e.now(),
                        Below::Transmitted {
                            epoch: p.epoch,
                            bytes: size as u64 + 64,
                        }
                    )
                    .is_ok()
                );
                if e.exchange().is_some() {
                    exchange(&mut e);
                }
            }
        }
        _ => panic!("unknown workload {kind}"),
    }
    assert!(!e.is_closed(), "the connection stayed open");
}
