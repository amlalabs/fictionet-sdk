//! STATUS of a listener (RFC 9293 sections 3.9.1.5 and 3.10.6): the local
//! socket is the one the passive OPEN gave, and no remote socket is specified,
//! whatever the row held before.

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_layer_tcp::{
    Arenas, Config, Conn, EARLY_RUNS, Memory, NO_RESET, Owed, RESETS, Run, Tcp, runs_for,
};

mod wire;

const BYTES: usize = 256;
const CONFIG: Config = Config {
    connections: 1,
    receive_bytes: BYTES,
    send_bytes: BYTES,
    runs: runs_for(BYTES),
    early_runs: EARLY_RUNS,
    resets: RESETS,
};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

/// Every arena is the caller's.
struct Borrowed<'m>(core::marker::PhantomData<&'m mut ()>);

impl<'m> Memory for Borrowed<'m> {
    type Buffer = &'m mut [u8];
    type Runs = &'m mut [Run];
    type Rows = &'m mut [Conn<&'m mut [u8], &'m mut [Run]>];
    type Owed = &'m mut [Owed];
}

fn on_the_heap(seed: u8) -> Tcp<Heap> {
    let row = Conn::closed(
        vec![0; BYTES],
        vec![0; BYTES],
        vec![Run::EMPTY; CONFIG.early_runs],
        vec![Run::EMPTY; CONFIG.runs],
    );
    let arenas = Arenas {
        rows: vec![row],
        owed: vec![NO_RESET; RESETS],
    };
    Tcp::new(&CONFIG, arenas, [seed; 32]).expect("the arenas fit")
}

/// One listener: what its passive OPEN gives, the addresses STATUS names in
/// LISTEN, and the two addresses of a peer's SYN.
struct Case {
    bound: TcpBound,
    local: Address,
    unspecified: Address,
    peer: Address,
    here: Address,
}

/// A listener on every local address has no family, and names IPv4's
/// unspecified address, whatever family its peer has.
fn cases() -> [Case; 4] {
    let (peer4, here4) = (Address::v4(0x0a00_0001), Address::v4(0x0a00_0002));
    let (peer6, here6) = (0x2001_0db8 << 96 | 1, 0x2001_0db8 << 96 | 2);
    let case = |bound, local, unspecified, peer, here| Case {
        bound,
        local,
        unspecified,
        peer,
        here,
    };
    let (none4, none6) = (Address::v4(0), Address::v6(0));
    let (peer6, bound6, here6) = (Address::v6(peer6), TcpBound::V6(here6), Address::v6(here6));
    [
        case(TcpBound::Any, none4, none4, peer4, here4),
        case(TcpBound::Any, none4, none4, peer6, here6),
        case(TcpBound::V4(0x0a00_0002), here4, none4, peer4, here4),
        case(bound6, here6, none6, peer6, here6),
    ]
}

fn open<M: Memory>(host: &mut Tcp<M>, now: u64, ask: TcpHostCall) -> TcpName {
    match host.host_call(now, ask) {
        TcpHostAnswer::Named(name) => name,
        answer => panic!("the OPEN answered {answer:?}"),
    }
}

fn listen<M: Memory>(host: &mut Tcp<M>, now: u64, case: &Case) -> TcpName {
    let ask = TcpHostCall::OpenPassive {
        row: 0,
        local_port: 80,
        bound: case.bound,
    };
    open(host, now, ask)
}

fn connect<M: Memory>(host: &mut Tcp<M>, now: u64, case: &Case) -> TcpName {
    let ask = TcpHostCall::OpenActive {
        row: 0,
        local_address: case.peer,
        local_port: 10000,
        remote_address: case.here,
        remote_port: 80,
    };
    open(host, now, ask)
}

fn abort<M: Memory>(host: &mut Tcp<M>, now: u64, name: TcpName) {
    let answer = host.host_call(now, TcpHostCall::Abort { name });
    assert_eq!(answer, TcpHostAnswer::Taken);
}

/// STATUS of `name`, by the call and by the host call, names these sockets.
fn names<M: Memory>(
    host: &mut Tcp<M>,
    now: u64,
    name: TcpName,
    state: TcpState,
    local: Address,
    remote: (Address, u16),
) {
    let status = host.status(name).expect("a live connection");
    assert_eq!(status.state, state);
    assert_eq!((status.local_address, status.local_port), (local, 80));
    assert_eq!((status.remote_address, status.remote_port), remote);
    let answer = host.host_call(now, TcpHostCall::Status { name });
    assert_eq!(answer, TcpHostAnswer::Status(status));
}

/// A listener names its socket when it opens, its peer's after a SYN, and its
/// own again once the peer's RST brought it back to LISTEN.
fn listens<M: Memory>(host: &mut Tcp<M>, now: u64, case: &Case) {
    let name = listen(host, now, case);
    let own = (case.unspecified, 0);
    names(host, now, name, TcpState::Listen, case.local, own);

    let mut peer = on_the_heap(2);
    let peer_name = connect(&mut peer, now, case);
    assert!(wire::moved(&mut peer, host, now), "the SYN");
    let its = (case.peer, 10000);
    names(host, now, name, TcpState::SynReceived, case.here, its);

    assert!(wire::moved(host, &mut peer, now), "the SYN,ACK");
    abort(&mut peer, now, peer_name);
    assert!(wire::moved(&mut peer, host, now), "the RST");
    names(host, now, name, TcpState::Listen, case.local, own);
}

#[test]
fn a_listener_names_the_socket_its_open_gave() {
    for case in &cases() {
        listens(&mut on_the_heap(1), 10, case);
    }
}

#[test]
fn a_listener_in_the_callers_memory_names_the_socket_its_open_gave() {
    for case in &cases() {
        let (mut received, mut sent) = ([0; BYTES], [0; BYTES]);
        let mut early = [Run::EMPTY; CONFIG.early_runs];
        let mut runs = [Run::EMPTY; CONFIG.runs];
        let mut rows = [Conn::closed(
            &mut received[..],
            &mut sent[..],
            &mut early[..],
            &mut runs[..],
        )];
        let mut owed = [NO_RESET; RESETS];
        let arenas = Arenas {
            rows: &mut rows[..],
            owed: &mut owed[..],
        };
        let mut host: Tcp<Borrowed<'_>> =
            Tcp::new(&CONFIG, arenas, [1; 32]).expect("the arenas fit");
        listens(&mut host, 10, case);
    }
}

#[test]
fn a_listener_on_a_row_used_before_names_no_old_peer() {
    for case in &cases() {
        for established in [false, true] {
            let mut host = on_the_heap(1);
            let mut old = on_the_heap(3);
            listen(&mut old, 10, case);
            let name = connect(&mut host, 10, case);
            if established {
                assert!(wire::moved(&mut host, &mut old, 10), "the SYN");
                assert!(wire::moved(&mut old, &mut host, 10), "the SYN,ACK");
                let status = host.status(name).expect("a live connection");
                assert_eq!(status.state, TcpState::Established);
            }
            abort(&mut host, 11, name);
            let _ = wire::moved(&mut host, &mut old, 11);
            listens(&mut host, 12, case);
        }
    }
}
