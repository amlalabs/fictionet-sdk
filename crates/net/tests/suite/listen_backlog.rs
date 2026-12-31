//! A listener holds as many clients as its backlog says until the program
//! accepts them, in memory it took when it was opened.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::net::Ipv4Addr;
use std::rc::Rc;

use fictionet_core::Cidr;
use fictionet_net::address::HardwareAddress;
use fictionet_net::error::{ListenError, RecvError};
use fictionet_net::phy::{Device, DeviceCapabilities, Medium};
use fictionet_net::socket::LocalPort;
use fictionet_net::socket::tcp::{State, TcpBuffers, TcpOptions};
use fictionet_net::time::Instant;
use fictionet_net::{Net, OwnedNet, TcpListener, TcpStream};

use super::allocator::Ledger;
use super::secrets_of;

const SERVER: Ipv4Addr = Ipv4Addr::new(10, 0, 0, 2);
/// The blocks of one socket: two buffers and three run tables.
const BLOCKS: usize = 5;
const SMALL: TcpBuffers = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);

type Packets = Rc<RefCell<VecDeque<Vec<u8>>>>;

/// One end of a link.
struct End {
    arrive: Packets,
    leave: Packets,
    packet: Vec<u8>,
}

impl Device for End {
    fn receive(&mut self, _: Instant) -> Option<&[u8]> {
        self.packet = self.arrive.borrow_mut().pop_front()?;
        Some(&self.packet)
    }
    fn release(&mut self) {}
    fn transmit(&mut self, _: Instant, len: usize) -> Option<&mut [u8]> {
        self.packet = vec![0; len];
        Some(&mut self.packet)
    }
    fn send(&mut self) {
        let packet = std::mem::take(&mut self.packet);
        self.leave.borrow_mut().push_back(packet);
    }
    fn capabilities(&self) -> DeviceCapabilities {
        DeviceCapabilities {
            medium: Medium::Ip,
            max_transmission_unit: 1500,
            ..DeviceCapabilities::default()
        }
    }
}

/// A server whose memory `ledger` counts, and the clients' host.
struct World<'l> {
    server: OwnedNet<&'l Ledger>,
    clients: OwnedNet,
    at_server: End,
    at_clients: End,
}

impl<'l> World<'l> {
    fn new(ledger: &'l Ledger) -> Self {
        let (x, y) = (Packets::default(), Packets::default());
        let mut at_server = End {
            arrive: Rc::clone(&x),
            leave: Rc::clone(&y),
            packet: Vec::new(),
        };
        let mut at_clients = End {
            arrive: y,
            leave: x,
            packet: Vec::new(),
        };
        let mut server = Net::builder(HardwareAddress::Ip, secrets_of(1, 1))
            .tcp_capacity(16)
            .allocator(ledger)
            .build(&mut at_server, Instant::ZERO)
            .expect("a network");
        let mut clients = Net::builder(HardwareAddress::Ip, secrets_of(2, 2))
            .build(&mut at_clients, Instant::ZERO)
            .expect("a network");
        let on = |address: Ipv4Addr| [Cidr::new(address.into(), 24).expect("a prefix")];
        server.set_ip_addrs(&on(SERVER)).expect("an address");
        clients
            .set_ip_addrs(&on(Ipv4Addr::new(10, 0, 0, 1)))
            .expect("an address");
        Self {
            server,
            clients,
            at_server,
            at_clients,
        }
    }

    fn listen(&mut self, backlog: usize) -> TcpListener {
        self.server
            .listen(80, backlog, SMALL, TcpOptions::new())
            .expect("a listener")
    }

    /// Asks for `count` connections, and sends nothing yet.
    fn connect(&mut self, count: usize) -> Vec<TcpStream> {
        let to = (SERVER, 80);
        let mut one = || {
            self.clients
                .connect(to, LocalPort::Any, SMALL, TcpOptions::new())
                .expect("a connection")
        };
        (0..count).map(|_| one()).collect()
    }

    /// Polls both until nothing is on the link.
    fn settle(&mut self) {
        for _ in 0..8 {
            self.clients.poll(Instant::ZERO, &mut self.at_clients);
            self.server.poll(Instant::ZERO, &mut self.at_server);
        }
    }

    /// Every client that is ready.
    fn accept_all(&mut self, listener: &mut TcpListener) -> Vec<TcpStream> {
        let mut taken = Vec::new();
        while let Some(stream) = self.server.accept(listener).expect("it is open") {
            taken.push(stream);
        }
        taken
    }

    fn state(&self, client: &TcpStream) -> State {
        self.clients.tcp(client).status().expect("it is open").state
    }
}

#[test]
fn as_many_clients_as_the_backlog_come_between_two_accepts() {
    for backlog in [1, 2, 5] {
        let ledger = Ledger::new(usize::MAX);
        let mut world = World::new(&ledger);
        let mut listener = world.listen(backlog);
        let clients = world.connect(backlog);
        world.settle();
        for client in &clients {
            assert_eq!(world.state(client), State::Established, "{backlog}");
        }
        assert_eq!(world.accept_all(&mut listener).len(), backlog);
    }
}

#[test]
fn a_client_past_the_backlog_is_refused() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let mut listener = world.listen(3);
    let clients = world.connect(4);
    world.settle();
    let mut octets = [0; 4];
    let refused = clients
        .iter()
        .filter(|&c| world.clients.tcp_mut(c).recv(&mut octets) == Err(RecvError::Refused))
        .count();
    assert_eq!(refused, 1);
    assert_eq!(world.accept_all(&mut listener).len(), 3);
}

#[test]
fn every_accepted_client_makes_room_for_another() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let mut listener = world.listen(2);
    for _ in 0..5 {
        let clients = world.connect(2);
        world.settle();
        assert_eq!(world.accept_all(&mut listener).len(), 2);
        for client in &clients {
            assert_eq!(world.state(client), State::Established);
        }
    }
}

#[test]
fn a_client_that_waits_is_taken_before_those_that_come_after_it() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let mut listener = world.listen(2);
    let clients = world.connect(2);
    for (client, letter) in clients.iter().zip([b"a", b"b"]) {
        assert_eq!(world.clients.tcp_mut(client).send(letter), Ok(1));
    }
    world.settle();
    let mut read = Vec::new();
    // One new client comes for each that is accepted. The two that wait are
    // the first two taken.
    for later in 0..4 {
        let taken = world.server.accept(&mut listener).expect("it is open");
        let mut octet = [0];
        let n = world
            .server
            .tcp_mut(&taken.expect("a client"))
            .recv(&mut octet);
        assert_eq!(n, Ok(1));
        read.push(octet[0]);
        let next = world.connect(1);
        assert_eq!(world.clients.tcp_mut(&next[0]).send(&[b'0' + later]), Ok(1));
        world.settle();
    }
    read[..2].sort_unstable();
    assert_eq!(&read, b"ab01");
}

#[test]
fn a_flood_of_clients_asks_for_no_memory() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let empty = ledger.live();
    let mut listener = world.listen(4);
    assert_eq!(ledger.live(), empty + 4 * BLOCKS, "set aside at the open");
    let clients = world.connect(60);
    let before = ledger.asked();
    world.settle();
    assert_eq!(ledger.asked(), before, "a poll asks for nothing");
    let open = |c: &&TcpStream| world.state(c) == State::Established;
    assert_eq!(clients.iter().filter(open).count(), 4);
    assert_eq!(world.accept_all(&mut listener).len(), 4);
}

#[test]
fn a_refused_block_opens_nothing_and_goes_back() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let first = world.listen(1);
    let before = ledger.live();
    ledger.keep_tables();
    for granted in 0..3 * BLOCKS {
        ledger.grant(granted);
        let refused = world.server.listen(81, 3, SMALL, TcpOptions::new());
        assert_eq!(refused.err(), Some(ListenError::Full), "{granted}");
        assert_eq!(ledger.live(), before, "{granted}");
    }
    assert_eq!(world.server.listener(&first).is_listening(), Ok(true));
}

#[test]
fn a_refused_accept_hands_the_client_over_and_makes_up_for_it_later() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let mut listener = world.listen(2);
    let _clients = world.connect(2);
    world.settle();
    ledger.grant(0);
    assert_eq!(world.accept_all(&mut listener).len(), 2);
    assert_eq!(world.server.listener(&listener).is_listening(), Ok(false));
    assert!(matches!(world.server.accept(&mut listener), Ok(None)));
    ledger.grant(usize::MAX);
    assert!(matches!(world.server.accept(&mut listener), Ok(None)));
    assert_eq!(world.server.listener(&listener).is_listening(), Ok(true));
    // All of the backlog is there again, not one place of it.
    let _more = world.connect(2);
    world.settle();
    assert_eq!(world.accept_all(&mut listener).len(), 2);
}

#[test]
fn closing_a_listener_gives_all_its_memory_back() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let empty = ledger.live();
    let listener = world.listen(6);
    let clients = world.connect(2);
    world.settle();
    world.server.close(listener).expect("it was open");
    world.settle();
    assert_eq!(ledger.live(), empty);
    // Clients that were not accepted are told.
    let mut octets = [0; 4];
    for client in &clients {
        let read = world.clients.tcp_mut(client).recv(&mut octets);
        assert_eq!(read, Err(RecvError::Reset));
    }
}

#[test]
fn aborting_a_listener_gives_all_its_memory_back() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let empty = ledger.live();
    let listener = world.listen(6);
    let _clients = world.connect(2);
    world.settle();
    world.server.abort(listener).expect("it was open");
    world.settle();
    assert_eq!(ledger.live(), empty);
}

#[test]
fn a_backlog_of_zero_is_refused() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let before = ledger.asked();
    let refused = world.server.listen(80, 0, SMALL, TcpOptions::new());
    assert_eq!(refused.err(), Some(ListenError::InvalidOption));
    assert_eq!(ledger.asked(), before);
}

#[test]
fn changed_settings_are_those_of_every_waiting_place() {
    let ledger = Ledger::new(usize::MAX);
    let mut world = World::new(&ledger);
    let mut listener = world.listen(3);
    let options = TcpOptions::new().nagle(false).tos(8);
    world
        .server
        .listener_mut(&mut listener)
        .set_options(options)
        .expect("good settings");
    let _clients = world.connect(3);
    world.settle();
    let taken = world.accept_all(&mut listener);
    assert_eq!(taken.len(), 3);
    for stream in &taken {
        let read = world.server.tcp(stream).options().expect("it is open");
        assert_eq!((read.get_nagle(), read.get_tos()), (false, 8));
    }
}

#[test]
fn a_backlog_larger_than_the_network_can_be_is_refused() {
    let ledger = Ledger::new(1000);
    let mut world = World::new(&ledger);
    let before = ledger.live();
    let refused = world
        .server
        .listen(80, usize::MAX, SMALL, TcpOptions::new());
    assert_eq!(refused.err(), Some(ListenError::Full));
    assert_eq!(ledger.live(), before);
}
