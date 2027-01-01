//! The clock and output order through the public client calls.

use super::*;
use core::cell::Cell;

const OPENED: Time = Time::from_micros((1 << 63) + 777_999);

#[derive(Default)]
struct Draws(Cell<u64>);

impl Draws {
    fn record(&self, index: u64) {
        assert_eq!(index, self.0.get());
        self.0.set(index + 1);
    }
}

impl Entropy for Draws {
    fn word(&self, index: u64) -> u32 {
        self.record(index);
        index as u32 + 7
    }
    fn bounded(&self, index: u64, _: u64) -> u64 {
        self.record(index);
        0
    }
}

fn boot(time: Time, outputs: usize, draws: &Draws) -> C {
    let mut c: C = Client::builder(Hardware::Ethernet(HW), Limits { offers: 4, outputs })
        .build(time)
        .unwrap();
    assert_eq!(c.now().as_millis(), time.as_millis());
    assert_eq!(c.wake(), None);
    assert_eq!(
        c.take_above(draws, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    c
}

fn sent(c: &mut C, draws: &Draws, kind: SendType) -> Send {
    let Some(Output::Send(s)) = c.give(draws) else {
        panic!("missing send")
    };
    assert_eq!(s.kind, kind);
    s
}

#[test]
fn absolute_wake_and_repeated_or_older_readings() {
    let draws = Draws::default();
    let mut c = boot(OPENED, 8, &draws);
    let first = Time::from_millis(OPENED.as_millis() + 1000);
    assert_eq!(c.wake(), Some(first));
    assert!(c.step(Time::from_millis(first.as_millis() - 1), &draws));
    assert!(c.give(&draws).is_none());
    assert!(c.step(first, &draws));
    let count = draws.0.get();
    let next = c.wake();
    assert!(c.step(first, &draws));
    assert!(!c.step(OPENED, &draws));
    let send = sent(&mut c, &draws, SendType::Discover);
    let offer = message(2, send.xid, &lease_options(600));
    let owner = offer.payload().0.clone();
    let back = c.take_below(OPENED, &draws, offer).unwrap_err();
    assert!(Rc::ptr_eq(&owner, &back.payload().0));
    assert_eq!(c.now(), first);
    assert_eq!(c.wake(), next);
    assert_eq!(draws.0.get(), count);
    assert!(c.give(&draws).is_none());
    c.take_below(first, &draws, back).unwrap();
    sent(&mut c, &draws, SendType::Request);
}

#[test]
fn reply_at_a_deadline_follows_the_due_send() {
    for outputs in [7, 16] {
        let draws = Draws::default();
        let mut c = boot(OPENED, outputs, &draws);
        assert!(c.step(c.wake().unwrap(), &draws));
        let discover = sent(&mut c, &draws, SendType::Discover);
        let retry = c.wake().unwrap();
        c.take_below(retry, &draws, message(2, discover.xid, &lease_options(600)))
            .unwrap();
        assert_eq!(c.now(), retry);
        sent(&mut c, &draws, SendType::Discover);
        let request = sent(&mut c, &draws, SendType::Request);
        c.take_below(retry, &draws, message(5, request.xid, &lease_options(600)))
            .unwrap();
        assert!(matches!(
            c.give(&draws),
            Some(Output::CheckAddress(ADDRESS))
        ));
        assert_eq!(
            c.take_above(&draws, Application::Probe(ADDRESS, ProbeResult::Clear)),
            Answer::Consumed
        );
        assert!(matches!(
            c.give(&draws),
            Some(Output::Notice(Notice::Initialized(_)))
        ));
        assert!(matches!(
            c.give(&draws),
            Some(Output::AnnounceAddress(ADDRESS))
        ));
        assert!(c.give(&draws).is_none());
    }
}

#[test]
fn no_room_returns_the_owner_without_advancing_or_drawing() {
    let draws = Draws::default();
    let mut c = boot(OPENED, 6, &draws);
    let first = c.wake().unwrap();
    assert!(c.step(first, &draws));
    let count = draws.0.get();
    let retry = c.wake().unwrap();
    let offer = message(2, 8, &lease_options(600));
    let owner = offer.payload().0.clone();
    let back = c.take_below(retry, &draws, offer).unwrap_err();
    assert!(Rc::ptr_eq(&owner, &back.payload().0));
    assert_eq!(c.now(), first);
    assert_eq!(c.wake(), Some(retry));
    assert_eq!(c.queued(), 1);
    assert_eq!(sent(&mut c, &draws, SendType::Discover).xid, 8);
    let back = c.take_below(retry, &draws, back).unwrap_err();
    assert!(Rc::ptr_eq(&owner, &back.payload().0));
    assert_eq!(draws.0.get(), count);
    assert_eq!(c.now(), first);
    assert!(c.step(retry, &draws));
    sent(&mut c, &draws, SendType::Discover);
    c.take_below(retry, &draws, back).unwrap();
    sent(&mut c, &draws, SendType::Request);
}

#[test]
fn a_deadline_past_the_last_moment_is_the_last_moment() {
    let draws = Draws::default();
    let mut c = boot(Time::from_micros(u64::MAX - 1_000_000), 8, &draws);
    assert_eq!(c.wake(), Some(Time::from_millis(u64::MAX / 1000)));
    assert!(c.step(Time::LAST, &draws));
    sent(&mut c, &draws, SendType::Discover);
    assert_eq!(c.wake(), Some(Time::LAST));
}

/// The client is made in the middle of a millisecond, and counts whole ones.
#[test]
fn each_wake_has_work_and_no_moment_before_it_has() {
    let draws = Draws::default();
    let mut c = boot(Time::from_micros(1_999), 8, &draws);
    for _ in 0..6 {
        let wake = c.wake().unwrap();
        assert!(c.step(Time::from_micros(wake.as_micros() - 1), &draws));
        assert!(c.give(&draws).is_none());
        assert!(c.step(wake, &draws));
        sent(&mut c, &draws, SendType::Discover);
        assert!(c.wake() > Some(wake));
    }
}

#[test]
fn a_buffer_can_shorten_after_decoding() {
    #[derive(Clone, Debug)]
    struct Payload(Vec<u8>, Cell<bool>);
    impl AsRef<[u8]> for Payload {
        fn as_ref(&self) -> &[u8] {
            if self.1.get() { &[] } else { &self.0 }
        }
    }
    let e = Mix(0);
    let mut c: Client<Payload, Owned> = config().build(OPENED).unwrap();
    assert_eq!(
        c.take_above(&e, Application::Command(Command::Boot(None))),
        Answer::Consumed
    );
    assert!(c.step(c.wake().unwrap(), &e));
    let Some(Output::Send(discover)) = c.give(&e) else {
        panic!("no DHCPDISCOVER")
    };
    let bytes = message_bytes(2, 2, discover.xid, ADDRESS.to_bits(), &[]);
    let offer = Received::new(Payload(bytes, Cell::new(false))).unwrap();
    offer.payload().1.set(true);
    c.take_below(c.now(), &e, offer).unwrap();
    assert_eq!(c.phase(), Phase::Selecting);
    assert_eq!(c.queued(), 0);
}

#[test]
fn packet_storage_can_shorten_after_the_option_index_is_built() {
    #[derive(Clone, Debug)]
    struct Packet(Vec<u8>, Cell<usize>);

    impl AsRef<[u8]> for Packet {
        fn as_ref(&self) -> &[u8] {
            let left = self.1.get();
            if left == 0 {
                return &[];
            }
            self.1.set(left - 1);
            &self.0
        }
    }

    for reads in 1..=9 {
        let e = Mix(0);
        let mut c: Client<Packet, Owned> = config().require_options(&[1]).build(OPENED).unwrap();
        assert_eq!(
            c.take_above(&e, Application::Command(Command::Boot(None))),
            Answer::Consumed
        );
        assert!(c.step(c.wake().unwrap(), &e));
        let Some(Output::Send(discover)) = c.give(&e) else {
            panic!("no DHCPDISCOVER")
        };
        let options = lease_options(600);
        let fields: Vec<_> = options
            .iter()
            .map(|(code, value)| (*code, value.as_slice()))
            .collect();
        let bytes = message_bytes(2, 2, discover.xid, ADDRESS.to_bits(), &fields);
        let offer = Received::new(Packet(bytes, Cell::new(reads))).unwrap();
        c.take_below(c.now(), &e, offer).unwrap();
        if reads <= 3 {
            assert_eq!(c.phase(), Phase::Selecting);
            assert_eq!(c.queued(), 0);
        }
    }
}
