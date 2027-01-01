//! The resolver through its public calls. hickory-proto writes the replies.

use core::time::Duration;

use fictionet_core::{Address, Endpoint, Time};
use fictionet_engine_dns::message::{Message, RecordAt};
use fictionet_engine_dns::{
    Answer, Application, Arenas, Attempt, BuildError, Builder, ConnectionRow, Draw, EdnsMode,
    Failure, LIMIT, Limits, Lookup, LookupRow, Memory, Name, Output, Owned, Question, ROUND_TRIPS,
    Resolver, RoundTrip, Route, Server, ServerRow, Span, Table, Taken,
};
use hickory_proto::op::{Edns, Message as Reply, MessageType, OpCode, Query, ResponseCode};
use hickory_proto::rr::rdata::{A, CNAME, NS, SOA};
use hickory_proto::rr::{Name as ReplyName, RData, Record, RecordType};

const LIMITS: Limits = Limits {
    lookups: 4,
    servers: 2,
    work: 8,
    connections: 2,
};

fn address(last: u8) -> Address {
    Address::V4([192, 0, 2, last])
}

fn address6(last: u8) -> Address {
    Address::v6((0x2001_0db8 << 96) | u128::from(last))
}

const HERE: Address = Address::V4([192, 0, 2, 1]);

fn at(address: Address) -> Endpoint {
    Endpoint::new(address, 53)
}

fn server(address: Address) -> Server {
    Server {
        remote: at(address),
        local: None,
    }
}

fn servers() -> [Server; 2] {
    [server(address(53)), server(address(54))]
}

fn question(name: &str) -> Question {
    Question {
        name: Name::from_text(name).expect("a name"),
        qtype: 1,
        qclass: 1,
    }
}

fn lookup(handle: u64, servers: &[Server]) -> Lookup<'_> {
    Lookup {
        handle,
        question: question("www.example."),
        servers,
        deadline: Time::from_millis(1_000_000),
        tcp_first: false,
        edns: EdnsMode::Optional,
    }
}

/// A query the resolver gave.
#[derive(Clone, Copy, Debug)]
struct Sent {
    handle: u64,
    route: Route,
    id: u16,
    question: Question,
    opt: Option<u16>,
}

impl Sent {
    fn server(&self) -> Address {
        match self.route {
            Route::Udp { remote, .. } => remote.address,
            Route::Tcp { .. } => panic!("a query over UDP"),
        }
    }

    fn key(&self) -> u64 {
        match self.route {
            Route::Tcp { key } => key,
            Route::Udp { .. } => panic!("a query over TCP"),
        }
    }
}

/// A program with one resolver, whose draws count up.
struct Program {
    resolver: Resolver<Owned>,
    now: u64,
    draws: u16,
}

impl Program {
    fn new(resolver: Resolver<Owned>) -> Self {
        Self {
            resolver,
            now: 0,
            draws: 0,
        }
    }

    fn with(limits: Limits) -> Self {
        Self::new(
            Resolver::builder(limits, &[HERE])
                .build(Time::ZERO)
                .expect("a resolver"),
        )
    }

    fn tell(&mut self, input: Application<'_>) -> Answer {
        self.resolver.take_above(input)
    }

    fn look_up(&mut self, lookup: Lookup<'_>) {
        assert_eq!(self.tell(Application::Lookup(lookup)), Answer::Consumed);
    }

    fn pass(&mut self, ms: u64) {
        self.now += ms;
        assert!(self.resolver.step(Time::from_millis(self.now)));
    }

    /// The next output, with a draw in hand.
    fn give(&mut self) -> Option<Output> {
        let draw = Draw {
            id: 100 + self.draws,
            port: 40_000 + self.draws,
            case: [0; 32],
        };
        if self.tell(Application::Entropy(draw)) == Answer::Consumed {
            self.draws += 1;
        }
        self.resolver.give()
    }

    fn query(&mut self) -> Sent {
        match self.give() {
            Some(Output::Query {
                handle,
                route,
                id,
                question,
                opt,
            }) => Sent {
                handle,
                route,
                id,
                question,
                opt,
            },
            other => panic!("a query, not {other:?}"),
        }
    }

    fn quiet(&mut self) {
        let output = self.give();
        assert!(output.is_none(), "{output:?}");
    }

    fn failed(&mut self) -> (u64, Failure) {
        match self.give() {
            Some(Output::Failed { handle, why }) => (handle, why),
            other => panic!("a failure, not {other:?}"),
        }
    }

    /// Takes a request for a connection and opens it.
    fn open(&mut self, key: u64) -> Endpoint {
        match self.give() {
            Some(Output::Connect { local, remote, .. }) => {
                let opened = Application::Connected { key, local, remote };
                assert_eq!(self.tell(opened), Answer::Consumed);
                remote
            }
            other => panic!("a connection, not {other:?}"),
        }
    }

    fn receive(&mut self, route: Route, octets: &[u8]) -> Taken {
        let mut records = [RecordAt::EMPTY; 64];
        let reply = Message::read(octets, &mut records).expect("a message");
        self.resolver
            .take_below(Time::from_millis(self.now), route, reply)
            .expect("the clock goes on")
    }

    fn reply(&mut self, sent: &Sent, change: impl FnOnce(&mut Reply)) -> Taken {
        let octets = reply(sent, change);
        self.receive(sent.route, &octets)
    }
}

fn text(name: &str) -> ReplyName {
    ReplyName::from_ascii(name).expect("a name")
}

/// A reply to `sent` without data, with the question as it was sent.
fn reply(sent: &Sent, change: impl FnOnce(&mut Reply)) -> Vec<u8> {
    use hickory_proto::serialize::binary::{BinDecodable, BinDecoder};
    let mut message = Reply::new(sent.id, MessageType::Response, OpCode::Query);
    let name = ReplyName::read(&mut BinDecoder::new(sent.question.name.wire())).expect("a name");
    message.add_query(Query::query(name, RecordType::from(sent.question.qtype)));
    if sent.opt.is_some() {
        message.set_edns(Edns::new());
    }
    change(&mut message);
    message.to_vec().expect("a message")
}

fn data(name: &str) -> Record {
    Record::from_rdata(text(name), 300, RData::A(A::new(192, 0, 2, 80)))
}

fn alias(name: &str, target: &str) -> Record {
    Record::from_rdata(text(name), 300, RData::CNAME(CNAME(text(target))))
}

fn soa() -> Record {
    let soa = SOA::new(text("ns.example."), text("admin.example."), 1, 2, 3, 4, 5);
    Record::from_rdata(text("example."), 300, RData::SOA(soa))
}

fn is_answer(taken: Taken, handle: u64, name: &str) -> bool {
    let wanted = Name::from_text(name).expect("a name");
    matches!(taken, Taken::Answer { handle: own, name } if own == handle && name == wanted)
}

// What a program gets from a lookup.

#[test]
fn a_lookup_ends_with_the_data_of_its_reply() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let octets = reply(&sent, |reply| {
        reply.add_answer(data("www.example."));
    });
    let mut records = [RecordAt::EMPTY; 8];
    let reply = Message::read(&octets, &mut records).expect("a message");
    let taken = program
        .resolver
        .take_below(Time::from_millis(5), sent.route, reply);
    let Ok(Taken::Answer { handle: 1, name }) = taken else {
        panic!("data, not {taken:?}");
    };
    let [record] = reply.answers() else {
        panic!("one answer");
    };
    assert!(reply.is_at(record, &name));
    assert_eq!(reply.data(record), [192, 0, 2, 80]);
    program.quiet();
    assert_eq!(program.resolver.wake(), None);
}

/// RFC 1034 section 5.2.2: a reply with only the alias leads to a query for
/// its target, at once.
#[test]
fn an_alias_without_data_is_asked_again_at_its_target() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let first = program.query();
    let taken = program.reply(&first, |reply| {
        reply.add_answer(alias("www.example.", "a.example."));
        reply.add_answer(alias("a.example.", "b.example."));
    });
    assert!(matches!(taken, Taken::Again));
    let second = program.query();
    assert_eq!(second.handle, 1);
    assert_eq!(second.question.name, question("b.example.").name);
    let taken = program.reply(&second, |reply| {
        reply.add_answer(data("b.example."));
    });
    assert!(is_answer(taken, 1, "b.example."));
}

/// The aliases of one reply are followed in any order of its records.
#[test]
fn data_behind_aliases_names_where_they_end() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let taken = program.reply(&sent, |reply| {
        reply.add_answer(data("b.example."));
        reply.add_answer(alias("a.example.", "B.example."));
        reply.add_answer(alias("WWW.example.", "a.example."));
    });
    assert!(is_answer(taken, 1, "b.example."));
}

/// RFC 1034 section 3.6.2: a loop is an error, in one reply.
#[test]
fn a_loop_of_aliases_ends_the_lookup() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let taken = program.reply(&sent, |reply| {
        reply.add_answer(alias("www.example.", "a.example."));
        reply.add_answer(alias("a.example.", "www.example."));
    });
    assert!(matches!(taken, Taken::Ended));
    assert_eq!(program.failed(), (1, Failure::AliasLoop));
}

/// A loop over several replies ends when the lookup's work is spent.
#[test]
fn a_loop_over_two_replies_spends_the_work() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    for turn in 0..LIMITS.work {
        let sent = program.query();
        let (from, to) = if turn % 2 == 0 {
            ("www.example.", "a.example.")
        } else {
            ("a.example.", "www.example.")
        };
        assert_eq!(sent.question.name, question(from).name);
        let taken = program.reply(&sent, |reply| {
            reply.add_answer(alias(from, to));
        });
        assert!(matches!(taken, Taken::Again));
    }
    assert_eq!(program.failed(), (1, Failure::Exhausted));
}

/// RFC 1034 section 5.2.2: for the types CNAME and ANY the alias is the data.
#[test]
fn an_alias_is_the_data_when_it_was_asked_for() {
    for qtype in [5, 255] {
        let mut program = Program::with(LIMITS);
        let servers = servers();
        let mut asked = lookup(1, &servers);
        asked.question.qtype = qtype;
        program.look_up(asked);
        let sent = program.query();
        let taken = program.reply(&sent, |reply| {
            reply.add_answer(alias("www.example.", "a.example."));
        });
        assert!(is_answer(taken, 1, "www.example."));
    }
}

/// RFC 2308 section 2: a name that does not exist, and one without the data,
/// also behind an alias.
#[test]
fn a_denial_ends_the_lookup() {
    for aliased in [false, true] {
        for (rcode, why) in [
            (ResponseCode::NXDomain, Failure::NameError),
            (ResponseCode::NoError, Failure::NoData),
        ] {
            let mut program = Program::with(LIMITS);
            program.look_up(lookup(1, &servers()));
            let sent = program.query();
            let taken = program.reply(&sent, |reply| {
                reply.metadata.response_code = rcode;
                if aliased {
                    reply.add_answer(alias("www.example.", "a.example."));
                }
                reply.add_authority(soa());
            });
            assert!(matches!(taken, Taken::Ended));
            assert_eq!(program.failed(), (1, why));
        }
    }
}

/// Two aliases of one name (RFC 1034 section 3.6.2), data beside an alias, and
/// a reply that only names other servers: another server is asked.
#[test]
fn a_reply_that_fits_no_rule_removes_its_server() {
    let changes: [fn(&mut Reply); 3] = [
        |reply| {
            reply.add_answer(alias("www.example.", "a.example."));
            reply.add_answer(alias("www.example.", "b.example."));
        },
        |reply| {
            reply.add_answer(alias("www.example.", "a.example."));
            reply.add_answer(data("www.example."));
        },
        |reply| {
            let other = RData::NS(NS(text("ns.example.")));
            reply.add_authority(Record::from_rdata(text("example."), 300, other));
        },
    ];
    for change in changes {
        let mut program = Program::with(LIMITS);
        program.look_up(lookup(1, &servers()));
        let sent = program.query();
        assert_eq!(sent.server(), address(53));
        assert!(matches!(program.reply(&sent, change), Taken::Again));
        assert_eq!(program.query().server(), address(54));
    }
}

/// Only the authority section names other servers or denies the data (RFC 2308
/// section 2.2).
#[test]
fn records_of_other_sections_deny_nothing() {
    let named = || {
        let other = RData::NS(NS(text("ns.example.")));
        Record::from_rdata(text("example."), 300, other)
    };
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let taken = program.reply(&sent, |reply| {
        reply.add_authority(named());
        reply.add_additional(soa());
    });
    assert!(matches!(taken, Taken::Again));
    let sent = program.query();
    let taken = program.reply(&sent, |reply| {
        reply.add_additional(named());
    });
    assert!(matches!(taken, Taken::Ended));
    assert_eq!(program.failed(), (1, Failure::NoData));
}

/// The same alias twice is one alias.
#[test]
fn a_repeated_alias_is_followed() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let taken = program.reply(&sent, |reply| {
        reply.add_answer(alias("www.example.", "a.example."));
        reply.add_answer(alias("www.example.", "A.example."));
        reply.add_answer(data("a.example."));
    });
    assert!(is_answer(taken, 1, "a.example."));
}

// Which lookups the resolver takes.

#[test]
fn a_lookup_is_refused_or_waits_with_nothing_changed() {
    let mut program = Program::with(Limits {
        lookups: 1,
        ..LIMITS
    });
    let two = servers();
    let twice = [two[0], two[0]];
    let three = [two[0], two[1], server(address(55))];
    let no_port = [Server {
        remote: Endpoint::new(address(53), 0),
        local: None,
    }];
    for servers in [&[][..], &twice, &three, &no_port] {
        let refused = program.tell(Application::Lookup(lookup(1, servers)));
        assert_eq!(refused, Answer::Refused);
    }
    // RFC 1035 section 3.2.3: AXFR, and IXFR (RFC 1995).
    for qtype in [251, 252] {
        let mut transfer = lookup(1, &two);
        transfer.question.qtype = qtype;
        assert_eq!(program.tell(Application::Lookup(transfer)), Answer::Refused);
    }
    program.look_up(lookup(1, &two));
    assert_eq!(
        program.tell(Application::Lookup(lookup(1, &two))),
        Answer::Refused
    );
    assert_eq!(
        program.tell(Application::Lookup(lookup(2, &two))),
        Answer::Busy
    );
    assert_eq!(program.query().handle, 1);
    program.quiet();
}

/// While the result of a lookup waits, its handle is in use: two results with
/// one handle would leave the program unable to tell them apart.
#[test]
fn a_handle_is_free_again_only_when_its_result_is_given() {
    let mut program = Program::with(LIMITS);
    let servers = servers();
    let mut short = lookup(1, &servers);
    short.deadline = Time::from_millis(100);
    program.look_up(short);
    program.pass(100);
    let again = Application::Lookup(lookup(1, &servers));
    assert_eq!(program.tell(again), Answer::Refused);
    assert_eq!(program.failed(), (1, Failure::Timeout));
    program.look_up(lookup(1, &servers));
}

#[test]
fn a_cancelled_lookup_gives_nothing_more() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    program.look_up(lookup(2, &servers()));
    let sent = program.query();
    assert_eq!(sent.handle, 1);
    assert_eq!(program.tell(Application::Cancel(1)), Answer::Consumed);
    assert_eq!(program.tell(Application::Cancel(1)), Answer::Refused);
    let taken = program.reply(&sent, |reply| {
        reply.add_answer(data("www.example."));
    });
    assert!(matches!(taken, Taken::Unmatched));
    assert_eq!(program.query().handle, 2);
    program.quiet();
}

/// A cancel takes back a result that was not given yet.
#[test]
fn a_cancelled_result_is_not_given() {
    let mut program = Program::with(LIMITS);
    let servers = servers();
    let mut short = lookup(1, &servers);
    short.deadline = Time::from_millis(100);
    program.look_up(short);
    program.pass(100);
    assert_eq!(program.tell(Application::Cancel(1)), Answer::Consumed);
    program.quiet();
    program.look_up(lookup(1, &servers));
}

/// A lookup whose deadline has passed when it comes ends at once.
#[test]
fn an_expired_lookup_times_out() {
    let mut program = Program::with(LIMITS);
    program.pass(10);
    let servers = servers();
    let mut late = lookup(1, &servers);
    late.deadline = Time::from_millis(10);
    program.look_up(late);
    assert_eq!(program.failed(), (1, Failure::Timeout));
}

// Time.

#[test]
fn the_clock_never_goes_back() {
    let opened = 1_000;
    let resolver = Resolver::builder(LIMITS, &[HERE]).build(Time::from_millis(opened));
    let mut resolver = resolver.expect("a resolver");
    assert!(!resolver.step(Time::from_millis(opened - 1)));
    assert!(resolver.step(Time::from_millis(opened + 10)));
    assert!(resolver.step(Time::from_millis(opened + 10)));
    assert!(!resolver.step(Time::from_millis(opened + 9)));
    assert_eq!(resolver.now(), Time::from_millis(opened + 10));
    assert!(resolver.step(Time::LAST));
}

/// RFC 1035 section 7.2: the next query goes 1.5 times the expected round trip
/// later, to the other server.
#[test]
fn a_silent_server_is_followed_by_the_next() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    assert_eq!(program.query().server(), address(53));
    program.quiet();
    assert_eq!(program.resolver.wake(), Some(Time::from_millis(7_500)));
    program.pass(7_499);
    program.quiet();
    program.pass(1);
    assert_eq!(program.query().server(), address(54));
    program.pass(7_500);
    assert_eq!(program.query().server(), address(53));
}

/// The wait that follows a reply comes from its round trip, for every port of
/// the same address, and is a mean of the last ones.
#[test]
fn the_wait_follows_the_round_trips() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    for (handle, trip, wait) in [(1, 4_000, 7_500), (2, 2_000, 6_000), (3, 1, 4_500)] {
        program.look_up(lookup(handle, &one));
        let sent = program.query();
        program.quiet();
        assert_eq!(
            program.resolver.wake(),
            Some(Time::from_millis(program.now + wait))
        );
        program.pass(trip);
        program.reply(&sent, |reply| {
            reply.add_answer(data("www.example."));
        });
    }
    // The mean is 1,500 ms now, and the least wait 2 seconds.
    program.look_up(lookup(4, &one));
    program.query();
    program.quiet();
    assert_eq!(
        program.resolver.wake(),
        Some(Time::from_millis(program.now + 2_250))
    );
}

/// RFC 1123 section 6.1.3.3: the wait has an upper bound, however late a reply
/// came.
#[test]
fn a_wait_has_an_upper_bound() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    let long = |handle| Lookup {
        deadline: Time::from_millis(LIMIT),
        ..lookup(handle, &one)
    };
    program.look_up(long(1));
    let sent = program.query();
    program.pass(1_000_000);
    program.reply(&sent, |reply| {
        reply.add_answer(data("www.example."));
    });
    program.look_up(long(2));
    program.query();
    program.quiet();
    assert_eq!(
        program.resolver.wake(),
        Some(Time::from_millis(program.now + 300_000))
    );
}

/// The oldest pair makes room for a new one.
#[test]
fn round_trips_are_remembered_for_the_last_pairs() {
    let mut program = Program::with(LIMITS);
    let far = |port: u16| {
        [Server {
            remote: Endpoint::new(address(99), port),
            local: None,
        }]
    };
    let ask = |program: &mut Program, port: u16| {
        let servers = far(port);
        program.look_up(Lookup {
            deadline: Time::from_millis(LIMIT),
            ..lookup(1, &servers)
        });
        let sent = program.query();
        program.quiet();
        let wait = program.resolver.wake().expect("a wait").as_millis() - program.now;
        program.pass(2_000);
        program.reply(&sent, |reply| {
            reply.add_answer(data("www.example."));
        });
        wait
    };
    assert_eq!(ask(&mut program, 1), 7_500);
    assert_eq!(ask(&mut program, 1), 3_000);
    for port in 0..ROUND_TRIPS as u16 {
        program.draws %= 1_000;
        ask(&mut program, 1_000 + port);
    }
    assert_eq!(ask(&mut program, 1), 7_500);
    assert_eq!(ask(&mut program, 1_000 + ROUND_TRIPS as u16 - 1), 3_000);
}

/// A copy goes on from the same state, apart from the first.
#[test]
fn a_copy_sends_the_same_queries() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let mut copy = Program {
        resolver: program.resolver.clone(),
        now: program.now,
        draws: program.draws,
    };
    program.pass(7_500);
    copy.pass(7_500);
    let (one, other) = (program.query(), copy.query());
    assert_eq!((one.id, one.server()), (other.id, other.server()));
    let answer = |reply: &mut Reply| {
        reply.add_answer(data("www.example."));
    };
    assert!(is_answer(program.reply(&sent, answer), 1, "www.example."));
    assert!(is_answer(copy.reply(&sent, answer), 1, "www.example."));
}

#[test]
fn deadlines_and_spent_work_end_lookups() {
    let mut program = Program::with(Limits { work: 1, ..LIMITS });
    let servers = servers();
    program.look_up(lookup(1, &servers));
    let mut short = lookup(2, &servers);
    short.deadline = Time::from_millis(1_000);
    program.look_up(short);
    let first = program.query();
    assert_eq!((first.handle, program.query().handle), (1, 2));
    program.pass(999);
    program.quiet();
    program.pass(1);
    assert_eq!(program.failed(), (2, Failure::Timeout));
    // The last query of a lookup has its whole wait for a reply.
    program.pass(6_499);
    program.quiet();
    program.pass(1);
    assert_eq!(program.failed(), (1, Failure::Exhausted));
    assert_eq!(program.resolver.wake(), None);
}

/// A reply at the lookup's deadline comes too late.
#[test]
fn a_reply_at_the_deadline_matches_nothing() {
    let servers = servers();
    for (now, late) in [(999, false), (1_000, true)] {
        let mut program = Program::with(LIMITS);
        let mut short = lookup(1, &servers);
        short.deadline = Time::from_millis(1_000);
        program.look_up(short);
        let sent = program.query();
        program.now = now;
        let taken = program.reply(&sent, |reply| {
            reply.add_answer(data("www.example."));
        });
        assert_eq!(matches!(taken, Taken::Unmatched), late);
    }
}

#[test]
fn every_server_is_asked_as_often_as_set() {
    let resolver = Resolver::builder(LIMITS, &[HERE])
        .sends_per_server(2)
        .build(Time::ZERO);
    let mut program = Program::new(resolver.expect("a resolver"));
    // This host has no IPv6 address: that server is passed over.
    program.look_up(lookup(1, &[server(address(53)), server(address6(54))]));
    for _ in 0..2 {
        assert_eq!(program.query().server(), address(53));
        program.pass(7_500);
    }
    assert_eq!(program.failed(), (1, Failure::NoServers));
}

// Random numbers.

#[test]
fn a_due_lookup_waits_for_a_draw() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    assert!(program.resolver.give().is_none());
    // The program is not to sleep before it brought one.
    assert_eq!(program.resolver.wake(), Some(Time::ZERO));
    program.query();
    program.look_up(lookup(2, &servers()));
    assert!(program.resolver.give().is_none());
    program.query();
}

/// RFC 5452 section 9.2: "utilizing the full range available (0-65535)".
#[test]
fn every_id_can_be_drawn() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    program.look_up(lookup(2, &servers()));
    for (id, port) in [(0, 2_000), (u16::MAX, 2_001)] {
        let draw = Draw {
            id,
            port,
            case: [0; 32],
        };
        program.tell(Application::Entropy(draw));
        let output = program.resolver.give();
        assert!(matches!(output, Some(Output::Query { id: own, .. }) if own == id));
    }
}

#[test]
fn a_cancel_keeps_the_result_of_another_lookup() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    program.look_up(lookup(2, &servers()));
    let first = program.query();
    let taken = program.reply(&first, |reply| {
        reply.metadata.response_code = ResponseCode::NXDomain;
    });
    assert!(matches!(taken, Taken::Ended));
    assert_eq!(program.tell(Application::Cancel(2)), Answer::Consumed);
    assert_eq!(program.failed(), (1, Failure::NameError));
    program.quiet();
}

/// No address of this host fits the first server.
#[test]
fn a_server_out_of_reach_is_skipped() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &[server(address6(53)), server(address(54))]));
    assert_eq!(program.query().server(), address(54));
    program.pass(7_500);
    assert_eq!(program.query().server(), address(54));
}

/// RFC 5452 section 9.2: ports from 1024 up and 53, but none that is excluded
/// or in use.
#[test]
fn a_draw_with_an_unusable_port_is_dropped() {
    let resolver = Resolver::builder(LIMITS, &[HERE])
        .excluded_ports(&[5_000])
        .build(Time::ZERO);
    let mut resolver = resolver.expect("a resolver");
    let mut ask = |handle, port| {
        let servers = servers();
        resolver.take_above(Application::Lookup(lookup(handle, &servers)));
        let draw = Draw {
            id: 9,
            port,
            case: [0; 32],
        };
        assert_eq!(
            resolver.take_above(Application::Entropy(draw)),
            Answer::Consumed
        );
        resolver.give().is_some()
    };
    for port in (0..1_024).filter(|port| *port != 53).chain([5_000]) {
        assert!(!ask(1, port));
    }
    assert!(ask(1, 2_000));
    assert!(!ask(2, 2_000));
    assert!(ask(2, 53));
    assert!(ask(3, 1_024));
    assert!(ask(4, u16::MAX));
}

/// RFC 5452 section 9.2: two outstanding queries use different source ports,
/// also when they are of one lookup.
#[test]
fn a_retry_takes_another_source_port() {
    let mut resolver = Resolver::builder(LIMITS, &[HERE])
        .build(Time::ZERO)
        .expect("a resolver");
    resolver.take_above(Application::Lookup(lookup(1, &servers())));
    let mut sends = |now, port| {
        resolver.step(Time::from_millis(now));
        resolver.take_above(Application::Entropy(Draw {
            id: 9,
            port,
            case: [0; 32],
        }));
        resolver.give().is_some()
    };
    assert!(sends(0, 2_000));
    assert!(!sends(7_500, 2_000));
    assert!(sends(7_500, 2_001));
}

#[test]
fn one_draw_is_held() {
    let mut program = Program::with(LIMITS);
    let draw = |id| {
        Application::Entropy(Draw {
            id,
            port: 6_000,
            case: [0; 32],
        })
    };
    assert_eq!(program.tell(draw(7)), Answer::Consumed);
    assert_eq!(program.tell(draw(8)), Answer::Busy);
    program.look_up(lookup(1, &servers()));
    assert_eq!(program.query().id, 7);
}

// Which reply belongs to which query.

/// RFC 5452 section 9.1: the route, the ID and the question. RFC 6891 section
/// 6.2.3: no more octets than the query offered.
#[test]
fn a_reply_matches_its_route_id_question_and_size() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let sent = program.query();
    let changes: [fn(&mut Reply); 5] = [
        |reply| reply.metadata.id += 1,
        |reply| reply.metadata.message_type = MessageType::Query,
        |reply| reply.metadata.op_code = OpCode::Status,
        |reply| {
            reply.queries[0].set_query_type(RecordType::AAAA);
        },
        |reply| {
            reply.queries.clear();
        },
    ];
    for change in changes {
        assert!(matches!(program.reply(&sent, change), Taken::Unmatched));
    }
    let elsewhere = Sent {
        route: Route::Udp {
            local: Endpoint::new(HERE, 40_000),
            remote: at(address(54)),
        },
        ..sent
    };
    for other in [
        elsewhere,
        Sent {
            route: Route::Tcp { key: 1 },
            ..sent
        },
    ] {
        assert!(matches!(program.reply(&other, |_| {}), Taken::Unmatched));
    }
    let padded = |octets: usize| {
        reply(&sent, |reply| {
            reply.add_answer(data("www.example."));
            let empty = reply.to_vec().expect("a message").len();
            // One more record of 10 octets, the root as its name, and its data.
            let fill = vec![0; octets - empty - 11];
            let record = hickory_proto::rr::rdata::NULL::with(fill);
            reply.add_additional(Record::from_rdata(
                ReplyName::root(),
                0,
                RData::NULL(record),
            ));
        })
    };
    assert_eq!(padded(1_233).len(), 1_233);
    assert!(matches!(
        program.receive(sent.route, &padded(1_233)),
        Taken::Unmatched
    ));
    let taken = program.receive(sent.route, &padded(1_232));
    assert!(is_answer(taken, 1, "www.example."));
}

/// draft-vixie-dnsext-dns0x20: the draw picks the letters' case, and the reply
/// has to repeat it.
#[test]
fn the_name_goes_out_in_the_case_of_the_draw() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    // Octets 1 and 3 of the name: its first and third letters.
    let mut case = [0; 32];
    case[0] = 0b1010;
    program.tell(Application::Entropy(Draw {
        id: 77,
        port: 40_500,
        case,
    }));
    let sent = program.query();
    assert_eq!(&sent.question.name.wire()[..4], b"\x03WwW");
    let lower = Sent {
        question: question("www.example."),
        ..sent
    };
    assert!(matches!(program.reply(&lower, |_| {}), Taken::Unmatched));
    let taken = program.reply(&sent, |reply| {
        reply.add_answer(data("www.example."));
    });
    assert!(is_answer(taken, 1, "www.example."));
}

/// RFC 5452 section 9.1: a query that the program does not have yet is not out,
/// so no reply can answer it.
#[test]
fn a_reply_to_a_query_not_yet_given_matches_nothing() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let guess = Sent {
        handle: 1,
        route: Route::Udp {
            local: Endpoint::new(HERE, 40_000),
            remote: at(address(53)),
        },
        id: 100,
        question: question("www.example."),
        opt: Some(1232),
    };
    let draw = Draw {
        id: guess.id,
        port: 40_000,
        case: [0; 32],
    };
    program.tell(Application::Entropy(draw));
    program.pass(0);
    assert!(matches!(program.reply(&guess, |_| {}), Taken::Unmatched));
    let sent = program.query();
    assert_eq!(sent.id, guess.id);
    assert!(!matches!(program.reply(&guess, |_| {}), Taken::Unmatched));
}

// What a reply's header makes a lookup do.

/// RFC 2181 section 9 and RFC 7766 section 5: over TCP, at the same server.
#[test]
fn a_reply_cut_short_is_asked_for_over_tcp() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    program.query();
    program.pass(7_500);
    let sent = program.query();
    assert_eq!(sent.server(), address(54));
    let cut = |reply: &mut Reply| reply.metadata.truncation = true;
    assert!(matches!(program.reply(&sent, cut), Taken::Again));
    assert_eq!(program.open(5), at(address(54)));
    let over_tcp = program.query();
    assert_eq!(over_tcp.key(), 5);
    // Nothing larger is left.
    assert!(matches!(program.reply(&over_tcp, cut), Taken::Ended));
    assert_eq!(program.failed(), (1, Failure::Truncated));
    assert!(matches!(program.give(), Some(Output::Close { key: 5 })));
}

/// A server that failed is not asked over TCP either.
#[test]
fn a_removed_server_is_not_asked_over_tcp() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    let first = program.query();
    program.pass(7_500);
    program.query();
    program.pass(7_500);
    let third = program.query();
    assert_eq!(third.server(), first.server());
    let failed = |reply: &mut Reply| reply.metadata.response_code = ResponseCode::ServFail;
    assert!(matches!(program.reply(&third, failed), Taken::Again));
    let cut = |reply: &mut Reply| reply.metadata.truncation = true;
    assert!(matches!(program.reply(&first, cut), Taken::Again));
    assert_eq!(program.open(5), at(address(54)));
}

/// RFC 6891 sections 6.1.3 and 6.2.2.
#[test]
fn a_server_without_edns_is_asked_again_without_it() {
    let changes: [fn(&mut Reply); 3] = [
        |reply| {
            reply.edns = None;
            reply.metadata.response_code = ResponseCode::FormErr;
        },
        |reply| {
            reply.edns = None;
            reply.metadata.response_code = ResponseCode::NotImp;
        },
        |reply| reply.metadata.response_code = ResponseCode::BADVERS,
    ];
    for change in changes {
        let mut program = Program::with(LIMITS);
        program.look_up(lookup(1, &servers()));
        program.query();
        program.pass(7_500);
        let sent = program.query();
        assert_eq!(sent.opt, Some(1_232));
        program.pass(7_500);
        assert_eq!(program.query().server(), address(53));
        program.pass(10);
        assert!(matches!(program.reply(&sent, change), Taken::Again));
        // At once, but only at the server that replied: the other one still
        // has time to.
        let plain = program.query();
        assert_eq!((plain.server(), plain.opt), (address(54), None));

        let mut program = Program::with(LIMITS);
        let servers = servers();
        let mut required = lookup(1, &servers);
        required.edns = EdnsMode::Required;
        program.look_up(required);
        let sent = program.query();
        assert!(matches!(program.reply(&sent, change), Taken::Ended));
        assert_eq!(program.failed(), (1, Failure::EdnsUnavailable));
    }
}

/// RFC 1035 section 7.2: another error removes the server, BADVERS to a query
/// without EDNS too, and the next one keeps its own wait.
#[test]
fn a_failed_server_is_not_asked_again() {
    let codes = [
        (ResponseCode::ServFail, EdnsMode::Optional),
        (ResponseCode::Refused, EdnsMode::Optional),
        // RFC 6891 section 6.1.3: twelve bits, of which the header has only
        // four. These end in NOERROR and NXDOMAIN there.
        (ResponseCode::Unknown(32), EdnsMode::Optional),
        (ResponseCode::Unknown(19), EdnsMode::Optional),
        (ResponseCode::FormErr, EdnsMode::Off),
        (ResponseCode::BADVERS, EdnsMode::Off),
    ];
    for (code, edns) in codes {
        let mut program = Program::with(LIMITS);
        let servers = servers();
        let mut asked = lookup(1, &servers);
        asked.edns = edns;
        program.look_up(asked);
        let first = program.query();
        assert_eq!(first.opt.is_none(), edns == EdnsMode::Off);
        program.pass(7_500);
        let second = program.query();
        program.pass(10);
        let fail = |reply: &mut Reply| {
            if code == ResponseCode::BADVERS {
                reply.set_edns(Edns::new());
            }
            reply.metadata.response_code = code;
        };
        assert!(matches!(program.reply(&first, fail), Taken::Again));
        assert!(matches!(program.reply(&first, fail), Taken::Unmatched));
        program.quiet();
        assert_eq!(program.resolver.wake(), Some(Time::from_millis(15_000)));
        assert!(matches!(program.reply(&second, fail), Taken::Ended));
        assert_eq!(program.failed(), (1, Failure::NoServers));
    }
}

/// The failure of a server leaves the query to the next one its wait, with no
/// try and with no work left.
#[test]
fn a_failed_server_leaves_the_last_query_its_wait() {
    for (work, sends) in [(8, 1), (3, 3)] {
        let resolver = Resolver::builder(Limits { work, ..LIMITS }, &[HERE])
            .sends_per_server(sends)
            .build(Time::ZERO)
            .expect("a resolver");
        let mut program = Program::new(resolver);
        program.look_up(lookup(1, &servers()));
        let first = program.query();
        program.pass(7_500);
        let second = program.query();
        program.pass(10);
        let taken = program.reply(&first, |reply| {
            reply.metadata.response_code = ResponseCode::ServFail;
        });
        assert!(matches!(taken, Taken::Again));
        program.quiet();
        assert_eq!(program.resolver.wake(), Some(Time::from_millis(15_000)));
        let taken = program.reply(&second, |reply| {
            reply.add_answer(data("www.example."));
        });
        assert!(is_answer(taken, 1, "www.example."));
    }
}

/// RFC 6891 section 6.2.5.
#[test]
fn a_smaller_reply_size_is_offered_after_a_wait() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    program.query();
    let reduce = |handle, bytes| Application::ReduceUdp { handle, bytes };
    assert_eq!(program.tell(reduce(1, 512)), Answer::Refused);
    program.pass(7_500);
    for (handle, bytes) in [(2, 512), (1, 511), (1, 1_232), (1, 1_300)] {
        assert_eq!(program.tell(reduce(handle, bytes)), Answer::Refused);
    }
    assert_eq!(program.tell(reduce(1, 512)), Answer::Consumed);
    assert_eq!(program.query().opt, Some(512));
}

// Connections.

fn over_tcp(handle: u64, servers: &[Server]) -> Lookup<'_> {
    Lookup {
        tcp_first: true,
        ..lookup(handle, servers)
    }
}

/// RFC 7766 section 6.2.1: one connection to a server for all lookups. It
/// closes when no lookup needs it (section 6.2.3).
#[test]
fn lookups_share_a_connection() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    program.look_up(over_tcp(1, &one));
    program.look_up(over_tcp(2, &one));
    program.open(9);
    let (first, second) = (program.query(), program.query());
    assert_eq!((first.key(), second.key()), (9, 9));
    assert_ne!(first.id, second.id);
    program.quiet();
    for sent in [first, second] {
        program.quiet();
        let taken = program.reply(&sent, |reply| {
            // RFC 7766 section 7: over TCP the question can be missing.
            reply.queries.clear();
            reply.add_answer(data("www.example."));
        });
        assert!(is_answer(taken, sent.handle, "www.example."));
    }
    assert!(matches!(program.give(), Some(Output::Close { key: 9 })));
    program.quiet();
    assert_eq!(program.tell(Application::Closed(9)), Answer::Refused);
}

/// RFC 7766 section 6.2.1: an ID in use on the connection is not used again.
#[test]
fn an_id_in_use_on_the_connection_is_dropped() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    program.look_up(over_tcp(1, &one));
    program.look_up(over_tcp(2, &one));
    program.open(9);
    let first = program.query();
    let draw = Draw {
        id: first.id,
        port: 0,
        case: [0; 32],
    };
    assert_eq!(program.tell(Application::Entropy(draw)), Answer::Consumed);
    program.quiet();
    assert_ne!(program.query().id, first.id);
}

#[test]
fn a_lost_connection_is_opened_again() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    program.look_up(over_tcp(1, &one));
    program.open(9);
    let lost = program.query();
    assert_eq!(program.tell(Application::Closed(9)), Answer::Consumed);
    program.open(10);
    let sent = program.query();
    assert_eq!(sent.key(), 10);
    assert!(matches!(program.reply(&lost, |_| {}), Taken::Unmatched));
    let taken = program.reply(&sent, |reply| {
        reply.add_answer(data("www.example."));
    });
    assert!(is_answer(taken, 1, "www.example."));
}

#[test]
fn an_aborted_connection_is_closed() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    program.look_up(over_tcp(1, &one));
    program.open(9);
    program.query();
    assert_eq!(program.tell(Application::Abort(9)), Answer::Consumed);
    assert_eq!(program.tell(Application::Abort(9)), Answer::Refused);
    assert_eq!(program.tell(Application::Cancel(1)), Answer::Consumed);
    assert!(matches!(program.give(), Some(Output::Close { key: 9 })));
    program.quiet();
}

/// A reply on a connection that is still there counts after another one of the
/// lookup is lost.
#[test]
fn only_the_queries_of_a_lost_connection_are_forgotten() {
    let mut program = Program::with(LIMITS);
    program.look_up(over_tcp(1, &servers()));
    program.open(5);
    let lost = program.query();
    program.pass(10_000);
    program.open(6);
    let kept = program.query();
    assert_eq!((lost.key(), kept.key()), (5, 6));
    assert_eq!(program.tell(Application::Closed(5)), Answer::Consumed);
    // The last query keeps its wait.
    program.quiet();
    assert_eq!(program.resolver.wake(), Some(Time::from_millis(20_000)));
    assert!(matches!(program.reply(&lost, |_| {}), Taken::Unmatched));
    let taken = program.reply(&kept, |reply| {
        reply.add_answer(data("www.example."));
    });
    assert!(is_answer(taken, 1, "www.example."));
}

/// A query counts for its server after its connection is lost.
#[test]
fn a_query_on_a_lost_connection_counts() {
    let resolver = Resolver::builder(LIMITS, &[HERE])
        .sends_per_server(1)
        .build(Time::ZERO);
    let mut program = Program::new(resolver.expect("a resolver"));
    program.look_up(over_tcp(1, &[server(address(53))]));
    program.open(5);
    program.query();
    assert_eq!(program.tell(Application::Closed(5)), Answer::Consumed);
    assert_eq!(program.failed(), (1, Failure::NoServers));
}

/// The last query over TCP has its whole wait too, on its connection.
#[test]
fn spent_work_waits_for_the_last_query_over_tcp() {
    let mut program = Program::with(Limits { work: 2, ..LIMITS });
    program.look_up(over_tcp(1, &servers()));
    program.open(5);
    program.query();
    program.pass(9_999);
    program.quiet();
    program.pass(1);
    assert_eq!(program.failed(), (1, Failure::Exhausted));
    assert!(matches!(program.give(), Some(Output::Close { key: 5 })));
}

/// A connection stays open while a lookup waits for a draw to use it.
#[test]
fn a_connection_a_lookup_waits_to_use_stays_open() {
    let mut program = Program::with(LIMITS);
    program.look_up(over_tcp(1, &[server(address(53))]));
    program.look_up(over_tcp(2, &[server(address(54))]));
    program.open(1);
    assert_eq!(program.query().handle, 1);
    program.open(2);
    assert_eq!(program.tell(Application::Cancel(1)), Answer::Consumed);
    // The draw is the one held; without it only the first connection closes.
    let sent = program.query();
    assert_eq!((sent.handle, sent.key()), (2, 2));
    assert!(matches!(program.give(), Some(Output::Close { key: 1 })));
    program.quiet();
}

/// Only a connection that was asked for is taken, with a key of its own.
#[test]
fn a_connection_that_was_not_asked_for_is_refused() {
    let mut program = Program::with(LIMITS);
    let connected = |key, server| Application::Connected {
        key,
        local: HERE,
        remote: at(address(server)),
    };
    assert_eq!(program.tell(connected(1, 53)), Answer::Refused);
    program.look_up(over_tcp(1, &[server(address(53))]));
    program.look_up(over_tcp(2, &[server(address(54))]));
    program.open(1);
    assert_eq!(program.query().key(), 1);
    assert!(matches!(program.give(), Some(Output::Connect { .. })));
    assert_eq!(program.tell(connected(1, 54)), Answer::Refused);
    assert_eq!(program.tell(connected(2, 54)), Answer::Consumed);
    assert_eq!(program.query().key(), 2);
}

/// A connection that fails, or does not open in time, is asked for again while
/// there is work.
#[test]
fn a_connection_that_does_not_open_is_asked_for_again() {
    let mut program = Program::with(Limits { work: 3, ..LIMITS });
    program.look_up(over_tcp(1, &[server(address(53))]));
    let Some(Output::Connect { local, remote, .. }) = program.give() else {
        panic!("a connection");
    };
    program.quiet();
    let failed = Application::ConnectFailed { local, remote };
    assert_eq!(program.tell(failed), Answer::Consumed);
    assert!(matches!(program.give(), Some(Output::Connect { .. })));
    assert_eq!(program.resolver.wake(), Some(Time::from_millis(10_000)));
    program.pass(10_000);
    assert!(matches!(program.give(), Some(Output::Connect { .. })));
    assert_eq!(program.failed(), (1, Failure::Exhausted));
}

#[test]
fn a_lookup_waits_for_a_place_for_its_connection() {
    let mut program = Program::with(Limits {
        connections: 1,
        ..LIMITS
    });
    program.look_up(over_tcp(1, &[server(address(53))]));
    program.look_up(over_tcp(2, &[server(address(54))]));
    program.open(1);
    let sent = program.query();
    program.quiet();
    program.reply(&sent, |reply| {
        reply.add_answer(data("www.example."));
    });
    assert!(matches!(program.give(), Some(Output::Close { key: 1 })));
    assert_eq!(program.open(2), at(address(54)));
    assert_eq!(program.query().handle, 2);
}

/// A lookup whose time is over ends before another one sends its next query.
#[test]
fn an_end_comes_before_the_queries_of_others() {
    let mut program = Program::with(LIMITS);
    program.look_up(lookup(1, &servers()));
    program.look_up(Lookup {
        deadline: Time::from_millis(5),
        ..lookup(2, &servers())
    });
    program.pass(5);
    assert_eq!(program.failed(), (2, Failure::Timeout));
    assert_eq!(program.query().handle, 1);
}

/// RFC 1035 section 7.1: the work for one lookup is limited, whatever the
/// others do. Eight units of work with five minutes each are 40 minutes.
#[test]
fn a_lookup_ends_though_others_keep_every_connection() {
    fn far(handle: u64, servers: &[Server]) -> Lookup<'_> {
        Lookup {
            deadline: Time::from_millis(LIMIT),
            ..over_tcp(handle, servers)
        }
    }
    let mut program = Program::with(Limits {
        connections: 1,
        ..LIMITS
    });
    let [busy, wanted] = servers();
    program.look_up(far(3, &[busy]));
    program.open(9);
    program.look_up(far(1, &[wanted]));
    for handle in 4..484 {
        let sent = program.query();
        assert_eq!((sent.handle, sent.key()), (handle - 1, 9));
        program.quiet();
        program.pass(5_000);
        if handle < 483 {
            let taken = program.reply(&sent, |reply| {
                reply.add_answer(data("www.example."));
            });
            assert!(is_answer(taken, sent.handle, "www.example."));
            program.look_up(far(handle, &[busy]));
        }
    }
    assert_eq!(program.failed(), (1, Failure::Timeout));
}

/// The connection to a server that stays silent makes room for one to the next
/// server.
#[test]
fn a_silent_connection_gives_its_place_to_the_next_server() {
    let mut program = Program::with(Limits {
        connections: 1,
        ..LIMITS
    });
    program.look_up(over_tcp(1, &servers()));
    assert_eq!(program.open(1), at(address(53)));
    program.query();
    program.pass(9_999);
    program.quiet();
    program.pass(1);
    assert!(matches!(program.give(), Some(Output::Close { key: 1 })));
    assert_eq!(program.open(2), at(address(54)));
    assert_eq!(program.query().key(), 2);
}

// Addresses.

/// A query goes from an address of the server's family, or the one the lookup
/// names. Without one the server cannot be asked.
#[test]
fn a_query_goes_from_a_fitting_address() {
    let here = [address6(1), HERE, address(2)];
    for tcp_first in [false, true] {
        let cases = [
            (address(53), None, Some(HERE)),
            (address(53), Some(address(2)), Some(address(2))),
            (address6(53), None, Some(address6(1))),
            (address(53), Some(address(9)), None),
            (address(53), Some(address6(1)), None),
        ];
        for (remote, local, from) in cases {
            let resolver = Resolver::builder(LIMITS, &here).build(Time::ZERO);
            let mut program = Program::new(resolver.expect("a resolver"));
            let servers = [Server {
                remote: at(remote),
                local,
            }];
            program.look_up(Lookup {
                tcp_first,
                ..lookup(1, &servers)
            });
            let used = match program.give() {
                Some(Output::Query {
                    route: Route::Udp { local, .. },
                    ..
                }) => Some(local.address),
                Some(Output::Connect { local, .. }) => Some(local),
                Some(Output::Failed {
                    why: Failure::NoServers,
                    ..
                }) => None,
                other => panic!("{other:?}"),
            };
            assert_eq!(used, from);
        }
    }
}

// How a resolver is made.

#[test]
fn a_wrong_setting_is_named() {
    let build = |limits| Resolver::builder(limits, &[HERE]).build(Time::ZERO).err();
    for limits in [
        Limits {
            lookups: 0,
            ..LIMITS
        },
        Limits {
            servers: 0,
            ..LIMITS
        },
        Limits { work: 0, ..LIMITS },
        Limits {
            connections: 0,
            ..LIMITS
        },
    ] {
        assert_eq!(build(limits), Some(BuildError::Limits));
    }
    let most = Limits {
        lookups: 504,
        work: 128,
        ..LIMITS
    };
    assert_eq!(
        build(most),
        Some(BuildError::TooFewPorts {
            needed: 64_512,
            most: 64_511
        })
    );
    for address in [
        Address::V4([0; 4]),
        Address::V4([224, 0, 0, 1]),
        Address::V6([0; 16]),
        Address::v6(0xff02 << 112),
    ] {
        assert_eq!(
            Resolver::builder(LIMITS, &[HERE, address])
                .build(Time::ZERO)
                .err(),
            Some(BuildError::Address { address })
        );
    }
    let start = || Resolver::builder(LIMITS, &[HERE]);
    assert_eq!(
        start().udp_reply_bytes(511).build(Time::ZERO).err(),
        Some(BuildError::UdpReplyBytes {
            bytes: 511,
            least: 512
        })
    );
    assert_eq!(
        start().sends_per_server(0).build(Time::ZERO).err(),
        Some(BuildError::SendsPerServer)
    );
}

/// The bounds of RFC 1035 section 7.2. A part of a millisecond counts whole.
#[test]
fn a_span_out_of_bounds_is_refused() {
    let start = || Resolver::builder(LIMITS, &[HERE]);
    let ms = Duration::from_millis;
    let part = Duration::from_nanos(1);
    let spans = [
        (Span::RetryLeast, 2_000, 5_000),
        (Span::FirstRoundTrip, 5_000, 10_000),
        (Span::TcpWait, 1, LIMIT),
    ];
    for (span, least, most) in spans {
        let build = |wait| {
            let builder = match span {
                Span::RetryLeast => start().retry_least(wait),
                Span::FirstRoundTrip => start().first_round_trip(wait),
                Span::TcpWait => start().tcp_wait(wait),
            };
            builder.build(Time::ZERO).err()
        };
        let wrong = |milliseconds| {
            Some(BuildError::Span {
                span,
                milliseconds,
                least,
                most,
            })
        };
        assert_eq!(build(ms(least)), None);
        assert_eq!(build(ms(least - 1) + part), None);
        assert_eq!(build(ms(least - 1)), wrong(least - 1));
        assert_eq!(build(ms(most)), None);
        assert_eq!(build(ms(most) + part), wrong(most + 1));
        assert_eq!(build(Duration::MAX), wrong(u64::MAX));
    }
}

#[test]
fn a_refused_allocation_is_an_error() {
    let limits = Limits {
        servers: usize::MAX / LIMITS.lookups,
        ..LIMITS
    };
    assert_eq!(
        Resolver::builder(limits, &[HERE]).build(Time::ZERO).err(),
        Some(BuildError::Allocation)
    );
}

/// Tables of a program's own type.
struct Vectors;

impl Memory for Vectors {
    type Lookups = Vec<LookupRow>;
    type Servers = Vec<ServerRow>;
    type Attempts = Vec<Attempt>;
    type Connections = Vec<ConnectionRow>;
    type RoundTrips = Vec<RoundTrip>;
    type Addresses = Vec<Address>;
    type Ports = Vec<u16>;
}

/// Limits past the address space are an answer, not a panic and not a size
/// that was cut.
#[test]
fn limits_past_the_address_space_are_refused() {
    let servers = Limits {
        lookups: 2,
        servers: usize::MAX,
        ..LIMITS
    };
    let work = Limits {
        lookups: 2,
        work: usize::MAX,
        ..LIMITS
    };
    let ports = Limits {
        lookups: 1,
        work: usize::MAX,
        ..LIMITS
    };
    for limits in [servers, work, ports] {
        let start = || Resolver::builder(limits, &[HERE]).excluded_ports(&[2000]);
        let empty = Arenas::<Vectors> {
            lookups: vec![],
            servers: vec![],
            attempts: vec![],
            connections: vec![],
            round_trips: vec![],
            addresses: vec![],
            ports: vec![],
        };
        assert_eq!(start().layout(), Err(BuildError::Limits));
        assert_eq!(start().build(Time::ZERO).err(), Some(BuildError::Limits));
        assert_eq!(
            start().build_in(Time::ZERO, empty).err(),
            Some(BuildError::Limits)
        );
    }
}

/// Each part has to be as long as the layout says, no place less or more.
#[test]
fn a_table_of_another_length_is_named() {
    let start = || -> Builder<'_> { Resolver::builder(LIMITS, &[HERE]).excluded_ports(&[2000]) };
    let size = start().layout().expect("a layout");
    let tables = [
        (Table::Lookups, size.lookups),
        (Table::Servers, size.servers),
        (Table::Attempts, size.attempts),
        (Table::Connections, size.connections),
        (Table::RoundTrips, size.round_trips),
        (Table::Addresses, size.addresses),
        (Table::Ports, size.ports),
    ];
    let build = |changed: Option<Table>, length: usize| {
        let of = |table, needed| {
            if changed == Some(table) {
                length
            } else {
                needed
            }
        };
        let arenas = Arenas::<Vectors> {
            lookups: vec![LookupRow::EMPTY; of(Table::Lookups, size.lookups)],
            servers: vec![ServerRow::EMPTY; of(Table::Servers, size.servers)],
            attempts: vec![Attempt::EMPTY; of(Table::Attempts, size.attempts)],
            connections: vec![ConnectionRow::EMPTY; of(Table::Connections, size.connections)],
            round_trips: vec![RoundTrip::EMPTY; of(Table::RoundTrips, size.round_trips)],
            addresses: vec![HERE; of(Table::Addresses, size.addresses)],
            ports: vec![0; of(Table::Ports, size.ports)],
        };
        start().build_in(Time::ZERO, arenas).err()
    };
    assert_eq!(build(None, 0), None);
    for (table, needed) in tables {
        for length in [needed - 1, needed + 1] {
            assert_eq!(
                build(Some(table), length),
                Some(BuildError::TableLength {
                    table,
                    length,
                    needed
                })
            );
        }
    }
}

/// A program that steps exactly when `wake` says finds the work due.
#[test]
fn each_moment_wake_names_has_work() {
    let mut program = Program::with(LIMITS);
    let one = [server(address(53))];
    program.look_up(lookup(1, &one));
    program.query();
    loop {
        program.quiet();
        let at = program.resolver.wake().expect("a lookup waits");
        assert!(program.resolver.step(Time::from_micros(at.as_micros() - 1)));
        program.quiet();
        assert!(program.resolver.step(at));
        match program.give() {
            Some(Output::Failed { .. }) => break,
            Some(_) => {}
            None => panic!("nothing is due at {at:?}"),
        }
    }
}
