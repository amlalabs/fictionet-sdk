//! (b) One `Each` whose make function looks at the key and gives one kind
//! of machine for odd keys and another for even keys. And an `Either`
//! that chooses later, by a fact.

use fictionet_core::{
    Arm, Backing, By, Cx, Driver, Each, Either, Heap, In, Input, Machine, Mem, Never, Next, Out,
    Output, Over, Path, Rise, frames, messages,
};

use crate::machines::{Carry, Echo, Mirror, Sniff};
use crate::stack::{Framer, Note, Reply};
use crate::{T0, byte, of_key, run};

/// A framed echo: it answers whole length-prefixed messages.
type Framed = Over<Reply, Over<Framer, Carry>>;

/// What the author writes: a framed echo for odd keys, a plain echo for
/// even keys.
fn by_parity(key: &u8, _cx: &Cx) -> Option<Either<Framed, Echo>> {
    Some(if key % 2 == 1 {
        Either::A(Over::new(
            Reply::default(),
            Over::new(Framer::default(), Carry::tagged(*key)),
        ))
    } else {
        Either::B(Echo::default())
    })
}

/// The length-prefixed messages in a run of bytes, and what is left over.
fn messages(mut stream: &[u8]) -> (Vec<Vec<u8>>, &[u8]) {
    let mut out = Vec::new();
    while let [high, low, rest @ ..] = stream {
        let length = usize::from(u16::from_be_bytes([*high, *low]));
        if rest.len() < length {
            break;
        }
        out.push(rest[..length].to_vec());
        stream = &rest[length..];
    }
    (out, stream)
}

fn stream_of(frames: &[Vec<u8>]) -> Vec<u8> {
    frames
        .iter()
        .flat_map(|frame| frame[1..].to_vec())
        .collect()
}

/// Both arms work side by side. The odd key answers each whole message
/// once and says nothing for half a message. The even key sends every
/// frame straight back, half a message or not.
#[test]
fn odd_keys_are_framed_and_even_keys_are_plain() {
    let mut driver = Driver::new(
        Each::new(By {
            route: byte(0),
            make: by_parity,
        }),
        Mem::heap(1 << 16),
    );
    let first: &[u8] = b"a first message";
    let second: &[u8] = b"and a second, longer than one frame's piece of it";
    let mut stream = Vec::new();
    for message in [first, second] {
        stream.extend((message.len() as u16).to_be_bytes());
        stream.extend(message);
    }
    let cut = stream.len() - 3;
    let (head, tail) = stream.split_at(cut);
    let pieces: Vec<&[u8]> = head.chunks(7).collect();

    let mut odd = Vec::new();
    let mut even = Vec::new();
    for piece in &pieces {
        let frames = [[&[5][..], piece].concat(), [&[6][..], piece].concat()];
        let back = run(&mut driver, T0, &frames);
        odd.extend(of_key(&back, 5));
        even.extend(of_key(&back, 6));
        assert_eq!(of_key(&back, 6), [frames[1].clone()]);
    }
    let (whole, rest) = (
        messages(&stream_of(&odd)).0,
        messages(&stream_of(&odd)).1.to_vec(),
    );
    assert_eq!(
        whole,
        [first.to_vec()],
        "the second message is not whole yet"
    );
    assert!(rest.is_empty(), "a framed echo sends no part of a message");

    let back = run(&mut driver, T0, &[[&[5][..], tail].concat()]);
    odd.extend(of_key(&back, 5));
    assert_eq!(
        messages(&stream_of(&odd)).0,
        [first.to_vec(), second.to_vec()]
    );
    assert_eq!(stream_of(&even), head);
    assert!(matches!(driver.root.get(&5), Some(Either::A(_))));
    assert!(matches!(driver.root.get(&6), Some(Either::B(_))));
}

/// The world of the next test: a mirror for streams that start with `#`,
/// a framed echo for the rest, chosen by the first byte.
type Sniffed<C> = Over<Either<Mirror, Over<Reply, Framer>, C>, Over<Sniff, Carry>>;

fn by_first_byte(note: &Note) -> Option<Arm> {
    match note {
        Note::First(b'#') => Some(Arm::A),
        Note::First(_) => Some(Arm::B),
    }
}

/// The choice function, as a type that can be named.
type Choice = fn(&Note) -> Option<Arm>;

fn sniffed() -> Driver<Sniffed<Choice>, Heap> {
    let either = Either::open(
        Mirror::default(),
        Over::new(Reply::default(), Framer::default()),
        by_first_byte as Choice,
    );
    let root = Over::new(either, Over::new(Sniff::default(), Carry::default()));
    Driver::new(root, Mem::heap(1 << 16))
}

/// An `Either` that has not chosen takes nothing, and nothing is lost for
/// it: the bytes wait in the machine below, the fact chooses, and the
/// chosen machine is lent every byte from the first.
#[test]
fn a_fact_chooses_and_no_byte_is_replayed_or_lost() {
    let mut mirror = sniffed();
    assert!(matches!(mirror.root.upper, Either::Open(_)));
    let sent: &[u8] = b"#every byte of this, the first one too";
    let back = run(&mut mirror, T0, &[sent[..9].to_vec(), sent[9..].to_vec()]);
    assert!(matches!(mirror.root.upper, Either::A(_)));
    assert_eq!(back.concat(), sent);

    let mut framed = sniffed();
    let message: &[u8] = b"one whole message";
    let mut stream = (message.len() as u16).to_be_bytes().to_vec();
    stream.extend(message);
    let back = run(
        &mut framed,
        T0,
        &[stream[..4].to_vec(), stream[4..].to_vec()],
    );
    assert!(matches!(framed.root.upper, Either::B(_)));
    assert_eq!(messages(&back.concat()).0, [message.to_vec()]);
}

/// A machine that remembers how it was started.
#[derive(Default)]
struct Started {
    steps: u32,
    first_was_the_time: bool,
    facts: Vec<Note>,
}

impl Machine for Started {
    type FromBelow = frames::Up<Note>;
    type ToBelow = frames::Down;
    type FromAbove = messages::Down<Never>;
    type ToAbove = messages::Up<Never, Note>;
    type LowerKey = Never;
    type UpperKey = Never;
    type Fact = Note;

    fn step<B: Backing>(&mut self, _mem: &mut Mem<B>, _cx: &mut Cx, input: In<Self>) -> Out<Self> {
        if self.steps == 0 {
            self.first_was_the_time = matches!(input, Input::Time);
        }
        self.steps += 1;
        if let Input::Below(Rise::Fact(note)) = input {
            self.facts.push(note);
        }
        Output::of(Next::IDLE)
    }
}

/// Until a fact chooses, an `Either` says it takes nothing, gives nothing
/// and wants no time, whatever it is stepped with. The machine the fact
/// chooses is started with the time, then hears the fact that chose it,
/// and has heard nothing else. The other machine is gone.
#[test]
fn the_chosen_machine_starts_with_the_time_and_then_hears_the_fact() {
    for (first, arm) in [(b'#', Arm::A), (b'x', Arm::B)] {
        let mut mem = Mem::heap(1 << 12);
        let mut cx = Cx {
            now: T0,
            account: mem.root(),
            path: Path::new(),
            to: Path::new(),
            work: u32::MAX,
            turn: 1,
        };
        let mut either = Either::open(
            Started::default(),
            Started::default(),
            by_first_byte as Choice,
        );
        for input in [Input::Time, Input::Retry, Input::PullDown(None)] {
            let out = either.step(&mut mem, &mut cx, input);
            assert!(out.next == Next::IDLE, "it takes nothing before it chooses");
            assert!(matches!(either, Either::Open(_)));
        }
        let note = Note::First(first);
        either.step(&mut mem, &mut cx, Input::Below(Rise::Fact(note)));
        let chosen = match (&either, arm) {
            (Either::A(chosen), Arm::A) | (Either::B(chosen), Arm::B) => chosen,
            _ => panic!("the choice function was not followed"),
        };
        assert!(chosen.first_was_the_time);
        assert_eq!(
            chosen.steps, 2,
            "the time, then the fact, and nothing before"
        );
        assert_eq!(chosen.facts, [note]);
    }
}
