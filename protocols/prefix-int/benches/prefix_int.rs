//! Thread CPU time for RFC integers, fragmented delivery, padded integers,
//! refusals with a large unread suffix, and streams of small integers.
//! Run with `CARGO_PROFILE_BENCH_LTO=fat CARGO_PROFILE_BENCH_CODEGEN_UNITS=1
//! cargo bench -p fictionet-proto-prefix-int --bench prefix_int`.

use fictionet_codec::{Emit, Parse};
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_prefix_int::prefix_int::{Error, Integer, MAX_BYTES, PutInteger};
use std::hint::black_box;

fn cpu_ns() -> u64 {
    let time = rustix::time::clock_gettime(rustix::time::ClockId::ThreadCPUTime);
    time.tv_sec as u64 * 1_000_000_000 + time.tv_nsec as u64
}

fn measure<T>(label: &str, bytes: usize, work: usize, units: usize, mut call: impl FnMut() -> T) {
    let iterations = (4_000_000 / (work + 1)).clamp(8, 250_000);
    for _ in 0..8 {
        black_box(call());
    }
    let mut samples = [0; 5];
    for sample in &mut samples {
        let start = cpu_ns();
        for _ in 0..iterations {
            black_box(call());
        }
        *sample = cpu_ns() - start;
    }
    samples.sort_unstable();
    println!(
        "{label}: {bytes} bytes, {iterations} calls/sample, {:.2} CPU ns/integer",
        samples[2] as f64 / (iterations * units) as f64,
    );
}

type Read = (Option<Result<u64, Error>>, usize, Result<(), Error>);

fn read(prefix: u8, max_value: u64, limit: usize, wire: &[u8], chunk: usize) -> Read {
    let mut parser = Integer::with_limits(prefix, max_value, limit);
    let mut used = 0;
    for part in wire.chunks(chunk) {
        let mut input = Piece::new(part);
        parser.step(Time(0), &mut input);
        used += part.len() - input.len();
        if let Some(value) = parser.next() {
            return (Some(value.map(|fed| fed.found())), used, parser.end());
        }
    }
    (None, used, parser.end())
}

fn write(prefix: u8, value: u64, chunk: usize, out: &mut [u8; MAX_BYTES]) -> usize {
    let mut encoder = PutInteger::new(prefix, 0, value).expect("valid flags");
    let mut used = 0;
    loop {
        let end = (used + chunk).min(out.len());
        let (n, done) = encoder.emit(&mut out[used..end]);
        used += n;
        if done {
            return used;
        }
        assert_ne!(n, 0, "encoder stalled with room");
    }
}

fn valid(name: &str, prefix: u8, value: u64) {
    let mut wire = [0; MAX_BYTES];
    let size = write(prefix, value, MAX_BYTES, &mut wire);
    assert_eq!(size, PutInteger::size(prefix, value));
    for chunk in [1, MAX_BYTES] {
        assert_eq!(
            read(prefix, u64::MAX, MAX_BYTES, &wire[..size], chunk),
            (Some(Ok(value)), size, Ok(())),
        );
        let mut emitted = [0; MAX_BYTES];
        assert_eq!(write(prefix, value, chunk, &mut emitted), size);
        assert_eq!(&emitted[..size], &wire[..size]);
        measure(&format!("{name} read chunk {chunk}"), size, size, 1, || {
            read(prefix, u64::MAX, MAX_BYTES, black_box(&wire[..size]), chunk)
        });
        measure(&format!("{name} write room {chunk}"), size, size, 1, || {
            write(prefix, black_box(value), chunk, black_box(&mut emitted))
        });
    }
    measure(&format!("{name} encoded size"), size, size, 1, || {
        PutInteger::size(prefix, black_box(value))
    });
}

fn unusual(name: &str, wire: &[u8], max_value: u64, limit: usize, expected: Read) {
    for chunk in [1, wire.len().max(1)] {
        assert_eq!(read(5, max_value, limit, wire, chunk), expected);
        measure(
            &format!("{name} chunk {chunk}"),
            wire.len(),
            expected.1,
            1,
            || read(5, max_value, limit, black_box(wire), chunk),
        );
    }
}

fn many(wire: &[u8], chunk: usize) -> (usize, u64) {
    let mut parser = Integer::new(5);
    let mut count = 0;
    let mut sum = 0;
    for part in wire.chunks(chunk) {
        let mut input = Piece::new(part);
        while !input.is_empty() {
            parser.step(Time(0), &mut input);
            let value = parser
                .next()
                .expect("complete integer")
                .expect("valid value");
            count += 1;
            sum += value.found();
            parser.reset();
        }
    }
    (count, sum)
}

fn main() {
    valid("zero prefix 5", 5, 0);
    valid("RFC ten prefix 5", 5, 10);
    valid("prefix boundary", 5, 31);
    valid("RFC 1337 prefix 5", 5, 1337);
    valid("RFC 42 prefix 8", 8, 42);
    valid("HPACK index prefix 7", 7, 257);
    valid("QPACK prefix 1", 1, 1 << 20);
    valid("maximum value prefix 5", 5, u64::MAX);
    valid("maximum value prefix 8", 8, u64::MAX);

    unusual("empty", &[], u64::MAX, MAX_BYTES, (None, 0, Ok(())));
    unusual(
        "truncated",
        &[31, 128],
        u64::MAX,
        MAX_BYTES,
        (None, 2, Err(Error::Cut)),
    );
    unusual(
        "value refusal",
        &[31, 255, 0],
        31,
        MAX_BYTES,
        (Some(Err(Error::Overflow)), 2, Ok(())),
    );
    unusual(
        "overflow",
        &[255; 32],
        u64::MAX,
        MAX_BYTES,
        (Some(Err(Error::Overflow)), 11, Ok(())),
    );

    let mut padding = vec![128; 1 << 20];
    padding[0] = 31;
    *padding.last_mut().expect("nonempty padding") = 0;
    unusual(
        "long legal zero padding",
        &padding,
        u64::MAX,
        padding.len(),
        (Some(Ok(31)), padding.len(), Ok(())),
    );
    unusual(
        "octet refusal with huge suffix",
        &padding,
        u64::MAX,
        8,
        (Some(Err(Error::Overflow)), 8, Ok(())),
    );
    unusual(
        "octet refusal without suffix",
        &padding[..8],
        u64::MAX,
        8,
        (Some(Err(Error::Overflow)), 8, Ok(())),
    );

    let mut trailing = vec![255; 1 << 20];
    trailing[0] = 10;
    unusual(
        "small value with huge suffix",
        &trailing,
        u64::MAX,
        MAX_BYTES,
        (Some(Ok(10)), 1, Ok(())),
    );

    let small: Vec<u8> = (0..30).cycle().take(8192).collect();
    let sum: u64 = small.iter().map(|&b| u64::from(b)).sum();
    for chunk in [1, small.len()] {
        assert_eq!(many(&small, chunk), (small.len(), sum));
        measure(
            &format!("many small chunk {chunk}"),
            small.len(),
            small.len(),
            small.len(),
            || many(black_box(&small), chunk),
        );
    }
}
