//! The transfers of Linux's mptcp_connect.sh (a file sent over several
//! subflows with reordering between them, with and without checksums) and
//! the corruption case of mptcp_join.sh fail_tests, at the level this engine
//! covers: every segment's TCP header and DSS option go through the codecs,
//! the subflow projection, the DSN lift, the mapping fit, immutability and
//! the checksum. The sender side is written here from RFC 8684 §3.3 with its
//! own checksum (RFC 1071); only the receiver uses the engine. The stream
//! the receiver rebuilds from the engine's answers must be the one sent.

use crate::support;

use std::collections::VecDeque;

use fictionet_engine_mptcp::dss::{
    CheckedMapping, Declaration, SegmentRange, check_mapping, resolve_checked,
};
use fictionet_engine_mptcp::subflow::{Frame, project};
use fictionet_proto_mptcp::mptcp::{Dss, Mapping, MptcpOption, Sequence};
use fictionet_proto_tcp::tcp::flags;
use support::{Rng, emit, parse, rfc_checksum, tcp_header, tcp_header_bytes};

/// One TCP segment on a subflow.
struct Segment {
    header: [u8; 20],
    dss: Option<Vec<u8>>,
    payload: Vec<u8>,
}

/// The sender's view of one subflow.
struct Sending {
    /// The receiver's initial receive sequence number for this subflow.
    irs: u64,
    /// The next relative subflow sequence number (the SYN is 0).
    next_ssn: u64,
    queue: VecDeque<Segment>,
}

struct Run {
    idsn: u64,
    checksums: bool,
    stream: Vec<u8>,
    subflows: Vec<Sending>,
    /// Data offsets (from the IDSN) of mappings whose bytes were corrupted.
    corrupted: Vec<u128>,
    /// Data offset of the DATA_FIN.
    fin: u128,
}

fn sequence(rng: &mut Rng, wire: u64) -> Sequence {
    if rng.flip() {
        Sequence::Long(wire)
    } else {
        Sequence::Short(wire as u32)
    }
}

impl Run {
    fn new(rng: &mut Rng, checksums: bool, len: usize, paths: usize) -> Self {
        // A third of the runs start just below a 32-bit DSN wrap, so short
        // DSNs wrap during the transfer (§3.3.1).
        let idsn = if rng.below(3) == 0 {
            (rng.next() & !0xffff_ffff) | (0xffff_ffff - rng.below(1 << 16))
        } else {
            rng.next()
        };
        let subflows = (0..paths)
            .map(|_| Sending {
                irs: rng.below(1 << 40),
                next_ssn: 1,
                queue: VecDeque::new(),
            })
            .collect();
        Self {
            idsn,
            checksums,
            stream: rng.bytes(len),
            subflows,
            corrupted: Vec::new(),
            fin: len as u128 + 1,
        }
    }

    /// Sends data offsets `first..first + len` (offset 1 is the first data
    /// octet, §3.3.1) as one mapping on `path`, split into segments, with
    /// the DSS on the first segment and on some of the others. `fin` adds
    /// the DATA_FIN octet to the mapping (§3.3.3).
    fn send(&mut self, rng: &mut Rng, path: usize, first: usize, len: usize, fin: bool) {
        let data = self.stream[first - 1..first - 1 + len].to_vec();
        let ssn = self.subflows[path].next_ssn;
        let dsn = self.idsn.wrapping_add(first as u64);
        let dll = (len + usize::from(fin)) as u16;
        let checksum = self
            .checksums
            .then(|| rfc_checksum(dsn, ssn as u32, dll, &data));
        let mapping = Mapping {
            data_sequence_number: sequence(rng, dsn),
            subflow_sequence_number: ssn as u32,
            data_level_length: dll,
            checksum,
        };
        let option = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: Some(mapping),
            data_fin: fin,
        });
        let wire = emit(&option, &[]).unwrap();
        let mut at = 0;
        while at < len {
            let size = (rng.range(1, 1460) as usize).min(len - at);
            let sub = &mut self.subflows[path];
            let seq = sub.irs + sub.next_ssn;
            sub.queue.push_back(Segment {
                header: tcp_header_bytes(seq as u32, 1, flags::ACK, 1024),
                dss: (at == 0 || rng.below(3) == 0).then(|| wire.clone()),
                payload: data[at..at + size].to_vec(),
            });
            sub.next_ssn += size as u64;
            at += size;
        }
    }

    /// A DATA_FIN on a segment of its own (§3.3.3): SSN 0, Data-Level
    /// Length 1, the checksum over the pseudo-header alone.
    fn send_standalone_fin(&mut self, rng: &mut Rng, path: usize) {
        let dsn = self.idsn.wrapping_add(self.fin as u64);
        let option = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: Some(Mapping {
                data_sequence_number: sequence(rng, dsn),
                subflow_sequence_number: 0,
                data_level_length: 1,
                checksum: self.checksums.then(|| rfc_checksum(dsn, 0, 1, &[])),
            }),
            data_fin: true,
        });
        let sub = &mut self.subflows[path];
        let seq = sub.irs + sub.next_ssn;
        sub.queue.push_back(Segment {
            header: tcp_header_bytes(seq as u32, 1, flags::ACK, 1024),
            dss: Some(emit(&option, &[]).unwrap()),
            payload: Vec::new(),
        });
    }

    /// The whole stream as mappings over random subflows, some data sent
    /// again on another subflow (reinjection, §3.3.6), and the DATA_FIN on
    /// the last mapping or on its own segment.
    fn send_all(&mut self, rng: &mut Rng) {
        let paths = self.subflows.len();
        let total = self.stream.len();
        let standalone = rng.flip();
        let mut first = 1;
        while first <= total {
            let len = (rng.range(1, 4000) as usize).min(total + 1 - first);
            let last = first + len > total;
            let path = rng.below(paths as u64) as usize;
            self.send(rng, path, first, len, last && !standalone);
            if paths > 1 && rng.below(10) == 0 {
                let other = (path + 1 + rng.below(paths as u64 - 1) as usize) % paths;
                self.send(rng, other, first, len, last && !standalone);
            }
            first += len;
        }
        if standalone {
            let path = rng.below(paths as u64) as usize;
            self.send_standalone_fin(rng, path);
        }
    }

    /// Inverts one payload octet of the segment at `index` on `path`, as
    /// the tc pedit action of fail_tests does, and records which mapping
    /// that octet belongs to.
    fn corrupt(&mut self, rng: &mut Rng, path: usize) {
        let queue = &mut self.subflows[path].queue;
        let candidates: Vec<usize> = (0..queue.len())
            .filter(|&i| !queue[i].payload.is_empty())
            .collect();
        let index = candidates[rng.below(candidates.len() as u64) as usize];
        let at = rng.below(queue[index].payload.len() as u64) as usize;
        queue[index].payload[at] ^= 0xff;
        // The mapping is the last DSS at or before this segment.
        let wire = (0..=index)
            .rev()
            .find_map(|i| queue[i].dss.clone())
            .unwrap();
        let Ok(MptcpOption::Dss(Dss {
            mapping: Some(mapping),
            ..
        })) = parse(&wire)
        else {
            unreachable!()
        };
        let offset = resolve_checked(self.idsn, 0, mapping.data_sequence_number).unwrap();
        self.corrupted.push(offset);
    }
}

/// The receiver's view of one subflow.
#[derive(Default)]
struct Receiving {
    /// Next expected relative subflow sequence number.
    next_ssn: u64,
    declared: Vec<Declaration>,
    /// The mapping being filled, its decoded form and the reference it was
    /// lifted against, and its covered data so far.
    current: Option<(Declaration, Mapping, u64, Vec<u8>)>,
}

/// What the receiver ends with.
struct Received {
    stream: Vec<Option<u8>>,
    failed: Vec<u128>,
    fin: Option<u128>,
}

fn data_len(declaration: &Declaration) -> u128 {
    u128::from(declaration.data_level_length) - u128::from(declaration.data_fin)
}

fn receive(run: &mut Run, rng: &mut Rng) -> Received {
    let mut subflows: Vec<Receiving> = (0..run.subflows.len())
        .map(|_| Receiving {
            next_ssn: 1,
            ..Receiving::default()
        })
        .collect();
    let mut out = Received {
        stream: vec![None; run.stream.len() + 2],
        failed: Vec::new(),
        fin: None,
    };
    // The contiguous data the receiver holds: its Data ACK point.
    let mut data_next = 1u64;
    loop {
        let ready: Vec<usize> = (0..run.subflows.len())
            .filter(|&p| !run.subflows[p].queue.is_empty())
            .collect();
        if ready.is_empty() {
            break;
        }
        // Subflows interleave at random; each one is in order (TCP).
        let path = ready[rng.below(ready.len() as u64) as usize];
        let segment = run.subflows[path].queue.pop_front().unwrap();
        let sub = &mut subflows[path];
        let irs = run.subflows[path].irs;
        let frame = Frame {
            irs,
            iss: 0,
            receive_next: irs + sub.next_ssn,
            send_next: 1,
            send_scale: 0,
        };
        let coordinates = project(&frame, &tcp_header(&segment.header));
        let first_ssn = coordinates.seq;
        assert_eq!(first_ssn, u128::from(sub.next_ssn));
        let range = SegmentRange {
            first_ssn,
            len_bytes: segment.payload.len(),
        };
        if let Some(wire) = &segment.dss {
            let Ok(MptcpOption::Dss(Dss {
                mapping: Some(mapping),
                data_fin,
                ..
            })) = parse(wire)
            else {
                panic!("DSS does not decode: {wire:02x?}");
            };
            let dsn = resolve_checked(run.idsn, data_next, mapping.data_sequence_number)
                .expect("a DSN after the IDSN");
            let declaration = Declaration {
                dsn,
                ssn: u128::from(mapping.subflow_sequence_number),
                path: path as u64,
                data_level_length: mapping.data_level_length,
                checksum: mapping.checksum,
                data_fin,
                wide: matches!(mapping.data_sequence_number, Sequence::Long(_)),
            };
            assert!(
                declaration.fits_segment(range, mapping.subflow_sequence_number),
                "mapping {dsn}@{} does not fit segment {first_ssn}+{}",
                declaration.ssn,
                range.len_bytes
            );
            for earlier in &sub.declared {
                assert!(declaration.compatible(earlier));
            }
            sub.declared.push(declaration);
            if segment.payload.is_empty() {
                // The standalone DATA_FIN: its checksum covers only the
                // pseudo-header.
                assert!(matches!(
                    check_mapping(run.idsn, data_next, &mapping, &[], run.checksums),
                    CheckedMapping::Valid(at) if at == dsn
                ));
                out.fin = Some(dsn);
                continue;
            }
            let repeated = sub
                .current
                .as_ref()
                .is_some_and(|(d, ..)| d.ssn == declaration.ssn && d.dsn == declaration.dsn);
            if !repeated {
                assert!(
                    sub.current.is_none(),
                    "a new mapping before the last was filled"
                );
                sub.current = Some((declaration, mapping, data_next, Vec::new()));
            }
        }
        let (declaration, mapping, reference, covered) =
            sub.current.as_mut().expect("data with no mapping");
        for (i, &byte) in segment.payload.iter().enumerate() {
            let ssn = first_ssn + i as u128;
            assert!(ssn >= declaration.ssn && ssn - declaration.ssn < data_len(declaration));
            let offset = (declaration.dsn + (ssn - declaration.ssn)) as usize;
            // Reinjected data must agree with what was already received,
            // unless one of the copies was corrupted.
            match out.stream[offset] {
                Some(had) if run.corrupted.is_empty() => assert_eq!(had, byte),
                Some(_) => {}
                None => out.stream[offset] = Some(byte),
            }
            covered.push(byte);
        }
        sub.next_ssn += segment.payload.len() as u64;
        if covered.len() as u128 == data_len(declaration) {
            match check_mapping(run.idsn, *reference, mapping, covered, run.checksums) {
                CheckedMapping::Valid(at) => assert_eq!(at, declaration.dsn),
                CheckedMapping::ChecksumInvalid => out.failed.push(declaration.dsn),
                _ => panic!("mapping at {} refused", declaration.dsn),
            }
            if declaration.data_fin {
                out.fin = Some(declaration.dsn + data_len(declaration));
            }
            sub.current = None;
        }
        while out
            .stream
            .get(data_next as usize)
            .is_some_and(Option::is_some)
        {
            data_next += 1;
        }
    }
    for sub in &subflows {
        assert!(sub.current.is_none(), "a mapping was left unfilled");
    }
    out
}

/// mptcp_connect.sh: transfers of up to a few hundred kilobytes over one to
/// four subflows, reordered between subflows, with checksums on and off.
/// Every byte arrives at its data sequence number and the DATA_FIN at the
/// end of the stream.
#[test]
fn transfers_rebuild_the_stream() {
    let mut rng = Rng::new(0x6d70_7463);
    for round in 0..300 {
        let checksums = round % 2 == 0;
        let paths = 1 + (round % 4);
        let len = rng.range(1, 300_000) as usize;
        let mut run = Run::new(&mut rng, checksums, len, paths);
        run.send_all(&mut rng);
        let received = receive(&mut run, &mut rng);
        assert!(received.failed.is_empty(), "round {round}");
        for offset in 1..=len {
            assert_eq!(
                received.stream[offset],
                Some(run.stream[offset - 1]),
                "round {round}"
            );
        }
        assert_eq!(received.fin, Some(run.fin), "round {round}");
    }
}

/// mptcp_join.sh fail_tests ("Infinite map", "MP_FAIL MP_RST"): a middlebox
/// inverts payload octets. With checksums negotiated, exactly the mappings
/// that carried a corrupted octet fail their checksum (§3.3.1), which is
/// what starts the MP_FAIL exchange of §3.7.
#[test]
fn corrupted_mappings_and_only_those_fail() {
    let mut rng = Rng::new(0x6661_696c);
    for round in 0..200 {
        let paths = 1 + (round % 2);
        let len = rng.range(2000, 100_000) as usize;
        let mut run = Run::new(&mut rng, true, len, paths);
        run.send_all(&mut rng);
        let path = rng.below(paths as u64) as usize;
        if run.subflows[path]
            .queue
            .iter()
            .all(|s| s.payload.is_empty())
        {
            continue;
        }
        run.corrupt(&mut rng, path);
        let mut received = receive(&mut run, &mut rng);
        // The lift in `corrupt` used reference zero; the stream is far
        // shorter than half a DSN cycle, so the offsets agree.
        received.failed.sort_unstable();
        received.failed.dedup();
        assert_eq!(received.failed, run.corrupted, "round {round}");
    }
}
