//! Kani proofs that the S7comm steps a peer drives allocate no more than
//! they charge, with every allocation counted
//! (verification/resources/kani/counting.rs). Compiled only under
//! `cargo kani -Z stubbing -Z c-ffi -Z mem-predicates -Z restrict-vtable`,
//! as a child module of src/stdlib/protocols/s7comm.rs, so each harness
//! calls the production functions.
//!
//! The steps, and what each charges:
//!
//! - `reassemble` (a data TPDU into the message): the first segment
//!   charges the message's room, its own length when it is the last and
//!   the message limit when more come; later segments are copied into it.
//! - `Transport::segments` (a message out in data TPDUs): the message's
//!   bytes and a TPKT and TPDU header for each segment.
//! - `Server::encode` (an answer): its encoded length.
//! - `write_read_answer` in the storage `Server::read` charges: the
//!   read's bound, [`read_answer_len`].
//!
//! The bounds, each an inequality:
//!
//! - **Within the charge**: the most bytes live at once, from the step's
//!   first allocation, is at most what the step charged to the budget,
//!   read from `Budget::used`.
//! - **Linear copying**: the bytes asked of the allocator are at most
//!   `per × input + fixed`, named in each harness: one byte a byte of
//!   input, and as fixed terms the room a step charges ahead (the message
//!   limit) and the headers a step adds (`DT_OVERHEAD` a segment, the
//!   answer's header).
//!
//! Every length is one of a few constants, one harness a shape, as the
//! README asks: CBMC does not finish symbolic allocation sizes.

use super::*;
use crate::counting::{counted_proof, measure, so_far};

/// The budget every harness charges.
const LIMIT: usize = 4096;
/// The message limit: the PDU length.
const PDU: usize = 240;

/// A data TPDU of `len` bytes, with EOT when `last`, into an empty
/// message, then a second of `len` bytes when the first was not the last.
fn reassembly(len: usize, last: bool) {
    let budget = Budget::new(LIMIT);
    let data = [0x5a_u8; 64];
    let (outcome, cost) = measure(|| {
        let mut message = None;
        let before = so_far();
        let first = reassemble(&mut message, &budget, &data[..len], last, PDU);
        let after = so_far();
        // The first segment asks for its room and nothing else.
        let room = if last { len } else { PDU };
        assert!(after.requested - before.requested <= len + if last { 0 } else { PDU });
        assert!(budget.used() >= room);
        let second = if last {
            None
        } else {
            let before = so_far();
            let s = reassemble(&mut message, &budget, &data[..len], true, PDU);
            // The second is copied into room already paid for.
            assert!(so_far().requested - before.requested == 0);
            Some(s)
        };
        (first, second, message)
    });
    assert!(cost.peak <= budget.used());
    std::mem::forget(outcome);
    std::mem::forget(budget);
}

counted_proof! {
    /// A message in one segment.
    #[kani::unwind(8)]
    fn a_last_segment_stays_within_its_charge() {
        reassembly(40, true);
    }
}

counted_proof! {
    /// A message in two segments.
    #[kani::unwind(8)]
    fn two_segments_stay_within_their_charge() {
        reassembly(40, false);
    }
}

/// `message` of `len` bytes out in TPDUs of `tpdu` bytes.
fn segmenting(len: usize, tpdu: usize) {
    let budget = Budget::new(LIMIT);
    let message = [7_u8; 300];
    let count = len.div_ceil(tpdu - 3).max(1);
    let (out, cost) = measure(|| Transport::segments(&budget, &message[..len], tpdu));
    let out = out.expect("the budget has room");
    assert_eq!(out.len(), len + count * DT_OVERHEAD);
    assert!(cost.peak <= budget.used());
    assert!(cost.requested <= len + count * DT_OVERHEAD);
    std::mem::forget(out);
    std::mem::forget(budget);
}

counted_proof! {
    /// A message in one segment.
    #[kani::unwind(8)]
    fn one_segment_out_stays_within_its_charge() {
        segmenting(100, 128);
    }
}

counted_proof! {
    /// A message in three segments.
    #[kani::unwind(8)]
    fn three_segments_out_stay_within_their_charge() {
        segmenting(300, 128);
    }
}

/// A PLC that answers every item with zeros.
struct Zeros;

impl Plc for Zeros {
    fn read(&mut self, _item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
        out.fill(0);
        Ok(())
    }
    fn write(&mut self, _item: &Item, _data: &[u8]) -> Result<(), ReturnCode> {
        Ok(())
    }
}

counted_proof! {
    /// An upload part's answer: what `Server::encode` charges is what it
    /// allocates, and it copies the part once.
    #[kani::unwind(8)]
    fn an_answer_stays_within_its_charge() {
        let budget = Budget::new(LIMIT);
        let bytes = [3_u8; 64];
        let pdu = Pdu {
            rosctr: Rosctr::AckData,
            reference: 1,
            error: ErrorCode::NONE,
            body: BlockPart { function: function::UPLOAD, more: true, bytes: &bytes },
        };
        let (out, cost) = measure(|| Server::<Zeros>::encode(&budget, &pdu));
        let out = out.expect("the budget has room").expect("the answer fits its room");
        assert!(cost.peak <= budget.used());
        assert!(cost.requested <= bytes.len() + ACK_HEADER_LEN + 2 + PART_HEADER);
        std::mem::forget(out);
        std::mem::forget(budget);
    }
}

/// The parameters of a read of three items of five bytes.
fn three_items() -> Vec<u8> {
    let items = [Item::bytes(Area::Flags, 0, 5); 3];
    let mut param = Vec::with_capacity(2 + 3 * ITEM_LEN);
    ReadRequest(&items).write_param(&mut param);
    param
}

counted_proof! {
    /// A read's answer, written in the storage `Server::read` charges for
    /// it: never more than the bound it charged.
    #[kani::unwind(8)]
    fn a_read_answer_stays_within_its_charge() {
        let budget = Budget::new(LIMIT);
        let param = three_items();
        let Ok(Job::Read(items)) = Job::parse(&param, &[]) else {
            panic!("a written read job reads");
        };
        let bound = read_answer_len(items);
        let (out, cost) = measure(|| {
            let mut out = ChargedBytes::with_capacity(&budget, bound).expect("room");
            let filled = out.fill(|v| {
                write_read_answer(v, 1, items, &mut Zeros);
                Ok::<(), Infallible>(())
            });
            assert!(filled.is_ok());
            out
        });
        assert!(cost.peak <= budget.used());
        assert!(cost.requested <= bound);
        std::mem::forget(out);
        std::mem::forget(budget);
    }
}

counted_proof! {
    /// Control: the same answer written into storage of its own first and
    /// copied into charged storage after, as a server that charges once it
    /// knows the length would: the copy is live beside the charged bytes,
    /// past the charge.
    #[kani::should_panic]
    #[kani::unwind(8)]
    fn control_an_answer_written_before_its_charge() {
        let budget = Budget::new(LIMIT);
        let param = three_items();
        let Ok(Job::Read(items)) = Job::parse(&param, &[]) else {
            panic!("a written read job reads");
        };
        let bound = read_answer_len(items);
        let (out, cost) = measure(|| {
            let mut first = Vec::with_capacity(bound);
            write_read_answer(&mut first, 1, items, &mut Zeros);
            let charged = ChargedBytes::copy_of(&budget, &first).expect("room");
            drop(first);
            charged
        });
        assert!(cost.peak <= budget.used());
        std::mem::forget(out);
        std::mem::forget(budget);
    }
}
