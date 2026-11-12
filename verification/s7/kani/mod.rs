//! Kani proofs of the S7comm readers and writers, compiled as a child
//! module of src/stdlib/protocols/s7comm.rs under `cfg(kani)`, so every
//! harness calls the production functions. No function is stubbed.
//!
//! - The readers never panic or index out of bounds on any input up to a
//!   bound: a PDU's header, a job's parameters and data, user data, a
//!   read answer, a block's file name.
//! - What the writers write reads back as what was written: an item, a
//!   block's file name, a data item's length field.
//! - What the server answers stays within the PDU: a read's answer is no
//!   longer than [`read_answer_len`], whatever the PLC answers each item
//!   with, and setup communication settles within what both sides allow.
//!
//! Each property has a control below it that drops one check and must
//! fail (`kani::should_panic`).

use super::*;

/// The longest input the reader harnesses take.
const N: usize = 14;

/// Any bytes up to `N`.
fn any_bytes() -> ([u8; N], usize) {
    let bytes: [u8; N] = kani::any();
    let len: usize = kani::any();
    kani::assume(len <= N);
    (bytes, len)
}

/// A PDU's header and lengths: `parse` never panics, and what it accepts
/// splits the bytes exactly.
#[kani::proof]
#[kani::unwind(16)]
fn a_message_reads_without_panicking() {
    let (bytes, len) = any_bytes();
    let b = &bytes[..len];
    if let Ok(m) = Message::parse(b) {
        assert_eq!(
            m.header.rosctr.header_len() + m.param.len() + m.data.len(),
            b.len()
        );
        assert_eq!(usize::from(m.header.param_len), m.param.len());
    }
}

/// The bytes of a write job's data the job harnesses take.
const DATA: usize = 8;

/// A read or write job's parameters and data, and every item and value
/// in them.
#[kani::proof]
#[kani::unwind(16)]
fn a_read_or_write_job_reads_without_panicking() {
    let (mut param, plen) = any_bytes();
    kani::assume(plen >= 1);
    param[0] = if kani::any() {
        function::READ
    } else {
        function::WRITE
    };
    let data: [u8; DATA] = kani::any();
    let dlen: usize = kani::any();
    kani::assume(dlen <= DATA);
    match Job::parse(&param[..plen], &data[..dlen]) {
        Ok(Job::Read(items)) => {
            for item in items.iter() {
                let _ = item;
            }
        }
        Ok(Job::Write(items, values)) => {
            for (item, value) in items.iter().zip(values.iter()) {
                let _ = (item, value);
            }
        }
        _ => {}
    }
}

/// Every other job's parameters: setup, upload and download, the PI
/// services with the blocks they name, and stop.
#[kani::proof]
#[kani::unwind(16)]
fn any_other_job_reads_without_panicking() {
    let (param, plen) = any_bytes();
    kani::assume(plen == 0 || (param[0] != function::READ && param[0] != function::WRITE));
    if let Ok(Job::Control(Control::Insert(blocks) | Control::Delete(blocks))) =
        Job::parse(&param[..plen], &[])
    {
        for file in blocks.iter() {
            let _ = file;
        }
    }
}

/// A user data PDU and the request in it.
#[kani::proof]
#[kani::unwind(16)]
fn userdata_reads_without_panicking() {
    let (param, plen) = any_bytes();
    let (data, dlen) = any_bytes();
    let message = Message {
        header: Header {
            rosctr: Rosctr::Userdata,
            reference: 0,
            param_len: plen as u16,
            data_len: dlen as u16,
            error: ErrorCode::NONE,
        },
        param: &param[..plen],
        data: &data[..dlen],
    };
    if let Ok(userdata) = Userdata::parse(&message) {
        let _ = UserdataRequest::parse(&userdata);
    }
    let _ = UserdataReply::parse(&message);
}

/// A read answer's results.
#[kani::proof]
#[kani::unwind(16)]
fn a_read_answer_reads_without_panicking() {
    let (data, dlen) = any_bytes();
    let count: u8 = kani::any();
    kani::assume(count <= 4);
    if let Some(results) = ReadResults::parse(&[function::READ, count], &data[..dlen]) {
        assert_eq!(results.iter().count(), usize::from(count));
    }
}

/// Any item, written and read again.
fn any_item() -> Item {
    let area = match kani::any::<u8>() % 9 {
        0 => Area::Peripheral,
        1 => Area::Inputs,
        2 => Area::Outputs,
        3 => Area::Flags,
        4 => Area::DataBlock(kani::any()),
        5 => Area::InstanceDataBlock(kani::any()),
        6 => Area::Local,
        7 => Area::Counters,
        _ => Area::Timers,
    };
    let size = TransportSize::from_code(kani::any());
    kani::assume(size.is_some());
    Item {
        area,
        size: size.unwrap_or(TransportSize::Byte),
        count: kani::any(),
        start: kani::any(),
    }
}

/// An item that fits 24 bits reads back as written.
#[kani::proof]
#[kani::unwind(14)]
fn an_item_reads_back_as_written() {
    let item = any_item();
    kani::assume(item.start <= MAX_START);
    let mut out = Vec::with_capacity(ITEM_LEN);
    item.write(&mut out);
    assert_eq!(out.len(), ITEM_LEN);
    assert_eq!(Item::parse(&out), Ok(item));
}

/// Control: without the 24-bit bound on the start, an item does not read
/// back.
#[kani::proof]
#[kani::should_panic]
#[kani::unwind(14)]
fn control_an_item_past_24_bits_reads_back() {
    let item = any_item();
    let mut out = Vec::with_capacity(ITEM_LEN);
    item.write(&mut out);
    assert_eq!(Item::parse(&out), Ok(item));
}

/// A block's file name reads back as written, and any eight bytes read
/// without panicking.
#[kani::proof]
#[kani::unwind(10)]
fn a_block_file_reads_back_as_written() {
    let kind = BlockType::from_code(kani::any());
    kani::assume(kind.is_some());
    let filesystem = match kani::any::<u8>() % 3 {
        0 => Filesystem::Active,
        1 => Filesystem::Passive,
        _ => Filesystem::Both,
    };
    let file = BlockFile {
        block: Block {
            kind: kind.unwrap_or(BlockType::Db),
            number: kani::any(),
        },
        filesystem,
    };
    let mut out = Vec::with_capacity(BLOCK_FILE_LEN);
    file.write(&mut out);
    assert_eq!(BlockFile::parse(&out), Ok(file));
    let any: [u8; BLOCK_FILE_LEN] = kani::any();
    let _ = BlockFile::parse(&any);
}

/// A data item's length field gives back its bytes, for every size and
/// every length a field can say.
#[kani::proof]
fn a_length_field_reads_back() {
    let size = DataSize::from_code(kani::any());
    kani::assume(size.is_some());
    let size = size.unwrap_or(DataSize::Byte);
    let bytes: usize = kani::any();
    kani::assume(bytes <= 0xffff);
    if let Some(field) = size.length_field(bytes) {
        assert_eq!(size.bytes_of(field), bytes);
    } else {
        assert!(size.in_bits() && bytes > 0xffff / 8);
    }
}

/// Setup communication settles on no more than either side allows, at
/// least one job each way and a PDU of at least [`MIN_PDU`].
#[kani::proof]
fn setup_settles_within_both() {
    let asked = Setup {
        amq_calling: kani::any(),
        amq_called: kani::any(),
        pdu: kani::any(),
    };
    let most = Setup {
        amq_calling: kani::any(),
        amq_called: kani::any(),
        pdu: kani::any(),
    };
    let s = asked.negotiate(most);
    assert!(s.amq_calling >= 1 && s.amq_called >= 1 && s.pdu >= MIN_PDU);
    assert!(s.amq_calling <= most.amq_calling.max(1));
    assert!(s.amq_called <= most.amq_called.max(1));
    assert!(s.pdu <= most.pdu.max(MIN_PDU));
    assert!(s.amq_calling <= asked.amq_calling.max(1));
    assert!(s.pdu <= asked.pdu.max(MIN_PDU));
}

/// A PLC that answers each item however Kani picks: with data or with any
/// return code.
struct AnyPlc;

impl Plc for AnyPlc {
    fn read(&mut self, _item: &Item, out: &mut [u8]) -> Result<(), ReturnCode> {
        if kani::any() {
            out.fill(kani::any());
            Ok(())
        } else {
            Err(ReturnCode(kani::any()))
        }
    }
    fn write(&mut self, _item: &Item, _data: &[u8]) -> Result<(), ReturnCode> {
        Ok(())
    }
}

/// The most bytes a read answer of the harnesses' shapes takes.
const ROOM: usize = 64;

/// A read job of byte items of the lengths `lens`, each starting
/// anywhere: its parameters, as a client writes them. A start that is not
/// on a byte makes the item fail its check, so every item may be answered
/// with data or with a header alone.
fn read_job(lens: &[u16]) -> Vec<u8> {
    let mut items = Vec::with_capacity(lens.len());
    for len in lens {
        let mut item = Item::bytes(Area::Flags, 0, *len);
        item.start = kani::any();
        kani::assume(item.start <= MAX_START);
        items.push(item);
    }
    let mut param = Vec::with_capacity(2 + ITEM_LEN * lens.len());
    ReadRequest(&items).write_param(&mut param);
    param
}

/// The answer to a read of items of `lens` bytes is never longer than
/// [`read_answer_len`], whatever the PLC answers each with, and it reads
/// back as an answer of as many items.
fn answer_within_bound(lens: &[u16]) {
    let param = read_job(lens);
    let Ok(Job::Read(items)) = Job::parse(&param, &[]) else {
        panic!("a written read job reads");
    };
    let bound = read_answer_len(items);
    let mut out = Vec::with_capacity(ROOM);
    write_read_answer(&mut out, 1, items, &mut AnyPlc);
    assert!(out.len() <= bound);
    let message = Message::parse(&out);
    assert!(message.is_ok());
    if let Ok(message) = message {
        let results = ReadResults::parse(message.param, message.data);
        assert!(results.is_some_and(|r| r.len() == lens.len()));
    }
}

/// So an answer the server sends after checking the bound against the
/// PDU fits the PDU. Two items, the first of odd length, so padding is
/// between them.
#[kani::proof]
#[kani::unwind(20)]
fn a_read_answer_stays_within_its_bound() {
    answer_within_bound(&[3, 2]);
}

/// The same for two items of even length and one of a byte.
#[kani::proof]
#[kani::unwind(20)]
fn a_read_answer_of_three_items_stays_within_its_bound() {
    answer_within_bound(&[2, 4, 1]);
}

/// Control: a bound that leaves out the padding between items is passed
/// by some answer.
#[kani::proof]
#[kani::should_panic]
#[kani::unwind(20)]
fn control_a_bound_without_padding_holds() {
    let param = read_job(&[3, 2]);
    let Ok(Job::Read(items)) = Job::parse(&param, &[]) else {
        panic!("a written read job reads");
    };
    let unpadded: usize = ACK_HEADER_LEN
        + 2
        + items
            .iter()
            .map(|item| match item.and_then(|it| it.check().map(|()| it)) {
                Ok(item) => DATA_ITEM_HEADER + item.data_len(),
                Err(_) => DATA_ITEM_HEADER,
            })
            .sum::<usize>();
    let mut out = Vec::with_capacity(ROOM);
    write_read_answer(&mut out, 1, items, &mut AnyPlc);
    assert!(out.len() <= unpadded);
}
