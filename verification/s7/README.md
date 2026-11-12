# S7comm

S7comm (`src/stdlib/protocols/s7comm.rs`) is the protocol of Siemens
S7-300 and S7-400 PLCs on ISO-on-TCP, port 102. The module has the wire
format both ways, a `Transport` layer that runs the COTP class 0
connection on the byte stream, a `Server` layer that answers from world
code through the `Plc` trait, and a `Client` codec.

The Rust code is the source of truth: there is no parallel model. It is
checked three ways: Kani proofs compiled into the module, Rust tests with
costed replays (verification/README.md, "Resource properties"), and a
differential test against python-snap7 (the snap7 C library) and nmap's
`s7-info`.

## Running

```sh
cargo xtask s7-verify                 # kani, resources and diff
cargo xtask s7-verify kani            # the harnesses that finish
cargo xtask s7-verify kani <harness>  # one harness by name
cargo xtask s7-verify resources       # the costed replays
cargo xtask s7-verify diff            # needs S7_PYTHON and nmap
```

Run Cargo in the work slice with its own target directory, as
verification/README.md says. Each Kani harness runs on its own, with its
log in a directory of its own. `diff` needs `S7_PYTHON`, a Python with
python-snap7 2.x installed (2.x bundles the snap7 C library; 3.x is a pure
Python rewrite), for example a venv made with
`python3 -m venv venv && venv/bin/pip install "python-snap7<3"`, and nmap
on the path.

## Kani (`kani/mod.rs`)

Compiled into `s7comm.rs` under `cfg(kani)`; every harness calls the
production functions, with no stubs. Kani 0.68.0, CBMC 6.11.0, run on
2026-11-12.

| Harness | Claim | Verdict |
| --- | --- | --- |
| `a_message_reads_without_panicking` | `Message::parse` on any 0 to 14 bytes never panics, and what it accepts splits the bytes exactly | successful |
| `a_read_or_write_job_reads_without_panicking` | `Job::parse` of a read or write job (14 bytes of parameters, 8 of data) never panics, nor does iterating its items and values | successful |
| `any_other_job_reads_without_panicking` | `Job::parse` of any other 14 bytes of parameters never panics, nor does iterating a PI service's blocks | successful |
| `userdata_reads_without_panicking` | `Userdata::parse`, `UserdataRequest::parse` and `UserdataReply::parse` never panic | successful |
| `a_read_answer_reads_without_panicking` | `ReadResults::parse` and its iterator never panic, and accepted results count as the header says | successful |
| `an_item_reads_back_as_written` | any S7ANY item with a 24-bit start reads back as written | successful |
| `control_an_item_past_24_bits_reads_back` | control: without the 24-bit bound the round trip fails | fails, as it must |
| `a_block_file_reads_back_as_written` | a block's file name reads back as written; any 8 bytes read without panicking | successful |
| `a_length_field_reads_back` | a data item's length field gives back its bytes for every size | successful |
| `setup_settles_within_both` | setup communication settles within what both sides allow, at least one job each way and a PDU of at least 240 | successful |
| `a_read_answer_stays_within_its_bound`, `a_read_answer_of_three_items_stays_within_its_bound` | the answer to a read is no longer than `read_answer_len`, whatever the PLC answers | not yet finishing |
| `control_a_bound_without_padding_holds` | control for the two above | not yet finishing: stopped after 26 minutes in symbolic execution |

The answer bound has no Kani verdict yet. The tests check it on fixed
cases (`an_answer_longer_than_the_pdu_is_refused`, and every answer in
the costed replays at PDU lengths 240 to 960).

Negative controls by scratch change, not yet run: an unchecked slice in
`ValueIter::next` and in `Message::parse` (for the two never-panic
harnesses), a length field that drops `Int` from its bit units, a block
number past 65535, and setup without its lower clamp of one.

### Counted harnesses (`kani/resources.rs`), not yet finishing

`counted_proof!` harnesses on `reassemble`, `Transport::segments`,
`Server::encode` and `write_read_answer` in its charged storage, with the
control `control_an_answer_written_before_its_charge`. None has a
verdict. `one_segment_out_stays_within_its_charge` ran 13 minutes and
past 8 GB unwinding the compare-and-swap loop in `Budget::take_with`
310 times, the harness's unwind bound then; the bound is now 8 and the
harnesses have not been run since. They are not wired as must-pass.

## Costed replays

`s7comm::tests::costed_server_sessions_stay_within_their_charge_and_copy_linearly`
runs a server through setup, reads and writes of every size up to 200
bytes, the mode and protection records and a missing list, an upload in
parts, a download the PLC pulls in four parts and a refused job, at PDU
lengths 240, 480 and 960: 76 steps, the closest 262 of 262 bytes charged
and 736 of 754 bytes allowed. Each message is one step: its charge is what
the connection's budget held before it, and what the step charged is read
from the budget after, with what it let go and the message it took in.
The PLC in the replay allocates nothing of its own.
`costed_reassembly_stays_within_its_charge_and_copies_linearly` puts
messages of 240 and 960 bytes back together from segments of 1 to 960
bytes: 777 steps, the closest 240 of 240 charged and 240 of 241 allowed.

Negative controls by scratch change, each restored afterwards:

| Scratch change | Replay verdict |
| --- | --- |
| `reassemble` grows a message a segment at a time (`grow_to`) instead of charging its room first | fails: "step 2: 3 bytes asked for on 1 bytes of input, past 2 allowed" |
| `Server::encode` writes an answer into a vector of its own and copies it into charged storage | fails: "step 0: 294 bytes live at once, past the 0 charged and 262 the step charged" |

The second replay first failed on the code itself: a list that fits one
answer was encoded into a charged buffer and copied into the answer, so
both were live for a moment. It is now written straight into the answer.

## Differential test (`tests/s7_diff.rs`)

All 57 comparisons pass. Each compares decoded meaning, never bytes this
SDK wrote:

- python-snap7's client (the snap7 C library) against a world's S7 server
  over a real socket: PDU length; data block and flag reads and writes,
  read back through snap7 and checked in the PLC; a missing data block
  refused; SZL 0x0011 and 0x001C decoded to the PLC's records; CPU info,
  order code and firmware version; CPU state across stop and hot start;
  protection; block counts, the data block list and block info; a full
  upload of OB 1 byte for byte; a download snap7 makes, which the PLC
  receives byte for byte; a refused delete.
- nmap's `s7-info` against the same server: module, basic hardware,
  version, system name, module type, serial number, plant
  identification and copyright are the PLC's identity records.
- The S7comm client against snap7's server: connection and setup; reads
  of snap7's data block and flags give the bytes the script registered; a
  missing data block is refused; writes land in snap7's memory; SZL 0x0011
  and 0x001C decode to the same records snap7's own client reads.

## What is left out

- S7comm-plus, the item syntaxes other than S7ANY, the user data groups
  other than block and CPU functions, and COTP classes other than 0 (the
  module's documentation lists them).
- The world's own allocations are outside the connection's budget: the
  records `Plc::szl` returns, the entries `Plc::blocks` returns, and what
  the world keeps of a download.
- One fragmented list per connection: a new list request drops an
  unfinished one. One upload and one download at a time.
- The AmQ bounds the answers the server holds; answers the transport and
  the peer hold besides are a fixed few, and past them the server reads
  no further job.
