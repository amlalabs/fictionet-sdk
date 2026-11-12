# Industrial protocols

The codecs and servers of the protocols the most exposed PLCs and OT
devices speak, and how each one is held to its specification and to
independent implementations:

| Protocol | Codec | Server and device trait |
| --- | --- | --- |
| Modbus/TCP read device identification (function 43, MEI type 14) | `src/stdlib/protocols/modbus.rs` | `src/stdlib/services/ot/modbus.rs`, `Device` |
| Omron FINS over UDP and TCP | `src/stdlib/protocols/fins.rs` | `src/stdlib/services/ot/fins.rs`, `Controller` |
| MELSEC MC protocol (SLMP), 3E binary frames | `src/stdlib/protocols/slmp.rs` | `src/stdlib/services/ot/slmp.rs`, `Station` |

Every server is a `Responder` (`src/stdlib/services/ot/respond.rs`) over
`Framed`, or a datagram layer for FINS/UDP. Before each answer it charges
the server's `MOST_HELD` to the connection's budget; with no room, the
request waits and nothing is allocated for it.

```sh
systemd-run --user --scope -q --slice=fictionet-work.slice \
  -p MemoryMax=10G -p MemorySwapMax=0 \
  env CARGO_BUILD_JOBS=4 CARGO_INCREMENTAL=0 CARGO_TARGET_DIR=target-ot \
  OT_DIFF_PYTHON=/path/to/venv/bin/python \
  cargo xtask ot-verify all
```

`ot-verify kani` runs the reader and round-trip harnesses,
`ot-verify resources` the counted harnesses and the costed replays,
and `ot-verify diff` the differential tests (`tests/ot_diff.rs`).
There are no TLA+ or Lean models here: the Rust code is the source of
truth, and each property is a Kani harness on it, a test, or agreement
with an independent implementation. The differential tests need nmap on the
path and a Python with `pymodbus`, `fins` (the PyPI package of that
name) and `pymcprotocol`, named by `OT_DIFF_PYTHON`.

## Kani

The harnesses in `kani/` are compiled into the production modules under
`cfg(kani)` and call the production functions, with no stubs. Each reader
harness gives the reader every input up to a length and checks that it
never panics and that what it reads writes back: the same bytes where the
protocol has one encoding, the same value where it has several (a RUN
command with or without its program number).

## Resource properties

The counted harnesses (`kani/*_resources.rs`) build a server inside the
counter's `measure`, answer one request of a fixed shape, the largest of
its command, and state two bounds on the answer alone: no moment holds
more than the `MOST_HELD` the responder charged, and the bytes asked of
the allocator come to at most `MOST_HELD` too. The costed replays run the
same answers over a long seeded session of requests of every command and
size, malformed ones and random bytes among them, each step through
`Costs::step` with the charge `MOST_HELD` and the linear bound
`0 × input + MOST_HELD`.


## Verdicts

Run on 2026-11-12 with Kani through `cargo xtask ot-verify`, one harness
at a time in a 14 GiB scope. The OT proof work was then stopped; what is
below is all that ran.

Passed (`VERIFICATION:- SUCCESSFUL`), and wired as must-pass in
`ot-verify kani`:

| Harness | Property |
| --- | --- |
| `modbus::proofs::requests_read_without_panic` | any request PDU of up to 7 bytes reads without a panic |
| `modbus::proofs::identification_requests_write_and_read_back` | every read device identification request writes and reads back |
| `fins::proofs::frames_read_without_panic_and_write_back` | any frame of up to 16 bytes reads without a panic and writes back as its bytes |
| `fins::proofs::commands_read_without_panic` | any command code with up to 8 bytes of text reads without a panic |
| `fins::proofs::responses_read_without_panic` | any response of up to 10 bytes to any command reads without a panic |
| `fins::proofs::clocks_write_back` | a clock reads only from BCD in range and writes back as its bytes |
| `fins::proofs::statuses_write_back` | a status of any 26 bytes reads without a panic and writes back |
| `fins::proofs::tcp_messages_read_without_panic_and_write_back` | any FINS/TCP input of up to 28 bytes reads without a panic, and a message writes back as the bytes it took |
| `slmp::proofs::frames_read_without_panic_and_write_back` | any 3E input of up to 20 bytes reads without a panic, and a frame writes back as the bytes it took |
| `counting::proofs::the_counter_sees_every_allocation` | the counting stubs see every allocation (run by `ot-verify resources`) |

Negative controls. `fins::proofs::frames_read_without_panic_and_write_back`
failed on the code as first written: the header reader dropped the RSV
byte, so a frame with RSV set wrote back different bytes (Kani's failed
check: the assertion that the bytes write back). The header now keeps
RSV, and the harness passes; that failure on the old code is the
harness's control. No other harness has a control with a verdict: the
scratch-change controls were planned (one per harness, each breaking the
part its harness covers) but not run before the work stopped.

The FINS/TCP opening's rules (a frame answered only after a node
response, a node given at most once, a refusal last) are also a unit
test, `the_opening_keeps_its_rules_and_the_check_catches_a_server_that_does_not`
in `services/ot/fins.rs`, which checks every sequence of up to three
client messages against the production server and, as its control,
against a server that answers frames before the opening, which the check
must catch.

Not yet finishing (in the code, listed in `NOT_YET_FINISHING` in
`xtask/src/ot_verify.rs`, not must-pass):

- Ran out of CBMC's 14 GiB in an earlier, larger form, then shrunk and
  not run again: `modbus::proofs::single_requests_write_back`,
  `register_writes_write_back` and `coil_writes_write_back` (the former
  `multiple_writes_write_back`), `identification_responses_read_without_panic`,
  `identification_responses_write_back`,
  `every_answer_is_a_response_a_device_may_send`,
  `fins::proofs::commands_write_back` and `run_and_stop_write_back`,
  `services::ot::fins::opening::frames_flow_only_after_a_node_is_given`,
  `slmp::proofs::commands_write_back`.
- `slmp::proofs::commands_read_without_panic` failed only its unwinding
  assertion (the device table search loop was longer than the harness's
  unwind); the table is now a `match`, and the harness has not run since.
- The counted resource harnesses (`*_resources.rs`): the first,
  `a_coil_read_stays_within_its_charge`, was stopped while CBMC ran; the
  others have not run.

## Costed replays

Each server's replay passed in the unit tests
(`cargo test -p fictionet --lib services::ot`), 20,000 seeded steps
each:

| Session | Closest to the charge | Closest to the linear bound |
| --- | --- | --- |
| Modbus server answers | 2,503 of 2,503 bytes | 2,503 of 2,503 bytes |
| FINS/TCP answers | 4,012 of 6,040 bytes | 6,016 of 6,040 bytes |
| MELSEC 3E answers | 10,752 of 15,360 bytes | 10,752 of 15,360 bytes |

The Modbus bound is met exactly by a read of 2,000 coils: the scratch,
the packed coils and the reply, each allocated once. Before
`Response::to_pdu` allocated its PDU once at `MAX_PDU`, its growth by
doubling would have put that read past the charge. No replay has a run
negative control.

## Differential tests

`ot-verify diff` (2026-11-12, `tests/ot_diff.rs`, over real TCP sockets
bridged into a world network):

- Modbus against pymodbus 3.16.2: agrees. Every stream code followed to
  its end (the extended stream took three responses), single objects,
  the illegal data address for a missing object, register and coil
  writes read back, and the exceptions for an address past the table and
  a function the device lacks.
- Modbus against nmap 7.991's modbus-discover: agrees. It printed
  `Device identification: Acme Controls AC-100 V1.02`, the device's basic
  objects.
- FINS/TCP against nmap's omron-info: agrees. Response code, model (the
  space-padded model run into the version, as on a real CJ2M), version,
  program area, IOM, DM words, timer/counter, EM banks, memory card. The
  UDP form needs nmap's UDP scan, which needs root, and is not run.
- FINS against the `fins` library (1.0.5) over TCP and UDP: failed on
  the first run, in the test's own client script (it passed a list where
  the library takes one value); the script is fixed and has not run
  again.
- MELSEC 3E against pymcprotocol 0.3.0: agrees. CPU model name and code,
  word and bit writes read back, bits read as words, the end code for a
  read past the device, remote STOP and RUN.
