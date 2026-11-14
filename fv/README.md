# fv: Fictionet's specifications as fuzz targets

Each target here takes any bytes, drives the code it covers with them, and
panics when that code does something its specification forbids. The
specification is the RFC's rule, a property the area's TLA+ or Lean model
proves, or a rule from `SECURITY.md`. So "this target exits 0 on every
input" says the code meets its specification on every input, and never
crashes or hangs.

That statement is the one Theorem's OSS Verify proves in Rocq about a
compiled program: a static riscv64 Linux binary, linked against musl, with
the vendored smoltcp, rustls and quinn-proto inside it. `cargo xtask fv`
builds the same programs here and runs them under QEMU. The rules a target
follows so that such a proof means what it says are at the top of
`src/lib.rs`.

## Targets

| Target | What it checks | From |
|---|---|---|
| `checksum` | RFC 1071 checksums word by word; pseudo-headers (RFC 9293, 768, 8200); the RFC 1624 TTL update | Lean `Ip/Checksum.lean` |
| `tcp_seq` | Sequence comparison and segment acceptability over the 32-bit space; RFC 5961 RST, SYN and ACK rules | Lean `TcpRfc/Arrive.lean` |
| `ip_reassembly` | Fragments in any order with any copies give the original; RFC 5722 overlaps; IPv4 header rules | Lean `Ip/Reassembly.lean`, `RfcReassembly.tla` |
| `mptcp` | RFC 8684 options, 64-bit data sequence numbers, token, IDSN, join HMAC, DSS checksum and mapping | Lean `verification/mptcp` |
| `http1_framing` | RFC 9112 framing for every permitted recipient choice: no request smuggling | Lean `request_agrees`, `head_agrees` |
| `hpack` | RFC 7541 integers, strings, Huffman and tables; encoder and decoder tables in step | Lean `hpack-grpc`, `HpackSync.tla` |
| `http2` | RFC 9113 as the server speaks it to a client sending any bytes: frame sizes and placement, stream states, both flow-control windows, SETTINGS acknowledged once each in order, PING echoed, GOAWAY's last stream never grows | RFC 9113, `Flow.tla`, `Settings.tla`, `Lifecycle.tla` |
| `qpack` | RFC 9204 encoder and decoder, references and eviction | `QpackSync.tla` |
| `http3` | RFC 9114 frames, streams and errors; RFC 9218 priority updates | RFC 9114, RFC 9218 |
| `dns` | Names on the wire, the authoritative answer, serial numbers (RFC 1034, 1035, 1982), RFC 2181 bailiwick | The deleted Lean files in `verification/dns/lean` |
| `websocket` | RFC 6455 framing, masking, control frames, the Close body and UTF-8; nothing delivered after a Close | `Rfc6455.tla`, `Assembly.tla` |
| `tcp_stream` | Every byte read is the peer's byte at that position, once, in order; window and RFC 5961 rules | RFC 9293, `Rfc9293.tla` |
| `budget` | Never over a limit; a refused charge changes nothing; nothing counted after retire | `Resources.tla` |
| `sandbox` | Frames reach only the sandbox they are addressed to; budgets hold; the world keeps answering | `SECURITY.md` |
| `tls` | rustls: nothing read before Finished; plaintext only from authenticated records; no nonce twice; key update order; nothing sent after close | RFC 8446, `tls-rfc` TLA+ |
| `quic` | quinn-proto: anti-amplification; no nonce twice; flow control; stream data in order | RFC 9000, RFC 9001 |
| `ssh` | The SSH server against a client the input steers: packets of 16 to 35,000 bytes with four bytes of padding in whole blocks; sequence numbers under the MAC, with strict KEX; the exchange's order and its signed exchange hash; EXT_INFO only where allowed; no connection message before USERAUTH_SUCCESS, which needs the password, and answers in order; one reply per channel open; data within the window and maximum packet; nothing after CLOSE | RFC 4253 sections 6, 6.1, 6.4, 7, 7.1, 7.3, 8 and 10; RFC 4252 sections 5 and 5.1; RFC 4254 sections 5.1 to 5.3; RFC 8308 section 2.4; RFC 8731; `Transport.tla`, `Auth.tla`, `Close.tla`, `Window.tla` |

The pure targets are written as a `Spec` (`src/spec.rs`). The same
specification then runs under the fuzz driver and under the explorer
(`explore/examples/fv.rs`), which visits every state up to a bound.

## Commands

From the repository root:

```sh
cargo xtask fv [--random N] [target]...   # riscv64 builds under QEMU, seeds plus N random inputs
cargo xtask fv breakages [target]...      # every breakage record must fire its own check
cargo xtask fv breakages --place [target]... # every record must name one line, without building
cargo xtask fv findings [target]...       # replays fv/findings/; fails while any still breaks
cargo fuzz run <target> --features libfuzzer   # from fv/
```

`cargo xtask fv` needs `clang`, `qemu-riscv64`, and the toolchain in
`rust-toolchain.toml` with its riscv64 target and `rust-src`.

## Breakage records

Each property check carries a record of a one-line change to the code
under it that makes the check fire:

```rust
// mutant: src/stdlib/protocols/http1.rs:chunk_framing `let Some(second) = input.get(1) else {` -> `let Some(second) = input.get(1) else { return Err(error);`
// input: seed-3
ensure_eq!(normal(split), normal(decode_all(make, bytes)), "the same items however the input is split");
```

The place is a function (`path:function`, or `path:Type::method`) whose
body holds the old text on exactly one line, or a line number with the text
near it. `and:` lines add more edits to the same build. The runner applies
each record to a copy of the tree, holding only the files git lists, then
runs the input. It counts the record only if the run stops on that record's
own check: the message in the check's call, 12 characters or more. A record
whose check has no such message is an error.

### Records fired

Each row is the last full `cargo xtask fv breakages <target>` run on that
target: records that fired their own check, of records run.

| Target | Fired | Run on |
|---|---|---|
| `checksum` | 8 of 8 | `abd1b17dd` |
| `tcp_stream` | 13 of 13 | `e75112d07` |
| `sandbox` | 9 of 9 | `0596c917e` |
| `http2` | 27 of 27 | `f8bb7e766` |
| `quic` | 21 of 21 | `6f2cda9ab` |
| `budget` | 27 of 27 at `0ef4ca872`; rerun pending | `0ef4ca872` |
| `http1_framing` | 20 of 20 | `6f2cda9ab` |
| `tls` | 29 of 30 | `697aaae0a` |
| `hpack` | 24 of 24 | `6f2cda9ab` |
| `ssh` | 19 of 19 | `268e3fa63` |
| `websocket` | 24 of 24 | `42a955b0b` |
| `dns` | 19 of 19 | `15a83ebc7` |
| `tcp_seq` | 22 of 24 | `683fe8d0e` |
| `mptcp` | 25 of 26 | `3a06c0a73` |
| `ip_reassembly` | 12 of 19 | `6f2cda9ab` |

The one `tls` record that did not fire is `tls.rs:442` on seed-14
(`rustls/src/vecbuf.rs:push_paid`): after close_notify a write is also
refused by `check_writable` and `send_appdata_encrypt`, so that one edit
never reached the check. It is now one grouped record over all three
refusals and waits for its run.

Of the records that did not fire: `tcp_seq.rs:594` (one octet too few
taken off the send queue per ACK) did not fire on seed-1; `tcp_seq.rs:672`
fired its own check, but the runner then built without the `reasons`
feature, so the message printed unfilled and did not match (fixed in the
runner since); `mptcp.rs:820` stopped first on the Data ACK check; and the
seven `ip_reassembly` records are rewritten in `4315fcaa8`, after that run.
Each of these targets is being run again.

Main has moved `budget`'s refusal code since its run (`95ea001e0`), so
four of its records were repointed in `4315fcaa8` and have not run yet;
its row stands for `0ef4ca872` until its rerun.

The other targets are being run now, one at a time. A target joins this
table when its run ends.

### Where this stopped (2026-11-14)

The breakage runs are paused while Step comes first. Every record on main
places (357). Every record fired in `checksum`, `sandbox`, `http2`,
`tcp_stream`, `quic`, `hpack`, `http1_framing`, `websocket` and `dns`.
These have records changed since their last run, which have not run
yet: `budget` (four refusal records follow the moved budget code), `tls`
(1129, 1038, the CertificateVerify check restated on seeds 23 and 24),
`qpack` (1117; 1038 and 1477 with no known cause yet), `http3` (1390 and
1398, cause not yet printed), `ip_reassembly` (all seven, seeds 10 and
11), `mptcp` (820) and `tcp_seq` (594; 672 should fire now that runs use
`reasons`). Next: run the unmutated checks on the new seeds (tls 23, 24;
ip_reassembly 10, 11; mptcp 11, 12), then rerun those seven targets and
replace their rows. The scripts that do this are in
`.fictionet-comp-work/fv-fire-*` beside the SDK checkout.

The binary proof of `checksum` stopped at the same time. It is proved for
inputs of 0 bytes and of 37 bytes or more; inputs of 1 to 36 bytes, the
harness contract, `plain_halts_holds` and `oft check` remain. That proof
is about the binary built from `f2df1217a`; main's binary differs in the
harness body since `94b1f1778`, so the proof is ported once it is
finished. Its log and next step are in the proofs workspace's
`progress.md`.

## Findings

`findings/<target>/` holds inputs on which the code breaks its
specification. Once the code is fixed, the input moves to the target's
seeds, and a breakage record that reverts the fix takes its place.
