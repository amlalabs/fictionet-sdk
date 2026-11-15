# SSH and Modbus proof report

## Files deleted

The deletion-only commit removed these files before replacement:

| File | Original lines | Final disposition |
| --- | ---: | --- |
| `verification/aeneas/protocols/lakefile.lean` | 16 | Rewritten with the original targets and the SSH targets. |
| `verification/aeneas/protocols/translate.sh` | 22 | Restored unchanged; the SSH translation has its own directory. |

No Rust parser file was deleted or rewritten. The isolation commit removed
27 module-declaration lines from `protocols/src/lib.rs` and added
`autotests = false` to `protocols/Cargo.toml`, because the unrelated
integration tests import the isolated-out modules. The final commit reverts
both isolation changes. No test body or assertion changed.

## Files written

| File | Lines |
| --- | ---: |
| `verification/aeneas/protocols/SshProtocols.lean` | 5008 |
| `verification/aeneas/protocols/SshProofs.lean` | 230 |
| `verification/aeneas/protocols/SshCuts.lean` | 243 |
| `verification/aeneas/protocols/lakefile.lean` | 19 |
| `verification/aeneas/protocols/ssh/translate.sh` | 57 |
| `verification/aeneas/protocols/ssh/README.md` | 397 |
| `verification/aeneas/protocols/translate.sh` | 22, restored unchanged |

`SshProtocols.lean` is unedited Aeneas output from the real Rust modules.
The existing HPACK and QUIC Lean files and translation script are unchanged.
Temporary commit-message files at the worktree root were written and removed
to satisfy `git commit -F`; they are the only temporary hand-written files
outside the proof directory. Cargo artifacts use the requested target directory.

## Command output

All Cargo commands used this environment and scope:

```sh
CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh-target \
systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo ...
```

Checks below ran while the crate was isolated. They do not claim that the
restored whole crate builds. The isolation revert is the last source change.

`cargo fmt -p fictionet-protocols` exited successfully without output or changes.

`cargo test -p fictionet-protocols`:

```text
    Finished `test` profile [optimized + debuginfo] target(s) in 0.09s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh-target/debug/deps/fictionet_protocols-349279bf61709cac)

running 37 tests
test modbus::tests::device_identification_enforces_codes_flags_and_object_counts ... ok
test modbus::tests::mbap_protocol_and_length_are_validated_before_pdu_bytes ... ok
test modbus::tests::single_coils_are_binary_and_count_fields_match_quantities ... ok
test modbus::tests::exceptions_preserve_the_unflagged_function_and_map_request_errors ... ok
test modbus::tests::read_and_write_quantities_fit_their_functions_and_address_space ... ok
test ssh::tests::language_tags_follow_the_referenced_language_tag_grammar ... ok
test ssh::tests::key_exchange_requires_algorithms_and_zero_reserved_fields ... ok
test ssh::tests::line_grammar_limits_and_incomplete_input_are_checked ... ok
test ssh::tests::mpints_are_minimal_twos_complement_and_zero_has_no_content ... ok
test modbus::tests::independent_modbus_requests_decode_to_application_values ... ok
test ssh::tests::packet_header_enforces_alignment_padding_and_payload_limits ... ok
test ssh::tests::names_are_printable_nonempty_and_have_one_complete_extension_domain ... ok
test ssh::tests::utf8_refuses_overlong_surrogate_out_of_range_and_incomplete_sequences ... ok
test modbus::tests::frames_keep_pdu_positions_and_leave_the_next_frame_for_reset ... ok
test ssh::tests::lines_preserve_positions_without_retaining_text ... ok
test ssh_connection::tests::notification_requests_refuse_reply_flags ... ok
test ssh_connection::tests::signal_names_are_standard_or_have_an_extension_domain ... ok
test ssh::tests::transport_messages_agree_with_independent_ssh_encodings ... ok
test ssh_transport::tests::shares_are_minimal_positive_and_greater_than_one ... ok
test ssh_connection::tests::terminal_modes_require_complete_arguments_and_a_stop ... ok
test ssh_host::tests::key_integers_are_canonical_and_positive ... ok
test ssh::tests::packet_spans_partition_payload_and_padding_and_stop_before_the_next_packet ... ok
test ssh_transport::tests::messages_agree_with_an_independent_implementation ... ok
test ssh_host::tests::rsa_fields_preserve_positions_across_boundaries ... ok
test ssh_connection::tests::messages_agree_with_an_independent_implementation ... ok
test ssh_connection::tests::unknown_names_are_spans_and_known_prefixes_are_not_misclassified ... ok
test ssh_transport::tests::dh_messages_preserve_positions_and_values_across_boundaries ... ok
test ssh_host::tests::algorithm_and_payload_limits_are_checked ... ok
test ssh::tests::bounded_messages_reject_truncation_and_concatenated_messages_are_preserved ... ok
test ssh_transport::tests::reply_size_limit_counts_all_strings ... ok
test ssh::tests::debug_payload_limit_counts_both_strings ... ok
test modbus::tests::read_responses_have_nonempty_bounded_counts_and_whole_registers ... ok
test ssh_connection::tests::named_size_limits_include_names_headers_and_channel_numbers ... ok
test ssh_connection::tests::connection_messages_preserve_values_positions_and_views ... ok
test ssh_connection::tests::data_limit_counts_headers_and_extended_codes_are_preserved ... ok
test ssh::tests::messages_preserve_values_spans_and_views_across_boundaries ... ok
test modbus::tests::all_functions_preserve_fields_spans_lists_and_views ... ok

test result: ok. 37 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s

   Doc-tests fictionet_protocols

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`lake build` in `verification/aeneas/protocols`:

```text
ℹ [3604/3609] Replayed SshProofs
info: SshProofs.lean:214:0: 'SshProofs.address_range' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:215:0: 'SshProofs.exception_round_trip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:216:0: 'SshProofs.share_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:217:0: 'SshProofs.modes_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:218:0: 'SshProofs.finish_total' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:219:0: 'SshProofs.utf8_incomplete' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:220:0: 'SshProofs.mpint_zero_rejected' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:221:0: 'SshProofs.mpint_empty_accepted' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:222:0: 'SshProofs.mpint_sign_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.ops.range.RangeInclusive.impl.contains]
info: SshProofs.lean:223:0: 'SshProofs.name_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:224:0: 'SshProofs.content_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.ops.range.RangeInclusive.impl.contains]
info: SshProofs.lean:225:0: 'SshProofs.string_byte_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.ops.range.RangeInclusive.impl.contains]
info: SshProofs.lean:226:0: 'SshProofs.positive_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:227:0: 'SshProofs.share_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: SshProofs.lean:228:0: 'SshProofs.modes_completion' depends on axioms: [propext, Classical.choice, Quot.sound]
ℹ [3607/3609] Replayed SshCuts
info: SshCuts.lean:146:0: 'SshCuts.string_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.ops.range.RangeInclusive.impl.contains]
info: SshCuts.lean:147:0: 'SshCuts.string_step_total' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.ops.range.RangeInclusive.impl.contains]
info: SshCuts.lean:238:0: 'SshCuts.Lines.line_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 core.ops.range.RangeInclusive.impl.contains]
Build completed successfully (3609 jobs).
```

`bash verification/aeneas/protocols/ssh/translate.sh` also succeeded. It builds
the dependencies with the Charon sysroot, translates only the named module
roots, and invokes `lake build`. The extraction output included:

```text
[Info ] Imported: verification/aeneas/protocols/.lake/ssh_protocols.llbc
[Info ] Generated: verification/aeneas/protocols/SshProtocols.lean
[Warn ] The crate contains extracted external, unknown definitions: we advise using the option -split-files to allow manually providing these definitions in separate files.
[Info ] Total execution time: 4.436387 seconds
```

`cargo bench -p fictionet-protocols --lib --profile test --no-run`:

```text
    Finished `test` profile [optimized + debuginfo] target(s) in 0.04s
  Executable benches src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh-target/debug/deps/fictionet_protocols-349279bf61709cac)
```

This only compiled the harness; it supplies no performance measurement.

`cargo doc -p fictionet-protocols --no-deps`:

```text
    Checking fictionet-core v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh/core)
    Checking fictionet-codec v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh/codec)
 Documenting fictionet-protocols v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh/protocols)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.49s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/prove-ssh-target/doc/fictionet_protocols/index.html
```

`cargo clippy -p fictionet-protocols --lib --tests -- -D warnings` failed.
After dependency checking, its error output was:

```text
error: manual implementation of `Option::map`
   --> core/src/timers.rs:162:9
    |
162 | /         match self.entries[position].take() {
163 | |             Some((_, key)) => Some(key),
164 | |             None => None,
165 | |         }
    | |_________^ help: try: `self.entries[position].take().map(|(_, key)| key)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#manual_map
    = note: `-D clippy::manual-map` implied by `-D warnings`
    = help: to override `-D warnings` add `#[allow(clippy::manual_map)]`

error: manual implementation of `Option::map`
   --> core/src/timers.rs:172:9
    |
172 | /         match &self.entries[self.len - 1] {
173 | |             Some((deadline, _)) => Some(*deadline),
174 | |             None => None,
175 | |         }
    | |_________^ help: try: `self.entries[self.len - 1].as_ref().map(|(deadline, _)| *deadline)`
    |
    = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#manual_map

error: could not compile `fictionet-core` (lib) due to 2 previous errors
warning: build failed, waiting for other jobs to finish...
```

The first Cargo test attempt also failed because integration tests imported
removed HTTP, HPACK and QPACK modules; adding the integration-test isolation
setting fixed that build boundary without changing those tests.

## What did not fit

The full protocol proof request is not complete. No Rust implementation or
dependency was changed to make extraction fit.

The initial extraction of all five modules failed on string emitters with
`Early returns inside of loops are not supported yet`. After excluding
encoders and views, extraction failed on the function type in
`fictionet_codec::layout::List<T>` with `Arrow types are not supported yet`.
Generated layout conversion paths also failed with `Unimplemented` at
`core::convert::From<T>::from`. Excluding the layout trait instead made
Charon reject its generic associated types; this did not supply a usable
layout model. These are exclusions, not correctness assumptions or stubs.

`ReadSignalName::step` separately failed with `Unimplemented` while evaluating
the `SIGNALS` global at `protocols/src/ssh/connection.rs` lines 76 and 88.
That reader is excluded; the other three handwritten readers translate.

The default loop extraction generated Lean that did not typecheck because
`done` resolved to a parser field. The supported `-loops-to-rec` and
`-impl-namespace` options produce Lean that checks. The output was never edited.

Rust's `RangeInclusive::contains` still does not translate: including its
body reaches an Aeneas internal error in `RangeBounds::contains`. Its
generated opaque declaration is the only Rust standard-library axiom in
`SshProtocols.lean`. No behavior or totality law for it was added. The cut
equations hold for any interpretation of that function; binary and mpint
totality use branches that do not call it. The printed dependency lists
still include it through the translated function definitions.

The proof audit lists only Lean's `propext`, `Classical.choice`, `Quot.sound`,
and, where shown above, the generated Rust standard-library declaration
`core.ops.range.RangeInclusive.impl.contains`. There is no added axiom,
`sorry`, `admit`, native evaluation proof, or translated cryptography. TCP
is absent from the isolated crate.

`git diff --cached --check` reports two trailing spaces in unedited generated
Lean, on lines 3329 and 4914. Handwritten files have no whitespace errors.

## What is proved and what is left

The theorem table describes complete statements, not claims of full RFC
conformance. Supporting private lemmas connect the cut equations to the
actual translated `SM::step` loops, rather than to an independent Rust model.

| Theorem | Parser or function and plain statement | Specification |
| --- | --- | --- |
| `SshProofs.address_range` | Modbus address validation returns exactly whether address plus quantity is at most 65536; the addition cannot panic. | [Modbus Application Protocol section 4.4](https://www.modbus.org/file/secure/modbusprotocolspecification.pdf) |
| `SshProofs.exception_round_trip` | Modbus exception decoding followed by encoding preserves every byte, including unknown codes. This is a code conversion, not a PDU round trip. | Modbus Application Protocol section 7 |
| `SshProofs.share_guard` | The DH share guard accepts exactly a present nonnegative first byte and either multiple bytes or a first byte above one. | [RFC 4253 section 8](https://www.rfc-editor.org/rfc/rfc4253#section-8), guard only |
| `SshProofs.modes_transition` | Every terminal-mode content byte returns; argument bytes count down, stop opcodes stop, and other opcodes request four argument bytes. | [RFC 4254 section 8](https://www.rfc-editor.org/rfc/rfc4254#section-8) |
| `SshProofs.finish_total` | Finishing each of the seven SSH content validators returns a protocol result for every validator state. | [RFC 4251 section 5](https://www.rfc-editor.org/rfc/rfc4251#section-5) |
| `SshProofs.utf8_incomplete` | The UTF-8 validator rejects a nonzero continuation count at the field boundary. | RFC 4251 section 5 |
| `SshProofs.mpint_zero_rejected` | The mpint validator rejects a single zero byte at the field boundary. | RFC 4251 section 5 |
| `SshProofs.mpint_empty_accepted` | The mpint validator accepts its zero-length representation. | RFC 4251 section 5 |
| `SshProofs.mpint_sign_rejected` | The mpint validator rejects a redundant positive or negative leading sign byte. | RFC 4251 section 5 |
| `SshProofs.name_boundary` | The name completion check rejects exactly an empty component or a trailing extension separator. This does not prove the preceding character or domain checks. | RFC 4251 sections 5 and 6 |
| `SshProofs.content_total` | Every content byte of Binary or Mpint returns a protocol result and preserves its kind, including overflow and malformed input. | RFC 4251 section 5 |
| `SshProofs.string_byte_total` | Every byte transition of a Binary or Mpint length-prefixed reader returns and preserves its content kind, including malformed headers and content. | RFC 4251 section 5 |
| `SshProofs.positive_completion` | The RSA integer reader's actual completion closure accepts exactly a present nonnegative leading byte and preserves the span. | RFC 4253 section 6.6 and RFC 4251 section 5 |
| `SshProofs.share_completion` | The DH reader's actual completion closure accepts exactly its sign and small-value guard and preserves the span. | RFC 4253 section 8, guard only |
| `SshProofs.modes_completion` | The mode reader's actual completion closure accepts its span exactly when it recorded a stop opcode. | RFC 4254 section 8 |
| `SshCuts.string_cut` | Any split of input to `ReadOctets` gives the same complete parser state, pending error or result, and spans as joined input. | RFC 4251 section 5 wire representation; chunking is an implementation property |
| `SshCuts.string_step_total` | Actual Binary and Mpint machine steps on every finite byte source return normally with scheduling, parser state and remaining source; the kind is preserved. | RFC 4251 section 5 |
| `SshCuts.Lines.line_cut` | Any split of a banner or identification line gives the same complete parser state, pending result or error, and spans as joined input. | RFC 4253 section 4.2 wire representation; chunking is an implementation property |

Assumptions and scope:

- Translation uses the host x86-64 target and the pinned Charon sysroot.
- Cut and whole-step theorems instantiate the actual source trait with a
  finite FIFO list of byte values. They do not assume a theorem about an
  arbitrary effectful source implementation or infinite input.
- Cut comparisons project away scheduling and unused source bytes. They
  retain the entire parser state. The two calls may use different times.
- Cut theorems have no reset or output drain between the calls. Repeated
  use covers any finite partition under that condition; an accumulated
  output-polling trace theorem is not supplied.
- Binary and mpint totality assume only that the existing content kind is
  respectively Binary or Mpint; they require no header, length, counter or
  input-validity invariant.
- Boundary theorems assume the specific kind and counters written in their
  statements; they do not assume the desired accept/reject conclusion.
- Completion theorems quantify over every source implementation, first-byte
  observation and supplied span. They prove the actual completion check,
  not that the outer reader recorded the right byte or reached completion.
- The DH guard theorem does not prove canonical encoding, arithmetic,
  signature verification, or the negotiated prime's upper bound, and does
  not assert that its predicate is the complete RFC acceptance policy.
- No formal primitive-operation cost bound is supplied. Totality is proved
  only where stated. A loop-free byte body alone is not reported as a cost
  theorem. No protocol encoder/parser round-trip theorem was obtained.

Partial coverage, one line per handwritten reader or shared field parser:

| Parser | Missing properties and reason |
| --- | --- |
| `ssh::ReadOctets` / `Octets` | No encoder round trip, complete header/span acceptance specification, polling-trace theorem or work bound; emitter extraction failed and those proofs were not completed. |
| `ssh::Utf8` | Cut and incomplete-sequence boundary rejection only; full UTF-8 grammar, whole-step totality and round trip remain unproved, with range containment opaque. |
| `ssh::ServiceName` | Cut and component-boundary check only; character/domain grammar, whole-step totality and round trip remain unproved, with range containment opaque. |
| `ssh::NameList` | Cut and component-boundary check only; list grammar, whole-step totality and round trip remain unproved, with range containment opaque. |
| `ssh::Language` | Cut and finishing totality only; language grammar, whole-step totality and round trip were not proved. |
| `ssh::Languages` | Cut and finishing totality only; language-list grammar, whole-step totality and round trip were not proved. |
| `ssh::Mpint` | Cut, byte/step totality and the stated minimality checks only; complete canonical-value correspondence, round trip, polling trace and work bound were not proved. |
| `ssh::Lines` | Cut only; RFC grammar acceptance/rejection, round trip, whole-step totality, polling trace and work bound were not proved. |
| `ssh::ReadPacket` | No theorem; it depends on the generated packet-header layout whose model was not obtained. |
| `ssh_connection::ReadSignalName` | No theorem; Aeneas cannot evaluate the referenced `SIGNALS` global. |
| `ssh_connection::ReadModes` | Byte grammar and completion checks only; full machine cut, totality, round trip and work bound require outer/inner reader invariants not proved here. |
| `ssh_host::ReadPositive` | Completion check only; full machine cut, totality, round trip and work bound require outer/inner reader invariants not proved here. |
| `ssh_transport::ReadShare` | Guard and completion check only; full machine cut, totality, round trip and work bound require outer/inner reader invariants not proved here. |

No theorem for the following generated parsers. The fixed-layout entries
were not individually isolated after the combined layout extraction failed;
this is not a claim that each one is inherently untranslatable.

| Parser | Reason |
| --- | --- |
| `ssh::Byte` | Generated layout model not obtained. |
| `ssh::Boolean` | Generated layout model not obtained. |
| `ssh::Uint32` | Generated layout model not obtained. |
| `ssh::Uint64` | Generated layout model not obtained. |
| `ssh::DisconnectReason` | Generated layout model not obtained. |
| `ssh::Unknown` | Generated layout model not obtained. |
| `ssh::Disconnect` | Generated layout model not obtained. |
| `ssh::Ignore` | Generated layout model not obtained. |
| `ssh::Unimplemented` | Generated layout model not obtained. |
| `ssh::Debug` | Generated layout model not obtained. |
| `ssh::ServiceRequest` | Generated layout model not obtained. |
| `ssh::ServiceAccept` | Generated layout model not obtained. |
| `ssh::KexInit` | Generated layout model not obtained. |
| `ssh::Message` | Generated layout model not obtained. |
| `ssh::PacketHead` | Generated layout model not obtained. |
| `ssh_connection::Dimensions` | Generated layout model not obtained. |
| `ssh_connection::TcpIp` | Generated layout model not obtained. |
| `ssh_connection::Forward` | Generated layout model not obtained. |
| `ssh_connection::GlobalHead` | Generated layout model not obtained. |
| `ssh_connection::OpenHead` | Generated layout model not obtained. |
| `ssh_connection::RequestHead` | Generated layout model not obtained. |
| `ssh_connection::Env` | Generated layout model not obtained. |
| `ssh_connection::Exec` | Generated layout model not obtained. |
| `ssh_connection::Subsystem` | Generated layout model not obtained. |
| `ssh_connection::Signal` | Generated layout model not obtained. |
| `ssh_connection::ExitStatus` | Generated layout model not obtained. |
| `ssh_connection::ExitSignal` | Generated layout model not obtained. |
| `ssh_connection::TerminalMode` | Generated layout model not obtained. |
| `ssh_connection::Pty` | Generated layout model not obtained. |
| `ssh_connection::Global` | Named-layout model not obtained. |
| `ssh_connection::ChannelOpen` | Named-layout model not obtained. |
| `ssh_connection::Request` | Named-layout model not obtained. |
| `ssh_connection::ChannelRequest` | Generated layout model not obtained. |
| `ssh_connection::ChannelOpenConfirmation` | Generated layout model not obtained. |
| `ssh_connection::ChannelOpenFailure` | Generated layout model not obtained. |
| `ssh_connection::WindowAdjust` | Generated layout model not obtained. |
| `ssh_connection::Data` | Generated layout model not obtained. |
| `ssh_connection::ExtendedData` | Generated layout model not obtained. |
| `ssh_connection::Channel` | Generated layout model not obtained. |
| `ssh_connection::Success` | Generated layout model not obtained. |
| `ssh_connection::ForwardingSuccess` | Generated layout model not obtained. |
| `ssh_connection::Message` | Generated layout model not obtained. |
| `ssh_host::RsaKey` | Generated layout model not obtained. |
| `ssh_host::RsaSignature` | Generated layout model not obtained. |
| `ssh_transport::DhInit` | Generated layout model not obtained. |
| `ssh_transport::DhReply` | Generated layout model not obtained. |
| `ssh_transport::Message` | Generated layout model not obtained. |
| `modbus::Frame` | Generated layout model not obtained. |
| `modbus::ReadBits` | Only its address-validation helper is proved; generated parser model not obtained. |
| `modbus::ReadRegisters` | Only its address-validation helper is proved; generated parser model not obtained. |
| `modbus::WriteCoil` | Generated layout model not obtained. |
| `modbus::WriteRegister` | Generated layout model not obtained. |
| `modbus::WriteCoils` | Only its address-validation helper is proved; generated parser model not obtained. |
| `modbus::WriteRegisters` | List marker function type is unsupported; only address validation is proved. |
| `modbus::ReadDeviceId` | Generated layout model not obtained. |
| `modbus::Encapsulated` | Generated layout model not obtained. |
| `modbus::Request` | Depends on unsupported list layouts. |
| `modbus::Bits` | Generated layout model not obtained. |
| `modbus::Registers` | List marker function type is unsupported. |
| `modbus::WroteCoils` | Only its address-validation helper is proved; generated parser model not obtained. |
| `modbus::WroteRegisters` | Only its address-validation helper is proved; generated parser model not obtained. |
| `modbus::Object` | Generated layout model not obtained. |
| `modbus::DeviceIdentification` | List marker function type is unsupported. |
| `modbus::EncapsulatedReply` | Depends on unsupported list layouts. |
| `modbus::Response` | Depends on unsupported list layouts; the exception-code theorem is not a response-parser theorem. |

Full Modbus parser proofs, generated SSH layout proofs, all protocol round
trips, complete normative grammar proofs and formal work bounds remain open.
