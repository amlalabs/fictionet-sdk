Files deleted before replacement, with original line counts:

| File | Lines |
| --- | ---: |
| engines/src/modbus.rs | 609 |
| engines/src/modbus/tests.rs | 416 |
| verification/aeneas/engines/modbus/Spec.lean | 260 |
| verification/aeneas/engines/modbus/Proofs.lean | 115 |
| verification/aeneas/engines/modbus/ModbusEngine.lean | 118 |
| verification/aeneas/engines/modbus/README.md | 227 |

The interface, tests, specification, proofs and old report were deleted in one deletion-only commit. The old generated translation was deleted in a second deletion-only commit before regeneration.

Files written, with final line counts:

| File | Lines |
| --- | ---: |
| engines/src/modbus.rs | 736 |
| engines/src/modbus/tests.rs | 794 |
| verification/aeneas/engines/modbus/Spec.lean | 328 |
| verification/aeneas/engines/modbus/Proofs.lean | 222 |
| verification/aeneas/engines/modbus/ModbusEngine.lean | 173 |
| verification/aeneas/engines/modbus/README.md | 465 |

The server gives supported, validated requests to the application and takes complete response ADUs as answers. It owns no process image. The application chooses register contents, write effects and address exceptions. Protocol-invalid PDUs and unsupported functions retain their automatic exceptions; invalid MBAP headers close the connection.

Each server table slot holds one request and then one answer. Pulling its request event changes Offered to Waiting. A valid matching answer changes Waiting to Answer. Further answers do nothing. Invalid answers leave the request pending. Pulling the wire packet releases the slot. Slot capacity is the const parameter N. Full tables stop pulling their one byte flow, while application commands drain independently.

Timeouts are explicit constructor arguments, in the world's clock units. Every step checks deadlines. Unanswered server requests, including events the application has not pulled, become Server Device Failure replies at the deadline. Late answers do nothing. Answered slots retain their response until the wire pulls it. Saturating deadline arithmetic cannot wrap. Names increase with checked addition; after the last name, another request closes the connection with Exhausted. The client has one transaction and closes on its submission deadline if unsent or unanswered.

Outputs are constructed from the machine state or table when pulled. There is no output queue, callback, allocation or shared ownership in the engine. These are single-connection machines, so their byte flow uses plain pulling.

The neighbor implementations are:

| Machine | Wire input | Application input | Wire output | Application output |
| --- | --- | --- | --- | --- |
| Client<B> | SM<WireInput<B>> | SM<ClientCommand<B>> | Source<WireOutput> | Source<ClientEvent> |
| Server<B, N> | SM<WireInput<B>> | SM<ServerCommand<B>> | Source<WireOutput> | Source<ServerEvent> |

B implements AsRef<[u8]> and need not implement Clone.

Public Rust names added:

- WireInput<B>, with Bytes(Piece<B>) and Close.
- WireOutput, with Send(Packet) and Closed(Error).
- ClientCommand<B>, with Request(Piece<B>) and Close.
- ClientEvent, with Reply(Packet), Rejected(Error) and Closed(Error).
- ServerCommand<B>, with Answer { id: u64, bytes: Piece<B> } and Close.
- ServerEvent, with Request { id: u64, packet: Packet } and Closed(Error).
- Error::Timeout and Error::Exhausted.

Public Rust names removed:

- ClientInput<B>, including Request, Bytes and Close.
- ClientOutput, including Send, Reply, Rejected and Closed.
- ServerInput<B>, including Bytes and Close.
- Error::Busy.
- Server::coils, Server::discrete_inputs, Server::holding_registers and Server::input_registers.
- Default for Client<B> and Default for Server<B, N>.
- SM<ClientInput<B>>, Source<ClientOutput>, SM<ServerInput<B>> and Source<Result<Packet, Error>>.

Packet, Error, its conversion from wire::Error, Client<B> and Server<B, N> remain. Client::new and Server::new now require a timeout. Server's N now bounds pending slots, replacing process-image capacity. A busy client leaves the next application request in its source, using single-flow backpressure.

All fourteen earlier theorems remain. The thirty checked theorems say:

| Theorem | Plain statement |
| --- | --- |
| phase_refines | Every accepted Rust client phase transition is allowed by the phase specification. |
| phase_total | Every Rust client phase and event has a terminating result. |
| closed_absorbing | The closed Rust phase cannot transition to another phase. |
| header_matches | Rust header acceptance requires equal transaction and unit and a normal or exception function match. |
| write_matches | Rust write confirmation requires both its address and its value or quantity to match. |
| header_refines | Every accepted Rust header satisfies the independent header specification. |
| wrong_unit_rejected | A different unit is rejected even when its transaction matches. |
| wrong_address_rejected | A different write address is rejected even when its value matches. |
| id_only_control | Transaction equality alone accepts a wrong-unit control that the actual matcher rejects. |
| rejected_request_preserves_image | The application model preserves its whole image on a rejected request. |
| server_preserves_transaction_and_unit | The application model's answer preserves the request transaction and unit. |
| write_preserves_other_addresses | The application model's writes preserve every address outside the written interval. |
| framed_size_bound | A specified complete ADU has between eight and 260 bytes. |
| framing_preserves_suffix | A specified input equals its emitted frame followed by its retained suffix. |
| answerable_exact | Rust permits an answer exactly for a waiting slot with the same name and time before its deadline. |
| expired_exact | Rust expires exactly offered or waiting slots whose deadlines have arrived. |
| late_answer_rejected | The Rust answer guard rejects answers at or after the deadline. |
| duplicate_answer_rejected | The Rust answer guard rejects already answered slots. |
| dead_name_rejected | The Rust answer guard rejects another name. |
| answer_guards_total | The Rust answer, expiry and name-successor guards always terminate. |
| fresh_strict | A successful Rust name successor is strictly greater than its predecessor. |
| fresh_exhausted | The largest Rust name has no successor, so name allocation cannot wrap. |
| spec_duplicate_answer_rejected | After an accepted answer, the specification cannot replace it with another answer. |
| spec_late_answer_rejected | A late specified answer changes nothing. |
| spec_dead_name_rejected | An answer for another specified name changes nothing. |
| spec_timeout_retires | Every expired specified slot is answered, including an undelivered question. |
| server_table_bound | Every specified server transition preserves its table limit, assuming the initial bound. |
| server_name_monotone | Specified server transitions never decrease the next name. |
| spec_answer_preserves_name | A specified answer preserves its slot's name. |
| spec_timeout_preserves_name | A specified timeout preserves its slot's name. |

The Rust theorems use the regenerated Aeneas translation of the actual advance, matches_header, matches_write, answerable, expired and fresh functions. The other theorems use the independent specification. Image operations remain in that specification as an application model; the Rust engine has no image. No theorem was removed or admitted.

Command outputs follow. Commands ran from the repository root unless a working directory is stated. All cargo commands used the requested target directory and systemd scope. Heavy proof commands ran sequentially.

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo fmt -p fictionet-engines`

Exit status: 0.

No output.

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo test -p fictionet-engines`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
   Compiling fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus/engines)
    Finished `test` profile [optimized + debuginfo] target(s) in 0.55s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target/debug/deps/fictionet_engines-c2b388c386b1bd5b)

running 80 tests
test dns::tests::authority_and_resolver_preserve_the_query_and_both_address_families ... ok
test dns::tests::deadline_cancels_unsent_work_and_backpressure_preserves_inputs ... ok
test dns::tests::authority_refuses_unserved_names_and_preserves_output_backpressure ... ok
test dns::tests::case_and_compression_preserve_name_identity_and_wrong_record_owners_do_not_resolve ... ok
test http1::tests::a_final_response_cannot_preload_the_next_exchange ... ok
test dns::tests::malformed_truncated_and_query_packets_cannot_publish_an_address ... ok
test dns::tests::every_key_component_is_required_even_when_the_id_only_control_accepts ... ok
test dns::tests::hickory_reads_authority_answers_and_supplies_resolver_answers ... ok
test http1::tests::clean_end_before_a_final_response_is_an_error ... ok
test http1::tests::close_framed_response_completes_only_at_clean_end ... ok
test http1::tests::client_and_server_reuse_after_complete_exchanges ... ok
test http1::tests::connect_preserves_tunnel_bytes ... ok
test http1::tests::connect_response_keeps_tunnel_data_in_the_same_buffer ... ok
test http1::tests::informational_responses_keep_the_request_and_head_has_no_body ... ok
test http1::tests::incomplete_messages_fail_on_clean_end ... ok
test http1::tests::invalid_and_oversized_heads_never_reach_the_wire ... ok
test http1::tests::outgoing_bytes_after_a_body_boundary_are_withheld ... ok
test http1::tests::outgoing_bodies_preserve_input_at_every_command_cut ... ok
test http1::tests::preferring_length_over_chunked_changes_the_boundary ... ok
test http1::tests::tunnel_end_is_terminal_and_closes_the_wire_once ... ok
test http1::tests::unread_output_stops_further_input_pulls ... ok
test http2::tests::capacity_is_an_admission_limit_even_without_a_peer_limit ... ok
test http2::tests::half_closed_streams_consume_credit_until_both_ends_close ... ok
test http2::tests::idle_resets_and_invalid_identifiers_do_not_allocate ... ok
test http1::tests::ambiguous_lengths_fail_independently_of_segmentation ... ok
test http2::tests::local_refusal_preserves_every_field ... ok
test http2::tests::lowered_limits_preserve_existing_streams ... ok
test http2::tests::output_backpressure_preserves_the_next_input ... ok
test http2::tests::priority_never_creates_a_stream ... ok
test http2::tests::refused_received_identifiers_cannot_be_reused ... ok
test http2::tests::reservations_need_no_credit_but_activation_does ... ok
test http2::tests::reset_releases_credit_before_the_next_stream ... ok
test ip::tests::accepting_an_overlapping_fragment_breaks_the_reassembly_property ... ok
test ip::tests::an_overlap_discards_the_assembly_and_later_fragments_until_expiry ... ok
test ip::tests::arp_transmission_preserves_the_request_or_reply_and_addresses_the_link ... ok
test ip::tests::backpressure_preserves_the_next_input_and_controls_remain_live ... ok
test ip::tests::coverage_rejects_conflicting_ends_and_unrepresentable_ranges_transactionally ... ok
test ip::tests::every_fragment_order_reconstructs_the_original_without_copying ... ok
test ip::tests::every_truncation_is_rejected_without_a_partial_datagram ... ok
test ip::tests::ipv6_reassembly_is_order_independent_and_atomic_fragments_are_independent ... ok
test ip::tests::neighbor_messages_are_checked_before_delivery_and_atomic_fragments_are_rejected ... ok
test modbus::tests::client_deadlines_cover_unsent_and_unanswered_requests ... ok
test modbus::tests::deadlines_retire_offered_and_delivered_questions_without_reusing_names ... ok
test modbus::tests::exhausted_names_and_clock_boundaries_never_wrap ... ok
test modbus::tests::full_tables_hold_bytes_while_answers_for_other_questions_progress ... ok
test modbus::tests::questions_allow_one_valid_answer_and_drain_dead_commands ... ok
test modbus::tests::invalid_requests_do_not_mutate_storage_and_bad_headers_close ... ok
test modbus::tests::client_confirmation_is_independent_of_tcp_piece_boundaries ... ok
test modbus::tests::read_confirmations_require_the_requested_count_and_zero_padding ... ok
test modbus::tests::independent_client_and_server_preserve_the_process_image ... ok
test modbus::tests::same_transaction_does_not_authorize_an_unrelated_write_response ... ok
test modbus::tests::tcp_cuts_and_coalescing_preserve_transactions_and_backpressure ... ok
test ssh::tests::connection_messages_are_unavailable_before_authentication ... ok
test http1::tests::segmentation_preserves_every_message_boundary ... ok
test ssh::tests::passwords_have_the_utf8_encoding_required_by_the_authentication_protocol ... ok
test ssh::tests::window_credit_is_exact_and_wrapping_is_detected ... ok
test modbus::tests::read_limits_preserve_bit_order_register_order_and_padding ... ok
test ssh::tests::unsupported_versions_never_reach_key_exchange ... ok
test ssh::tests::algorithm_lists_require_a_common_method ... ok
test tls::tests::every_unverified_or_misaligned_finished_is_rejected ... ok
test udp::tests::silent_control_and_ip_error_prohibitions_suppress_only_rejections ... ok
test udp::tests::a_pending_output_prevents_pulls_and_draining_resumes_in_order ... ok
test ssh::tests::an_incorrect_algorithm_guess_discards_only_the_guessed_packet ... ok
test udp::tests::independent_checksums_accept_odd_even_and_absent_checksums ... ok
test udp::tests::invalid_lengths_and_corrupt_checksums_never_reach_a_port_or_icmp ... ok
test ssh::tests::authentication_tags_are_checked_before_service_transitions ... ok
test ssh::tests::key_exchange_authentication_and_channels_preserve_credit ... ok
test ssh::tests::unknown_messages_receive_unimplemented_without_changing_phase ... ok
test tls::tests::output_and_buffer_backpressure_do_not_consume_input ... ok
test ssh::tests::version_exchange_does_not_depend_on_input_cuts ... ok
test tls::tests::authenticated_application_data_is_withheld_until_peer_finished ... ok
test tls::tests::application_data_survives_both_directions_and_key_updates ... ok
test tls::tests::releasing_early_data_is_detected_by_the_application_gate_property ... ok
test tls::tests::key_update_with_trailing_bytes_cannot_replace_the_read_key ... ok
test tls::tests::invalid_record_tags_and_exhausted_sequences_never_release_application_bytes ... ok
test tls::tests::incorrect_finished_and_finished_crossing_a_key_boundary_never_connect ... ok
test udp::tests::every_port_is_delivered_or_rejected_according_to_membership ... ok
test tls::tests::declining_psk_still_requires_modes_and_the_last_extension_position ... ok
test tls::tests::trusted_rustls_peer_completes_handshake_for_arbitrary_transport_cuts ... ok
test tls::tests::openssl_and_curl_can_request_and_receive_https ... ok

test result: ok. 80 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.01s

   Doc-tests fictionet_engines

running 0 tests

test result: ok. 0 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo clippy -p fictionet-engines --all-targets --no-deps`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
    Checking fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus/engines)
warning: large size difference between variants
  --> engines/src/modbus.rs:34:1
   |
34 | / pub enum WireOutput {
35 | |     Send(Packet),
   | |     ------------ the largest variant contains at least 280 bytes
36 | |     Closed(Error),
   | |     ------------- the second-largest variant contains at least 1 bytes
37 | | }
   | |_^ the entire enum is at least 288 bytes
   |
help: consider boxing the large fields or introducing indirection in some other way to reduce the total size of the enum
  --> engines/src/modbus.rs:35:5
   |
35 |     Send(Packet),
   |     ^^^^^^^^^^^^
   = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#large_enum_variant
   = note: `#[warn(clippy::large_enum_variant)]` on by default

warning: large size difference between variants
  --> engines/src/modbus.rs:44:1
   |
44 | / pub enum ClientEvent {
45 | |     Reply(Packet),
   | |     ------------- the largest variant contains at least 280 bytes
46 | |     Rejected(Error),
   | |     --------------- the second-largest variant contains at least 1 bytes
47 | |     Closed(Error),
48 | | }
   | |_^ the entire enum is at least 288 bytes
   |
help: consider boxing the large fields or introducing indirection in some other way to reduce the total size of the enum
  --> engines/src/modbus.rs:45:5
   |
45 |     Reply(Packet),
   |     ^^^^^^^^^^^^^
   = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#large_enum_variant

warning: large size difference between variants
  --> engines/src/modbus.rs:60:1
   |
60 | / pub enum ServerEvent {
61 | |     Request { id: u64, packet: Packet },
   | |     ----------------------------------- the largest variant contains at least 288 bytes
62 | |     Closed(Error),
   | |     ------------- the second-largest variant contains at least 1 bytes
63 | | }
   | |_^ the entire enum is at least 296 bytes
   |
help: consider boxing the large fields or introducing indirection in some other way to reduce the total size of the enum
  --> engines/src/modbus.rs:61:5
   |
61 |     Request { id: u64, packet: Packet },
   |     ^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^^
   = help: for further information visit https://rust-lang.github.io/rust-clippy/rust-1.99.0/index.html#large_enum_variant

warning: `fictionet-engines` (lib) generated 3 warnings
warning: `fictionet-engines` (lib test) generated 3 warnings (3 duplicates)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.61s
```

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo doc -p fictionet-engines --no-deps`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
 Documenting fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus/engines)
    Finished `dev` profile [unoptimized + debuginfo] target(s) in 0.23s
   Generated /home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target/doc/fictionet_engines/index.html
```

`CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo bench -p fictionet-engines`

Exit status: 0.

```text
warning: constant `PEM_DASHES` is never used
    --> protocols/src/x509.rs:1734:7
     |
1734 | const PEM_DASHES: &[u8] = b"-----";
     |       ^^^^^^^^^^
     |
     = note: `#[warn(dead_code)]` (part of `#[warn(unused)]`) on by default

warning: `fictionet-protocols` (lib) generated 1 warning
   Compiling fictionet-engines v0.1.0 (/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus/engines)
    Finished `bench` profile [optimized] target(s) in 1.46s
     Running unittests src/lib.rs (/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target/release/deps/fictionet_engines-f17c7cda43c67200)

running 80 tests
test dns::tests::authority_and_resolver_preserve_the_query_and_both_address_families ... ignored
test dns::tests::authority_refuses_unserved_names_and_preserves_output_backpressure ... ignored
test dns::tests::case_and_compression_preserve_name_identity_and_wrong_record_owners_do_not_resolve ... ignored
test dns::tests::deadline_cancels_unsent_work_and_backpressure_preserves_inputs ... ignored
test dns::tests::every_key_component_is_required_even_when_the_id_only_control_accepts ... ignored
test dns::tests::hickory_reads_authority_answers_and_supplies_resolver_answers ... ignored
test dns::tests::malformed_truncated_and_query_packets_cannot_publish_an_address ... ignored
test http1::tests::a_final_response_cannot_preload_the_next_exchange ... ignored
test http1::tests::ambiguous_lengths_fail_independently_of_segmentation ... ignored
test http1::tests::clean_end_before_a_final_response_is_an_error ... ignored
test http1::tests::client_and_server_reuse_after_complete_exchanges ... ignored
test http1::tests::close_framed_response_completes_only_at_clean_end ... ignored
test http1::tests::connect_preserves_tunnel_bytes ... ignored
test http1::tests::connect_response_keeps_tunnel_data_in_the_same_buffer ... ignored
test http1::tests::incomplete_messages_fail_on_clean_end ... ignored
test http1::tests::informational_responses_keep_the_request_and_head_has_no_body ... ignored
test http1::tests::invalid_and_oversized_heads_never_reach_the_wire ... ignored
test http1::tests::outgoing_bodies_preserve_input_at_every_command_cut ... ignored
test http1::tests::outgoing_bytes_after_a_body_boundary_are_withheld ... ignored
test http1::tests::preferring_length_over_chunked_changes_the_boundary ... ignored
test http1::tests::segmentation_preserves_every_message_boundary ... ignored
test http1::tests::tunnel_end_is_terminal_and_closes_the_wire_once ... ignored
test http1::tests::unread_output_stops_further_input_pulls ... ignored
test http2::tests::capacity_is_an_admission_limit_even_without_a_peer_limit ... ignored
test http2::tests::half_closed_streams_consume_credit_until_both_ends_close ... ignored
test http2::tests::idle_resets_and_invalid_identifiers_do_not_allocate ... ignored
test http2::tests::local_refusal_preserves_every_field ... ignored
test http2::tests::lowered_limits_preserve_existing_streams ... ignored
test http2::tests::output_backpressure_preserves_the_next_input ... ignored
test http2::tests::priority_never_creates_a_stream ... ignored
test http2::tests::refused_received_identifiers_cannot_be_reused ... ignored
test http2::tests::reservations_need_no_credit_but_activation_does ... ignored
test http2::tests::reset_releases_credit_before_the_next_stream ... ignored
test ip::tests::accepting_an_overlapping_fragment_breaks_the_reassembly_property ... ignored
test ip::tests::an_overlap_discards_the_assembly_and_later_fragments_until_expiry ... ignored
test ip::tests::arp_transmission_preserves_the_request_or_reply_and_addresses_the_link ... ignored
test ip::tests::backpressure_preserves_the_next_input_and_controls_remain_live ... ignored
test ip::tests::coverage_rejects_conflicting_ends_and_unrepresentable_ranges_transactionally ... ignored
test ip::tests::every_fragment_order_reconstructs_the_original_without_copying ... ignored
test ip::tests::every_truncation_is_rejected_without_a_partial_datagram ... ignored
test ip::tests::ipv6_reassembly_is_order_independent_and_atomic_fragments_are_independent ... ignored
test ip::tests::neighbor_messages_are_checked_before_delivery_and_atomic_fragments_are_rejected ... ignored
test modbus::tests::client_confirmation_is_independent_of_tcp_piece_boundaries ... ignored
test modbus::tests::client_deadlines_cover_unsent_and_unanswered_requests ... ignored
test modbus::tests::deadlines_retire_offered_and_delivered_questions_without_reusing_names ... ignored
test modbus::tests::exhausted_names_and_clock_boundaries_never_wrap ... ignored
test modbus::tests::full_tables_hold_bytes_while_answers_for_other_questions_progress ... ignored
test modbus::tests::independent_client_and_server_preserve_the_process_image ... ignored
test modbus::tests::invalid_requests_do_not_mutate_storage_and_bad_headers_close ... ignored
test modbus::tests::questions_allow_one_valid_answer_and_drain_dead_commands ... ignored
test modbus::tests::read_confirmations_require_the_requested_count_and_zero_padding ... ignored
test modbus::tests::read_limits_preserve_bit_order_register_order_and_padding ... ignored
test modbus::tests::same_transaction_does_not_authorize_an_unrelated_write_response ... ignored
test modbus::tests::tcp_cuts_and_coalescing_preserve_transactions_and_backpressure ... ignored
test ssh::tests::algorithm_lists_require_a_common_method ... ignored
test ssh::tests::an_incorrect_algorithm_guess_discards_only_the_guessed_packet ... ignored
test ssh::tests::authentication_tags_are_checked_before_service_transitions ... ignored
test ssh::tests::connection_messages_are_unavailable_before_authentication ... ignored
test ssh::tests::key_exchange_authentication_and_channels_preserve_credit ... ignored
test ssh::tests::passwords_have_the_utf8_encoding_required_by_the_authentication_protocol ... ignored
test ssh::tests::unknown_messages_receive_unimplemented_without_changing_phase ... ignored
test ssh::tests::unsupported_versions_never_reach_key_exchange ... ignored
test ssh::tests::version_exchange_does_not_depend_on_input_cuts ... ignored
test ssh::tests::window_credit_is_exact_and_wrapping_is_detected ... ignored
test tls::tests::application_data_survives_both_directions_and_key_updates ... ignored
test tls::tests::authenticated_application_data_is_withheld_until_peer_finished ... ignored
test tls::tests::declining_psk_still_requires_modes_and_the_last_extension_position ... ignored
test tls::tests::every_unverified_or_misaligned_finished_is_rejected ... ignored
test tls::tests::incorrect_finished_and_finished_crossing_a_key_boundary_never_connect ... ignored
test tls::tests::invalid_record_tags_and_exhausted_sequences_never_release_application_bytes ... ignored
test tls::tests::key_update_with_trailing_bytes_cannot_replace_the_read_key ... ignored
test tls::tests::openssl_and_curl_can_request_and_receive_https ... ignored
test tls::tests::output_and_buffer_backpressure_do_not_consume_input ... ignored
test tls::tests::releasing_early_data_is_detected_by_the_application_gate_property ... ignored
test tls::tests::trusted_rustls_peer_completes_handshake_for_arbitrary_transport_cuts ... ignored
test udp::tests::a_pending_output_prevents_pulls_and_draining_resumes_in_order ... ignored
test udp::tests::every_port_is_delivered_or_rejected_according_to_membership ... ignored
test udp::tests::independent_checksums_accept_odd_even_and_absent_checksums ... ignored
test udp::tests::invalid_lengths_and_corrupt_checksums_never_reach_a_port_or_icmp ... ignored
test udp::tests::silent_control_and_ip_error_prohibitions_suppress_only_rejections ... ignored

test result: ok. 0 passed; 0 failed; 80 ignored; 0 measured; 0 filtered out; finished in 0.00s
```

`lake build`, in verification/aeneas/engines/modbus.

Exit status: 0.

```text
✔ [3593/3597] Built Spec (1.9s)
✔ [3595/3597] Built Proofs (1.5s)
Build completed successfully (3597 jobs).
```

Charon extracted the six actual Rust guards with --preset=aeneas --error-on-warnings from engines/src/lib.rs, using nightly-2026-09-17 dependency metadata built with cargo build -p fictionet-engines --target x86_64-unknown-linux-gnu --ignore-rust-version in the required scope and target directory. The dependency build exited successfully. The final extraction exited successfully with no output.

The final Aeneas invocation used -backend lean -loops-to-rec -impl-namespace -no-progress-bar -warnings-as-errors -abort-on-error and wrote into the proof folder's .lake directory. Its unchanged generated output was copied to ModbusEngine.lean through the file tool. Exit status: 0.

```text
[Info ] Imported: verification/aeneas/engines/modbus/.lake/modbus_engine.llbc
[Info ] Generated: verification/aeneas/engines/modbus/.lake/ModbusEngine.lean
[Info ] Total execution time: 0.250173 seconds
```

An earlier additional strict command, `CARGO_TARGET_DIR=/home/souvik/Projects/amlalabs/.fictionet-comp-work/io-modbus-target systemd-run --user --scope --quiet --slice=fictionet-build.slice -p MemoryMax=16G cargo clippy -p fictionet-engines --all-targets --no-deps -- -D warnings`, exited with status 101. Its diagnostics included:

```text
error: large size difference between variants
  --> engines/src/modbus.rs:34:1
error: large size difference between variants
  --> engines/src/modbus.rs:44:1
error: large size difference between variants
  --> engines/src/modbus.rs:60:1
error: could not compile `fictionet-engines` (lib) due to 3 previous errors
error: could not compile `fictionet-engines` (lib test) due to 3 previous errors
```

This last block is an excerpt of the strict command's output. The ordinary Clippy output above contains its complete enum-size diagnostics. No lint suppression, allocation or padding was added. Earlier Lean builds exposed reserved identifiers, missing decidable equality and incomplete proof tactics; those specification and proof errors were corrected. No Rust behavior test failed, changed expectation, or was skipped.

Anything that did not fit:

- Strict warning-free Clippy conflicts with these bounded, allocation-free packet enums: their packet arms are much larger than their error arms. Ordinary Clippy succeeds with the three warnings shown above.
- The pre-existing unused PEM_DASHES warning remains in protocols. No protocol code was changed.
- cargo bench runs the standard test harness in benchmark mode. It reports the ordinary tests ignored because there are no benchmark functions. All eighty tests run under cargo test; no performance measurement was obtained.
- cargo fmt sorted engines/src/lib.rs, and cargo refreshed stale dependency edges in Cargo.lock. Both unrelated changes were restored exactly. There are no retained changes outside the Modbus implementation, tests and proof folder. Temporary commit messages were removed.

Anything left unproved:

- Full client and server Rust SM and Source refinement against the specification, including parser-dependent transitions, terminal notifications and table mutations.
- Receiver implementation refinement, segmentation invariance and byte serialization against the independent framing specification.
- Totality, allocation bounds, memory safety and arithmetic safety for the entire parser-dependent Rust call graph.
- End-to-end TCP integration, scheduling fairness and performance bounds.

The seven existing Modbus behavior properties were retained under the new interface. Application image behavior is exercised by answering through rmodbus, and independent rmodbus clients validate the responses. Five added properties cover answer correlation and uniqueness, deadlines before and after event delivery, dead names, full-table backpressure, independent progress, command draining, terminal notifications, client timeouts, and counter and clock exhaustion.
