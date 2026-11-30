import HttpSemantics.Witnesses.Fixtures

section

namespace HttpSemantics.Examples
#print axioms complete_http1_te_sent
#print axioms forwarded_multiplex_response
#print axioms forwarded_source_length_rejected
#print axioms complete_http1_response_choices
#print axioms complete_http1_chunked_trailer_sent
#print axioms forwarded_trailer_choices
#print axioms advertised_trailer_discard_rejected
#print axioms complete_http1_connection_rejected
#print axioms complete_http1_framing_rejected
#print axioms complete_http10_interim_rejected
#print axioms forwarded_multiplex_repair_rejected
#print axioms complete_options_type_absent
#print axioms complete_http1_control_syntax
#print axioms complete_request_context_rejected
#print axioms complete_response_sent
#print axioms same_fields_self
#print axioms forwarded_cr_repaired
#print axioms forwarded_transfer_length_removed

#print axioms forwarded_invalid_length_rejected
#print axioms forwarded_transfer_length_rejected
#print axioms server_method_roles
#print axioms complete_options_type_rejected
#print axioms complete_trailer_permission_rejected

#print axioms connect_request_length
#print axioms forwarded_host_retention
#print axioms host_translation_conflict
#print axioms host_translation_counterexample_rejected
#print axioms received_interim_parsing
#print axioms actual_element_lengths
#print axioms complete_send_connection_rejected
#print axioms forwarded_cr_rejected
#print axioms safe_control_choices
#print axioms singleton_across_sections
#print axioms request_body_framing
#print axioms length_forwarding_versions
#print axioms optional_authority_requests
#print axioms query_without_path
#print axioms query_control_sent
#print axioms target_authority_context
#print axioms interim_forwarding_choices
#print axioms malformed_requires_output
#print axioms combined_example
#print axioms field_boundaries
#print axioms repair_example
#print axioms length_example
#print axioms length_capacity_example
#print axioms list_example
#print axioms trailing_empty_example
#print axioms interior_empty_example
#print axioms empty_members_do_not_count
#print axioms quoted_plain
#print axioms quoted_date_example
#print axioms quoted_pair_example
#print axioms method_examples
#print axioms status_example
#print axioms version_whitespace
#print axioms h2_minimum
#print axioms request_examples
#print axioms te_examples
#print axioms uri_rejections
#print axioms sender_length_rejections
#print axioms repeated_authority_choice
#print axioms malformed_error_choices
#print axioms connect_examples
#print axioms framing_examples
#print axioms completion_examples
#print axioms authority_examples
#print axioms empty_get_message
#print axioms data_after_trailers_rejected

end HttpSemantics.Examples

end
