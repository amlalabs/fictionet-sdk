import RestsOnFoundations
import JsonProofs.Lemmas.Base64SimdRefines
import JsonProofs.Lemmas.Base64Refines
import JsonProofs.Lemmas.Base64EncodeEntry
import JsonProofs.Lemmas.StringScanFast
import JsonProofs.Lemmas.StringScan
import JsonProofs.Lemmas.ParserBounds
import JsonProofs.Lemmas.ParserReplay
import JsonProofs.Lemmas.DocumentRoundtrip
import JsonProofs.Lemmas.StringSimdMask
import JsonProofs.Lemmas.StringSimdPrefix
import JsonProofs.Lemmas.StringPlainRun
import JsonProofs.Top.Base64Rfc
import JsonProofs.Top.JsonRfc

/-! The release theorems of the library `protoJson`: each rests on Lean's
foundations alone (`RestsOnFoundations`). -/

#rests_on_foundations
  JsonProtoSpec.Base64.decode_block_refines
  JsonProtoSpec.Base64.decode_buffer_refines
  JsonProtoSpec.Base64.encode_block_refines
  JsonProtoSpec.Base64.encode_buffer_refines
  JsonProtoSpec.Base64.encode_decode_roundtrip
  JsonProtoSpec.scan_string_loop_eq_reference
  JsonProtoSpec.scan_string_spec
  JsonProtoSpec.scan_string_iff
  JsonProtoSpec.Runtime.child_stages
  JsonProtoSpec.Runtime.canonical_decode_iff
  JsonProtoSpec.Runtime.general_decode_iff
  JsonProtoSpec.Runtime.encode_decode_roundtrip
  JsonProtoSpec.StringSimd.first_special_exact
  JsonProtoSpec.StringSimd.first_special_spec
  JsonProtoSpec.StringSimd.vector_plain_prefix_spec
  JsonProtoSpec.reference_advance_plain
  JsonProtoSpec.scan_plain_run_eq_loop
  JsonBase64Rfc.encode_rfc
  JsonBase64Rfc.decode_rfc
  JsonBase64Rfc.roundtrip_rfc
  JsonRfc.decode_ijson
  JsonRfc.decode_canonical_ijson
  JsonRfc.decode_complete
