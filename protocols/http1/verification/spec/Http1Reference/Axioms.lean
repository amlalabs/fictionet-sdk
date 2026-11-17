import Http1Reference.Obligations
import Http1Reference.Bounds

/-!
# What the reference codec's theorems rest on

Each line prints the axioms under one theorem. Only `propext`, `Classical.choice`
and `Quot.sound` may appear.
-/

open Http1Spec.Ref

#print axioms ref_codec
#print axioms ref_understandsChunked
#print axioms ref_ignoresEmptyLine
#print axioms ref_requestLines
#print axioms ref_clientObsFold
#print axioms ref_clientNoRequestLines
#print axioms ref_streams
#print axioms ref_request
#print axioms ref_response
#print axioms ref_requestHeadOnly
#print axioms ref_responseHeadOnly
#print axioms ref_requestSound
#print axioms ref_responseSound
#print axioms ref_requestComplete
#print axioms ref_responseComplete
#print axioms requestOpen_wait_start
#print axioms requestOpen_head_bound
#print axioms responseOpen_head_bound
#print axioms serverConfig_ok
#print axioms clientConfig_ok

/-- The reference codec meets the obligations for the server and the client
configurations of `Config.lean`. -/
theorem ref_codec_server : Http1Spec.Interface.CodecObligations refDec serverConfig true refEnc :=
  ref_codec serverConfig true serverConfig_ok

theorem ref_codec_client : Http1Spec.Interface.CodecObligations refDec clientConfig false refEnc :=
  ref_codec clientConfig false clientConfig_ok

#print axioms ref_codec_server
#print axioms ref_codec_client
