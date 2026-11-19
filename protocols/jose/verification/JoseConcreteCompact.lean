module

public import JoseSharedBase64Encode
public import JoseSharedBase64Decode
public import JoseDecodeSound

@[expose] public section

open Aeneas.Std Result Wire fictionet_proto_jose

namespace JoseCodec

abbrev sharedBase64 := indexed.JsonBase64.Insts.Fictionet_proto_joseCompactBase64Url

/-- The concrete compact decoder accepts exactly the canonical envelope
with an Ed25519-sized signature and enough destination space. -/
theorem shared_compact_acceptance (wire header payload : Slice U8) :
    (∃ result header' payload',
      compact.decode_jws sharedBase64 wire header payload = ok (.Ok result, header', payload')) ↔
    ∃ h p s, wire.val = JoseProtoSpec.compact JoseProtoSpec.base64url h p s ∧
      s.length = 64 ∧ h.length ≤ header.val.length ∧ p.length ≤ payload.val.length :=
  translated_compact_acceptance sharedBase64 JoseProtoSpec.base64url shared_decodes64
    shared_decodesOnly64 JoseProtoSpec.base64url_no_dot wire header payload

/-- The initialized prefix of the concrete compact encoder decodes back
to the original header, payload and signature. -/
theorem shared_compact_roundtrip (inputHeader inputPayload output header payload : Slice U8)
    (signature : Array U8 64#usize)
    (cap : (JoseProtoSpec.compact JoseProtoSpec.base64url
      inputHeader.val inputPayload.val signature.val).length ≤ output.val.length)
    (headerFits : inputHeader.val.length ≤ header.val.length)
    (payloadFits : inputPayload.val.length ≤ payload.val.length) :
    ∃ stop wire received decoded header' payload',
      compact.encode_jws sharedBase64 inputHeader inputPayload signature output = ok (.Ok stop, wire) ∧
      received.val = wire.val.take stop.val ∧
      compact.decode_jws sharedBase64 received header payload = ok (.Ok decoded, header', payload') ∧
      header'.val.take decoded.header_bytes.val = inputHeader.val ∧
      payload'.val.take decoded.payload_bytes.val = inputPayload.val ∧
      decoded.signature.val = signature.val :=
  translated_compact_roundtrip sharedBase64 JoseProtoSpec.base64url json_base64_encodes
    shared_decodes64 JoseProtoSpec.base64url_no_dot inputHeader inputPayload output header payload
    signature cap headerFits payloadFits

end JoseCodec
