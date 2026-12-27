module
public import Http1Engine.Effect.Http1.Shared
public import Http1Engine.Effect.Fields.Tail
import all FictionetEngineHttp1.Groups.Http1_octets
@[expose] public section

/-! # Effect lemma for `Http1.octets` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `Http1.octets`. -/
theorem http1_octets_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.octets aR aM cB hH kK cC s =
      (match s.segment with
      | none => (do
        let sl ← lift (Array.to_slice (Std.Array.empty Std.U8))
        fictionet_proto_http1.http1.decoder.Decoder.octets s.decoder sl)
      | some held => (do
        let sl ← fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes
        let sl1 ← fields.tail sl s.head_at
        fictionet_proto_http1.http1.decoder.Decoder.octets s.decoder sl1)) := by rfl

theorem http1_octets_of_held (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    {held : Held B} {s0 s1 bytes : Slice U8} {at0 : Usize}
    (hseg : s.segment = some held) (hat : s.head_at = at0)
    (hbytes0 : fictionet_core.byte_stream.octets.Octets.bytes aR held.bytes = ok s0)
    (htail : fields.tail s0 at0 = ok s1)
    (hoct : fictionet_proto_http1.http1.decoder.Decoder.octets s.decoder s1 = ok bytes) :
    Http1.octets aR aM cB hH kK cC s = ok bytes := by
  rw [http1_octets_eq, hseg, hat]; dsimp only
  simp only [hbytes0, bind_ok, htail, hoct]

end Http1EngineRuns
