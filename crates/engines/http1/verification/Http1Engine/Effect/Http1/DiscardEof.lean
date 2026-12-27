module
public import Http1Engine.Effect.Http1.Shared
import all FictionetEngineHttp1.Groups.rules_Http1_discard_eof
@[expose] public section

/-! # Effect lemma for `rules.Http1.discard_eof` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

section DiscardEofEffect

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `rules.Http1.discard_eof`. -/
theorem discard_eof_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    rules.Http1.discard_eof aR aM cB hH kK cC s =
    rules.Http1.finish_closure aR aM cB hH kK cC
      { s with read := .Ended, connection := { s.connection with peer_ended := true } } false := by rfl

/-- Pure operational effect of `rules.Http1.discard_eof`. -/
theorem discard_eof_effect (s s' : Http1 B H K C HEAD LINES PENDING USER WIRE)
    (h : rules.Http1.discard_eof aR aM cB hH kK cC s = ok s') :
    rules.Http1.finish_closure aR aM cB hH kK cC
      { s with read := .Ended, connection := { s.connection with peer_ended := true } } false = ok s' := by
  rw [discard_eof_eq] at h; exact h

end DiscardEofEffect

end Http1EngineRuns
