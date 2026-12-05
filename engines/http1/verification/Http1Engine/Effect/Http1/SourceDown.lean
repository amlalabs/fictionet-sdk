module
public import Http1Engine.Effect.Http1.GiveDown
@[expose] public section

/-! # Effect lemma for `Http1.SourceDownCommand.next` -/

open Aeneas Aeneas.Std Result fictionet_engine_http1

namespace Http1EngineRuns

set_option autoImplicit false

variable {B H K C : Type} {HEAD LINES PENDING USER WIRE : Usize}
variable (aR : core.convert.AsRef B (Slice U8)) (aM : core.convert.AsMut B (Slice U8))
  (cB : core.clone.Clone B) (hH : fields.Head H)
  (kK : fictionet_proto_http1.http1.send.Knowledge K) (cC : Clock C)

/-- Exact equation for `Http1`'s `SourceDownCommand.next`. -/
theorem source_down_next_eq (s : Http1 B H K C HEAD LINES PENDING USER WIRE) :
    Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC s =
      rules.Http1.give_down aR aM cB hH kK cC s := rfl

theorem http1_give_down_core (s : Http1 B H K C HEAD LINES PENDING USER WIRE)
    {r : Option (fictionet_codec.machine.Down (fictionet_interface_byte_stream.Command B)) ×
      Http1 B H K C HEAD LINES PENDING USER WIRE}
    (h : Http1.Insts.Fictionet_codecMachineSourceDownCommand.next aR aM cB hH kK cC s = ok r) :
    SameCore s r.2 ∧ r.2.user = s.user := by
  rw [source_down_next_eq] at h
  cases (give_down_iff aR aM cB hH kK cC s r.2 r.1).mp h with
  | empty _ _ hs' | octetsSplit _ _ _ _ _ _ _ _ _ _ _ _ _ hs'
  | octetsWhole _ _ _ _ _ _ _ _ _ _ _ _ hs' | finish _ _ _ _ _ hs' | close _ _ _ _ _ hs' =>
    rw [hs']; exact ⟨SameCore.of_rfl, rfl⟩

end Http1EngineRuns
