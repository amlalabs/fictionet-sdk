import TcpProtoSpec.Decide
import TcpProtoSpec.Endpoint

/-! # Rules of TCP that can be decided for one log -/

set_option autoImplicit false

namespace StackAccept.Written

open TcpProtoSpec TcpProtoSpec.Decide

variable {M : Type} {a : Agreed} {tr : List (Entry M)}

/-- Decides a rule for each entry with those before it. -/
macro "by_entry" rule:ident : tactic => `(tactic| (
  unfold $rule
  refine @List.decidableBAll _ _ (fun pe => ?_) _
  obtain ⟨_, e⟩ := pe
  cases e <;> dsimp only <;> try infer_instance))

instance : Decidable (UserCallsStateOk a tr) := by
  by_entry UserCallsStateOk
  rename_i c; cases c <;> dsimp only <;> infer_instance

instance : Decidable (SynRequiresOpenOk a tr) := by by_entry SynRequiresOpenOk

instance : Decidable (SendDataOk a tr) := by by_entry SendDataOk

instance {cfg : EndpointConfig} : Decidable (PushOk cfg a tr) := by
  unfold PushOk
  refine @instDecidableForall _ _ inferInstance ?_
  refine @List.decidableBAll _ _ (fun pe => ?_) _
  obtain ⟨_, e⟩ := pe
  cases e <;> dsimp only <;> infer_instance

instance {net cfg} : Decidable (IsnClockDrivenOk net cfg a tr false) := by
  unfold IsnClockDrivenOk IsnFormulaOk
  refine @instDecidableForall _ _ inferInstance ?_
  refine @List.decidableBAll _ _ (fun pe => ?_) _
  obtain ⟨_, e⟩ := pe
  cases e <;> dsimp only <;> infer_instance

instance {s : Segment} {c : CongestionVars} {i : Nat} : Decidable (CwndOctetOk a tr s c i) := by
  unfold CwndOctetOk; infer_instance

instance : Decidable (CwndBoundOk a tr) := by by_entry CwndBoundOk

instance {p : RtoProfile} {t : Nat} : Decidable (ExpiryAfterSend p a tr t) :=
  decidable_of_iff (∀ y, earliestOutstanding a (proj tr) = some y → ∀ last, lastSend p a tr y = some last →
      (last.1 : Rat) + last.2 ≤ t)
    ⟨fun h y _ _ first last => h y first _ last, fun h y first _ is => h y _ _ first is⟩

instance {p : RtoProfile} {t : Nat} : Decidable (TimeoutCountTakesTime p a tr t) :=
  decidable_of_iff ((sndState a (proj tr)).synAcked = true → zeroWindowRegime a (proj tr) = false →
      ∀ y, earliestRtoPosition a tr = some y → ∀ since, rtoStallSince a tr y = some since →
        (since : Rat) + rtoBackoffFrom p p.floor (retransmissionTimeouts a tr y + 1) ≤ (t : Rat) + p.floor)
    ⟨fun h y since up open_ first stood => h up open_ y first since stood,
      fun h up open_ y first since stood => h y since up open_ first stood⟩

instance {p : RtoProfile} : Decidable (TimerExpiryOk p a tr) := by by_entry TimerExpiryOk

instance {pc : Option CongestionVars} {c : CongestionVars} : Decidable (CongestionStepOk a tr pc c) := by
  unfold CongestionStepOk
  cases pc <;> dsimp only
  · infer_instance
  · cases lastTrigger tr with
    | none => dsimp only; infer_instance
    | some last => obtain ⟨j, e⟩ := last; cases e <;> dsimp only <;> infer_instance

/-- The segment that came at `l`, if one did. -/
def cameIn (tr : List (Entry M)) (l : Nat) : Option Rx := tr[l]?.bind fun | .received r _ => some r | _ => none

theorem cameIn_iff {l : Nat} {r : Rx} : cameIn tr l = some r ↔ ∃ m, tr[l]? = some (.received r m) := by
  simp only [cameIn, Option.bind_eq_some_iff]
  refine ⟨fun ⟨e, at_, is⟩ => ?_, fun ⟨m, at_⟩ => ⟨_, at_, rfl⟩⟩
  cases e <;> cases is
  exact ⟨_, at_⟩

instance {y : UInt32} {k j : Nat} : Decidable (sameStall a tr y k j) :=
  decidable_of_iff (k < j ∧ (∀ l < j + 1, k ≤ l → outstanding (sndState a (proj (tr.take l))) y = true ∧
      (sndState a (proj (tr.take l))).una = (sndState a (proj (tr.take j))).una) ∧
      ∀ l < j, k ≤ l → ∀ r, cameIn tr l = some r → r.seg.header.flags.ack = true → r.d.action = .process →
        zeroWindowRegime a (proj (tr.take l)) = false ∧ zeroWindowRegime a (proj (tr.take (l + 1))) = false) (by
    unfold sameStall; simp only [cameIn_iff]; grind)

instance {k j : Nat} : Decidable (sameProbeStall a tr k j) :=
  decidable_of_iff (k < j ∧ (windowProbes a (tr.take k)).2.2.isSome = true ∧
      ∀ l < j, k ≤ l → ∀ r, cameIn tr l = some r → r.seg.header.flags.ack = true → r.d.action ≠ .process) (by
    unfold sameProbeStall; simp only [cameIn_iff]; grind)

end StackAccept.Written
