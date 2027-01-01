import StackProofs.Acceptance.Written.Steps

/-! # Each step follows from those before it

`Follows`: TCP's rules for one event allow each step of a log, after what went and came before it. It can be decided. -/

open Aeneas Aeneas.Std Result fictionet_core
open TcpProtoSpec TcpProtoSpec.Decide TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.R3Witnesses
open TcpProtoSpec.Satisfiable (wire rx mss1460)

set_option autoImplicit false

namespace StackAccept.Written

open HeldBack (host key agreed)

/-- These come before the instance that would go through every number or word. -/
instance (priority := high) decExistsLT {P : Nat → Prop} [DecidablePred P] {n : Nat} : Decidable (∃ k < n, P k) :=
  Nat.decidableExistsLT n

instance (priority := high) decExistsMem {α : Type} {P : α → Prop} [DecidablePred P] {l : List α} : Decidable (∃ x ∈ l, P x) :=
  List.decidableBEx P l

section
variable {t : Nat} {seq ack : UInt32} {flags w room : Nat} {data : Bytes} {ect : Bool} {nxt : UInt32}

instance {Q : UInt32 → Prop} : Decidable (∀ y, (goesTx t seq ack flags data ect room).loc.held y = true → Q y) :=
  isTrue fun _ held => nomatch held

theorem no_sack : (goesTx t seq ack flags data ect room).seg.sackValues = [] := by
  unfold goesTx; cases isSyn flags <;> rfl

instance {Q : List SackBlock → Prop} : Decidable (∀ bs ∈ (goesTx t seq ack flags data ect room).seg.sackValues, Q bs) :=
  isTrue (by simp [no_sack])

theorem tolerated : OptionsTolerated (optionArea (comesRx t seq ack flags w data nxt room).bytes)
    (comesRx t seq ack flags w data nxt room).seg.options := by
  apply Wire.tolerated_of_parse
  have area : optionArea (comesRx t seq ack flags w data nxt room).bytes = if isSyn flags then mss1460 else [] := by
    unfold comesRx
    cases isSyn flags <;> simp [rx, wire, optionArea, headerLen, byteAt, fixedHeaderLen, beBytes, List.range_succ, mss1460]
  have options : (comesRx t seq ack flags w data nxt room).seg.options = if isSyn flags then [.mss 1460] else [] := by
    unfold comesRx; cases isSyn flags <;> rfl
  rw [area, options]
  cases isSyn flags <;> decide +kernel

instance {net cfg a p} : Decidable (SendOk net cfg a p (goesTx t seq ack flags data ect room)) := by
  unfold SendOk SendRules
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals first | infer_instance | (split <;> infer_instance)

instance : Decidable (OptionsTolerated (optionArea (comesRx t seq ack flags w data nxt room).bytes)
    (comesRx t seq ack flags w data nxt room).seg.options) :=
  isTrue tolerated

instance {net cfg a p} : Decidable (RecvOk net cfg a p (comesRx t seq ack flags w data nxt room)) := by
  unfold RecvOk Received
  repeat' refine @instDecidableAnd _ _ ?_ ?_
  all_goals infer_instance

instance {net cfg a p} : Decidable (EventOk net cfg a (p, .sent (goesTx t seq ack flags data ect room))) := by
  unfold EventOk; infer_instance

instance {net cfg a p} : Decidable (EventOk net cfg a (p, .received (comesRx t seq ack flags w data nxt room))) := by
  unfold EventOk; infer_instance

instance {net cfg a p} : Decidable (EventOk net cfg a (p, .cwndReduced t)) := by
  unfold EventOk; infer_instance

end

/-- The rules for the event of a step, if it has one, after the events `p`. -/
def Move.Fits (p : List Event) (s : Move) : Prop :=
  match s.entry.event? with
  | some e => EventOk exNet (host key) agreed (p, e)
  | none => True

instance {p : List Event} {s : Move} : Decidable (s.Fits p) := by
  cases s <;> dsimp only [Move.Fits, Move.entry, Entry.event?] <;> infer_instance

/-- Each step of a log follows from those before it. -/
def Follows (steps : List Move) : Prop := ∀ i < steps.length, ∀ s, steps[i]? = some s → s.Fits (proj ((logOf steps).take i))

instance {steps : List Move} : Decidable (Follows steps) := by unfold Follows; infer_instance

end StackAccept.Written
