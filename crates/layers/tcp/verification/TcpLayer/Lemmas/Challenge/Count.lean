import RfcFormTcpReading

/-! # The challenge ACKs a log answered since a window start

RFC 5961 section 7 limits the challenge ACKs sent in an interval.
`challengeCountSince lcfg a tr start` counts the arrivals of the log `tr`
answered with a challenge ACK (`challengeAnswered`) at or after `start`. It
bounds a row's native count of the current window, so it lives below the
row invariant (`TcpLayerTopInv`).
-/

open Aeneas Aeneas.Std
open TcpProtoSpec TcpProtoSpec.HostCalls

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataRfcRx

/-- Count prior challenge decisions at or after the native window start. -/
def challengeCountSince {M : Type} (lcfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (start : Nat) : Nat :=
  ((List.range tr.length).filter fun j =>
    match (tr[j]? : Option (Entry M)) with
    | some (.received y _) => challengeAnswered lcfg a (proj (tr.take j)) y && decide (start ≤ y.t)
    | _ => false).length

/-- The new trace entry contributes one exactly when it is a challenge reply
in the same window. -/
theorem challengeCountSince_snoc {M : Type} (lcfg : LocalConfig) (a : Agreed)
    (tr : List (Entry M)) (e : Entry M) (start : Nat) :
    challengeCountSince lcfg a (tr ++ [e]) start =
      challengeCountSince lcfg a tr start +
        match e with
        | .received y _ => if challengeAnswered lcfg a (proj tr) y && decide (start ≤ y.t) then 1 else 0
        | _ => 0 := by
  unfold challengeCountSince
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append, List.length_append]
  congr 1
  · apply congrArg List.length
    apply List.filter_congr
    intro j member
    have earlier := List.mem_range.mp member
    rw [List.getElem?_append_left earlier, List.take_append_of_le_length (Nat.le_of_lt earlier)]
  · rw [List.filter_cons, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
      List.getElem?_cons_zero, List.take_append_of_le_length (Nat.le_refl _), List.take_length]
    cases e <;> simp
    split <;> rfl

/-- Appending entries never lowers the count. -/
theorem challengeCountSince_le_append {M : Type} (lcfg : LocalConfig) (a : Agreed)
    (tr es : List (Entry M)) (start : Nat) :
    challengeCountSince lcfg a tr start ≤ challengeCountSince lcfg a (tr ++ es) start := by
  induction es generalizing tr with
  | nil => rw [List.append_nil]
  | cons e es ih =>
    have step : tr ++ e :: es = (tr ++ [e]) ++ es := by simp
    rw [step]
    refine Nat.le_trans ?_ (ih (tr ++ [e]))
    rw [challengeCountSince_snoc]
    exact Nat.le_add_right _ _

/-- The count reads only the RFC 5961 switches, which every configuration of the
TCP constructor turns on. -/
theorem challengeCountSince_tcpLocalConfigOf {M : Type} (rb rb' : Usize)
    (key key' : Std.Array U8 32#usize) (a : Agreed) (tr : List (Entry M)) (start : Nat) :
    challengeCountSince (tcpLocalConfigOf rb deviceMtu key) a tr start =
      challengeCountSince (tcpLocalConfigOf rb' deviceMtu key') a tr start := rfl

end TcpLayerTopDataRfcRx
