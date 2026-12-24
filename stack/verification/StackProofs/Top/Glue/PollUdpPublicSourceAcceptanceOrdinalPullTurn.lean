import StackProofs.Top.Glue.PollUdpPublicSourceAcceptanceOrdinalPullLeft

/-! # The report of each datagram that left in a run of pulls comes in its turn, once -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem filter_at_prefix_rank {A : Type} (test : A → Bool) {xs : List A} {i : Nat} {a : A}
    (read : xs[i]? = some a) (passes : test a = true) :
    (xs.filter test)[((xs.take i).filter test).length]? = some a := by
  induction xs generalizing i with
  | nil => simp at read
  | cons head tail ih =>
    cases i with
    | zero =>
      obtain rfl : head = a := Option.some.inj read
      simp [passes]
    | succ i =>
      have rest := ih (i := i) read
      cases h : test head <;> simpa [h, List.filter_cons] using rest

private theorem filter_prefix_rank_lt {A : Type} (test : A → Bool) {xs : List A} {i j : Nat} {a : A}
    (before : i < j) (read : xs[i]? = some a) (passes : test a = true) :
    ((xs.take i).filter test).length < ((xs.take j).filter test).length := by
  induction xs generalizing i j with
  | nil => simp at read
  | cons head tail ih =>
    cases j with
    | zero => omega
    | succ j =>
      cases i with
      | zero =>
        obtain rfl : head = a := Option.some.inj read
        simp [passes]
      | succ i =>
        have rest := ih (i := i) (j := j) (Nat.lt_of_succ_lt_succ before) read
        cases h : test head <;> simpa [h, List.filter_cons] using rest

/-- How many datagrams left row `slot` before turn `turn`. -/
def publicSourceLeftRowRank (lefts : List PublicSourcePullLeft) (slot : Usize) (turn : Nat) : Nat :=
  (publicSourceLeftAt (lefts.take turn) slot).length

theorem publicSourceLeftAt_of_turn {lefts : List PublicSourcePullLeft} {turn : Nat} {d : PublicSourcePullLeft}
    (atTurn : lefts[turn]? = some d) :
    (publicSourceLeftAt lefts d.slot)[publicSourceLeftRowRank lefts d.slot turn]? = some d :=
  filter_at_prefix_rank (fun (t : PublicSourcePullLeft) => decide (t.slot = d.slot)) atTurn (by simp)

variable {UM U P Rows Addr : Type} {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts}
variable {n : Usize} {history final : PublicSourceHistory} {u out : Udp UM U P Rows Addr}
variable {answers : List (layer.Pulled Ab)} {lefts : List PublicSourcePullLeft}

/-- Each datagram that left is reported at its own turn, after the report owed at the start. The
report names its own socket, and exactly one accepted datagram is the one reported. -/
theorem PublicSourcePullTotals.report_turn_ordinal
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    (state : PublicSourceState mem c₀ facts₀ n u history.ordinary history.log.model
      q tagged history.entries history.lookups history.refusal)
    (aligned : PublicUdpOrdinalAlignment ledger history tagged)
    {turn : Nat} {d : PublicSourcePullLeft} (atTurn : lefts[turn]? = some d) :
    (∃! id, PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger d.slot
      (publicSourceLeftRowRank lefts d.slot turn) d id) ∧
    (udpPullReports answers ++ udpSlotReports out)[(udpSlotReports u).length + turn]? = some d.report := by
  have atRow := publicSourceLeftAt_of_turn atTurn
  obtain ⟨id, selected⟩ := totals.left_ordinal state aligned atRow
  refine ⟨⟨id, selected, fun _ other => totals.left_ordinal_functional state aligned atRow other selected⟩, ?_⟩
  rw [totals.reports, List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left,
    List.getElem?_map, atTurn]
  rfl

/-- One acceptance number is reported at one turn only, also when two reports read the same. -/
theorem PublicSourcePullTotals.report_turn_ordinal_injective
    (totals : PublicSourcePullTotals mem history u answers lefts final out)
    {ledger : List PublicUdpOrdinalEntry} {q : RunWithConfig} {tagged : List (Usize × Udp.Host.PendingSend)}
    {left right id : Nat} {a b : PublicSourcePullLeft}
    (atLeft : lefts[left]? = some a) (atRight : lefts[right]? = some b)
    (ordinalA : PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger a.slot
      (publicSourceLeftRowRank lefts a.slot left) a id)
    (ordinalB : PublicUdpPullLeftOrdinal mem u.rows c₀ q tagged history ledger b.slot
      (publicSourceLeftRowRank lefts b.slot right) b id) :
    left = right := by
  obtain ⟨_, sameRank, rfl⟩ := totals.left_ordinal_injective
    (publicSourceLeftAt_of_turn atLeft) (publicSourceLeftAt_of_turn atRight) ordinalA ordinalB
  rcases Nat.lt_trichotomy left right with earlier | sameTurn | later
  · have rankLt := filter_prefix_rank_lt (fun d => decide (d.slot = a.slot)) earlier atLeft (by simp)
    exact (Nat.ne_of_lt rankLt sameRank).elim
  · exact sameTurn
  · have rankLt := filter_prefix_rank_lt (fun d => decide (d.slot = a.slot)) later atRight (by simp)
    exact (Nat.ne_of_lt rankLt sameRank.symm).elim

#print axioms PublicSourcePullTotals.report_turn_ordinal
#print axioms PublicSourcePullTotals.report_turn_ordinal_injective

end StackGlue.Poll
