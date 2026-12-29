import TcpProtoSpec.Endpoint.SackedSkip
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory

/-! # What the text keeps of the peer's SACK blocks

The text folds two histories over a log: the blocks themselves (`sackedBlocksSinceRto`) and the runs a sender with a
given number of places holds of them (`sackedRuns`). Both change only at a retransmission timeout, which empties them,
and at a processed ACK while SACK is agreed. `sackReport` is the pair, so a step says once that it keeps both. -/

open TcpProtoSpec
open TcpLayerTopRowSackMerge (sackAgreed_append)

set_option autoImplicit false

namespace TcpLayerTopRowSack

/-- Entries with no retransmission timeout and no processed arrival leave the
history as it is (`sackHistStep` changes it only on those). -/
theorem sackedBlocks_append {Message : Type} (a : Agreed) (tr es : List (Entry Message))
    (h : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (hr : ∀ e ∈ es, ∀ x m, e = .received x m → x.d.action ≠ .process) :
    sackedBlocksSinceRto a (tr ++ es) = sackedBlocksSinceRto a tr := by
  induction es using List.reverseRecOn with
  | nil => simp
  | append_singleton es e ih =>
    rw [← List.append_assoc, sackedBlocksSinceRto_snoc,
      ih (fun e' he' => h e' (List.mem_append_left _ he'))
        (fun e' he' => hr e' (List.mem_append_left _ he'))]
    have he := h e (List.mem_append_right _ (List.mem_singleton_self _))
    have hre := hr e (List.mem_append_right _ (List.mem_singleton_self _))
    cases e with
    | timerExpired t => exact absurd rfl (he t)
    | received x m =>
      have hx : (x.d.action == .process) = false := beq_false_of_ne (hre x m rfl)
      simp [sackHistStep, hx]
    | _ => rfl

/-- A retransmission timeout empties the history. -/
theorem sackedBlocks_timeout {Message : Type} (a : Agreed) (tr : List (Entry Message)) (t : Nat) :
    sackedBlocksSinceRto a (tr ++ [.timerExpired t]) = [] := by
  rw [sackedBlocksSinceRto_snoc]
  rfl

/-- The blocks the peer reported since the last retransmission timeout, and the runs a sender with `places` places
holds of them. -/
def sackReport {Message : Type} (places : Nat) (a : Agreed) (tr : List (Entry Message)) :
    List SackBlock × List SackBlock :=
  (sackedBlocksSinceRto a tr, sackedRuns places a tr)

variable {Message : Type} (places : Nat) (a : Agreed) (tr : List (Entry Message))

/-- Entries with no retransmission timeout and no processed arrival keep the report. -/
theorem sackReport_append (es : List (Entry Message)) (noTimeout : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (noArrival : ∀ e ∈ es, ∀ x m, e = .received x m → x.d.action ≠ .process) :
    sackReport places a (tr ++ es) = sackReport places a tr := by
  refine Prod.ext (sackedBlocks_append a tr es noTimeout noArrival) ?_
  show sackedRuns places a (tr ++ es) = sackedRuns places a tr
  induction es using List.reverseRecOn with
  | nil => rw [List.append_nil]
  | append_singleton es e ih =>
    rw [← List.append_assoc, sackedRuns_snoc, ih (fun e member => noTimeout e (List.mem_append_left _ member))
      (fun e member => noArrival e (List.mem_append_left _ member))]
    cases e with
    | timerExpired t => exact absurd rfl (noTimeout _ List.mem_concat_self t)
    | received x m =>
      simp [sackRunsStep, beq_false_of_ne (noArrival _ List.mem_concat_self x m rfl)]
    | _ => rfl

/-- An arrival that is not processed keeps the report. -/
theorem sackReport_dropped {x : Rx} (dropped : x.d.action ≠ .process) (m : RecvMore) :
    sackReport places a (tr ++ [.received x m]) = sackReport places a tr :=
  sackReport_append places a tr _ (fun e member _ => by rw [List.mem_singleton.mp member]; nofun)
    (fun e member _ _ same => by rw [List.mem_singleton.mp member] at same; cases same; exact dropped)

/-- A retransmission timeout empties the report. -/
theorem sackReport_timeout (t : Nat) : sackReport places a (tr ++ [.timerExpired t]) = ([], []) :=
  Prod.ext (sackedBlocks_timeout a tr t) (sackedRuns_snoc places a tr _)

/-- While SACK is not agreed no entry reports anything. -/
theorem sackReport_snoc_not_agreed (off : sackAgreed (proj tr) = false) (e : Entry Message) :
    sackReport places a (tr ++ [e]) = ([], []) := by
  have empty : sackReport places a tr = ([], []) := by
    induction tr using List.reverseRecOn with
    | nil => rfl
    | append_singleton tr last ih =>
      rw [TcpProtoSpec.SendStream.proj_append] at off
      have before : sackAgreed (proj tr) = false :=
        Bool.eq_false_iff.mpr fun on => Bool.eq_false_iff.mp off (sackAgreed_append on _)
      exact step tr last before (ih before)
  exact step tr e off empty
where
  step (tr : List (Entry Message)) (e : Entry Message) (off : sackAgreed (proj tr) = false)
      (empty : sackReport places a tr = ([], [])) : sackReport places a (tr ++ [e]) = ([], []) := by
    obtain ⟨blocks, runs⟩ := Prod.mk.inj empty
    unfold sackReport
    rw [sackedBlocksSinceRto_snoc, sackedRuns_snoc, blocks, runs]
    cases e <;> simp [sackHistStep, sackRunsStep, validSackBlocks, off]

/-- Without SACK agreed on the log nothing is reported. -/
theorem sackReport_not_agreed (off : sackAgreed (proj tr) = false) : sackReport places a tr = ([], []) := by
  obtain rfl | ⟨tr, e, rfl⟩ := List.eq_nil_or_concat' tr
  · rfl
  · rw [TcpProtoSpec.SendStream.proj_append] at off
    exact sackReport_snoc_not_agreed places a tr
      (Bool.eq_false_iff.mpr fun on => Bool.eq_false_iff.mp off (sackAgreed_append on _)) e

end TcpLayerTopRowSack
