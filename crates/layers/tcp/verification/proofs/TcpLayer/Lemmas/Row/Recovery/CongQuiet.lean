import TcpLayer.Lemmas.Frame.Proto
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Handshake.UserTrace.RtoAtReactionSnocUser

/-! # The congestion field across a quiet entry

`cong_kept_snoc`: an entry that is no protocol event, no timeout, no loss detection and no
congestion record keeps the congestion field for every row: each history the field reads is
the same of the longer log.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopRowRecovery

theorem inRecovery_snoc_quiet (a : Agreed) (tr : List (Entry Msg)) (e : Entry Msg)
    (q : Quiet e) (record : ∀ t c, e ≠ .congestion t c) :
    inRecovery a (tr ++ [e]) = inRecovery a tr := by
  unfold inRecovery
  refine fold_snoc_quiet _ _ tr e q (fun acc hs hr => ?_)
  obtain ⟨_, ht, _, _⟩ := q
  cases e with
  | received x m => exact absurd rfl (hr x m)
  | timerExpired t => exact absurd rfl (ht t)
  | congestion t c => exact absurd rfl (record t c)
  | _ => rfl

/-- The indices of `tr ++ [e]` past `i` are those of `tr` and the last one. -/
private theorem range_snoc {tr : List (Entry Msg)} {i : Nat} (within : i < tr.length) :
    (List.range (tr.length + 1)).filter (fun k => decide (i < k ∧ k ≤ tr.length + 1 - 1)) =
      (List.range tr.length).filter (fun k => decide (i < k ∧ k ≤ tr.length - 1)) ++
        [tr.length] := by
  rw [List.range_succ, List.filter_append]
  congr 1
  · refine List.filter_congr (fun k hk => ?_)
    have := List.mem_range.mp hk
    simp only [decide_eq_decide]
    omega
  · simp [within]

/-- An entry that records no congestion state keeps the largest SMSS after `i`. -/
theorem maxSmssInRange_snoc_noRecord (tr : List (Entry Msg)) (e : Entry Msg) {i : Nat}
    (within : i < tr.length) (record : ∀ t c, e ≠ .congestion t c) :
    maxSmssInRange (tr ++ [e]) i ((tr ++ [e]).length - 1) =
      maxSmssInRange tr i (tr.length - 1) := by
  unfold maxSmssInRange
  rw [List.length_append, List.length_singleton, range_snoc within, List.filterMap_append]
  refine congrArg (List.foldl max 0) ((congrArg₂ (· ++ ·)
    (List.filterMap_congr fun k hk => ?_) ?_).trans (List.append_nil _))
  · rw [List.getElem?_append_left (List.mem_range.mp (List.mem_filter.mp hk).1)]
  · cases e with
    | congestion t c => exact absurd rfl (record t c)
    | _ => simp

/-- A quiet entry that records no congestion state keeps the avoidance and repair history. -/
private theorem history_snoc {B E : Type} {row : conn.Conn B E} {inc : Inc Msg} {e : Entry Msg}
    (q : Quiet e) (silent : e.event? = none) (record : ∀ t c, e ≠ .congestion t c)
    (history : rowCongestionHistory row inc) :
    rowCongestionHistory row (TcpLayerTopFrame.Inc.appendOwn inc [.entry e]) := by
  have log : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry e]).log =
      entries inc.log ++ [e] := TcpLayerTopFrame.appendOwn_entries inc _
  unfold rowCongestionHistory rowPreviousLoss rowAvoidanceHistory at history ⊢
  obtain ⟨previous, avoids, repair⟩ := history
  have onlyLast {j : Nat} {x : Entry Msg} (at_ : [e][j]? = some x) : x = e :=
    List.mem_singleton.mp (List.mem_of_getElem? at_)
  have repair' := rowRepairHistory_append [e] repair log rfl
    (Nat.le_refl _) (Nat.le_refl _) (Or.inl rfl) (Nat.le_refl _) (Nat.le_refl _) id
    (fun j x m at_ => absurd (onlyLast at_).symm (not_received q x m))
    (fun j t cv pc at_ => absurd (onlyLast at_).symm (record t cv))
  rw [log]
  refine ⟨by rw [TcpLayerTopFrame.appendOwn_agreed, lossEpisode_snoc_quiet _ _ _ q]; exact previous,
    ?_, repair'⟩
  intro tr i s n within sent stream y lower upper occupied stay sum
  dsimp only [tr] at within sent stream stay
  have old : i < (entries inc.log).length :=
    TcpLayerTopHandshakeUserTrace.lt_of_getElem?_snoc_ne sent (by
      rintro rfl
      cases silent)
  rw [List.getElem?_append_left old] at sent
  rw [List.take_append_of_le_length (Nat.le_of_lt old)] at stream
  have prior := avoids i s n old sent stream y lower upper occupied
    (stay_of_prefix (by simp) stay)
  rw [maxSmssInRange_snoc_noRecord _ _ old record]
  refine Eq.mpr (congrArg (fun total => (row.congestion.round_end.val ≤ y → total = 0) ∧
    (y < row.congestion.round_end.val →
      total ≤ maxSmssInRange (entries inc.log) i ((entries inc.log).length - 1))) ?_) prior
  dsimp only [sum, tr]
  rw [List.length_append, List.length_singleton, range_snoc old, List.map_append, List.sum_append]
  refine (congrArg₂ (· + ·) (congrArg List.sum (List.map_congr_left fun k hk => ?_)) ?_).trans
    (Nat.add_zero _)
  · have before := List.mem_range.mp (List.mem_filter.mp hk).1
    rw [List.getElem?_append_left before, List.take_append_of_le_length (Nat.le_of_lt before)]
    rfl
  · cases e with
    | congestion t c => exact absurd rfl (record t c)
    | _ => simp

/-- **A quiet entry keeps the congestion field for every row.** -/
theorem cong_kept_snoc {nm : Nat} {l l' : List (CallsEv Msg)} {inc : Inc Msg} {e : Entry Msg}
    (q : Quiet e) (silent : e.event? = none) (record : ∀ t c, e ≠ .congestion t c)
    (restart : ∀ t c, e ≠ .idleRestart t c) :
    TcpLayerTopFrame.Obs.congF.Kept deviceMtu nm l inc l' [.entry e] := by
  intro B E bR bM eR eM lwB lwE row before four est
  have log : entries (TcpLayerTopFrame.Inc.appendOwn inc [.entry e]).log =
      entries inc.log ++ [e] := TcpLayerTopFrame.appendOwn_entries inc _
  have proto : (TcpLayerTopFrame.Inc.appendOwn inc [.entry e]).proto = inc.proto :=
    (congrArg proj log).trans (proj_snoc_none _ e silent)
  rw [proto] at est
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, history⟩ := before four est
  rw [log, proto, TcpLayerTopFrame.appendOwn_agreed,
    TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _ record restart,
    dupAcks_snoc_quiet _ _ _ q, inRecovery_snoc_quiet _ _ _ q record,
    lossEpisode_snoc_quiet _ _ _ q, rtoRecoveryPoint_snoc_quiet _ _ _ q]
  refine ⟨c1, c2, c3, c4, c5, c6, c7, fun episode found => ?_, c9, c10, c11,
    history_snoc q silent record history⟩
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := c8 episode found
  exact ⟨e1, e2, e3, e4, e5, round_part_append (es := [e])
    (fun x hx s n same => by
      rw [List.mem_singleton.mp hx] at same
      subst same
      cases silent)
    e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)⟩

end TcpLayerTopRowRecovery
