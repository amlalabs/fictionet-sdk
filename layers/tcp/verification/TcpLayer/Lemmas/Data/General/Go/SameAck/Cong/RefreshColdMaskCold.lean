import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.CcSpec.InitRecoveryBudgetValueSpec
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Proc.Tail
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section Observers

variable {M : Type}

/-! ## The log observers after a same-ACK arrival and its reaction -/

/-- An entry a same-ACK arrival that starts no loss episode appends after its
`.received` entry: a congestion record, `cwndReduced` or an urgent report. -/
def CongCwnd (e : Entry M) : Prop :=
  (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t)) ∨
    (∃ t n, e = .report t (.urgent n))

theorem congCwnd_isReaction {e : Entry M} (h : CongCwnd e) : e.isReaction = true := by
  rcases h with ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩ <;> rfl

theorem dupAcks_append_congCwnd (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, CongCwnd e) : dupAcks a (tr ++ rs) = dupAcks a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    apply TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_reaction
    rcases hrs e List.mem_cons_self with h | h | ⟨t, n, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨t, _, h⟩))

theorem lossEpisode_append_congCwnd (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, CongCwnd e) : lossEpisode a (tr ++ rs) = lossEpisode a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    apply TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_reaction
    rcases hrs e List.mem_cons_self with h | h | ⟨t, n, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl ⟨t, _, h⟩))

theorem rtoRecoveryPoint_snoc_congCwnd (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : CongCwnd e) : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩ <;> rfl

theorem rtoRecoveryPoint_append_congCwnd (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, CongCwnd e) : rtoRecoveryPoint a (tr ++ rs) = rtoRecoveryPoint a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    exact rtoRecoveryPoint_snoc_congCwnd a tr e (hrs e List.mem_cons_self)

/-- A processed arrival that acknowledges nothing new keeps the post-RTO
recovery point. -/
theorem rtoRecoveryPoint_snoc_received_old (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (hnew : acksNew a (proj tr) x = false) :
    rtoRecoveryPoint a (tr ++ [.received x m]) = rtoRecoveryPoint a tr := by
  conv_lhs => unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (match rtoRecoveryPoint a tr with
    | none => none
    | some rp => if (acksNew a (proj tr) x && le32 rp (sndState a (proj (tr ++ [.received x m]))).una) = true
        then none else rtoRecoveryPoint a tr) = rtoRecoveryPoint a tr
  cases h : rtoRecoveryPoint a tr with
  | none => rfl
  | some rp => simp [hnew]

/-- A processed arrival that acknowledges nothing new keeps the loss episode
and the previous loss window. -/
theorem lossEpisode_snoc_received_old (a : Agreed) (tr : List (Entry M)) (x : Rx)
    (m : RecvMore) (hnew : acksNew a (proj tr) x = false) :
    lossEpisode a (tr ++ [.received x m]) = lossEpisode a tr := by
  rw [TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_received]
  dsimp only
  cases h1 : (lossEpisode a tr).1 with
  | some e => simp [hnew]
  | none =>
    cases h2 : (lossEpisode a tr).2 with
    | none => rfl
    | some w => simp [hnew]

/-- Reactions keep fast recovery running, and a record turns it on only after
three duplicate ACKs. -/
theorem inRecovery_append_congCwnd (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, CongCwnd e) :
    (inRecovery a tr = true → inRecovery a (tr ++ rs) = true) ∧
    (inRecovery a (tr ++ rs) = true →
      inRecovery a tr = true ∨ (fastRetransmitRecord a tr = true ∧ rs ≠ [])) := by
  induction rs generalizing tr with
  | nil => simp
  | cons e rs ih =>
    have hrs' : ∀ e' ∈ rs, CongCwnd e' := fun e' he' => hrs e' (List.mem_cons_of_mem _ he')
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp]
    obtain ⟨ih1, ih2⟩ := ih (tr ++ [e]) hrs'
    have hstep : (inRecovery a tr = true → inRecovery a (tr ++ [e]) = true) ∧
        (inRecovery a (tr ++ [e]) = true → inRecovery a tr = true ∨ fastRetransmitRecord a tr = true) := by
      rcases hrs e List.mem_cons_self with ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩
      · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion]
        constructor
        · intro h; simp [h]
        · intro h
          cases h0 : inRecovery a tr
          · rw [h0] at h; simp at h; exact Or.inr h
          · exact Or.inl rfl
      · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction a tr _
          (Or.inr (Or.inr ⟨t, rfl⟩))]
        exact ⟨id, Or.inl⟩
      · rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction a tr _
          (Or.inr (Or.inl ⟨t, _, rfl⟩))]
        exact ⟨id, Or.inl⟩
    refine ⟨fun h => ih1 (hstep.1 h), fun h => ?_⟩
    rcases ih2 h with h1 | ⟨h1, -⟩
    · rcases hstep.2 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, List.cons_ne_nil _ _⟩
    · have hfr : fastRetransmitRecord a (tr ++ [e]) = fastRetransmitRecord a tr :=
        fastRetransmitRecord_snoc_reaction a tr e
          (congCwnd_isReaction (hrs e List.mem_cons_self))
      rw [hfr] at h1
      exact Or.inr ⟨h1, List.cons_ne_nil _ _⟩

/-- The congestion-avoidance growth answers an ordinary ACK of new data: a
log ending in a received segment that acknowledges nothing new and its
reactions has none. -/
theorem caGrowth_after_old (a : Agreed) (tr q : List (Entry M)) (x : Rx) (m : RecvMore)
    (hnew : acksNew a (proj tr) x = false) (hq : ∀ e ∈ q, e.isReaction = true) :
    caGrowth a (tr ++ Entry.received x m :: q) = false := by
  unfold caGrowth
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr _ q rfl hq]
  dsimp only
  rw [TcpLayerTopDataProcTail.take_append_head_react, hnew]
  rfl

end Observers

section Ranges

private theorem sum_zero_of_all {l : List Nat} (h : ∀ x ∈ l, x = 0) : l.sum = 0 := by
  induction l with
  | nil => rfl
  | cons y l ih =>
    rw [List.sum_cons, h y List.mem_cons_self, ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem sum_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Nat)
    (hPQ : ∀ k < n, P k = Q k) (hFG : ∀ k < n, F k = G k)
    (hz : ∀ k, n ≤ k → k < n + m → F k = 0) :
    (((List.range (n + m)).filter P).map F).sum = (((List.range n).filter Q).map G).sum := by
  rw [List.range_add, List.filter_append, List.map_append, List.sum_append]
  have h2 : ((((List.range m).map (n + ·)).filter P).map F).sum = 0 := by
    apply sum_zero_of_all
    intro v hv
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hv
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
    rw [List.mem_range] at hj
    exact hz (n + j) (by omega) (by omega)
  rw [h2, Nat.add_zero]
  rw [List.filter_congr (fun k hk => hPQ k (List.mem_range.mp hk))]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)

private theorem foldl_max_ge (l : List Nat) (a : Nat) : a ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => exact Nat.le_refl _
  | cons y l ih => exact Nat.le_trans (Nat.le_max_left a y) (ih (max a y))

theorem foldl_max_range_add (n m : Nat) (P Q : Nat → Bool) (F G : Nat → Option Nat)
    (hPQ : ∀ k < n, P k = Q k) (hFG : ∀ k < n, F k = G k) :
    (((List.range n).filter Q).filterMap G).foldl max 0 ≤
      (((List.range (n + m)).filter P).filterMap F).foldl max 0 := by
  rw [List.range_add, List.filter_append, List.filterMap_append, List.foldl_append]
  have h1 : ((List.range n).filter P).filterMap F = ((List.range n).filter Q).filterMap G := by
    rw [List.filter_congr (fun k hk => hPQ k (List.mem_range.mp hk))]
    apply List.filterMap_congr
    intro k hk
    exact hFG k (List.mem_range.mp (List.mem_filter.mp hk).1)
  rw [h1]
  exact foldl_max_ge _ _

end Ranges

section Positions

variable {α : Type}

/-! ## Positions in a log with an arrival and its reaction appended -/

theorem get_at_arrival (tr rs : List α) (e0 : α) : (tr ++ e0 :: rs)[tr.length]? = some e0 := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero]

theorem get_after_arrival (tr rs : List α) (e0 : α) (j : Nat) :
    (tr ++ e0 :: rs)[tr.length + 1 + j]? = rs[j]? := by
  rw [List.getElem?_append_right (by omega), show tr.length + 1 + j - tr.length = j + 1 by omega,
    List.getElem?_cons_succ]

theorem take_after_arrival (tr rs : List α) (e0 : α) (j : Nat) :
    (tr ++ e0 :: rs).take (tr.length + 1 + j) = tr ++ e0 :: rs.take j := by
  rw [List.take_append, List.take_of_length_le (by omega),
    show tr.length + 1 + j - tr.length = j + 1 by omega, List.take_succ_cons]

theorem index_split {n k : Nat} (h : n ≤ k) : k = n ∨ ∃ j, k = n + 1 + j := by
  rcases Nat.eq_or_lt_of_le h with h | h
  · exact Or.inl h.symm
  · exact Or.inr ⟨k - n - 1, by omega⟩

end Positions

section QuietField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-! ## `cong_sync` when the arrival starts no loss episode -/

/-- The two clauses of `rowAvoidanceHistory` for one segment carry over when the
sum is the same, the largest SMSS only grows, and `round_end` is kept or moved to
SND.MAX above the segment's position. -/
theorem avoid_step {S S' Mx Mx' re re' y mx : Nat} (hy : y < mx) (hre : re' = re ∨ re' = mx)
    (hS : S' = S) (hM : Mx ≤ Mx') (old : (re ≤ y → S = 0) ∧ (y < re → S ≤ Mx)) :
    (re' ≤ y → S' = 0) ∧ (y < re' → S' ≤ Mx') := by
  rw [hS]
  refine ⟨fun h1 => ?_, fun h2 => ?_⟩
  · rcases hre with hr | hr
    · rw [hr] at h1; exact old.1 h1
    · omega
  · by_cases h : y < re
    · exact Nat.le_trans (old.2 h) hM
    · rw [old.1 (by omega)]; exact Nat.zero_le _

theorem congCwnd_of_quiet_rs {rs : List (Entry Msg)} {cw ss ms : Nat}
    (hrs : rs = [] ∨ ∃ t reduced, rs = Entry.congestion t ⟨cw, ss, ms⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced t) :
    ∀ e ∈ rs, CongCwnd e := by
  rcases hrs with rfl | ⟨t, reduced, rfl⟩
  · intro e he; cases he
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact Or.inl ⟨_, _, rfl⟩
    · cases reduced
      · cases he
      · rw [TcpLayerTopDataProcBurst.optCwnd_true, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨_, he⟩)

theorem sent_index_old {tr rs : List (Entry Msg)} {e0 : Entry Msg} {i : Nat} {s : Tx}
    {n : SendMore} (hrs : ∀ e ∈ rs, CongCwnd e) (he0 : ∀ s n, e0 ≠ .sent s n)
    (h : (tr ++ e0 :: rs)[i]? = some (.sent s n)) :
    i < tr.length ∧ tr[i]? = some (.sent s n) := by
  by_cases hi : i < tr.length
  · rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · exfalso
    rcases index_split (Nat.le_of_not_lt hi) with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival] at h
      exact he0 s n (Option.some.inj h)
    · rw [get_after_arrival] at h
      rcases hrs _ (List.mem_of_getElem? h) with ⟨t, c, he⟩ | ⟨t, he⟩ | ⟨t, n, he⟩ <;> cases he

end QuietField

section AckCold

open TcpLayerArrive (bind_ok_inv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The cold send state and `round_end` through the ACK check -/

/-- The cold send fields `cong_sync` reads apart from the round's segment
count: the loss episode's flight and segment budget, the round's last
segment, and the previous loss window. The round count `ep_seg_sent`
is not kept: an ACK in fast recovery can end the round (`ep_round_check`). -/
def ColdKeep (c d : conn.Conn B E) : Prop :=
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
  (d.send_cold.ep_min_until, d.send_cold.ep_round_until) =
    (c.send_cold.ep_min_until, c.send_cold.ep_round_until) ∧
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = c.send_cold.prev_loss_end

theorem ColdKeep.of_eq {c d : conn.Conn B E} (h : d.send_cold = c.send_cold) : ColdKeep c d := by
  unfold ColdKeep; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ColdKeep.trans {c d e : conn.Conn B E} (h1 : ColdKeep c d) (h2 : ColdKeep d e) :
    ColdKeep c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

end AckCold

section SliceField

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame (Fld)
open TcpLayerSackInv (RunsInv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## `cong_sync` on the same-ACK slice when no fast retransmit starts -/

/-- The reaction a same-ACK arrival records when it starts no fast retransmit:
nothing when cwnd, ssthresh and `reduced_until` are kept, else the congestion
record of the row's values, and `cwndReduced` when `reduced`. A `handle_ece`
cut at one segment can keep cwnd and ssthresh; it moves `reduced_until`, and
RFC 3168 section 6.1.2 counts it as a reduction (`lastReductionOffset`), so it
is recorded. -/
def quietReaction (c c' : conn.Conn B E) (t : Nat) (reduced : Bool) : List (Entry Msg) :=
  if c'.congestion.cwnd = c.congestion.cwnd ∧ c'.congestion.ssthresh = c.congestion.ssthresh ∧
      c'.ecn.reduced_until = c.ecn.reduced_until then []
  else Entry.congestion t
      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
    TcpLayerTopDataProcBurst.optCwnd reduced t

theorem quietReaction_no_loss (c c' : conn.Conn B E) (time : Nat) (reduced : Bool)
    (t : Nat) (y : UInt32) : Entry.lossDetected t y ∉ quietReaction c c' time reduced := by
  unfold quietReaction
  split <;> cases reduced <;> simp [TcpLayerTopDataProcBurst.optCwnd]

/-- A same or older ACK whose native step leaves the epoch active keeps the
bounds across the receive and its quiet congestion reaction. -/
theorem rowCubicSync_quiet_ack
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c' : conn.Conn B E} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {t : Nat} {reduced : Bool} (u : Option Nat)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (four : HasFourTuple c.state) (notTimeWait : c.state ≠ .TimeWait)
    (noAdvance : acksNew inc.agreed inc.proto x = false)
    (establishedAfter :
      established (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' t reduced))).agreed
        (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' t reduced))).proto = true)
    (algorithm : c'.settings.algorithm = c.settings.algorithm)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = c.send.una)
    (kept : c'.cc.cubic.epoch_active = true →
      c'.cc.cubic = c.cc.cubic ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
      c'.congestion.recovery = c.congestion.recovery) :
    rowCubicSync c' (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' t reduced))) := by
  intro _ _ active
  obtain ⟨epoch, cwnd, recovery⟩ := kept active
  have activeBefore : c.cc.cubic.epoch_active = true := epoch ▸ active
  obtain ⟨establishedBefore, cubic, notFast, pastSyn, west, estRem, count⟩ :=
    matched.cubic_sync four notTimeWait activeBefore
  obtain ⟨current, currentRead, currentWindow, _, _⟩ :=
    (matched.cong_sync four establishedBefore).1
  let tr := entries inc.log
  let urgent : List (Entry Msg) :=
    TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n))
  let received : List (Entry Msg) := tr ++ [Entry.received x m] ++ urgent
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have afterRead : congestionNow received = some current := by
    cases u <;> simpa [received, urgent, tr, congestionNow, TcpLayerTopDataProcBurst.optEntry] using currentRead
  have rxUnchanged : cubicCaBounds inc.agreed (tr ++ [.received x m]) = cubicCaBounds inc.agreed tr :=
    cubicCaBounds_snoc_no_new_ack _ _ _ _ noAdvance
  have unchanged : cubicCaBounds inc.agreed received = cubicCaBounds inc.agreed tr := by
    cases u
    · simpa [received, urgent, TcpLayerTopDataProcBurst.optEntry] using rxUnchanged
    · simp only [received, urgent, TcpLayerTopDataProcBurst.optEntry]
      rw [cubicCaBounds_snoc_quiet _ _ _
        (fun _ _ impossible => by cases impossible)
        (fun _ _ impossible => by cases impossible)
        (fun _ impossible => by cases impossible), rxUnchanged]
  have record : cubicCaBounds inc.agreed (received ++ [.congestion t cv]) =
      cubicCaBounds inc.agreed received := by
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil, afterRead]
    have sameWindow : cv.cwnd = current.cwnd := by
      change c'.congestion.cwnd.val = current.cwnd
      rw [cwnd, currentWindow]
    simp [sameWindow]
  have reaction : cubicCaBounds inc.agreed
      (received ++ quietReaction c c' t reduced) = cubicCaBounds inc.agreed received := by
    unfold quietReaction
    split
    · rw [List.append_nil]
    · change cubicCaBounds inc.agreed
        (received ++ ([.congestion t cv] ++ TcpLayerTopDataProcBurst.optCwnd reduced t)) = _
      rw [← List.append_assoc]
      cases reduced
      · simpa [TcpLayerTopDataProcBurst.optCwnd] using record
      · rw [TcpLayerTopDataProcBurst.optCwnd_true]
        rw [cubicCaBounds_snoc_quiet _ _ _
          (fun _ _ impossible => by cases impossible)
          (fun _ _ impossible => by cases impossible)
          (fun _ impossible => by cases impossible), record]
  have bounds : cubicCaBounds inc.agreed
      (entries (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' t reduced))).log) =
        cubicCaBounds inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
    change cubicCaBounds inc.agreed
      (tr ++ ([.received x m] ++ (urgent ++ quietReaction c c' t reduced))) = _
    rw [← List.append_assoc, ← List.append_assoc]
    exact reaction.trans unchanged
  refine ⟨establishedAfter, algorithm.trans cubic, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [recovery]
  · rwa [iss, una]
  · change c'.cc.cubic.w_est.val ≤ max
      (cubicCaBounds inc.agreed (entries (procInc inc (.received x m :: (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' t reduced))).log)).2
      c'.congestion.cwnd.val
    rwa [epoch, cwnd, bounds]
  · rwa [epoch, cwnd]
  · rwa [epoch, cwnd]

end SliceField

section ThirdField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {M : Type}

/-! ## `cong_sync` when the third duplicate ACK starts fast retransmit -/

theorem dupAcks_snoc_lossDetected (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    dupAcks a (tr ++ [.lossDetected t y]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem rtoRecoveryPoint_snoc_lossDetected (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (y : UInt32) : rtoRecoveryPoint a (tr ++ [.lossDetected t y]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- A loss detected outside a loss episode starts one at SND.NXT. -/
theorem lossEpisode_snoc_lossDetected (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32)
    (h : (lossEpisode a tr).1 = none) :
    lossEpisode a (tr ++ [.lossDetected t y]) =
      (some { recover := (sndState a (proj tr)).nxt, segments := outstandingSegments a tr,
              flight := if (sndState a (proj tr)).iss.isSome then
                ((sndState a (proj tr)).nxt - (sndState a (proj tr)).una).toNat else 0 },
        (lossEpisode a tr).2) := by
  conv_lhs => unfold lossEpisode
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  change (match (lossEpisode a tr).1 with
    | some _ => lossEpisode a tr
    | none => _) = _
  rw [h]
  rfl

/-- The congestion-avoidance growth answers an ordinary ACK of new data: a log
ending in a loss detection and its reactions has none. -/
theorem caGrowth_after_loss (a : Agreed) (tr q : List (Entry M)) (t : Nat) (y : UInt32)
    (hq : ∀ e ∈ q, e.isReaction = true) :
    caGrowth a (tr ++ Entry.lossDetected t y :: q) = false := by
  unfold caGrowth
  rw [TcpLayerTopDataProcTail.lastTrigger_append_head_react tr _ q rfl hq]

theorem sent_index_before {tr rs : List (Entry Msg)} {e0 : Entry Msg} {i : Nat} {s : Tx}
    {n : SendMore} (hrs : ∀ e ∈ rs, ∀ s n, e ≠ .sent s n) (he0 : ∀ s n, e0 ≠ .sent s n)
    (h : (tr ++ e0 :: rs)[i]? = some (.sent s n)) :
    i < tr.length ∧ tr[i]? = some (.sent s n) := by
  by_cases hi : i < tr.length
  · rw [List.getElem?_append_left hi] at h
    exact ⟨hi, h⟩
  · exfalso
    rcases index_split (Nat.le_of_not_lt hi) with rfl | ⟨j, rfl⟩
    · rw [get_at_arrival] at h
      exact he0 s n (Option.some.inj h)
    · rw [get_after_arrival] at h
      exact hrs _ (List.mem_of_getElem? h) s n rfl

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- An urgent report keeps the log's outstanding segments: it is not a send
and projects to no protocol event. -/
theorem outstandingSegments_snoc_report (a : Agreed) (tr : List (Entry M)) (t n : Nat) :
    outstandingSegments a (tr ++ [Entry.report t (.urgent n)]) = outstandingSegments a tr := by
  have hp : proj (tr ++ [Entry.report (Message := M) t (.urgent n)]) = proj tr := by
    rw [TcpProtoSpec.SendStream.proj_append]
    exact List.append_nil _
  unfold outstandingSegments
  simp only [hp, TcpLayerUser.prefixes_snoc, List.filterMap_append, List.filterMap_cons,
    List.filterMap_nil, List.append_nil]

/-- The duplicate-count clauses of `cong_sync` (`≥ 3` agrees, and below three the counts are
equal) from an equal count. -/
theorem dup_sync_of_eq {a b : Nat} (h : a = b) : (a ≥ 3 ↔ b ≥ 3) ∧ (a < 3 → a = b) :=
  ⟨by rw [h], fun _ => h⟩

/-- The log at the third duplicate ACK that starts fast retransmit: no
post-RTO recovery point (the runtime's guard has SND.UNA past `recover + 1`)
and three duplicate ACKs after the arrival (two before it). -/

theorem third_dup_log_facts
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hnew : acksNew inc.agreed inc.proto x = false)
    (hisdup : isDuplicateAck inc.agreed inc.proto x = true)
    (hguard : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una) :
    rtoRecoveryPoint inc.agreed (entries inc.log) = none ∧
      3 = dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) := by
  have hold : Fld.cong_sync.holds lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨-, -, -, -, o5, -, -, -, o9, -, -, -⟩ := hold hft hestL
  obtain ⟨-, g2, g3⟩ := hguard
  have hproj : proj (entries inc.log) = inc.proto := rfl
  refine ⟨?_, ?_⟩
  · cases h : rtoRecoveryPoint inc.agreed (entries inc.log) with
    | none => rfl
    | some _ =>
      have := o9.1 (by rw [h]; simp)
      omega
  · have hd0 : dupAcks inc.agreed (entries inc.log) = 2 := by
      have := o5 (by omega); omega
    rw [TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj, hnew, hisdup, hd0]; rfl

#print axioms third_dup_log_facts

end ThirdField

section AckFirst

open TcpLayerArrive (bind_ok_inv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## The row a fast retransmit leaves -/

theorem duplicate_ack_round {c c' : congestion.Congestion} {fl una nx : U64} {r : conn.Resend}
    (h : congestion.duplicate_ack c fl una nx = ok (c', r)) : c'.round_end = c.round_end := by
  unfold congestion.duplicate_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← (Prod.mk.inj (ok_inj h)).1]
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
        rw [← (Prod.mk.inj (ok_inj h)).1]
      · rw [← (Prod.mk.inj (ok_inj h)).1]
    · rw [← (Prod.mk.inj (ok_inj h)).1]

theorem cubic_duplicate_ack_round {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {fl una nx : U64} {r : conn.Resend}
    (h : congestion.cubic_duplicate_ack c cb fl una nx = ok (c', cb', r)) :
    c'.round_end = c.round_end := by
  unfold congestion.cubic_duplicate_ack at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · iterate 3 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← (Prod.mk.inj (ok_inj h)).1]
  · split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨⟨red, cbo⟩, hred, h⟩ := bind_ok_inv h
        iterate 5 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
        rw [← (Prod.mk.inj (ok_inj h)).1]
        unfold congestion.cubic_on_loss at hred
        iterate 2 (obtain ⟨_, _, hred⟩ := bind_ok_inv hred)
        rw [← (Prod.mk.inj (ok_inj hred)).1]
      · rw [← (Prod.mk.inj (ok_inj h)).1]
    · rw [← (Prod.mk.inj (ok_inj h)).1]

theorem refresh_cold_mask_cold {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion ∧ d.cc = x.cc := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl, rfl⟩

theorem init_recovery_budget_cold {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    d.send_cold.ep_seg_sent.val = 0 ∧
      d.send_cold.prev_loss_start = x.send_cold.prev_loss_start ∧
      d.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧ d.congestion = x.congestion ∧ d.cc = x.cc := by
  obtain ⟨bud, hrun⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_total_spec
    iR iM eR eM x fl una nx
  rw [hrun] at h
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The episode budget `init_recovery_budget` sets, read from
`init_recovery_budget_value_spec`. -/
theorem init_recovery_budget_le {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    1 < d.send_cold.ep_seg_budget.val →
      0 < x.incarnation.send_cold.largest_flight_segment.val ∧
      d.send_cold.ep_seg_budget.val ≤ max (((fl.val -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen x una nx +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen x una nx) +
        x.incarnation.send_cold.largest_flight_segment.val - 1) /
          x.incarnation.send_cold.largest_flight_segment.val) / 2) 1 := by
  obtain ⟨bud, hrun, hval⟩ := TcpLayerTopCloseArriveCcSpec.init_recovery_budget_value_spec
    iR iM eR eM x fl una nx
  rw [hrun] at h
  rw [← ok_inj h]
  exact hval

theorem cap_successive_loss_keep {x d : conn.Conn B E} {una pc ps : U64}
    (h : arrive.Conn.cap_successive_loss iR iM eR eM x una pc ps = ok d) :
    d.congestion.duplicate_acks = x.congestion.duplicate_acks ∧
      d.congestion.round_end = x.congestion.round_end ∧ d.send_cold = x.send_cold ∧
      d.congestion.recovery = x.congestion.recovery ∧ d.cc = x.cc := by
  unfold arrive.Conn.cap_successive_loss at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    iterate 2 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
    rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem sack_recovery_sent {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) :
    d.send_cold.ep_seg_sent = x.send_cold.ep_seg_sent := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]
  · split at h
    · rw [← ok_inj h]
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]

end AckFirst
end TcpLayerTopDataGeneralGoSameAckCong
