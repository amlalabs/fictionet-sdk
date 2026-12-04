import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
/-! # `cong_sync` of the processed row on the same-ACK slice (`TcpLayerTopDataGeneralGoSameAckCong`)

The same-ACK host steps (`TcpLayerTopDataGeneralGoSameAckFields`) need the
processed row's `RowMatchesInc.cong_sync`. This module proves that field for the record's new log `inc.log ++ .received x m :: rs`,
where `rs` is the reaction the arrival records.

* `go_slice_cold_kept`: the receive tail after the ACK check keeps the cold
  send state (the loss episode's flight, budget and round, and the previous
  loss window).
* The log observers after an arrival that acknowledges nothing new and its
  reaction entries: `dupAcks`, `inRecovery`, `lossEpisode`,
  `rtoRecoveryPoint`, `congestionNow`, the last ACK window, and the
  congestion-avoidance sums of `rowAvoidanceHistory`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataGeneralGoSameAckCong

open TcpLayerArrive (ok_inj)

section TailCold

open TcpLayerTopDataGeneralGo
open TcpLayerArrive (bind_ok_inv has_rst has_syn has_ack has_urg has_cwr paws_rejects_eq)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass zeroWindowAllow)
open TcpLayerTopDataProcText
open TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralGoTextSpec TcpLayerTopDataGeneralGoTextRecv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard boardSeqs)

/-- The receive tail after the ACK check (`heard`, `note_timestamp`, the ECN
steps and the text stage) never writes the cold send state: the processed
row's `send_cold` is the one `arrive_ack_with` returned. -/
theorem go_slice_cold_kept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.send_cold = c2.send_cold ∧ c'.agreed = c2.agreed ∧
      c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window := by
  let view := fun x : conn.Conn B E =>
    (x.send_cold, x.agreed, x.has_rx_ack_window, x.last_rx_ack_window)
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hm', hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hrst hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn
    have h1 := (hout (by omega)).1
    cases h1
  have h2recv : c2.recv = c.recv :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.recv_eq _ _ _ _ (hin hrange)
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -, -, -, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : view c3 = view c2 := by
    dsimp only [view]
    rw [hc3eq]
  -- `note_timestamp`.
  have v4 : view c4 = view c3 := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  -- The ECN steps.
  have v5 : view c5 = view c4 := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      rfl
    · rw [h54e]
  -- The text stage.
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 := TcpLayerTopDataGeneralGo.fin0_any hseg hfin
    (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ)
  obtain ⟨heq, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
  have v6 : view c6 = view c5 := by
    dsimp only [view]
    rw [heq]
  obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
    have hcl6 : c6.state ≠ .Closed := by rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl6)⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
  have v7 : view { c6 with incarnation.ack_owed := ao, owes := ow } = view c6 := rfl
  have retained : view { c6 with incarnation.ack_owed := ao, owes := ow } = view c2 := by
    rw [v7, v6, v5, v4, v3]
  obtain ⟨cold, rest⟩ := Prod.mk.inj retained
  obtain ⟨agreed, rest⟩ := Prod.mk.inj rest
  obtain ⟨has, last⟩ := Prod.mk.inj rest
  exact ⟨cold, agreed, has, last⟩

#print axioms go_slice_cold_kept

end TailCold

/-! ## The log observers after a same-ACK arrival and its reaction -/

section Observers

variable {M : Type}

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

/-! ## Sums and counts over a log with entries appended -/

section Ranges

theorem filter_length_range_add (n m : Nat) (F G : Nat → Bool)
    (hFG : ∀ k < n, F k = G k) (hz : ∀ k, n ≤ k → k < n + m → F k = false) :
    ((List.range (n + m)).filter F).length = ((List.range n).filter G).length := by
  rw [List.range_add, List.filter_append, List.length_append]
  have h2 : ((List.range m).map (n + ·)).filter F = [] := by
    rw [List.filter_eq_nil_iff]
    intro k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
    rw [List.mem_range] at hj
    simp [hz (n + j) (by omega) (by omega)]
  rw [h2, List.length_nil, Nat.add_zero]
  congr 1
  apply List.filter_congr
  intro k hk
  exact hFG k (List.mem_range.mp hk)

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

/-! ## Positions in a log with an arrival and its reaction appended -/

section Positions

variable {α : Type}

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

/-! ## `cong_sync` when the arrival starts no loss episode -/

section QuietField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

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

/-- `RowMatchesInc.cong_sync` of the processed row for the record's new log
`inc.log ++ .received x m :: (ur ++ rq)`, on an arrival that acknowledges
nothing new and starts no loss episode: `ur` is the optional urgent report,
`rq` is empty when cwnd and ssthresh are kept, and otherwise one congestion
record of the row's values (and `cwndReduced`).
The row facts are what the ACK check and the receive tail leave (SND.UNA,
SND.MAX, the agreement, the ends, the SMSS, the recover point and the
recovery state kept, the duplicate count up by one on a duplicate ACK,
`round_end` kept or set to SND.MAX, the cold send state kept, and the window
of this segment heard). `hlatch`: a record after three duplicate ACKs is
taken by `inRecovery` as the start of fast recovery, so the row must already
be in fast recovery then. -/
theorem same_ack_cong_sync_quiet
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {ur rq : List (Entry Msg)}
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = false)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hrecover : c'.congestion.recover = c.congestion.recover)
    (hrecovery : c'.congestion.recovery = c.congestion.recovery)
    (hdup : c'.congestion.duplicate_acks.val =
      if isDuplicateAck inc.agreed inc.proto x then
        min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
      else c.congestion.duplicate_acks.val)
    (hround : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hcold : c'.send_cold.loss_flight = c.send_cold.loss_flight ∧
      c'.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧

      c'.send_cold.ep_last_seq = c.send_cold.ep_last_seq ∧
      (c'.send_cold.ep_min_until, c'.send_cold.ep_round_until) =
    (c.send_cold.ep_min_until, c.send_cold.ep_round_until) ∧
      c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)))
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)])
    (hrq : (rq = [] ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh) ∨
      ∃ t reduced, rq = Entry.congestion t
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced t)
    (hlatch : rq ≠ [] → fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast)
    (hqcw : c.congestion.recovery ≠ .Fast →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hnotw : c.state ≠ .TimeWait) :
    Fld.cong_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: (ur ++ rq))) := by
  dsimp only [Fld.holds]
  intro _ _
  have hurU : ∀ e ∈ ur, ∃ t n, e = Entry.report t (.urgent n) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · intro e he; cases he
    · intro e he; rw [List.mem_singleton] at he; exact ⟨tu, n, he⟩
  have hrqC : ∀ e ∈ rq, CongCwnd e :=
    congCwnd_of_quiet_rs (hrq.imp (fun h => h.1) id)
  -- the reaction after the receive: the optional urgent report, then `rq`
  generalize hrsdef : ur ++ rq = rs
  have hrsC : ∀ e ∈ rs, CongCwnd e := by
    rw [← hrsdef]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact Or.inr (Or.inr (hurU e he))
    · exact hrqC e he
  have hrsR : ∀ e ∈ rs, e.isReaction = true := fun e he => congCwnd_isReaction (hrsC e he)
  have hent : entries (procInc inc (Entry.received x m :: rs)).log =
      entries inc.log ++ Entry.received x m :: rs := procInc_entries _ _
  have hproto : (procInc inc (Entry.received x m :: rs)).proto =
      inc.proto ++ [.received x] ++ proj rs :=
    TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m rs
  have hagr : (procInc inc (Entry.received x m :: rs)).agreed = inc.agreed := rfl
  rw [hent, hproto, hagr]
  have hsplit : entries inc.log ++ Entry.received x m :: rs =
      (entries inc.log ++ [Entry.received x m]) ++ rs := by simp
  have hproj : proj (entries inc.log) = inc.proto := rfl
  -- the log observers
  have hdupE : dupAcks inc.agreed (entries inc.log ++ Entry.received x m :: rs) =
      if isDuplicateAck inc.agreed inc.proto x then dupAcks inc.agreed (entries inc.log) + 1
      else dupAcks inc.agreed (entries inc.log) := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hrsC, TcpLayerTopDataProcSnd.dupAcks_snoc_rx,
      hproj, hnew]
    rfl
  have hlossE : lossEpisode inc.agreed (entries inc.log ++ Entry.received x m :: rs) =
      lossEpisode inc.agreed (entries inc.log) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hrsC,
      lossEpisode_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hrtoE : rtoRecoveryPoint inc.agreed (entries inc.log ++ Entry.received x m :: rs) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hrsC,
      rtoRecoveryPoint_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hrx : inRecovery inc.agreed (entries inc.log ++ [Entry.received x m]) =
      inRecovery inc.agreed (entries inc.log) := by
    rw [TcpLayerTopDataProcSnd.inRecovery_snoc_rx, hproj, hnew]; rfl
  -- the urgent report moves neither the recovery state nor the last fast retransmit
  have hurRec : inRecovery inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ ur) =
      inRecovery inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · rw [List.append_nil]
    · exact TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_nonCong_reaction _ _ _
        (Or.inr (Or.inl ⟨tu, _, rfl⟩))
  have hurFrr : fastRetransmitRecord inc.agreed ((entries inc.log ++ [Entry.received x m]) ++ ur) =
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · rw [List.append_nil]
    · exact fastRetransmitRecord_snoc_reaction _ _ _ rfl
  obtain ⟨hrec1, hrec2⟩ := inRecovery_append_congCwnd inc.agreed
    ((entries inc.log ++ [Entry.received x m]) ++ ur) rq hrqC
  have hfull : ((entries inc.log ++ [Entry.received x m]) ++ ur) ++ rq =
      entries inc.log ++ Entry.received x m :: rs := by rw [← hrsdef]; simp
  rw [hurRec, hrx, hfull] at hrec1
  rw [hurRec, hurFrr, hrx, hfull] at hrec2
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj rs)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e he => by
          rcases hrsC e he with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inl h))),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  -- the previous row's field
  have hold : Fld.cong_sync.holds lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, o4, o5, o6, o7, o8, o9, -, -, o12⟩ :=
    hold hft hestL
  obtain ⟨hlf, hbud, hlastSeq, -, hpls, hple⟩ := hcold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the congestion record in force
    rw [← hrsdef]
    rcases hrq with ⟨rfl, hcw, hss⟩ | ⟨t, reduced, rfl⟩
    · refine ⟨pc, ?_, ?_, ?_, ?_⟩
      · rcases hur with rfl | ⟨tu, n, rfl⟩
        · rw [show entries inc.log ++ Entry.received x m :: ([] ++ []) =
            entries inc.log ++ [Entry.received x m] from rfl,
            TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
          exact hpc
        · rw [show entries inc.log ++ Entry.received x m :: ([Entry.report tu (.urgent n)] ++ []) =
            (entries inc.log ++ [Entry.received x m]) ++ [Entry.report tu (.urgent n)] by simp,
            TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
              (fun _ _ h => by cases h) (fun _ _ h => by cases h),
            TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
          exact hpc
      · rw [hcw]; exact hpcw
      · rw [hss]; exact hpss
      · rw [hmss]; exact hpsm
    · refine ⟨⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
        ?_, rfl, rfl, rfl⟩
      rw [show entries inc.log ++ Entry.received x m :: (ur ++ Entry.congestion t
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd reduced t) =
        ((entries inc.log ++ Entry.received x m :: ur) ++ [Entry.congestion t
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩]) ++
          TcpLayerTopDataProcBurst.optCwnd reduced t by simp]
      cases reduced
      · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
      · rw [TcpLayerTopDataProcBurst.optCwnd_true,
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
            (fun _ _ h => by cases h)
            (fun _ _ h => by cases h),
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE, hdup]
    cases isDuplicateAck inc.agreed inc.proto x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · rw [hdupE, hdup]
    cases isDuplicateAck inc.agreed inc.proto x <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
      omega
  · -- fast recovery
    rw [hrecovery, hlossE]
    constructor
    · intro hf
      rcases o6.mp hf with h | h
      · exact Or.inl (hrec1 h)
      · exact Or.inr h
    · rintro (h | h)
      · rcases hrec2 h with h | ⟨h3, hne⟩
        · exact o6.mpr (Or.inl h)
        · exact hlatch hne h3
      · exact o6.mpr (Or.inr h)
  · rw [hlossE]
    intro h
    rcases hrec2 h with h | ⟨h3, hne⟩
    · exact o7 h
    · rcases o6.mp (hlatch hne h3) with h' | h'
      · exact o7 h'
      · exact h'
  · -- the loss episode
    rw [hlossE]
    intro ep hep
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := o8 ep hep
    rw [hrecover, hlf, huna, hmax, hbud, hlastSeq]
    have hes : ∀ e ∈ Entry.received x m :: rs, ∀ s n, e ≠ Entry.sent s n := by
      intro e he s n
      rcases List.mem_cons.mp he with rfl | he
      · intro h; cases h
      · rcases hrsC e he with ⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩ <;> (intro h; cases h)
    refine ⟨e1, e2, e3, e4, e5, ?_⟩
    rcases roundSent with kept | ⟨ended, sack⟩
    · rw [kept]
      exact round_part_append hes e6 e7 (Nat.le_refl _) rfl rfl (Nat.le_refl _)
    · rcases sack with sack | noFlight
      · exact round_part_at_arrival (fun e mem => hes e (List.mem_cons_of_mem _ mem))
          hact hack (Or.inl sack) e6 rfl (Or.inr (congrArg UScalar.val ended))
      · rw [ended, noFlight]
        refine ⟨?_, ?_⟩
        · intro positive
          have impossible : ¬ (0#u64).val > 0 := by decide
          exact False.elim (impossible positive)
        · intro _ _ _ _ _ _ _ _ outstanding _
          obtain ⟨_, lo, hi, _⟩ := outstanding
          exact False.elim (Nat.not_lt_of_ge lo hi)
  · rw [hrtoE, huna, hrecover, hmax]; exact o9
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨prev, avoid, rep⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hent, hagr, hlossE, hpls, hple, huna]
      exact prev
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      obtain ⟨hi', hget'⟩ := sent_index_old hrsC (fun _ _ h => by cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [huna] at hy1
      rw [hmax] at hy2
      have hlen : (entries inc.log ++ Entry.received x m :: rs).length =
          (entries inc.log).length + (rs.length + 1) := by
        simp only [List.length_append, List.length_cons]
      rw [hlen]
      refine avoid_step hy2 (hround.imp (congrArg UScalar.val) (congrArg UScalar.val)) ?_ ?_
        (avoid i s n hi' hget' hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay))
      · refine sum_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · rcases index_split hk1 with rfl | ⟨j, rfl⟩
          · rw [get_at_arrival]
          · rw [get_after_arrival, take_after_arrival]
            have hcg : caGrowth inc.agreed (entries inc.log ++ Entry.received x m :: rs.take j) =
                false :=
              caGrowth_after_old _ _ _ _ _ (by rw [hproj]; exact hnew)
                (fun e he => hrsR e (List.mem_of_mem_take he))
            cases hj : rs[j]? with
            | none => cases congestionNow _ <;> rfl
            | some e =>
              rcases hrsC e (List.mem_of_getElem? hj) with ⟨t, cv, rfl⟩ | ⟨t, rfl⟩ | ⟨t, n, rfl⟩
              · cases congestionNow _ <;> simp [hcg]
              · cases congestionNow _ <;> rfl
              · cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · -- the repair history: a duplicate ACK makes no repair and grows cwnd only in fast
      -- recovery, where a loss detection follows every repair
      have hnoRep : ∀ j x' m', (Entry.received x m :: rs)[j]? = some (.received x' m') →
          repairs inc.agreed ((entries inc.log ++ Entry.received x m :: rs).take
            ((entries inc.log).length + j)) x' = false := by
        intro j x' m' hj
        match j with
        | 0 =>
          simp only [List.getElem?_cons_zero, Option.some.injEq, Entry.received.injEq] at hj
          obtain ⟨rfl, rfl⟩ := hj
          rw [Nat.add_zero, List.take_left' rfl]
          unfold repairs
          split
          · rw [hproj, hnew, Bool.and_false]
          · rfl
        | j + 1 =>
          rw [List.getElem?_cons_succ] at hj
          rcases hrsC _ (List.mem_of_getElem? hj) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
      have htake1 : (entries inc.log ++ Entry.received x m :: rs).take ((entries inc.log).length + 1) =
          entries inc.log ++ [Entry.received x m] := by
        rw [show entries inc.log ++ Entry.received x m :: rs =
          (entries inc.log ++ [Entry.received x m]) ++ rs by simp, List.take_left' (by simp)]
      have hnow1 : congestionNow ((entries inc.log ++ Entry.received x m :: rs).take
          ((entries inc.log).length + 1)) = some pc := by
        rw [htake1, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h)]
        exact hpc
      have hround' : c'.congestion.round_end.val = c.congestion.round_end.val ∨
          c'.congestion.round_end.val = c.send.max.val :=
        hround.imp (fun h => by rw [h]) (fun h => by rw [h])
      rcases hrq with ⟨hrq0, hcw, hss⟩ | ⟨t, reduced, hrq1⟩
      · refine rowRepairHistory_append (Entry.received x m :: rs) rep hent hagr
          (le_of_eq (by rw [hss])) (le_of_eq (by rw [hcw])) hround' (by rw [huna]) (by rw [hmax])
          (fun _ => hnotw) hnoRep ?_
        intro j t' cv' pc' hj
        match j with
        | 0 => simp at hj
        | j + 1 =>
          rw [List.getElem?_cons_succ] at hj
          have hmem := List.mem_of_getElem? hj
          rw [← hrsdef, hrq0, List.append_nil] at hmem
          obtain ⟨_, _, h⟩ := hurU _ hmem
          cases h
      · subst hrq1
        subst hrsdef
        by_cases hF : c.congestion.recovery = .Fast
        · have hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
            rcases o6.mp hF with h | h
            · exact o7 h
            · exact h
          exact rowRepairHistory_in_episode _ hent hagr hep hnoRep
        · obtain ⟨hcwle, hssle⟩ := hqcw hF
          rcases hur with rfl | ⟨tu, n, rfl⟩
          · by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
            · exact rowRepairHistory_of_cut _ hent hagr _ rfl rfl 1 t _ pc rfl hnow1
                (by show c'.congestion.cwnd.val < pc.cwnd; rw [hpcw]; exact hlt) hnoRep
            · refine rowRepairHistory_append _ rep hent hagr hssle (by omega) hround' (by rw [huna])
                (by rw [hmax]) (fun _ => hnotw) hnoRep ?_
              intro j t' cv' pc' hj hpc'
              match j with
              | 0 => simp at hj
              | 1 =>
                simp only [List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, Entry.congestion.injEq] at hj
                obtain ⟨-, rfl⟩ := hj
                rw [hnow1] at hpc'
                cases hpc'
                show c'.congestion.cwnd.val ≤ pc.cwnd
                rw [hpcw]; omega
              | j + 2 =>
                simp only [List.nil_append, List.getElem?_cons_succ] at hj
                have hmem := List.mem_of_getElem? hj
                cases reduced <;> simp [TcpLayerTopDataProcBurst.optCwnd] at hmem
          · -- with the urgent report the congestion record is the third entry after the log
            have hnow2 : congestionNow ((entries inc.log ++ Entry.received x m ::
                ([Entry.report tu (.urgent n)] ++ Entry.congestion t
                  ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
                  TcpLayerTopDataProcBurst.optCwnd reduced t)).take
                ((entries inc.log).length + 2)) = some pc := by
              rw [show entries inc.log ++ Entry.received x m ::
                  ([Entry.report tu (.urgent n)] ++ Entry.congestion t
                    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
                    TcpLayerTopDataProcBurst.optCwnd reduced t) =
                  ((entries inc.log ++ [Entry.received x m]) ++ [Entry.report tu (.urgent n)]) ++
                    Entry.congestion t
                      ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
                      TcpLayerTopDataProcBurst.optCwnd reduced t by simp,
                List.take_left' (by simp),
                TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h),
                TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
                  (fun _ _ h => by cases h) (fun _ _ h => by cases h)]
              exact hpc
            by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
            · exact rowRepairHistory_of_cut _ hent hagr _ rfl rfl 2 t _ pc rfl hnow2
                (by show c'.congestion.cwnd.val < pc.cwnd; rw [hpcw]; exact hlt) hnoRep
            · refine rowRepairHistory_append _ rep hent hagr hssle (by omega) hround' (by rw [huna])
                (by rw [hmax]) (fun _ => hnotw) hnoRep ?_
              intro j t' cv' pc' hj hpc'
              match j with
              | 0 => simp at hj
              | 1 => simp at hj
              | 2 =>
                simp only [List.singleton_append, List.getElem?_cons_succ, List.getElem?_cons_zero,
                  Option.some.injEq, Entry.congestion.injEq] at hj
                obtain ⟨-, rfl⟩ := hj
                rw [hnow2] at hpc'
                cases hpc'
                show c'.congestion.cwnd.val ≤ pc.cwnd
                rw [hpcw]; omega
              | j + 3 =>
                simp only [List.singleton_append, List.getElem?_cons_succ] at hj
                have hmem := List.mem_of_getElem? hj
                cases reduced <;> simp [TcpLayerTopDataProcBurst.optCwnd] at hmem

#print axioms same_ack_cong_sync_quiet

end QuietField

/-! ## The cold send state and `round_end` through the ACK check -/

section AckCold

open TcpLayerArrive (bind_ok_inv)
open TcpLayerTopDataGeneralGoReactCong (DupQuiet duplicate_quiet)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

theorem ColdKeep.of_rowFrame {c d : conn.Conn B E}
    (h : TcpLayerTopDataGeneralGoReactCong.RowFrame c d) : ColdKeep c d := by
  obtain ⟨-, -, -, h4, h5, h6, h7, h8, h9, -⟩ := h
  exact ⟨h6, h7, h8, h9, h4, h5⟩

/-- `sack_recovery` changes only `sack_resent` and `room` of the cold send state. -/
theorem sack_recovery_cold {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : ColdKeep x d :=
  ColdKeep.of_rowFrame (TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion h).2.2.2.1

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
keeps the cold send fields `cong_sync` reads apart from the round count (no
fast retransmit, so no new loss episode budget). -/
theorem duplicate_quiet_cold {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (hguard : c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) : ColdKeep c d := by
  by_cases hw : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window
  · exact ColdKeep.of_rowFrame
      (TcpLayerTopDataGeneralGoReactCong.duplicate_quiet_same_window hmss hw.1 hw.2
        (hguard hw.1 hw.2) h).2.2.1
  · have moved : c.incarnation.has_rx_ack_window = false ∨
        c.incarnation.last_rx_ack_window ≠ window := by
      cases hh : c.incarnation.has_rx_ack_window
      · exact Or.inl rfl
      · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
    exact ColdKeep.of_rowFrame
      (TcpLayerTopDataGeneralGoReactCong.duplicate_window_changed_frame moved h).2.2.2.2.1

private theorem update_window_scaled_cold {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl⟩)

private theorem zwp_acked_cold {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  obtain ⟨_, hrun, fields, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h, fields]; exact ⟨rfl, rfl⟩

private theorem take_window_cold {x d : conn.Conn B E} {p u a w : U64}
    (h : arrive.Conn.take_window iR iM eR eM x p u a w = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  unfold arrive.Conn.take_window at h
  obtain ⟨y, hy, h⟩ := bind_ok_inv h
  have a1 := update_window_scaled_cold hy
  split at h
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨b1, b2⟩ := zwp_acked_cold h
      exact ⟨b1.trans a1.1, b2.trans a1.2⟩
    · rw [← ok_inj h]; exact a1
  · rw [← ok_inj h]; exact a1

private theorem after_ack_cold {x d : conn.Conn B E} {st : arrive.Step}
    (h : arrive.Conn.after_ack iR iM eR eM x = ok (st, d)) (hst : x.state = .Established) :
    d = x := by
  obtain ⟨st', d', hrun, hnot, hfa⟩ := TcpLayerTopCloseArriveSpec.after_ack_spec iR iM eR eM x
  rw [hrun] at h
  obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj h)
  by_cases hf : (match x.send.fin with | .Sent at' => x.send.una.val > at'.val | _ => false)
  · obtain ⟨-, -, -, other⟩ := hfa hf
    exact (other (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)
      (by change x.state ≠ _; rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- The ACK check on the same-ACK slice when the recovery state is kept
(`hkept`: no SACK entry into fast recovery): `same_ack_congestion`'s quiet
branch, with the duplicate stage's values on the returned row. -/
theorem same_ack_quiet_cong (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hkept : c2.congestion.recovery = c.congestion.recovery) :
    ∃ cg : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      (a = c.send.una → c.send.iss.val < c.send.una.val → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window) →
        ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una → DupQuiet cg c2.congestion) ∧
      ((a = c.send.una → c.send.iss.val < c.send.una.val → ¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
          c.last_rx_ack_window = seg.window)) →
        c2.congestion = { cg with cwnd := c2.congestion.cwnd } ∧
          c2.congestion.cwnd.val ≤ cg.cwnd.val) ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window ∧
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        TcpLayerTopDataGeneralGoReactCong.ColdFrame c c2) := by
  obtain ⟨cg, c3, hframe, hround, hdupq, hnodup, hentry, _⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE hsacked hlim hwf hcms hfloor hceil
      hopen hgo hlift hle
  have hquiet : c2.congestion = c3 ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
        ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window ∧
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        TcpLayerTopDataGeneralGoReactCong.ColdFrame c c2) := by
    rcases hentry with h | ⟨r3, haeq, ⟨-, -, -, pcong, -⟩, entered, -⟩
    · exact h
    · exfalso
      obtain ⟨enone, -, -, -, efast, -⟩ := entered
      rw [pcong] at enone
      rw [efast] at hkept
      have hcg : cg.recovery = .Fast := by rw [hframe.2.2.1]; exact hkept.symm
      by_cases issued : c.send.iss.val < c.send.una.val
      · by_cases hd : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
            c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
            c.last_rx_ack_window = seg.window
        · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una :=
            fun g => g.1 hcg
          have e := congrArg congestion.Congestion.recovery (hdupq haeq issued hd hng).1
          rw [enone, hcg] at e; cases e
        · have e := congrArg congestion.Congestion.recovery (hnodup (fun _ _ => hd)).1
          rw [enone, hcg] at e; cases e
      · have e := congrArg congestion.Congestion.recovery
          (hnodup (fun _ acknowledged => (issued acknowledged).elim)).1
        rw [enone, hcg] at e; cases e
  obtain ⟨same, hcold⟩ := hquiet
  refine ⟨cg, hframe, hround, fun ha issued hd hg => ?_, fun hd => ?_, hcold⟩
  · rw [same]; exact hdupq ha issued hd hg
  · rw [same]; exact hnodup hd

/-- `round_end` and the cold send fields through the ACK check on the same-ACK
slice, when the recovery state is kept (`hkept`: no SACK entry into fast
recovery). Read from `same_ack_quiet_cong`. -/
theorem same_ack_round_cold (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una seg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hkept : c2.congestion.recovery = c.congestion.recovery) :
    ∃ cg : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      ((a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val) →
        (c.has_rx_ack_window = true → c.last_rx_ack_window = seg.window →
          ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2) ∧
      (¬ (a = c.send.una ∧ seg.text = 0#usize ∧
          ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val) →
        c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2) := by
  obtain ⟨cg, hframe, hround, hdupq, hnodup, hcold⟩ :=
    same_ack_quiet_cong lwE hsacked hlim hwf hcms hfloor hceil hopen hgo hlift hle hkept
  have keep (A : Prop) (hA : A → ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una)
      (hdA : a = c.send.una → (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = seg.window) → A) :
      c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2 := by
    refine ⟨?_, ?_⟩
    · by_cases ha : a = c.send.una
      · by_cases issued : c.send.iss.val < c.send.una.val
        · by_cases hd : seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
              c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
              c.last_rx_ack_window = seg.window
          · rw [(hdupq ha issued hd (hA (hdA ha hd))).1]
          · rw [(hnodup (fun _ _ => hd)).1]
        · rw [(hnodup (fun _ acknowledged => (issued acknowledged).elim)).1]
      · rw [(hnodup (fun ack _ => absurd ack ha)).1]
    · obtain ⟨k1, k2, k3, k4, k5, k6, -⟩ := hcold (fun ⟨ack, empty, fin, flight, window, recent, guard⟩ =>
      hA (hdA ack ⟨empty, fin, flight, window, recent⟩) guard)
      exact ⟨k3, k4, k5, k6, k1, k2⟩
  refine ⟨cg, hframe, hround, fun hB hg => ?_, fun hB => ?_⟩
  · exact keep (c.has_rx_ack_window = true ∧ c.last_rx_ack_window = seg.window)
      (fun h => hg h.1 h.2) (fun _ h => ⟨h.2.2.2.1, h.2.2.2.2⟩)
  · exact keep False (fun h => h.elim) (fun ack h => hB ⟨ack, h.1, h.2.1, h.2.2.1⟩)

end AckCold

/-! ## `cong_sync` on the same-ACK slice when no fast retransmit starts -/

section SliceField

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

/-- `same_ack_cong_sync_slice` for any receive tail that keeps the send state, the
congestion state, the ends, the cold send state, the agreement and the ACK window
record of the row `c2` the ACK check left. -/
theorem same_ack_cong_sync_slice_tail (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {u : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state)
    (vsend : c'.send = c2.send) (vcong : c'.congestion = c2.congestion) (vends : c'.ends = c2.ends)
    (vcold : c'.send_cold = c2.send_cold) (vagr : c'.agreed = c2.agreed)
    (vhas : c'.has_rx_ack_window = c2.has_rx_ack_window)
    (vlast : c'.last_rx_ack_window = c2.last_rx_ack_window)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (reduced : Bool)
    (hlatch : quietReaction c c' x.t reduced ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' x.t reduced))) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the ACK check's row
  obtain ⟨position, lifted, unadvanced, same⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hnoadv
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ position.val ∧
      position.val ≤ c.send.max.val := by
    by_contra wrong
    have dropped : arrive.Step.Go = .Drop := (outside (by omega)).1
    cases dropped
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  simp only [Nat.not_lt.mpr unadvanced, ↓reduceIte] at una2
  -- the congestion state
  obtain ⟨cg, hframe, -, hdupq, hnodup, -⟩ :=
    same_ack_quiet_cong lwE env.sacked hlim env.cong env.cold
      (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted
      unadvanced hkept
  obtain ⟨fmss, frec, frecov, fdup, fcw, fss, -⟩ := hframe
  obtain ⟨cg', hframe', hround', hq1, hq2⟩ :=
    same_ack_round_cold lwE env.sacked hlim env.cong env.cold
      (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hgo lifted
      unadvanced hkept
  obtain ⟨fmss', frec', frecov', fdup', -, -, -⟩ := hframe'
  let duplicateTest := sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
    c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
    c.last_rx_ack_window = sg.window
  have hiff : isDuplicateAck inc.agreed inc.proto x = true ↔
      position = c.send.una ∧ duplicateTest := by
    have issMax := Nat.lt_of_lt_of_le hiu env.una_le_max
    have sender := hm.snd_sync hft issMax
    have iss : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [sender.1]; rfl
    have synced : (sndState inc.agreed inc.proto).synAcked = true := by
      rw [sender.2.2.2.1]
      exact decide_eq_true hiu
    constructor
    · intro dup
      have test := dup
      rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack iss synced hsyn
        (TcpLayerTopDataProcSnd.isDuplicateAck_noFin dup)] at test
      simp only [Bool.and_eq_true, beq_iff_eq] at test
      have ack := test.1.2.trans env.snd_una
      have iff := TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff lwB lwE env hm hft
        hseg hiu hact hack hsyn ack
      exact ⟨same.mp ack, iff.mp dup⟩
    · rintro ⟨positionEq, tests⟩
      exact (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff lwB lwE env hm hft
        hseg hiu hact hack hsyn (same.mpr positionEq)).mpr tests
  have hrow : c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.duplicate_acks.val =
        (if isDuplicateAck inc.agreed inc.proto x then
          min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
        else c.congestion.duplicate_acks.val) := by
    by_cases hA : position = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet (same.mpr positionEq)
        refine ⟨tests.1, tests.2.2.1, ⟨tests.2.2.2.1, tests.2.2.2.2, ?_, ?_, ?_⟩, tests.2.1⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, hd, -, -⟩ := hdupq positionEq hiu tests hng
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr ⟨positionEq, tests⟩))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [hd, fdup]
    · have heq := (hnodup (fun ack _ tests => hA ⟨ack, tests⟩)).1
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hiff.mp h)))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [heq, fdup]
  have cold : c2.congestion.round_end = cg'.round_end ∧ ColdKeep c c2 := by
    by_cases duplicate : position = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val
    · exact hq1 duplicate (fun hhas hlast hg =>
        hquiet (same.mpr duplicate.1) ⟨duplicate.2.1, duplicate.2.2.2, ⟨hhas, hlast,
          by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
          by rw [← frec']; exact hg.2.2⟩, duplicate.2.2.1⟩)
    · exact hq2 duplicate
  have hround : c2.congestion.round_end = c.congestion.round_end ∨
      c2.congestion.round_end = c.send.max := by rw [cold.1]; exact hround'
  -- the log
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
    (by rw [env.snd_una]; exact hnoadv)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  -- the round's send count: kept, or reset by the SACK blocks with SACK agreed
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    obtain ⟨hpeerOn, hourOn⟩ := hm.agreed_sack_sync hft hest.ne_synSent hest.ne_timeWait
    have hsynsNe : ourSyns inc.proto ≠ [] := by
      intro hnil
      have hnone :=
        TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
      have hiss1 := (hm.snd_sync hft (by have := env.una_le_max; omega)).1
      rw [hnone] at hiss1; cases hiss1
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)) := by
    rw [vcold]
    rcases hsent with same | ⟨reset, on⟩
    · exact Or.inl same
    · exact Or.inr ⟨reset, Or.inl (hagreedOn on)⟩
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ColdKeep.trans cold.2 (ColdKeep.of_eq vcold)
  refine same_ack_cong_sync_quiet
    (ur := TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)))
    (rq := quietReaction c c' x.t reduced) hm hft hestL hact hack hnew
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact hrow.1) (by rw [vcong]; exact hrow.2.1) (by rw [vcong]; exact hrow.2.2.1)
    (by rw [vcong]; exact hrow.2.2.2) (by rw [vcong]; exact hround)
    ⟨k1, k2, k3, k4, k5, k6⟩ roundSent (by rw [vhas, has2]) ?_
    (by
      cases u with
      | none => exact Or.inl rfl
      | some n => exact Or.inr ⟨x.t, n, rfl⟩)
    ?_ hlatch ?_ (by rcases hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
  · rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  · by_cases hu : c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh ∧ c'.ecn.reduced_until = c.ecn.reduced_until
    · left
      refine ⟨?_, hu.1, hu.2.1⟩
      unfold quietReaction; rw [ite_eq_left_of_eq_true _ _ (eq_true hu)]
    · right
      refine ⟨x.t, reduced, ?_⟩
      unfold quietReaction; rw [ite_eq_right_of_eq_false _ _ (eq_false hu)]
  · -- outside fast recovery the ACK check grows neither cwnd nor ssthresh
    intro hF
    rw [vcong]
    by_cases hA : position = c.send.una ∧ duplicateTest
    · obtain ⟨positionEq, tests⟩ := hA
      have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet (same.mpr positionEq)
        refine ⟨tests.1, tests.2.2.1, ⟨tests.2.2.2.1, tests.2.2.2.2, ?_, ?_, ?_⟩, tests.2.1⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, -, -, hnf, -⟩ := hdupq positionEq hiu tests hng
      have hcg : cg.recovery ≠ .Fast := by rw [frecov]; exact hF
      refine ⟨by rw [hnf hcg]; exact fcw, ?_⟩
      rw [heq]
      exact fss
    · obtain ⟨heq, hle⟩ := hnodup (fun ack _ tests => hA ⟨ack, tests⟩)
      refine ⟨hle.trans fcw, ?_⟩
      rw [heq]; exact fss

#print axioms same_ack_cong_sync_slice_tail

/-- `RowMatchesInc.cong_sync` of the processed row on the same-ACK slice when
the arrival starts no fast retransmit (`hquiet`), for the record's new log with
`quietReaction` after the receive. The row facts come from the translated ACK
check (`same_ack_congestion`, `same_ack_round_cold`, the ACK check's detail
spec) and the receive tail (`go_slice_ack_view_with_retransmit`,
`go_slice_cold_kept`). `hlatch` is the case where `inRecovery` reads the
record as the start of fast recovery and the row is not in fast recovery. -/
theorem same_ack_cong_sync_slice (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {u : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) x.seg.header.ack = false)
    (hquiet : x.seg.header.ack = UInt32.ofNat c.send.una.val →
      ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
        DuplicateFirstGuard c sg.window ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false))
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (hsent : TcpLayerTopDataGeneralGoReactCong.SackRoundRead c c2)
    (reduced : Bool)
    (hlatch : quietReaction c c' x.t reduced ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          quietReaction c c' x.t reduced))) := by
  -- the receive tail after the ACK check
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨vcold, vagr, vhas, vlast⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  exact same_ack_cong_sync_slice_tail (u := u) lwB lwE env hm hseg hsyn hack hgo hest vsend vcong
    vends vcold vagr vhas vlast hiu hact hnoadv hquiet hkept hsent reduced hlatch

#print axioms same_ack_cong_sync_slice

end SliceField



/-! ## `cong_sync` when the third duplicate ACK starts fast retransmit -/

section ThirdField

open TcpLayerTopDataGeneralGoLog (procInc procInc_entries)
open TcpLayerTopFrame (Fld)

variable {M : Type}

theorem dupAcks_snoc_lossDetected (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    dupAcks a (tr ++ [.lossDetected t y]) = dupAcks a tr := by
  unfold dupAcks
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem inRecovery_snoc_lossDetected (a : Agreed) (tr : List (Entry M)) (t : Nat) (y : UInt32) :
    inRecovery a (tr ++ [.lossDetected t y]) = inRecovery a tr := by
  unfold inRecovery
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

/-- `RowMatchesInc.cong_sync` of the processed row when the arrival is the
third duplicate ACK and starts fast retransmit, for the record's new log
`inc.log ++ .received x m :: (ur ++ lossSuffix)`: the optional urgent report
`ur` of the receive (`hur`), then the loss of SND.UNA, the congestion record
of the row's values, and `cwndReduced` when `reduced`. The urgent report moves
no congestion observer, no send state and no outstanding segment. The old row
is outside fast recovery and the log has no post-RTO recovery point. The row
facts are what a loss entry on a same ACK leaves (`duplicate`'s fast
retransmit, or the SACK entry): fast recovery with
`recover` at SND.MAX - 1, the duplicate count in step with the log after the arrival
(`cong_sync`'s two count clauses; three after a fast retransmit), the loss flight SND.MAX -
SND.UNA, no segment of the episode sent yet and its round at SND.UNA, the
previous loss window kept. One premise remains about the new episode:
`hbudget`, the segment budget `init_recovery_budget` sets against the log's
outstanding segments. No earlier send is in the new episode: no episode runs
at the duplicate ACK itself. -/
theorem same_ack_cong_sync_third
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {t : Nat} {reduced : Bool}
    {ur : List (Entry Msg)}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = false)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hnoRto : rtoRecoveryPoint inc.agreed (entries inc.log) = none)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hrecovery : c'.congestion.recovery = .Fast)
    (hrecover : c'.congestion.recover.val = c.send.max.val - 1)
    (hdup : (c'.congestion.duplicate_acks.val ≥ 3 ↔
        dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) ≥ 3) ∧
      (c'.congestion.duplicate_acks.val < 3 → c'.congestion.duplicate_acks.val =
        dupAcks inc.agreed (entries inc.log ++ [Entry.received x m])))
    (hround : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hlf : c'.send_cold.loss_flight.val = c.send.max.val - c.send.una.val)
    (hsent : c'.send_cold.ep_seg_sent.val = 0)
    (hpls : c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start)
    (hple : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)]) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (ur ++ TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced))) := by
  dsimp only [Fld.holds]
  intro _ _
  -- the optional urgent report: no congestion observer, no event, no send
  have hurU : ∀ e ∈ ur, ∃ t n, e = Entry.report t (.urgent n) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · intro e he; cases he
    · intro e he; rw [List.mem_singleton] at he; exact ⟨tu, n, he⟩
  have hurC : ∀ e ∈ ur, CongCwnd e := fun e he => Or.inr (Or.inr (hurU e he))
  have hurP : proj ur = [] := by
    rcases hur with rfl | ⟨tu, n, rfl⟩ <;> rfl
  have houtU : outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m] ++ ur) =
      outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) := by
    rcases hur with rfl | ⟨tu, n, rfl⟩
    · rw [List.append_nil]
    · exact outstandingSegments_snoc_report _ _ _ _
  set rx : Entry Msg := Entry.received x m with hrxd
  set ld : Entry Msg := Entry.lossDetected t (UInt32.ofNat c.send.una.val) with hldd
  set cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  set q : List (Entry Msg) :=
    Entry.congestion t cv :: TcpLayerTopDataProcBurst.optCwnd reduced t
  have hsuffix : TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced = ld :: q := by
    unfold TcpLayerTopDataGeneralGoReact.lossSuffix
    rw [TcpLayerTopDataProcBurst.optEntry_some]
    rfl
  rw [hsuffix]
  have hqC : ∀ e ∈ q, CongCwnd e :=
    congCwnd_of_quiet_rs (Or.inr ⟨t, reduced, rfl⟩)
  have hqR : ∀ e ∈ q, e.isReaction = true := fun e he => congCwnd_isReaction (hqC e he)
  have hent : entries (procInc inc (rx :: (ur ++ ld :: q))).log =
      entries inc.log ++ rx :: (ur ++ ld :: q) :=
    procInc_entries _ _
  have hproto : (procInc inc (rx :: (ur ++ ld :: q))).proto =
      inc.proto ++ [.received x] ++ proj q := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc, TcpProtoSpec.SendStream.proj_append, hurP,
      List.nil_append]
    rfl
  have hagr : (procInc inc (rx :: (ur ++ ld :: q))).agreed = inc.agreed := rfl
  rw [hent, hproto, hagr]
  have hproj : proj (entries inc.log) = inc.proto := rfl
  -- the log up to the loss detection: the arrival and the optional urgent report
  set P : List (Entry Msg) := entries inc.log ++ [rx] ++ ur with hPd
  have hsplit : entries inc.log ++ rx :: (ur ++ ld :: q) = (P ++ [ld]) ++ q := by
    rw [hPd]; simp
  -- the previous row's field
  have hold : Fld.cong_sync.holds lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨-, o2, o3, -, -, o6, -, -, -, -, -, o12⟩ := hold hft hestL
  have hnoEp : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some _ => exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hnf
  -- the log observers
  have hdupP : dupAcks inc.agreed P = dupAcks inc.agreed (entries inc.log ++ [rx]) := by
    rw [hPd, dupAcks_append_congCwnd _ _ _ hurC]
  have hdupE : dupAcks inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q)) =
      dupAcks inc.agreed (entries inc.log ++ [rx]) := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hqC, dupAcks_snoc_lossDetected, hdupP]
  have hloss1 : lossEpisode inc.agreed (entries inc.log ++ [rx]) =
      lossEpisode inc.agreed (entries inc.log) :=
    lossEpisode_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)
  have hlossP : lossEpisode inc.agreed P = lossEpisode inc.agreed (entries inc.log) := by
    rw [hPd, lossEpisode_append_congCwnd _ _ _ hurC, hloss1]
  have hprojP : proj P = proj (entries inc.log ++ [rx]) := by
    rw [hPd, TcpProtoSpec.SendStream.proj_append, hurP, List.append_nil]
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
  have hst1 := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack
    inc.agreed inc.proto x hact hack hiss
  have hnxt1 : (sndState inc.agreed (proj P)).nxt = UInt32.ofNat c.send.max.val := by
    rw [hprojP, TcpLayerTopDataRfcRx.proj_snoc_received, hproj, hst1]; exact env.snd_nxt
  have hiss1 : (sndState inc.agreed (proj P)).iss.isSome = true := by
    rw [hprojP, TcpLayerTopDataRfcRx.proj_snoc_received, hproj, hst1]; exact hiss
  have huna1 : (sndState inc.agreed (proj P)).una = UInt32.ofNat c.send.una.val := by
    rw [hprojP, TcpLayerTopDataRfcRx.proj_snoc_received, hproj,
      TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
        (TcpLayerTopDataGeneralGo.not_lt32_of_eq (hak.trans env.snd_una.symm))]
    exact env.snd_una
  have hl2 : lossEpisode inc.agreed (P ++ [ld]) =
      (some { recover := (sndState inc.agreed (proj P)).nxt,
              segments := outstandingSegments inc.agreed P,
              flight := if (sndState inc.agreed (proj P)).iss.isSome then
                ((sndState inc.agreed (proj P)).nxt -
                  (sndState inc.agreed (proj P)).una).toNat else 0 },
        (lossEpisode inc.agreed (entries inc.log)).2) := by
    rw [lossEpisode_snoc_lossDetected _ _ _ _ (by rw [hlossP]; exact hnoEp), hlossP]
  have hlossE : lossEpisode inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q)) =
      lossEpisode inc.agreed (P ++ [ld]) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hqC]
  have hrtoE : rtoRecoveryPoint inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q)) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hqC, rtoRecoveryPoint_snoc_lossDetected,
      hPd, rtoRecoveryPoint_append_congCwnd _ _ _ hurC,
      rtoRecoveryPoint_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hsplit2 : entries inc.log ++ rx :: (ur ++ ld :: q) =
      ((P ++ [ld]) ++ [Entry.congestion t cv]) ++
        TcpLayerTopDataProcBurst.optCwnd reduced t := by
    rw [hPd]; simp [q]
  have hcn : congestionNow (entries inc.log ++ rx :: (ur ++ ld :: q)) = some cv := by
    rw [hsplit2]
    cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
    · rw [TcpLayerTopDataProcBurst.optCwnd_true,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)
          (fun _ _ h => by cases h),
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj q)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e he => by
          rcases hqC e he with h | h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
          · exact Or.inr (Or.inl h))),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmax1 : 1 ≤ c.send.max.val := by
    have h1 := env.iss_lo
    have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have := env.iss_le_una; have := env.una_le_max
    omega
  have hqS : ∀ e ∈ ur ++ ld :: q, ∀ s n, e ≠ .sent s n := by
    intro e he s n h
    rcases List.mem_append.mp he with he | he
    · obtain ⟨_, _, he'⟩ := hurU e he
      rw [he'] at h; cases h
    rcases List.mem_cons.mp he with he | he
    · rw [he, hldd] at h; cases h
    · rcases hqC e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases h
  refine ⟨⟨cv, hcn, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE]; exact hdup.1
  · rw [hdupE]; exact hdup.2
  · rw [hrecovery, hlossE, hl2]; simp
  · rw [hlossE, hl2]; intro _; rfl
  · -- the new loss episode
    rw [hlossE, hl2]
    intro ep hep
    obtain rfl := Option.some.inj hep
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (sndState inc.agreed (proj P)).nxt = _
      rw [hnxt1, hrecover]
      congr 1
      omega
    · show (if _ then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hiss1), hnxt1, huna1, hlf]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
        (by have := env.flight_le; omega)
    · rw [huna, hrecover]; have := env.una_le_max; omega
    · rw [hrecover, hmax]; omega
    · show _ ≤ max (outstandingSegments inc.agreed P / 2) 1
      rw [show outstandingSegments inc.agreed P =
        outstandingSegments inc.agreed (entries inc.log ++ [rx]) from houtU]
      exact hbudget
    · intro hpos; omega
    · -- an earlier send is in no running episode at the duplicate ACK itself
      intro i s n _ hget _ _ hcont _ _
      exfalso
      obtain ⟨hi', -⟩ := sent_index_before hqS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      have hk : (lossEpisode inc.agreed ((entries inc.log ++ rx :: (ur ++ ld :: q)).take
          ((entries inc.log).length + 1))).1.isSome = true :=
        hcont _ (by omega) (by simp [hent])
      have htake : (entries inc.log ++ rx :: (ur ++ ld :: q)).take
          ((entries inc.log).length + 1) = entries inc.log ++ [rx] := by
        simp [List.take_append]
      rw [htake, hloss1, hnoEp] at hk
      cases hk
  · -- no post-RTO recovery point (`hnoRto`)
    rw [hrtoE, hnoRto]
    exact ⟨fun h => absurd rfl h, fun _ h => by cases h⟩
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨prev, avoid, -⟩ := o12
    refine ⟨?_, ?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hent, hagr, hlossE, hl2]
      dsimp only
      rw [hpls, hple, huna]
      rw [hnoEp] at prev
      revert prev
      cases (lossEpisode inc.agreed (entries inc.log)).2 with
      | none => exact id
      | some w =>
        rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
        exact ⟨a1, a2, a3, a4, fun _ => a5 rfl, a6, a7, a8⟩
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc hstay
      obtain ⟨hi', hget'⟩ := sent_index_before hqS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [huna] at hy1
      rw [hmax] at hy2
      have hlen : (entries inc.log ++ rx :: (ur ++ ld :: q)).length =
          (entries inc.log).length + ((ur ++ ld :: q).length + 1) := by
        simp only [List.length_append, List.length_cons]
      rw [hlen]
      refine avoid_step hy2 (hround.imp (congrArg UScalar.val) (congrArg UScalar.val)) ?_ ?_
        (avoid i s n hi' hget' hss y hy1 hy2 hocc (stay_of_prefix (by simp) hstay))
      · refine sum_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => ?_) (fun k hk1 hk2 => ?_)
        · rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
        · rcases index_split hk1 with rfl | ⟨j, rfl⟩
          · rw [get_at_arrival]
          · rw [get_after_arrival, take_after_arrival]
            rcases Nat.lt_or_ge j ur.length with hju | hju
            · -- the urgent report adds no growth
              rw [List.getElem?_append_left hju, List.getElem?_eq_getElem hju]
              obtain ⟨tu, nu, heu⟩ := hurU _ (List.getElem_mem hju)
              rw [heu]
            · obtain ⟨j2, rfl⟩ : ∃ j2, j = ur.length + j2 := ⟨j - ur.length, by omega⟩
              rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
              cases j2 with
              | zero => rfl
              | succ j2 =>
                rw [List.getElem?_cons_succ]
                have htk : (ur ++ ld :: q).take (ur.length + (j2 + 1)) =
                    ur ++ ld :: q.take j2 := by
                  rw [List.take_append, List.take_of_length_le (by omega),
                    show ur.length + (j2 + 1) - ur.length = j2 + 1 by omega, List.take_succ_cons]
                rw [htk]
                have hcg : caGrowth inc.agreed (entries inc.log ++ rx :: (ur ++ ld :: q.take j2)) =
                    false := by
                  rw [show entries inc.log ++ rx :: (ur ++ ld :: q.take j2) =
                    (entries inc.log ++ rx :: ur) ++ ld :: q.take j2 by simp]
                  exact caGrowth_after_loss _ _ _ _ _ (fun e he => hqR e (List.mem_of_mem_take he))
                cases hj : q[j2]? with
                | none => cases congestionNow _ <;> rfl
                | some e =>
                  rcases hqC e (List.mem_of_getElem? hj) with ⟨t', cv', rfl⟩ | ⟨t', rfl⟩ |
                      ⟨t', n', rfl⟩
                  · cases congestionNow _ <;> simp [hcg]
                  · cases congestionNow _ <;> rfl
                  · cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · -- the repair history: the loss detection ends the premise of every earlier repair
      refine rowRepairHistory_of_kill ((entries inc.log).length + 1 + ur.length) ld ?_
        (Or.inl ⟨_, _, hldd⟩) ?_
      · rw [hent, get_after_arrival, List.getElem?_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem?_cons_zero]
      · intro i x' m' hi hget
        rw [hent] at hget
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 1 + (ur.length + 1 + j) :=
          ⟨i - (entries inc.log).length - 1 - ur.length - 1, by omega⟩
        rw [get_after_arrival, List.getElem?_append_right (by omega),
          show ur.length + 1 + j - ur.length = j + 1 by omega, List.getElem?_cons_succ] at hget
        rcases hqC _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

#print axioms same_ack_cong_sync_third

end ThirdField

/-! ## The row a fast retransmit leaves -/

section AckFirst

open TcpLayerArrive (bind_ok_inv)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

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

private theorem cap_successive_loss_keep {x d : conn.Conn B E} {una pc ps : U64}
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

private theorem sack_recovery_sent {x d : conn.Conn B E}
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

/-- `duplicate` when it starts fast retransmit (`DupFirstGuard` at SND.UNA on
the last window heard): three duplicate ACKs, `round_end` kept, the new
episode's budget initialised with no segment of its round sent, and the
previous loss window kept. Read from the translated `duplicate`. -/
theorem duplicate_first_cold {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (hhas : c.has_rx_ack_window = true) (hlast : c.last_rx_ack_window = window)
    (hguard : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.congestion.duplicate_acks.val = 3 ∧ d.congestion.round_end = c.congestion.round_end ∧
      d.send_cold.ep_seg_sent.val = 0 ∧
      d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      d.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      d.congestion.recovery = .Fast ∧
      (1 < d.send_cold.ep_seg_budget.val →
        0 < c.send_cold.largest_flight_segment.val ∧
        d.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
          (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
            TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
          c.send_cold.largest_flight_segment.val - 1) /
            c.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (d.cc.cubic.epoch_active = false ∨ (c.settings.algorithm = .Reno ∧ d.cc.cubic = c.cc.cubic)) := by
  have notFast : c.incarnation.congestion.recovery ≠ .Fast := hguard.1
  have recoveryCase :
      (match c.incarnation.congestion.recovery with
       | .None => ok (congestion.Recovery.None, false)
       | .Fast => ok (congestion.Recovery.Fast, true)
       | .Timeout => ok (congestion.Recovery.Timeout, false)) =
        ok (c.incarnation.congestion.recovery, false) := by
    cases hc : c.incarnation.congestion.recovery
    · rfl
    · exact (notFast hc).elim
    · rfl
  unfold arrive.Conn.duplicate at h
  have h := (congrArg (fun x => Std.bind x _) recoveryCase).symm.trans h
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
  have unchanged :
      { c with incarnation.congestion.recovery := c.incarnation.congestion.recovery } = c := rfl
  have skips : ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = false := by
    change c.incarnation.has_rx_ack_window = true at hhas
    change c.incarnation.last_rx_ack_window = window at hlast
    simp [hhas, hlast]
  change (if ((¬ c.incarnation.has_rx_ack_window) ||
      (c.incarnation.last_rx_ack_window != window)) = true then _ else _) = _ at h
  simp only [skips, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨flight, hflight, h⟩ := bind_ok_inv h
  have hflv : flight.val = c.send.max.val - c.send.una.val := by
    unfold congestion.flight at hflight
    obtain ⟨r0, hr0, hr0v⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.max c.send.una
    rw [← ok_inj (hr0.symm.trans hflight)]
    exact hr0v
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  obtain ⟨hrec, hwas⟩ := Prod.mk.inj (ok_inj (recoveryCase.symm.trans hr))
  subst hrec hwas
  obtain ⟨⟨sc, lossFlight⟩, hsc, h⟩ := bind_ok_inv h
  have hscv : sc = c.incarnation.send_cold := by
    split at hsc
    · obtain ⟨_, _, hsc⟩ := bind_ok_inv hsc
      exact (Prod.mk.inj (ok_inj hsc)).1.symm
    · exact (Prod.mk.inj (ok_inj hsc)).1.symm
  subst hscv
  -- the algorithm's step: the third duplicate ACK
  obtain ⟨⟨cA, ccA, res⟩, hA, h⟩ := bind_ok_inv h
  have hcg : ({ c.congestion with recovery := c.congestion.recovery } : congestion.Congestion) =
      c.congestion := rfl
  have hstep : cA.duplicate_acks.val = 3 ∧ cA.round_end = c.congestion.round_end ∧
      res = conn.Resend.First ∧ cA.recovery = .Fast := by
    cases halg : c.settings.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.duplicate_ack c.congestion lossFlight c.send.una c.send.max =
          ok (c2, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, -, e4⟩ := e
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, hfa, _⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion lossFlight
          c.send.una c.send.max hmss
      have hround := duplicate_ack_round h2'
      rw [hrun] at h2'
      obtain ⟨h2a, h2b⟩ := Prod.mk.inj (ok_inj h2')
      have hF : r1' = conn.Resend.First := hfirst.mpr hguard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (hfa hF).2.1
      · rw [← e1, hround]
      · rw [← e4, ← h2b]; exact hF
      · rw [← e1, ← h2a]; exact (hfa hF).1
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      have h2' : congestion.cubic_duplicate_ack c.congestion c.cc.cubic lossFlight c.send.una
          c.send.max = ok (c2, cb, r1) := h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, -, e4⟩ := e
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, hfa, _⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
          lossFlight c.send.una c.send.max hmss
      have hround := cubic_duplicate_ack_round h2'
      rw [hrun] at h2'
      have e' := ok_inj h2'
      simp only [Prod.mk.injEq] at e'
      obtain ⟨h2a, -, h2c⟩ := e'
      have hF : r1' = conn.Resend.First := hfirst.mpr hguard
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (hfa hF).2.1
      · rw [← e1, hround]
      · rw [← e4, ← h2c]; exact hF
      · rw [← e1, ← h2a]; exact (hfa hF).1
  obtain ⟨hdA, hrA, hres, hfA⟩ := hstep
  have epochStep : ccA.cubic.epoch_active = false ∨
      (c.settings.algorithm = .Reno ∧ ccA.cubic = c.cc.cubic) := by
    cases algorithm : c.settings.algorithm <;> rw [algorithm] at hA
    · obtain ⟨⟨_, _⟩, _, hA⟩ := bind_ok_inv hA
      have eq := ok_inj hA
      simp only [Prod.mk.injEq] at eq
      exact Or.inr ⟨rfl, congrArg conn.Cc.cubic eq.2.1.symm⟩
    · obtain ⟨⟨_, _, _⟩, step, hA⟩ := bind_ok_inv hA
      have eq := ok_inj hA
      simp only [Prod.mk.injEq] at eq
      obtain ⟨updatedEq, ccEq, _⟩ := eq
      rw [← ccEq]
      rcases TcpLayerTopDataGeneralGoReactCong.cubic_duplicate_ack_epoch step notFast with stopped | kept
      · exact Or.inl stopped
      · exact (notFast (kept.2.2.symm.trans (by rw [updatedEq]; exact hfA))).elim
  subst hres
  -- the ECN-Echo minimum
  obtain ⟨cE, hE, h⟩ := bind_ok_inv h
  have hEf : cE.duplicate_acks = cA.duplicate_acks ∧ cE.round_end = cA.round_end ∧
      cE.recovery = cA.recovery := by
    split at hE
    · obtain ⟨_, _, hE⟩ := bind_ok_inv hE
      obtain ⟨_, _, hE⟩ := bind_ok_inv hE
      rw [← ok_inj hE]; exact ⟨rfl, rfl, rfl⟩
    · rw [← ok_inj hE]; exact ⟨rfl, rfl, rfl⟩
  -- Limited Transmit's credit
  obtain ⟨self2, grantRun, h⟩ := bind_ok_inv h
  have h2 : self2.congestion = cE ∧
      self2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧ self2.cc = ccA := by
    split at grantRun
    · unfold conn.Conn.end_limited_credit at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl, rfl, rfl⟩
  have h2k : self2.incarnation.send = c.incarnation.send ∧
      self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at grantRun
    · unfold conn.Conn.end_limited_credit at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl⟩
    · obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨_, _, grantRun⟩ := bind_ok_inv grantRun
      obtain ⟨⟨_, _⟩, _, grantRun⟩ := bind_ok_inv grantRun
      simp only [uncurry_apply_pair] at grantRun
      rw [← ok_inj grantRun]
      exact ⟨rfl, rfl⟩
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain rfl : b = true := (ok_inj hb).symm
  simp only [↓reduceIte, Bool.false_eq_true] at h
  -- the fast retransmit: budget, successive-loss cap, ECN-Echo cap, CWR
  obtain ⟨self3, hs3, h⟩ := bind_ok_inv h
  have h3 : self3.congestion.duplicate_acks.val = 3 ∧
      self3.congestion.round_end = c.congestion.round_end ∧
      self3.send_cold.ep_seg_sent.val = 0 ∧
      self3.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self3.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      self3.congestion.recovery = .Fast ∧
      (1 < self3.send_cold.ep_seg_budget.val →
        0 < c.send_cold.largest_flight_segment.val ∧
        self3.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
          (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
            TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
          c.send_cold.largest_flight_segment.val - 1) /
            c.send_cold.largest_flight_segment.val) / 2) 1) ∧
      (self3.cc.cubic.epoch_active = false ∨ (c.settings.algorithm = .Reno ∧ self3.cc.cubic = c.cc.cubic)) := by
    obtain ⟨s0, hs0, hs3⟩ := bind_ok_inv hs3
    have e0 : s0.congestion = self2.congestion ∧
        s0.send_cold.prev_loss_start = self2.send_cold.prev_loss_start ∧
        s0.send_cold.prev_loss_end = self2.send_cold.prev_loss_end ∧ s0.cc = self2.cc := by
      unfold conn.Conn.clear_limited_transmit at hs0
      simp only [lift, bind_ok] at hs0
      split at hs0 <;> rw [← ok_inj hs0] <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have e0k : s0.incarnation.send = self2.incarnation.send ∧
        s0.send_cold.largest_flight_segment = self2.send_cold.largest_flight_segment := by
      unfold conn.Conn.clear_limited_transmit at hs0
      simp only [lift, bind_ok] at hs0
      split at hs0 <;> rw [← ok_inj hs0] <;> exact ⟨rfl, rfl⟩
    obtain ⟨s4, hs4, hs3⟩ := bind_ok_inv hs3
    obtain ⟨b1, b3, b4, b5, bcc⟩ := init_recovery_budget_cold hs4
    have b8 := init_recovery_budget_le hs4
    obtain ⟨s5, hs5, hs3⟩ := bind_ok_inv hs3
    obtain ⟨k1, k2, k3, k4, kcc⟩ := cap_successive_loss_keep hs5
    obtain ⟨s6, hs6, hs3⟩ := bind_ok_inv hs3
    have e6 : s6.congestion.duplicate_acks = s5.congestion.duplicate_acks ∧
        s6.congestion.round_end = s5.congestion.round_end ∧ s6.send_cold = s5.send_cold ∧
        s6.congestion.recovery = s5.congestion.recovery ∧ s6.cc = s5.cc := by
      split at hs6
      · iterate 3 (obtain ⟨_, _, hs6⟩ := bind_ok_inv hs6)
        rw [← ok_inj hs6]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj hs6]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_ok_inv hs3
    obtain ⟨⟨_, _⟩, -, hs3⟩ := bind_ok_inv hs3
    obtain ⟨m1, m2, mcc⟩ := refresh_cold_mask_cold (iR := iR) (iM := iM) (eR := eR) (eM := eM) hs3
    have c5 : s4.congestion = self2.congestion := b5.trans e0.1
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [m2]; change s6.congestion.duplicate_acks.val = 3
      rw [e6.1, k1, c5, h2.1, hEf.1]; exact hdA
    · rw [m2]; change s6.congestion.round_end = _
      rw [e6.2.1, k2, c5, h2.1, hEf.2.1, hrA]
    · rw [m1]; change s6.send_cold.ep_seg_sent.val = 0
      rw [e6.2.2.1, k3]; exact b1
    · rw [m1]; change s6.send_cold.prev_loss_start = _
      rw [e6.2.2.1, k3, b3]; exact e0.2.1.trans h2.2.1
    · rw [m1]; change s6.send_cold.prev_loss_end = _
      rw [e6.2.2.1, k3, b4]; exact e0.2.2.1.trans h2.2.2.1
    · rw [m2]; change s6.congestion.recovery = _
      rw [e6.2.2.2.1, k4, c5, h2.1, hEf.2.2]; exact hfA
    · intro hgt
      rw [m1] at hgt ⊢
      change 1 < s6.send_cold.ep_seg_budget.val at hgt
      change 0 < _ ∧ s6.send_cold.ep_seg_budget.val ≤ _
      rw [e6.2.2.1, k3] at hgt ⊢
      have hs0send : s0.incarnation.send = c.incarnation.send := e0k.1.trans h2k.1
      have hs0L : s0.incarnation.send_cold.largest_flight_segment =
          c.incarnation.send_cold.largest_flight_segment := e0k.2.trans h2k.2
      obtain ⟨hpos, hle⟩ := b8 hgt
      simp only [TcpLayerTopCloseArriveCcSpec.recoverySynLen,
        TcpLayerTopCloseArriveCcSpec.recoveryFinLen] at hle
      try dsimp only at hpos
      rw [hs0send, hs0L, hflv] at hle
      rw [hs0L] at hpos
      refine ⟨hpos, ?_⟩
      simp only [TcpLayerTopCloseArriveCcSpec.recoverySynLen,
        TcpLayerTopCloseArriveCcSpec.recoveryFinLen]
      exact hle
    · rw [mcc]
      change s6.cc.cubic.epoch_active = false ∨
        (c.settings.algorithm = .Reno ∧ s6.cc.cubic = c.cc.cubic)
      rw [e6.2.2.2.2, kcc, bcc, e0.2.2.2, h2.2.2.2]
      exact epochStep
  obtain ⟨⟨r1, b1⟩, hb1, h⟩ := bind_ok_inv h
  obtain ⟨⟨r2, b2⟩, hb2, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  have hrec1 : r1 = self3.congestion.recovery := by
    cases hc : self3.congestion.recovery <;> simp only [hc] at hb1 <;>
      exact (Prod.mk.inj (ok_inj hb1)).1.symm
  have hrep1 : r2 = self3.congestion.repair := by
    cases hc : self3.congestion.repair <;> simp only [hc] at hb2 <;>
      exact (Prod.mk.inj (ok_inj hb2)).1.symm
  have same : ({ self3 with incarnation.congestion :=
      { self3.congestion with recovery := r1, repair := r2 } } : conn.Conn B E) = self3 := by
    rw [hrec1, hrep1]
  rw [same] at h
  split at h
  · obtain ⟨hcg2, -, cc, hfr, -⟩ := TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion h
    have hsent := sack_recovery_sent h
    obtain ⟨-, -, -, f4, f5, -, f7, -⟩ := hfr
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcg2]; exact h3.1
    · rw [hcg2]; exact h3.2.1
    · rw [hsent]; exact h3.2.2.1
    · rw [f4]; exact h3.2.2.2.1
    · rw [f5]; exact h3.2.2.2.2.1
    · rw [hcg2]; exact h3.2.2.2.2.2.1
    · intro hgt
      rw [f7] at hgt ⊢
      exact h3.2.2.2.2.2.2.1 hgt
    · rw [cc]
      exact h3.2.2.2.2.2.2.2
  · rw [← ok_inj h]
    exact h3

private theorem duplicate_epoch {c d : conn.Conn B E} {window : U16} {ece newSack : Bool}
    (mss : c.congestion.mss.val ≤ 65535)
    (run : arrive.Conn.duplicate iR iM eR eM c window ece newSack = ok d) :
    d.cc.cubic.epoch_active = false ∨
      (d.cc.cubic = c.cc.cubic ∧ (c.settings.algorithm = .Cubic →
        d.congestion.recovery = c.congestion.recovery ∧
        (c.congestion.recovery ≠ .Fast → d.congestion.cwnd = c.congestion.cwnd))) := by
  have quiet := TcpLayerTopDataGeneralGoReactCong.duplicate_quiet mss run
  by_cases moved : c.has_rx_ack_window = false ∨ c.last_rx_ack_window ≠ window
  · obtain ⟨keep, congestion, _, cc, _⟩ := quiet.1 moved
    exact Or.inr ⟨congrArg conn.Cc.cubic cc,
      fun _ => ⟨by rw [congestion],
        fun notFast => congrArg (fun x : conn.Conn B E => x.congestion.cwnd) (keep notFast)⟩⟩
  have heard : c.has_rx_ack_window = true := by
    cases read : c.has_rx_ack_window
    · exact (moved (Or.inl read)).elim
    · rfl
  have last : c.last_rx_ack_window = window :=
    Classical.byContradiction fun different => moved (Or.inr different)
  by_cases first : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una
  · obtain ⟨_, _, _, _, _, _, _, stopped⟩ := duplicate_first_cold mss heard last first run
    rcases stopped with stopped | ⟨reno, cc⟩
    · exact Or.inl stopped
    · exact Or.inr ⟨cc, fun cubic => by rw [reno] at cubic; cases cubic⟩
  · obtain ⟨congestion, cc, _⟩ := quiet.2 heard last first
    exact Or.inr ⟨congrArg conn.Cc.cubic cc,
      fun _ => ⟨by rw [congestion.1], congestion.2.2.2.1⟩⟩

open TcpLayerTopDataGeneralGoReactCong (ColdFrame ColdFrame.of_eq handle_ece_round_cold
  take_window_cong_with_epoch zwp_acked_cong_with_epoch after_ack_cong_with_epoch SackEntryCong) in
/-- The ACK check on an ESTABLISHED, FIN-WAIT-1, FIN-WAIT-2, CLOSE-WAIT, CLOSING or
LAST-ACK row whose segment acknowledges SND.UNA, split at `duplicate` and the SACK entry check: `self2` is the row after the
SACK and ECN-Echo steps (congestion only lowered, `round_end` kept or at
SND.MAX, the cold send fields `cong_sync` reads kept, SND.UNA, SND.MAX and the
window heard kept), `self3` is `duplicate`'s row on a segment it handles and
`self2` otherwise, `self4` is `self3` or its SACK entry into fast recovery,
and the returned row has `self4`'s cold send state and congestion state.
Read from the translated `arrive_ack_with`. -/
theorem same_ack_walk (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hcms : TcpLayerTopInv.ColdMaskSound c)
    (hfloor : seq.CYCLE.val ≤ c.send.una.val) (hceil : c.send.max.val ≤ seq.LIMIT.val)
    (hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (issued : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una) :
    ∃ (self2 self3 self4 : conn.Conn B E) (ece newSack : Bool),
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧
      TcpLayerTopDataGeneralGoReactCong.ColdFrame c self2 ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧
      (self2.send.iss = c.send.iss ∧ self2.send.fin = c.send.fin ∧
        self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment) ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧
      ((seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) →
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece newSack = ok self3) ∧
      (¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) → self3 = self2) ∧
      (self4 = self3 ∨ TcpLayerTopDataGeneralGoReactCong.SackEntryCong (eR := eR) (eM := eM)
        self3 self3.sacked self4.congestion) ∧
      c2.send_cold = self4.send_cold ∧ c2.congestion = self4.congestion ∧
      ((c.cc.cubic.epoch_active = true →
        c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast) →
        c2.cc.cubic.epoch_active = true →
        c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
        c2.congestion.recovery = c.congestion.recovery) := by
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hopen with state | state | state | state | state | state <;> rw [state] <;> exact nofun
  have notTimeWait : c.state ≠ .TimeWait := by
    rcases hopen with state | state | state | state | state | state <;> rw [state] <;> exact nofun
  obtain ⟨low, lowRun, _⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una c.send.max_window
  have inside : ((c.send.una < low) || (c.send.una > c.send.max)) = false := by
    unfold arrive.Conn.arrive_ack_with at hgo
    rw [hlift, bind_ok, lowRun, bind_ok] at hgo
    by_contra outside
    have isOutside := Bool.eq_true_of_not_eq_false outside
    rw [isOutside] at hgo
    simp only [↓reduceIte] at hgo
    cases (Prod.mk.inj (ok_inj hgo)).1
  have wrapper := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len c.send.una low hlift lowRun inside notSynReceived
  rw [wrapper.1 (fun ⟨_, lt⟩ => Nat.lt_irrefl _ lt)] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases state : c.incarnation.state <;> rw [state] at stateRun <;>
      first | exact (notTimeWait state).elim | exact (ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, newSack⟩, h1, hgo⟩ := bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  -- the SACK step keeps the congestion state, the window heard, SND.UNA and SND.MAX
  have hself1 : self1.congestion = c.congestion ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window ∧ self1.send.una = c.send.una ∧
      self1.send.max = c.send.max ∧ self1.cc = c.cc ∧ self1.agreed.ecn = c.agreed.ecn ∧
      self1.state = c.state ∧ self1.settings = c.settings ∧
      self1.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self1.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val ∧
      ColdFrame c self1 := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, hboard, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hboard,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      have hrow0 : ({ c with
          incarnation.agreed := { c.agreed with sack := c.agreed.sack },
          incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E) =
          { c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } := rfl
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hsacked,
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [hrow0]; exact hcms
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.2.1]; exact hwf
  obtain ⟨-, -, -, -, -, -, -, -, s1set, s1pls, s1ple, s1cms, s1runs, s1cold⟩ := id hself1
  have eceEpoch :
      self2.cc.cubic.epoch_active = false ∨
        (self2.cc.cubic = c.cc.cubic ∧
          (c.settings.algorithm = .Cubic → self2.congestion.cwnd = c.congestion.cwnd)) := by
    have e1 : self1.cc = c.cc := hself1.2.2.2.2.2.1
    have cwnd : self1.congestion.cwnd = c.congestion.cwnd :=
      congrArg congestion.Congestion.cwnd hself1.1
    split at h2
    · have native := TcpLayerTopDataGeneralGoReactCong.handle_ece_epoch h2
      rwa [e1, cwnd, s1set] at native
    · obtain rfl := ok_inj h2
      exact Or.inr ⟨congrArg conn.Cc.cubic e1, fun _ => cwnd⟩
  -- the ECN-Echo step: only lowers the congestion state
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧
      self2.state = c.state ∧ self2.settings = c.settings ∧
      self2.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self2.send_cold.prev_loss_end = c.send_cold.prev_loss_end ∧
      TcpLayerTopInv.ColdMaskSound self2 ∧
      TcpLayerSackInv.RunsInv lwE self2.sacked (self2.send.una.val + 1) self2.send.max.val ∧
      TcpLayerTopInv.CongestionWf self2.congestion self2.cc.cubic ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧ ColdFrame c self2 := by
    split at h2
    · have hround := handle_ece_round_cold hwf1.1 h2
      obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf2, -, hsound, -, -, -, -, -, -, -, -, -, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      obtain rfl := ok_inj h2
      have h1c : self1.incarnation.congestion = c.congestion := hself1.1
      rw [h1c] at hframe
      have h1c' : self1.congestion = c.congestion := hself1.1
      rw [h1c', hself1.2.2.2.2.1] at hround
      exact ⟨hframe, hself1.2.1, hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, hsound s1cms, s1runs, hwf2, hround.1,
        s1cold.trans (ColdFrame.of_eq hround.2.1)⟩
    · obtain rfl := ok_inj h2
      exact ⟨by rw [hself1.1]; exact ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl⟩, hself1.2.1,
        hself1.2.2.1, hself1.2.2.2.1, hself1.2.2.2.2.1,
        hself1.2.2.2.2.2.2.2.1, s1set, s1pls, s1ple, s1cms, s1runs, hwf1,
        Or.inl (congrArg congestion.Congestion.round_end hself1.1), s1cold⟩
  obtain ⟨hframe, hhas, hlast, huna, hmax, -, s2set, s2pls, s2ple, s2cms, s2runs,
    s2wf, s2round, s2cold⟩ := hself2
  have hkeep1 : self1.send.iss = c.send.iss ∧ self1.send.fin = c.send.fin ∧
      self1.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at h1
    · obtain ⟨⟨learned, row1⟩, hing, h1⟩ := bind_ok_inv h1
      obtain ⟨l1, sk, segs, mask, hrun, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
              incarnation.agreed := { c.agreed with sack := c.agreed.sack },
              incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at hing
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hing)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h1)
      exact ⟨rfl, rfl, rfl⟩
  have hkeep2 : self2.send.iss = c.send.iss ∧ self2.send.fin = c.send.fin ∧
      self2.send_cold.largest_flight_segment = c.send_cold.largest_flight_segment := by
    split at h2
    · have hf := TcpLayerArrive.handle_ece_frame iR iM eR eM _ _ h2
      have hc := (handle_ece_round_cold hwf1.1 h2).2.1
      have hs : self2.send = self1.send := hf.2.2
      exact ⟨by rw [hs]; exact hkeep1.1, by rw [hs]; exact hkeep1.2.1,
        by rw [hc]; exact hkeep1.2.2⟩
    · obtain rfl := ok_inj h2
      exact hkeep1
  -- the duplicate stage: SEG.ACK is SND.UNA, so no advance
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < c.send.una) && (c.send.una <= self2.send.max)) = false := by
    rw [huna]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  have hmss2 : self2.congestion.mss.val ≤ 65535 := by rw [hframe.1]; exact hwf.1
  -- the duplicate stage's row against the row the ACK check started from
  have hstage : self3.congestion.mss.val ≤ 65535 ∧ self3.settings = c.settings := by
    split at h3
    · rename_i hd
      have hlt : self2.send.una.val < self2.send.max.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hd; exact hd.1.2
      obtain ⟨cm, rs, cg', ka, ecn', sc, cb, hrun, hwf3, -⟩ :=
        TcpLayerTopCloseArriveUnaSpec.duplicate_total_cap_spec iR iM eR eM lwE self2 seg.window
          _ newSack s2cms s2runs (by rw [huna]; exact hfloor) hlt (by rw [hmax]; exact hceil) s2wf
      rw [hrun] at h3
      obtain rfl := ok_inj h3
      exact ⟨hwf3.1, s2set⟩
    · obtain rfl := ok_inj h3
      exact ⟨hmss2, s2set⟩
  -- the SACK entry check, then the rest of the ACK check, which keeps the congestion state
  -- and the scoreboard
  obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
  have hentry : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
      (self4 = self3 ∨ (SackEntryCong (eR := eR) (eM := eM) self3 self3.sacked self4.congestion ∧
        (self4.cc.cubic.epoch_active = false ∨
          (self3.settings.algorithm = .Reno ∧ self4.cc.cubic = self3.cc.cubic)))) := by
    have keep (h : self4 = self3) : self4.state = self3.state ∧ self4.sacked = self3.sacked ∧
        (self4 = self3 ∨ (SackEntryCong (eR := eR) (eM := eM) self3 self3.sacked self4.congestion ∧
        (self4.cc.cubic.epoch_active = false ∨
          (self3.settings.algorithm = .Reno ∧ self4.cc.cubic = self3.cc.cubic)))) := by
      subst h; exact ⟨rfl, rfl, Or.inl rfl⟩
    split at h4
    · split at h4
      · split at h4
        · obtain ⟨ksacked, -, -, kstate, kout⟩ := TcpLayerTopDataGeneralGoReactCong.enter_sack_recovery_cong_with_epoch hstage.1 h4
          exact ⟨kstate, ksacked, kout⟩
        · exact keep (ok_inj h4).symm
      · exact keep (ok_inj h4).symm
    · exact keep (ok_inj h4).symm
  have hentryCong := hentry.2.2.imp_right And.left
  have hentryEpoch := hentry.2.2.imp_right And.right
  have hrest : c2.congestion = self4.congestion ∧ c2.sacked = self4.sacked ∧
      c2.send_cold = self4.send_cold ∧ c2.cc = self4.cc := by
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.congestion = self4.congestion ∧ self5.sacked = self4.sacked ∧
        self5.send_cold = self4.send_cold ∧ self5.cc = self4.cc := by
      split at h5
      · obtain ⟨_, _, h5⟩ := bind_ok_inv h5
        have := take_window_cong_with_epoch h5
        exact this
      · rw [← ok_inj h5]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.congestion = self5.congestion ∧ self6.sacked = self5.sacked ∧
        self6.send_cold = self5.send_cold ∧ self6.cc = self5.cc := by
      split at h6
      · exact zwp_acked_cong_with_epoch h6
      · rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self7, h7, hgo⟩ := bind_ok_inv hgo
    have e7 : self7.congestion = self6.congestion ∧ self7.sacked = self6.sacked ∧
        self7.send_cold = self6.send_cold ∧ self7.cc = self6.cc := by
      split at h7
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self6
        rw [hrun] at h7
        rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
      · rw [← ok_inj h7]; exact ⟨rfl, rfl, rfl, rfl⟩
    obtain ⟨a1, a2, a3, a4⟩ := after_ack_cong_with_epoch hgo
    exact ⟨a1.trans (e7.1.trans (e6.1.trans e5.1)), a2.trans (e7.2.1.trans (e6.2.1.trans e5.2.1)),
      a3.trans (e7.2.2.1.trans (e6.2.2.1.trans e5.2.2.1)),
      a4.trans (e7.2.2.2.trans (e6.2.2.2.trans e5.2.2.2))⟩
  have finish
      (duplicateStep : self3.cc.cubic.epoch_active = false ∨
        (self3.cc.cubic = self2.cc.cubic ∧ (self2.settings.algorithm = .Cubic →
          self3.congestion.recovery = self2.congestion.recovery ∧
          (self2.congestion.recovery ≠ .Fast → self3.congestion.cwnd = self2.congestion.cwnd))))
      (before : c.cc.cubic.epoch_active = true →
        c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast)
      (active : c2.cc.cubic.epoch_active = true) :
      c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
      c2.congestion.recovery = c.congestion.recovery := by
    have active4 : self4.cc.cubic.epoch_active = true := by
      rw [hrest.2.2.2] at active
      exact active
    have epoch4 : self4.cc.cubic = self3.cc.cubic := by
      rcases hentryEpoch with equal | stopped | ⟨_, eq⟩
      · rw [equal]
      · rw [stopped] at active4
        cases active4
      · exact eq
    have active3 : self3.cc.cubic.epoch_active = true := by rwa [← epoch4]
    obtain ⟨epoch3, congestion3⟩ := duplicateStep.resolve_left (by
      intro stopped; rw [stopped] at active3; cases active3)
    have active2 : self2.cc.cubic.epoch_active = true := by rwa [← epoch3]
    obtain ⟨epoch2, cwnd2⟩ := eceEpoch.resolve_left (by
      intro stopped; rw [stopped] at active2; cases active2)
    have active0 : c.cc.cubic.epoch_active = true := by rwa [← epoch2]
    obtain ⟨cubic, notFast⟩ := before active0
    have same4 : self4 = self3 := by
      rcases hentryEpoch with eq | stopped | ⟨reno, _⟩
      · exact eq
      · rw [stopped] at active4
        cases active4
      · rw [hstage.2, cubic] at reno
        cases reno
    have algo2 : self2.settings.algorithm = .Cubic := by rw [s2set, cubic]
    obtain ⟨recovery3, cwnd3⟩ := congestion3 algo2
    have recovery2 : self2.congestion.recovery = c.congestion.recovery := hframe.2.2.1
    refine ⟨(congrArg conn.Cc.cubic hrest.2.2.2).trans (epoch4.trans (epoch3.trans epoch2)), ?_, ?_⟩
    · rw [hrest.1, same4, cwnd3 (by rw [recovery2]; exact notFast), cwnd2 cubic]
    · rw [hrest.1, same4, recovery3, recovery2]
  by_cases hd : (((((c.send.una = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) &&
      (self2.send.una > self2.send.iss)) = true
  · simp only [hd, ↓reduceIte] at h3
    refine ⟨self2, self3, self4, _, newSack, hframe, s2round, s2cold, huna, hmax, hkeep2, hhas,
      hlast, fun _ => h3, fun hA => ?_, hentryCong, hrest.2.2.1, hrest.1,
      finish (duplicate_epoch hmss2 h3)⟩
    exfalso; apply hA
    have hdv := hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
    refine ⟨hdv.1.1.1.2, ?_, ?_⟩
    · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rfl
      · simp [hx] at hd
    · have := hdv.1.2; rw [hmax, huna] at this; exact this
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    have h3e := ok_inj h3
    refine ⟨self2, self3, self4, false, newSack, hframe, s2round, s2cold, huna, hmax, hkeep2,
      hhas, hlast, fun hA => ?_, fun _ => h3e.symm, hentryCong, hrest.2.2.1, hrest.1,
      finish (by rw [← h3e]; exact Or.inr ⟨rfl, fun _ => ⟨rfl, fun _ => rfl⟩⟩)⟩
    exfalso; apply hd
    obtain ⟨ht, hf, hfl⟩ := hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, hkeep2.1, huna, hmax, ht, hf]
    exact ⟨⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩, issued⟩

/-- An accepted same or older ACK cannot start an epoch or alter an epoch it
leaves active. -/
theorem same_or_older_ack_epoch
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (matched : RowMatchesInc lwB lwE l nm c inc)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck)
    (issued : c.send.iss.val < c.send.una.val)
    (run : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (noAdvance : ack.val ≤ c.send.una.val) (active : c2.cc.cubic.epoch_active = true) :
    c2.cc.cubic = c.cc.cubic ∧ c2.congestion.cwnd = c.congestion.cwnd ∧
    c2.congestion.recovery = c.congestion.recovery := by
  have before (epoch : c.cc.cubic.epoch_active = true) :
      c.settings.algorithm = .Cubic ∧ c.congestion.recovery ≠ .Fast := by
    have sync := matched.cubic_sync
      (by rcases state with h | h | h | h | h | h <;> rw [h] <;> trivial)
      (by rcases state with h | h | h | h | h | h <;> rw [h] <;> exact nofun) epoch
    exact ⟨sync.2.1, sync.2.2.1⟩
  have limit := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have floor := Nat.le_trans env.iss_lo env.iss_le_una
  by_cases same : ack = c.send.una
  · subst ack
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, epoch⟩ :=
      same_ack_walk lwE env.sacked limit env.cong env.cold floor
        (Nat.le_of_lt env.max_lim) state issued run lifted
    exact epoch before active
  · have strict : ack.val < c.send.una.val :=
      Nat.lt_of_le_of_ne noAdvance (fun eq => same (UScalar.eq_of_val_eq eq))
    obtain ⟨_, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE env.sacked limit
        env.cong env.cold floor (Nat.le_of_lt env.max_lim) state run lifted noAdvance
    exact epoch strict (fun epoch => (before epoch).1) active

#print axioms same_ack_walk

#print axioms duplicate_first_cold

end AckFirst

/-! ## `cong_sync` on the same-ACK slice when the third duplicate ACK starts fast retransmit -/

section SliceThird

open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopFrame (Fld)
open TcpLayerTopCloseArriveUnaSpec (DuplicateFirstGuard)
open TcpLayerSackInv (RunsInv)
open TcpLayerTopDataGeneralGoHost (ackView go_slice_ack_view_with_retransmit)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- `RowMatchesInc.cong_sync` of the processed row on the same-ACK slice when the
arrival is the third duplicate ACK and starts fast retransmit (`hthird`), for the
record's new log with the optional urgent report of the receive (`u`) and then
`lossSuffix`. The row facts come from
the translated ACK check (`same_ack_decision`, `same_ack_walk`,
`duplicate_first_cold`) and the receive tail. One premise remains about the new
loss episode: `hbudget` (the segment budget `init_recovery_budget` sets, half
the flight in SMSS segments, against half the log's outstanding segments). -/
theorem same_ack_cong_sync_slice_third (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {u : Option Nat}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfinF : x.seg.header.flags.fin = false) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c sg.window)
    (reduced : Bool)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        (TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t reduced))) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfinF
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the receive tail after the ACK check
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨vcold, vagr, vhas, vlast⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  -- the ACK check's row
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      iR iM eR eM lwB lwE c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded flight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [lifted] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have range : c.send.una.val - c.send.max_window.val ≤ c.send.una.val ∧
      c.send.una.val ≤ c.send.max.val := ⟨Nat.sub_le _ _, env.una_le_max⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside range
  simp only [lt_self_iff_false, ↓reduceIte] at una2
  -- the fast retransmit
  obtain ⟨ht, hfl, hgd⟩ := hthird
  have hfl' : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl']; exact hfinF)
  have hfinB : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by simp [hfin0]
  obtain ⟨_, before, same, hbu, hbm, hbi, -, -, -, hframeB, hiffB, hout⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_decision lwB lwE env hest hkf1 hgo hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at hout
  have hdupT := TcpLayerTopDataGeneralGoReact.same_ack_duplicate_test hseg hfinF hbu hbm hbi hiu ht hfl
  obtain ⟨-, -, -, hfirst, -⟩ := hout
  obtain ⟨-, -, -, hlf, hrecovery, hrecover, hmssB, -⟩ := hfirst hdupT (hiffB.mpr hgd)
  obtain ⟨self2, self3, self4, ece, newSack, hframe2, hround2, hcold2, huna2, hmax2, -, hhas2,
    hlast2, hdupC, -, hentry4, hc2cold, hc2cong, _⟩ :=
    same_ack_walk lwE env.sacked hlim env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hiu hgo lifted
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨d1, d2, d3, d5, d6, d7, _, _⟩ := duplicate_first_cold (by rw [fmss]; exact env.cong.1)
    (by rw [hhas2]; exact gh) (by rw [hlast2]; exact gl) hguard2 (hdupC ⟨ht, hfinB, hfl⟩)
  -- the log
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x (TcpLayerTopDataGeneralGo.not_lt32_of_eq hack_una)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hisdup : isDuplicateAck inc.agreed inc.proto x = true :=
    (TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff lwB lwE env hm hft hseg hiu hact hack hsyn hak).mpr
      ⟨ht, hfinB, hfl, gh, gl⟩
  have h43 : self4 = self3 := by
    rcases hentry4 with h | ⟨enone, -⟩
    · exact h
    · rw [d7] at enone; cases enone
  subst h43
  have hc'cong : c'.congestion = self4.congestion := vcong.trans hc2cong
  have hc'cold : c'.send_cold = self4.send_cold := vcold.trans hc2cold
  have hlog := third_dup_log_facts hm hft hestL hnew hisdup ⟨g1, g2, g3⟩ (m := m)
  refine same_ack_cong_sync_third
    (ur := TcpLayerTopDataProcBurst.optEntry u (fun n => Entry.report x.t (.urgent n)))
    env hm hft hestL hiu hact hack hnew g1 hlog.1
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong, hmssB]; exact hframeB.1)
    (by rw [vcong]; exact hrecovery) (by rw [vcong, hrecover, hbm])
    (dup_sync_of_eq (by rw [hc'cong, ← hlog.2]; exact d1))
    (by rw [hc'cong, d2]; exact hround2)
    (by rw [vcold, hlf, hbm, hbu])
    (by rw [hc'cold]; exact d3)
    (by rw [hc'cold, d5]; exact hcold2.1) (by rw [hc'cold, d6]; exact hcold2.2.1)
    (by rw [vhas, has2]) ?_ hbudget hak
    (by
      cases u with
      | none => exact Or.inl rfl
      | some n => exact Or.inr ⟨x.t, n, rfl⟩)
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms same_ack_cong_sync_slice_third

/-- **The third duplicate ACK's episode budget** (RFC 5681 section 4.3): above one segment,
the processed row's budget is at most half the old row's data flight (SND.MAX - SND.UNA
without the SYN and FIN octets) in `largest_flight_segment` units, rounded up, and
`largest_flight_segment` is positive. Read from the translated ACK check
(`same_ack_walk`, `duplicate_first_cold`) and the receive tail. -/
theorem same_ack_third_budget (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfinF : x.seg.header.flags.fin = false) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hiu : c.send.iss.val < c.send.una.val)
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c sg.window) :
    c2.congestion.recovery = .Fast ∧
    (1 < c'.send_cold.ep_seg_budget.val →
      0 < c.send_cold.largest_flight_segment.val ∧
      c'.send_cold.ep_seg_budget.val ≤ max ((((c.send.max.val - c.send.una.val) -
        (TcpLayerTopCloseArriveCcSpec.recoverySynLen c c.send.una c.send.max +
          TcpLayerTopCloseArriveCcSpec.recoveryFinLen c c.send.una c.send.max) +
        c.send_cold.largest_flight_segment.val - 1) /
          c.send_cold.largest_flight_segment.val) / 2) 1) := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfinF
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨vcold, -, -, -⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  obtain ⟨_, lifted, _, same⟩ := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg
    (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
  rw [same.mp hak] at lifted
  obtain ⟨ht, hfl, hgd⟩ := hthird
  have hfl' : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl']; exact hfinF)
  have hfinB : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by simp [hfin0]
  obtain ⟨self2, self3, self4, ece, newSack, hframe2, -, -, huna2, hmax2, hkeep2, hhas2,
    hlast2, hdupC, -, hentry4, hc2cold, hc2cong, _⟩ :=
    same_ack_walk lwE env.sacked hlim env.cong env.cold (Nat.le_trans env.iss_lo env.iss_le_una)
      (Nat.le_of_lt env.max_lim) (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) hiu hgo lifted
  obtain ⟨fmss, frec, frecov, fdup, -, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨-, -, -, -, _, d7, d8, _⟩ := duplicate_first_cold (by rw [fmss]; exact env.cong.1)
    (by rw [hhas2]; exact gh) (by rw [hlast2]; exact gl) hguard2 (hdupC ⟨ht, hfinB, hfl⟩)
  have h43 : self4 = self3 := by
    rcases hentry4 with h | ⟨enone, -⟩
    · exact h
    · rw [d7] at enone; cases enone
  subst h43
  have hc'cold : c'.send_cold = self4.send_cold := vcold.trans hc2cold
  refine ⟨by rw [hc2cong]; exact d7, ?_⟩
  intro hgt
  rw [hc'cold] at hgt ⊢
  obtain ⟨hpos, hb⟩ := d8 hgt
  obtain ⟨kiss, kfin, kL⟩ := hkeep2
  rw [kL] at hpos hb
  rw [huna2, hmax2, TcpLayerTopCloseArriveCcSpec.recoverySynLen_congr kiss,
    TcpLayerTopCloseArriveCcSpec.recoveryFinLen_congr kfin] at hb
  exact ⟨hpos, hb⟩

#print axioms same_ack_third_budget

end SliceThird

end TcpLayerTopDataGeneralGoSameAckCong
