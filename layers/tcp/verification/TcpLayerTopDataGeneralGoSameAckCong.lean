import TcpLayerTopDataGeneralGoReactCong

/-! # `cong_sync` of the processed row on the same-ACK slice (`TcpLayerTopDataGeneralGoSameAckCong`)

`TcpLayerTopDataGeneralGoSameAck.take_general_go_same_ack` names the
processed row's `RowMatchesInc.cong_sync` as the premise `hcong`. This module
proves that field for the record's new log `inc.log ++ .received x m :: rs`,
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
    (hwf : RingWf lwB c.recv.buffer)
    (hruns : RunsInv lwE c.recv.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : arv.segment.header.flags.fin = false) (hverd : rxVerd c arv.segment = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.send_cold = c2.send_cold := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c arv.segment = false := by
    cases h0 : rxMissing c arv.segment
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c arv.segment = false := by
    cases h0 : rxPawsRej c arv.segment
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c arv.segment = true := by
    cases h0 : rxInWin c arv.segment
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx lwB lwE env hest hgo hc3
    (hc4a hA) (fun hs => hc4b (fun _ => hs)) hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -⟩ := hkeep
  obtain ⟨-, -, hncl⟩ := htail hA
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
  have h2recv : c2.recv = c.recv := (hin hrange).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  -- `heard`.
  obtain ⟨c3', hc3', hc3eq, -, -, -, -⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : c3.send_cold = c2.send_cold := by rw [hc3eq]
  -- `note_timestamp`.
  have v4 : c4.send_cold = c3.send_cold := by
    cases hs : c3.agreed.stamps
    · rw [hc4b (fun _ => hs)]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim)
      rw [hc4a hA hs] at hc4'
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
  have v5 : c5.send_cold = c4.send_cold := by
    by_cases hce : ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      rfl
    · have hoff : ce = true → c4.agreed.ecn = .Off := by
        intro hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hc, he⟩ hce
      rw [hc5b hoff]
  -- The text stage.
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv.buffer.storage).length - c.recv.buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hnot : ¬ inBoard (boardOf (lwE.view c.recv.early.rows) c.recv.early.len) c.recv.next.val :=
    TcpLayerTopDataEarlyAbove.not_inBoard_of_runs (hm.early_above_next hft)
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_fin sg.flags) (by rw [← hfl]; exact hfin)
  obtain ⟨c6', hc6', hpost⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
    (Or.inl h5st) (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [h5recv]; exact hwf) (by rw [h5recv]; exact hruns) (by rw [h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hnot) hbytes
  rw [hc6] at hc6'
  obtain rfl := TcpLayerArrive.ok_inj hc6'
  dsimp only [ArriveTextOpenPost] at hpost
  obtain ⟨heq, -⟩ := hpost
  have h6st : c6.state = .Established := by rw [heq]; exact h5st
  have v6 : c6.send_cold = c5.send_cold := by rw [heq]
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  show c6.send_cold = _
  rw [v6, v5, v4, v3]

#print axioms go_slice_cold_kept

end TailCold

/-! ## The log observers after a same-ACK arrival and its reaction -/

section Observers

variable {M : Type}

/-- A reaction entry of a same-ACK arrival that starts no loss episode: a
congestion record or `cwndReduced`. -/
def CongCwnd (e : Entry M) : Prop :=
  (∃ t c, e = .congestion t c) ∨ (∃ t, e = .wire (.cwndReduced t))

theorem congCwnd_isReaction {e : Entry M} (h : CongCwnd e) : e.isReaction = true := by
  rcases h with ⟨t, c, rfl⟩ | ⟨t, rfl⟩ <;> rfl

theorem dupAcks_append_congCwnd (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, CongCwnd e) : dupAcks a (tr ++ rs) = dupAcks a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    apply TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_reaction
    rcases hrs e List.mem_cons_self with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem lossEpisode_append_congCwnd (a : Agreed) (tr rs : List (Entry M))
    (hrs : ∀ e ∈ rs, CongCwnd e) : lossEpisode a (tr ++ rs) = lossEpisode a tr := by
  induction rs generalizing tr with
  | nil => rw [List.append_nil]
  | cons e rs ih =>
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp,
      ih (tr ++ [e]) (fun e' he' => hrs e' (List.mem_cons_of_mem _ he'))]
    apply TcpLayerTopCloseArriveOpenFinRfc.lossEpisode_snoc_reaction
    rcases hrs e List.mem_cons_self with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inr h))

theorem rtoRecoveryPoint_snoc_congCwnd (a : Agreed) (tr : List (Entry M)) (e : Entry M)
    (he : CongCwnd e) : rtoRecoveryPoint a (tr ++ [e]) = rtoRecoveryPoint a tr := by
  unfold rtoRecoveryPoint
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases he with ⟨t, c, rfl⟩ | ⟨t, rfl⟩ <;> rfl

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
      inRecovery a tr = true ∨ (3 ≤ dupAcks a tr ∧ rs ≠ [])) := by
  induction rs generalizing tr with
  | nil => simp
  | cons e rs ih =>
    have hrs' : ∀ e' ∈ rs, CongCwnd e' := fun e' he' => hrs e' (List.mem_cons_of_mem _ he')
    rw [show tr ++ e :: rs = (tr ++ [e]) ++ rs by simp]
    obtain ⟨ih1, ih2⟩ := ih (tr ++ [e]) hrs'
    have hdup : dupAcks a (tr ++ [e]) = dupAcks a tr :=
      dupAcks_append_congCwnd a tr [e] (fun e' he' => by
        rw [List.mem_singleton] at he'; rw [he']; exact hrs e List.mem_cons_self)
    have hstep : (inRecovery a tr = true → inRecovery a (tr ++ [e]) = true) ∧
        (inRecovery a (tr ++ [e]) = true → inRecovery a tr = true ∨ 3 ≤ dupAcks a tr) := by
      rcases hrs e List.mem_cons_self with ⟨t, c, rfl⟩ | ⟨t, rfl⟩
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
    refine ⟨fun h => ih1 (hstep.1 h), fun h => ?_⟩
    rcases ih2 h with h1 | ⟨h1, -⟩
    · rcases hstep.2 h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr ⟨h2, List.cons_ne_nil _ _⟩
    · rw [hdup] at h1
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

end TcpLayerTopDataGeneralGoSameAckCong
