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
        exact Or.inr ⟨_, he⟩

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
      rcases hrs _ (List.mem_of_getElem? h) with ⟨t, c, he⟩ | ⟨t, he⟩ <;> cases he

/-- `RowMatchesInc.cong_sync` of the processed row for the record's new log
`inc.log ++ .received x m :: rs`, on an arrival that acknowledges nothing new
and starts no loss episode: `rs` is empty when cwnd and ssthresh are kept,
and otherwise one congestion record of the row's values (and `cwndReduced`).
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
    {x : Rx} {m : RecvMore} {rs : List (Entry Msg)}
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
      c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∧
      c'.send_cold.ep_round_end = c.send_cold.ep_round_end ∧
      c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hrs : (rs = [] ∧ c'.congestion.cwnd = c.congestion.cwnd ∧
        c'.congestion.ssthresh = c.congestion.ssthresh) ∨
      ∃ t reduced, rs = Entry.congestion t
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
        TcpLayerTopDataProcBurst.optCwnd reduced t)
    (hlatch : rs ≠ [] → 3 ≤ dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) →
      c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c' (procInc inc (Entry.received x m :: rs)) := by
  dsimp only [Fld.holds]
  intro _ _
  have hrsC : ∀ e ∈ rs, CongCwnd e :=
    congCwnd_of_quiet_rs (hrs.imp (fun h => h.1) id)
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
  obtain ⟨hrec1, hrec2⟩ := inRecovery_append_congCwnd inc.agreed
    (entries inc.log ++ [Entry.received x m]) rs hrsC
  rw [hrx, ← hsplit] at hrec1 hrec2
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj rs)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e he => by
          rcases hrsC e he with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h))))),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  -- the previous row's field
  have hold : Fld.cong_sync.holds lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨⟨pc, hpc, hpcw, hpss, hpsm⟩, o2, o3, o4, o5, o6, o7, o8, o9, -, -, o12⟩ :=
    hold hft hestL
  obtain ⟨hlf, hbud, hsent, hrend, hpls, hple⟩ := hcold
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the congestion record in force
    rcases hrs with ⟨rfl, hcw, hss⟩ | ⟨t, reduced, rfl⟩
    · refine ⟨pc, ?_, ?_, ?_, ?_⟩
      · rw [List.append_nil] at hsplit
        rw [show entries inc.log ++ [Entry.received x m] = entries inc.log ++ [Entry.received x m]
          from rfl, TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
        exact hpc
      · rw [hcw]; exact hpcw
      · rw [hss]; exact hpss
      · rw [hmss]; exact hpsm
    · refine ⟨⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩,
        ?_, rfl, rfl, rfl⟩
      rw [show entries inc.log ++ Entry.received x m :: Entry.congestion t
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩ ::
          TcpLayerTopDataProcBurst.optCwnd reduced t =
        ((entries inc.log ++ [Entry.received x m]) ++ [Entry.congestion t
          ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩]) ++
          TcpLayerTopDataProcBurst.optCwnd reduced t by simp]
      cases reduced
      · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
      · rw [TcpLayerTopDataProcBurst.optCwnd_true,
          TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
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
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := o8 ep hep
    rw [hrecover, hlf, huna, hmax, hbud, hsent, hrend]
    refine ⟨e1, e2, e3, e4, e5, e6, e7, e8, ?_⟩
    intro i s n hi hget hss hle hocc
    obtain ⟨hi', hget'⟩ := sent_index_old hrsC (fun _ _ h => by cases h) hget
    rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss hle
    have hlen : (entries inc.log ++ Entry.received x m :: rs).length =
        (entries inc.log).length + (rs.length + 1) := by
      simp only [List.length_append, List.length_cons]
    rw [hlen]
    refine Nat.le_trans (Nat.le_of_eq (filter_length_range_add _ _ _ _ ?_ ?_))
      (e9 i s n hi' hget' hss hle hocc)
    · intro k hk
      rw [List.getElem?_append_left hk, List.take_append_of_le_length (Nat.le_of_lt hk)]
    · intro k hk1 hk2
      rcases index_split hk1 with rfl | ⟨j, rfl⟩
      · rw [get_at_arrival]; simp
      · rw [get_after_arrival]
        cases hj : rs[j]? with
        | none => simp
        | some e =>
          rcases hrsC e (List.mem_of_getElem? hj) with ⟨t, cv, rfl⟩ | ⟨t, rfl⟩ <;> simp
  · rw [hrtoE, huna, hrecover]; exact o9
  · rw [hwin, hrxs]; simp
  · intro r hr
    rw [hrxs] at hr
    simp at hr
    subst hr; exact hlast
  · -- the congestion history
    obtain ⟨prev, avoid⟩ := o12
    refine ⟨?_, ?_⟩
    · unfold rowPreviousLoss at prev ⊢
      rw [hent, hagr, hlossE, hpls, hple, huna]
      exact prev
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc
      obtain ⟨hi', hget'⟩ := sent_index_old hrsC (fun _ _ h => by cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [huna] at hy1
      rw [hmax] at hy2
      have hlen : (entries inc.log ++ Entry.received x m :: rs).length =
          (entries inc.log).length + (rs.length + 1) := by
        simp only [List.length_append, List.length_cons]
      rw [hlen]
      refine avoid_step hy2 (hround.imp (congrArg UScalar.val) (congrArg UScalar.val)) ?_ ?_
        (avoid i s n hi' hget' hss y hy1 hy2 hocc)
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
              rcases hrsC e (List.mem_of_getElem? hj) with ⟨t, cv, rfl⟩ | ⟨t, rfl⟩
              · cases congestionNow _ <;> simp [hcg]
              · cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])

#print axioms same_ack_cong_sync_quiet

end QuietField

end TcpLayerTopDataGeneralGoSameAckCong
