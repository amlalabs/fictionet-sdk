import TcpLayerTopDataGeneralGoReactCong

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
  have v3 : view c3 = view c2 := by dsimp only [view]; rw [hc3eq]
  -- `note_timestamp`.
  have v4 : view c4 = view c3 := by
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
  have v5 : view c5 = view c4 := by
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
  have v6 : view c6 = view c5 := by dsimp only [view]; rw [heq]
  obtain ⟨u, -, rfl⟩ := hncl (by rw [h6st]; intro hh; cases hh)
  have v7 : view { c6 with owes := c6.owes || tailOwes c6 u } = view c6 := rfl
  have all := v7.trans (v6.trans (v5.trans (v4.trans v3)))
  dsimp only [view] at all
  obtain ⟨a1, rest⟩ := Prod.mk.inj all
  obtain ⟨a2, rest⟩ := Prod.mk.inj rest
  obtain ⟨a3, a4⟩ := Prod.mk.inj rest
  exact ⟨a1, a2, a3, a4⟩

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
      c.congestion.recovery = .Fast)
    (hqcw : c.congestion.recovery ≠ .Fast →
      c'.congestion.cwnd.val ≤ c.congestion.cwnd.val ∧
      c'.congestion.ssthresh.val ≤ c.congestion.ssthresh.val)
    (hnotw : c.state ≠ .TimeWait) :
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
          rcases hrsC _ (List.mem_of_getElem? hj) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h
      have htake1 : (entries inc.log ++ Entry.received x m :: rs).take ((entries inc.log).length + 1) =
          entries inc.log ++ [Entry.received x m] := by
        rw [show entries inc.log ++ Entry.received x m :: rs =
          (entries inc.log ++ [Entry.received x m]) ++ rs by simp, List.take_left' (by simp)]
      have hnow1 : congestionNow ((entries inc.log ++ Entry.received x m :: rs).take
          ((entries inc.log).length + 1)) = some pc := by
        rw [htake1, TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h)]
        exact hpc
      have hround' : c'.congestion.round_end.val = c.congestion.round_end.val ∨
          c'.congestion.round_end.val = c.send.max.val :=
        hround.imp (fun h => by rw [h]) (fun h => by rw [h])
      rcases hrs with ⟨rfl, hcw, hss⟩ | ⟨t, reduced, rfl⟩
      · refine rowRepairHistory_append [Entry.received x m] rep hent hagr
          (le_of_eq (by rw [hss])) (le_of_eq (by rw [hcw])) hround' (by rw [huna]) (by rw [hmax])
          (fun _ => hnotw) hnoRep ?_
        intro j t' cv' pc' hj
        match j with
        | 0 => simp at hj
        | _ + 1 => simp at hj
      · by_cases hF : c.congestion.recovery = .Fast
        · have hep : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
            rcases o6.mp hF with h | h
            · exact o7 h
            · exact h
          exact rowRepairHistory_in_episode _ hent hagr hep hnoRep
        · obtain ⟨hcwle, hssle⟩ := hqcw hF
          by_cases hlt : c'.congestion.cwnd.val < c.congestion.cwnd.val
          · exact rowRepairHistory_of_cut _ hent hagr _ rfl rfl 1 t _ pc rfl hnow1
              (by show c'.congestion.cwnd.val < pc.cwnd; rw [hpcw]; exact hlt) hnoRep
          · refine rowRepairHistory_append _ rep hent hagr hssle (by omega) hround' (by rw [huna])
              (by rw [hmax]) (fun _ => hnotw) hnoRep ?_
            intro j t' cv' pc' hj hpc'
            match j with
            | 0 => simp at hj
            | 1 =>
              simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
                Entry.congestion.injEq] at hj
              obtain ⟨-, rfl⟩ := hj
              rw [hnow1] at hpc'
              cases hpc'
              show c'.congestion.cwnd.val ≤ pc.cwnd
              rw [hpcw]; omega
            | j + 2 =>
              simp only [List.getElem?_cons_succ] at hj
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

/-- The cold send fields `cong_sync` reads: the loss episode's flight, segment
budget, segments sent and round end, and the previous loss window. -/
def ColdKeep (c d : conn.Conn B E) : Prop :=
  d.send_cold.loss_flight = c.send_cold.loss_flight ∧
  d.send_cold.ep_seg_budget = c.send_cold.ep_seg_budget ∧
  d.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∧
  d.send_cold.ep_round_end = c.send_cold.ep_round_end ∧
  d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
  d.send_cold.prev_loss_end = c.send_cold.prev_loss_end

theorem ColdKeep.of_eq {c d : conn.Conn B E} (h : d.send_cold = c.send_cold) : ColdKeep c d := by
  unfold ColdKeep; rw [h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem ColdKeep.trans {c d e : conn.Conn B E} (h1 : ColdKeep c d) (h2 : ColdKeep d e) :
    ColdKeep c e := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6⟩

theorem refresh_cold_mask_cong {x d : conn.Conn B E}
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok d) : d.congestion = x.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]

/-- `handle_ece` (RFC 3168 section 6.1.2) keeps the cold send state and SND.MAX,
and leaves `round_end` as it was or at SND.MAX. -/
theorem handle_ece_round_cold {c d : conn.Conn B E} (hmss : c.congestion.mss.val ≤ 65535)
    (h : arrive.Conn.handle_ece iR iM eR eM c = ok d) :
    (d.congestion.round_end = c.congestion.round_end ∨ d.congestion.round_end = c.send.max) ∧
    d.send_cold = c.send_cold ∧ d.send.max = c.send.max := by
  obtain ⟨d', hd', hshape, -⟩ := TcpLayerTopDataCong.arrive_handle_ece_spec iR iM eR eM c hmss
  rw [hd'] at h
  obtain rfl := ok_inj h
  have hcold : d'.send_cold = c.send_cold ∧ d'.send.max = c.send.max := by
    rw [hshape]; exact ⟨rfl, rfl⟩
  refine ⟨?_, hcold⟩
  unfold arrive.Conn.handle_ece at hd'
  split at hd'
  · rw [← ok_inj hd']; exact Or.inl rfl
  · obtain ⟨fl, -, hd'⟩ := bind_ok_inv hd'
    split at hd'
    · obtain ⟨i, -, hd'⟩ := bind_ok_inv hd'
      obtain ⟨at_, -, hd'⟩ := bind_ok_inv hd'
      obtain ⟨self1, h1, hd'⟩ := bind_ok_inv hd'
      have hmax1 : self1.send.max = c.send.max := by
        split at h1
        · rw [(TcpLayerArrive.set_retransmit_frame iR iM eR eM _ _ _ h1).2.2]
        · rw [← ok_inj h1]
      obtain ⟨⟨i1, cc⟩, -, hd'⟩ := bind_ok_inv hd'
      dsimp only at hd'
      rw [refresh_cold_mask_cong (iR := iR) (iM := iM) (eR := eR) (eM := eM) hd']
      exact Or.inr hmax1
    · obtain ⟨⟨i, i1, i2, i3, r, i4, i5, r1, cb⟩, hm, hd'⟩ := bind_ok_inv hd'
      have hr4 : i4 = c.congestion.round_end ∨ i4 = c.send.max := by
        split at hm
        · iterate 5 (obtain ⟨_, _, hm⟩ := bind_ok_inv hm)
          have e := ok_inj hm
          simp only [Prod.mk.injEq] at e
          exact Or.inr e.2.2.2.2.2.1.symm
        · obtain ⟨⟨c1, cb1⟩, hc1, hm⟩ := bind_ok_inv hm
          iterate 2 (obtain ⟨_, _, hm⟩ := bind_ok_inv hm)
          have e := ok_inj hm
          simp only [Prod.mk.injEq] at e
          obtain ⟨c1', cb1', hrun, -, -, -, -, hround, -⟩ :=
            TcpLayerTopCloseArriveAckSpec.cubic_on_ece_total_spec c.congestion c.cc.cubic fl hmss
          rw [hrun] at hc1
          obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hc1)
          rw [← e.2.2.2.2.2.1, hround]
          exact Or.inl rfl
      dsimp only at hd'
      rw [refresh_cold_mask_cong (iR := iR) (iM := iM) (eR := eR) (eM := eM) hd']
      exact hr4

/-- `sack_recovery` changes only `sack_resent` and `room` of the cold send state. -/
theorem sack_recovery_cold {x d : conn.Conn B E}
    (h : arrive.Conn.sack_recovery iR iM eR eM x = ok d) : ColdKeep x d := by
  unfold arrive.Conn.sack_recovery at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨cg, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · split at h
    · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry_apply_pair] at h
        split at h
        · rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          rw [← ok_inj h]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `duplicate` on a row whose congestion state does not pass `DupFirstGuard`
keeps the cold send fields `cong_sync` reads (no fast retransmit, so no new
loss episode budget). -/
theorem duplicate_quiet_cold {c d : conn.Conn B E} {window : U16} {ece : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (hguard : c.has_rx_ack_window = true → c.last_rx_ack_window = window →
      ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece = ok d) : ColdKeep c d := by
  unfold arrive.Conn.duplicate at h
  by_cases hw : ((¬ c.has_rx_ack_window) || (c.last_rx_ack_window != window)) = true
  · simp only [hw, ↓reduceIte] at h
    rw [← ok_inj h]; exact ColdKeep.of_eq rfl
  · simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
    have hsk : c.has_rx_ack_window = true ∧ c.last_rx_ack_window = window := by
      revert hw
      cases c.has_rx_ack_window <;> by_cases hl : c.last_rx_ack_window = window <;> simp [hl]
    have hguard := hguard hsk.1 hsk.2
    obtain ⟨flight, hfl, h⟩ := bind_ok_inv h
    obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
    have hrec : r = c.congestion.recovery := by
      cases hc : c.congestion.recovery <;> rw [hc] at hr <;>
        exact (Prod.mk.inj (ok_inj hr)).1.symm
    obtain ⟨⟨cA, cbA, algo, res⟩, hA, h⟩ := bind_ok_inv h
    have hnf : res ≠ conn.Resend.First := by
      cases halg : c.cc.algorithm <;> rw [halg] at hA
      · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
        have e := ok_inj hA
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, e4⟩ := e
        have h2' : congestion.duplicate_ack c.congestion flight c.send.una c.send.max =
            ok (c2, r1) := by rw [hrec] at h2; exact h2
        obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
          TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion flight
            c.send.una c.send.max hmss
        rw [hrun] at h2'
        obtain ⟨-, h2b⟩ := Prod.mk.inj (ok_inj h2')
        rw [← e4, ← h2b]
        exact fun hf => hguard (hfirst.mp hf)
      · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
        have e := ok_inj hA
        simp only [Prod.mk.injEq] at e
        obtain ⟨-, -, -, e4⟩ := e
        have h2' : congestion.cubic_duplicate_ack c.congestion c.cc.cubic flight c.send.una
            c.send.max = ok (c2, cb, r1) := by rw [hrec] at h2; exact h2
        obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, -⟩ :=
          TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
            flight c.send.una c.send.max hmss
        rw [hrun] at h2'
        have e' := ok_inj h2'
        simp only [Prod.mk.injEq] at e'
        rw [← e4, ← e'.2.2]
        exact fun hf => hguard (hfirst.mp hf)
    obtain ⟨cE, -, h⟩ := bind_ok_inv h
    obtain ⟨b, hb, h⟩ := bind_ok_inv h
    have hbf : b = false := by
      cases res with
      | No => exact (ok_inj hb).symm
      | First => exact absurd rfl hnf
      | Lost => exact (ok_inj hb).symm
    subst hbf
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
    have hs1e := (ok_inj hs1).symm
    subst hs1e
    obtain ⟨⟨r1, b1⟩, -, h⟩ := bind_ok_inv h
    obtain ⟨⟨r2, b2⟩, -, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair] at h
    split at h
    · obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
      have k2 := sack_recovery_cold hs2
      split at h
      · rw [← ok_inj h]; exact k2
      · rw [← ok_inj h]; exact k2
    · rw [← ok_inj h]; exact ColdKeep.of_eq rfl

private theorem update_window_scaled_cold {x d : conn.Conn B E} {p a w : U64}
    (h : arrive.Conn.update_window_scaled iR iM eR eM x p a w = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  unfold arrive.Conn.update_window_scaled at h
  iterate 4 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  split at h <;> (rw [← ok_inj h]; exact ⟨rfl, rfl⟩)

private theorem zwp_acked_cold {x d : conn.Conn B E}
    (h : alive.Conn.zwp_acked iR iM eR eM x = ok d) :
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  obtain ⟨cm, hrun, -⟩ := TcpLayerTopCloseArriveSyncSpec.zwp_acked_spec iR iM eR eM x
  rw [hrun] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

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
    exact (other (by rw [hst]; intro h; cases h) (by rw [hst]; intro h; cases h)
      (by rw [hst]; intro h; cases h)).2
  · exact (hnot hf).2

/-- The cold send state and `round_end` the ACK check leaves on an ESTABLISHED
row whose segment acknowledges SND.UNA: the ECN-Echo step's congestion state
`cg` (only lowered, `EceAckFrame`) has `round_end` as before or at SND.MAX;
when no fast retransmit starts (the duplicate test fails, or `DupFirstGuard`
fails on `cg`) the returned row keeps `cg`'s `round_end` and the cold send
fields. Read from the translated `arrive_ack_with`. -/
theorem same_ack_round_cold (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una) :
    ∃ cg : congestion.Congestion,
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg ∧
      (cg.round_end = c.congestion.round_end ∨ cg.round_end = c.send.max) ∧
      ((seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) →
        (c.has_rx_ack_window = true → c.last_rx_ack_window = seg.window →
          ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) →
        c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2) ∧
      (¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) →
        c2.congestion.round_end = cg.round_end ∧ ColdKeep c c2) := by
  unfold arrive.Conn.arrive_ack_with at hgo
  rw [hlift, bind_ok] at hgo
  obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
  split at hgo
  · cases (Prod.mk.inj (ok_inj hgo)).1
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, lt_self_iff_false, decide_false, Bool.and_false] at hgo
  have hc : ({ c with state := conn.State.Established } : conn.Conn B E) = c := by rw [← hest]
  rw [hc] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨self1, h1, hgo⟩ := bind_ok_inv hgo
  have hself1 : self1.congestion = c.congestion ∧ self1.send_cold = c.send_cold ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.cc = c.cc ∧
      self1.state = .Established ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window := by
    split at h1
    · obtain ⟨sk, cm, hrun, -⟩ := TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec
        iR iM eR eM lwE
        ({ c with
            state := conn.State.Established, agreed := { c.agreed with sack := c.agreed.sack },
            send := { c.send with max_window := mw } } : conn.Conn B E) sack sack_len hsacked hlim
      rw [hrun] at h1
      rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee
  have hs1eta : ({ self1 with agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.1]; exact hwf
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧
      self2.send_cold = c.send_cold ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧ self2.state = .Established ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window := by
    split at h2
    · obtain ⟨hround, hcold, -⟩ := handle_ece_round_cold (by rw [hself1.1]; exact hwf.1) h2
      obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      have hs2 := ok_inj h2
      subst hs2
      rw [hself1.1] at hframe
      rw [hself1.1, hself1.2.2.2.1] at hround
      exact ⟨hframe, hround, hcold.trans hself1.2.1, hself1.2.2.1, hself1.2.2.2.1,
        hself1.2.2.2.2.2.1, hself1.2.2.2.2.2.2.1, hself1.2.2.2.2.2.2.2⟩
    · rw [← ok_inj h2]
      exact ⟨by rw [hself1.1]; exact ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl⟩,
        by rw [hself1.1]; exact Or.inl rfl, hself1.2.1, hself1.2.2.1, hself1.2.2.2.1,
        hself1.2.2.2.2.2.1, hself1.2.2.2.2.2.2.1, hself1.2.2.2.2.2.2.2⟩
  obtain ⟨hframe, hround2, hcold2, huna, hmax, hst2, hhas, hlast⟩ := hself2
  refine ⟨self2.congestion, hframe, hround2, ?_⟩
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < c.send.una) && (c.send.una <= self2.send.max)) = false := by
    rw [huna]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  have hst3 : self3.state = .Established := by
    split at h3
    · rw [(TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ h3).2.1]; exact hst2
    · rw [← ok_inj h3]; exact hst2
  -- the rest of the ACK check keeps the cold send state and the congestion state
  have hrest : c2.send_cold = self3.send_cold ∧ c2.congestion = self3.congestion := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        rw [(TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1]; exact hst3
      · rw [← ok_inj h4]; exact hst3
    have e4 : self4.send_cold = self3.send_cold ∧ self4.congestion = self3.congestion := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have := take_window_cold h4
        exact this
      · rw [← ok_inj h4]; exact ⟨rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.send_cold = self4.send_cold ∧ self5.congestion = self4.congestion := by
      split at h5
      · have := zwp_acked_cold h5
        exact this
      · rw [← ok_inj h5]; exact ⟨rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.send_cold = self5.send_cold ∧ self6.congestion = self5.congestion ∧
        self6.state = self5.state := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · rw [(TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1]; exact s4
      · rw [← ok_inj h5]; exact s4
    rw [after_ack_cold hgo (by rw [e6.2.2]; exact s5)]
    exact ⟨e6.1.trans (e5.1.trans e4.1), e6.2.1.trans (e5.2.trans e4.2)⟩
  rw [hrest.2]
  have hmss2 : self2.congestion.mss.val ≤ 65535 := by rw [hframe.1]; exact hwf.1
  have hk2 : ColdKeep c self2 := ColdKeep.of_eq hcold2
  by_cases hd : ((((c.send.una = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) = true
  · simp only [hd, ↓reduceIte] at h3
    obtain ⟨hmis, hq⟩ := duplicate_quiet hmss2 h3
    refine ⟨fun _ hg => ?_, fun hA => ?_⟩
    · have hg' : self2.has_rx_ack_window = true → self2.last_rx_ack_window = seg.window →
          ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
        intro h1 h2
        rw [huna]
        exact hg (by rw [← hhas]; exact h1) (by rw [← hlast]; exact h2)
      have k3 : ColdKeep self2 self3 := duplicate_quiet_cold hmss2 hg' h3
      refine ⟨?_, (hk2.trans k3).trans (ColdKeep.of_eq hrest.1)⟩
      by_cases hw : self2.has_rx_ack_window = true ∧ self2.last_rx_ack_window = seg.window
      · obtain ⟨hdq, -⟩ := hq hw.1 hw.2 (hg' hw.1 hw.2)
        have := congrArg congestion.Congestion.round_end hdq.1
        exact this
      · have hn : self2.has_rx_ack_window = false ∨ self2.last_rx_ack_window ≠ seg.window := by
          cases hh : self2.has_rx_ack_window
          · exact Or.inl rfl
          · exact Or.inr (fun hl => hw ⟨hh, hl⟩)
        rw [hmis hn]
    · exfalso; apply hA
      have hdv := hd
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
      refine ⟨hdv.1.1.2, ?_, ?_⟩
      · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
        · rfl
        · simp [hx] at hd
      · have := hdv.2; rw [hmax, huna] at this; exact this
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    have h3e := ok_inj h3
    refine ⟨fun hA => ?_, fun _ => ?_⟩
    · exfalso; apply hd
      obtain ⟨ht, hf, hfl⟩ := hA
      simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, ht, hf]
      exact ⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩
    · rw [← h3e]
      exact ⟨rfl, hk2.trans (ColdKeep.of_eq (hrest.1.trans (by rw [h3e])))⟩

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

/-- On the same-ACK slice the arrival is a duplicate ACK of RFC 5681 section 2
exactly when `arrive_ack_with` takes it to `duplicate` with the last window
heard: no text, no FIN, data in flight, and a window equal to the last one. -/
theorem same_ack_dup_iff (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {sg : arrive.Seg}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hseg : SegRel sg x.seg) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hsyn : x.seg.header.flags.syn = false) (hfin : x.seg.header.flags.fin = false)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val) :
    isDuplicateAck inc.agreed inc.proto x = true ↔
      (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
  constructor
  · intro hd
    have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
      rw [(hm.snd_sync hft (by have := env.una_le_max; omega)).1]; rfl
    rw [TcpLayerTopDataProcSnd.isDuplicateAck_open _ _ _ hact hack hiss hsyn hfin] at hd
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hd
    obtain ⟨⟨⟨hne, hempty⟩, -⟩, hwin⟩ := hd
    have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := hseg.flags
    have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
        (by rw [← hfl]; exact hfin)
    have hwin' := (hm.rx_ack_window_sync hft).trans hwin
    refine ⟨?_, by simp [hfin0], ?_, ?_, ?_⟩
    · apply UScalar.eq_of_val_eq
      rw [hseg.text]
      simp only [List.isEmpty_iff] at hempty
      rw [hempty]; rfl
    · by_contra hlt
      apply hne
      have hu : c.send.una.val = c.send.max.val := by have := env.una_le_max; omega
      rw [env.snd_una, env.snd_nxt, hu]
    · cases hh : c.has_rx_ack_window
      · rw [hh] at hwin'; simp at hwin'
      · rfl
    · cases hh : c.has_rx_ack_window
      · rw [hh] at hwin'; simp at hwin'
      · rw [hh] at hwin'
        simp only [ite_true, Option.some.injEq] at hwin'
        rw [hseg.window] at hwin'
        have h2 := congrArg UInt16.toNat hwin'
        rw [UInt16.toNat_ofNat', UInt16.toNat_ofNat'] at h2
        have hb1 : c.last_rx_ack_window.val < 65536 := c.last_rx_ack_window.hBounds
        have hb2 : sg.window.val < 65536 := sg.window.hBounds
        apply UScalar.eq_of_val_eq
        omega
  · rintro ⟨ht, -, hfl, hhas, hlast⟩
    have hempty : x.seg.data.isEmpty = true := by
      have h := hseg.text
      rw [ht] at h
      simp only [List.isEmpty_iff]
      exact List.eq_nil_of_length_eq_zero h.symm
    exact TcpLayerTopDataGeneralGoReactCong.same_ack_isDuplicateAck lwB lwE env hm hft hfl hact
      hack hsyn hfin hempty hak hhas (by rw [hseg.window, hlast])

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
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hquiet : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c sg.window))
    (reduced : Bool)
    (hlatch : quietReaction c c' x.t reduced ≠ [] →
      3 ≤ dupAcks inc.agreed (entries inc.log ++ [Entry.received x m]) →
      c.congestion.recovery = .Fast) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m :: quietReaction c c' x.t reduced)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the receive tail after the ACK check
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨vcold, vagr, vhas, vlast⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  -- the ACK check's row
  have lifted := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hak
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
  -- the congestion state
  obtain ⟨cg, hframe, hdupq, hnodup⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion lwE env.sacked hlim env.cong hest hgo
      lifted
  obtain ⟨fmss, frec, frecov, fdup, fcw, fss⟩ := hframe
  obtain ⟨cg', hframe', hround', hq1, hq2⟩ :=
    same_ack_round_cold lwE env.sacked hlim env.cong hest hgo lifted
  obtain ⟨fmss', frec', frecov', fdup', -, -⟩ := hframe'
  have hiff := same_ack_dup_iff lwB lwE env hm hft hseg hiu hact hack hsyn hfin hak
  have hrow : c2.congestion.mss = c.congestion.mss ∧
      c2.congestion.recover = c.congestion.recover ∧
      c2.congestion.recovery = c.congestion.recovery ∧
      c2.congestion.duplicate_acks.val =
        (if isDuplicateAck inc.agreed inc.proto x then
          min (2 ^ 64 - 1) (c.congestion.duplicate_acks.val + 1)
        else c.congestion.duplicate_acks.val) := by
    by_cases hA : sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window
    · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet
        refine ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, ?_, ?_, ?_⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, hd, -, -⟩ := hdupq hA hng
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hA))]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq, fmss]
      · rw [heq, frec]
      · rw [heq, frecov]
      · rw [hd, fdup]
    · rw [hnodup hA, ite_eq_right_of_eq_false _ _ (eq_false (fun h => hA (hiff.mp h)))]
      exact ⟨fmss, frec, frecov, by rw [fdup]⟩
  have hround : c2.congestion.round_end = c.congestion.round_end ∨
      c2.congestion.round_end = c.send.max := by
    have hcold := fun (hB : sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val) =>
      hq1 hB (fun hhas hlast hg => hquiet ⟨hB.1, hB.2.2, hhas, hlast,
        by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
        by rw [← frec']; exact hg.2.2⟩)
    by_cases hB : sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val
    · rw [(hcold hB).1]; exact hround'
    · rw [(hq2 hB).1]; exact hround'
  have hkeep : ColdKeep c c2 := by
    by_cases hB : sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val
    · exact (hq1 hB (fun hhas hlast hg => hquiet ⟨hB.1, hB.2.2, hhas, hlast,
        by rw [← frecov']; exact hg.1, by rw [← fdup']; exact hg.2.1,
        by rw [← frec']; exact hg.2.2⟩)).2
    · exact (hq2 hB).2
  -- the log
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hack_una
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := ColdKeep.trans hkeep (ColdKeep.of_eq vcold)
  refine same_ack_cong_sync_quiet hm hft hestL hact hack hnew
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong]; exact hrow.1) (by rw [vcong]; exact hrow.2.1) (by rw [vcong]; exact hrow.2.2.1)
    (by rw [vcong]; exact hrow.2.2.2) (by rw [vcong]; exact hround)
    ⟨k1, k2, k3, k4, k5, k6⟩ (by rw [vhas, has2]) ?_ ?_ hlatch ?_ (by rw [hest]; intro h; cases h)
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
    by_cases hA : sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window
    · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una := by
        rintro ⟨g1, g2, g3⟩
        apply hquiet
        refine ⟨hA.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, ?_, ?_, ?_⟩
        · rw [← frecov]; exact g1
        · rw [← fdup]; exact g2
        · rw [← frec]; exact g3
      obtain ⟨heq, -, -, hnf⟩ := hdupq hA hng
      have hcg : cg.recovery ≠ .Fast := by rw [frecov]; exact hF
      refine ⟨by rw [hnf hcg]; exact fcw, ?_⟩
      rw [heq]
      exact fss
    · rw [hnodup hA]; exact ⟨fcw, fss⟩

#print axioms same_ack_dup_iff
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

/-- `RowMatchesInc.cong_sync` of the processed row when the arrival is the
third duplicate ACK and starts fast retransmit, for the record's new log
`inc.log ++ .received x m :: lossSuffix` (the loss of SND.UNA, the congestion
record of the row's values, and `cwndReduced` when `reduced`). The row facts
are what `duplicate`'s fast retransmit leaves (fast recovery with `recover` at
SND.MAX - 1, three duplicate ACKs, the loss flight SND.MAX - SND.UNA, no
segment of the episode sent yet and its round at SND.UNA, the previous loss
window kept). Two premises remain about the new episode: `hbudget`, the
segment budget `init_recovery_budget` sets against the log's outstanding
segments, and `hfresh`, no earlier prefix of the log in the same episode. -/
theorem same_ack_cong_sync_third
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {t : Nat} {reduced : Bool}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc) (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true) (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (hnew : acksNew inc.agreed inc.proto x = false)
    (hisdup : isDuplicateAck inc.agreed inc.proto x = true)
    (hguard : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (huna : c'.send.una = c.send.una) (hmax : c'.send.max = c.send.max)
    (hagreed : c'.agreed = c.agreed) (hends : c'.ends = c.ends)
    (hmss : c'.congestion.mss = c.congestion.mss)
    (hrecovery : c'.congestion.recovery = .Fast)
    (hrecover : c'.congestion.recover.val = c.send.max.val - 1)
    (hdup : c'.congestion.duplicate_acks.val = 3)
    (hround : c'.congestion.round_end = c.congestion.round_end ∨
      c'.congestion.round_end = c.send.max)
    (hlf : c'.send_cold.loss_flight.val = c.send.max.val - c.send.una.val)
    (hsent : c'.send_cold.ep_seg_sent.val = 0)
    (hrend : c'.send_cold.ep_round_end = c.send.una)
    (hpls : c'.send_cold.prev_loss_start = c.send_cold.prev_loss_start)
    (hple : c'.send_cold.prev_loss_end = c.send_cold.prev_loss_end)
    (hwin : c'.has_rx_ack_window = true)
    (hlast : c'.last_rx_ack_window.val = x.seg.header.window.toNat)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hfresh : ∀ i ep, i ≤ (entries inc.log).length →
      (lossEpisode inc.agreed ((entries inc.log).take i)).1 = some ep →
      (lossEpisode inc.agreed ((entries inc.log ++ [Entry.received x m]) ++
        [Entry.lossDetected t (UInt32.ofNat c.send.una.val)])).1 ≠ some ep) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' t reduced)) := by
  dsimp only [Fld.holds]
  intro _ _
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
  have hent : entries (procInc inc (rx :: ld :: q)).log = entries inc.log ++ rx :: ld :: q :=
    procInc_entries _ _
  have hproto : (procInc inc (rx :: ld :: q)).proto = inc.proto ++ [.received x] ++ proj q := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; rfl
  have hagr : (procInc inc (rx :: ld :: q)).agreed = inc.agreed := rfl
  rw [hent, hproto, hagr]
  have hproj : proj (entries inc.log) = inc.proto := rfl
  have hsplit : entries inc.log ++ rx :: ld :: q = ((entries inc.log ++ [rx]) ++ [ld]) ++ q := by
    simp
  -- the previous row's field
  have hold : Fld.cong_sync.holds lwB lwE l nm c inc := hm.cong_sync
  dsimp only [Fld.holds] at hold
  obtain ⟨-, o2, o3, o4, o5, o6, -, -, o9, -, -, o12⟩ := hold hft hestL
  have g3 := hguard.2.2
  obtain ⟨g1, g2, -⟩ := hguard
  have hnoEp : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases h : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some _ => exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) g1
  have hnoRec : inRecovery inc.agreed (entries inc.log) = false := by
    cases h : inRecovery inc.agreed (entries inc.log) with
    | false => rfl
    | true => exact absurd (o6.mpr (Or.inl h)) g1
  have hd0 : dupAcks inc.agreed (entries inc.log) = 2 := by
    have := o5 (by omega); omega
  -- the log observers
  have hdup1 : dupAcks inc.agreed (entries inc.log ++ [rx]) = 3 := by
    rw [TcpLayerTopDataProcSnd.dupAcks_snoc_rx, hproj, hnew, hisdup, hd0]; rfl
  have hdupE : dupAcks inc.agreed (entries inc.log ++ rx :: ld :: q) = 3 := by
    rw [hsplit, dupAcks_append_congCwnd _ _ _ hqC, dupAcks_snoc_lossDetected, hdup1]
  have hloss1 : lossEpisode inc.agreed (entries inc.log ++ [rx]) =
      lossEpisode inc.agreed (entries inc.log) :=
    lossEpisode_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)
  have hiss : (sndState inc.agreed inc.proto).iss.isSome = true := by
    rw [(hm.snd_sync hft (by have := env.una_le_max; have := env.iss_le_una; omega)).1]; rfl
  have hst1 := TcpLayerTopCloseArriveOpenFinRfc.sndState_snoc_received_process_ack
    inc.agreed inc.proto x hact hack hiss
  have hnxt1 : (sndState inc.agreed (proj (entries inc.log ++ [rx]))).nxt =
      UInt32.ofNat c.send.max.val := by
    rw [TcpLayerTopDataRfcRx.proj_snoc_received, hproj, hst1]; exact env.snd_nxt
  have hiss1 : (sndState inc.agreed (proj (entries inc.log ++ [rx]))).iss.isSome = true := by
    rw [TcpLayerTopDataRfcRx.proj_snoc_received, hproj, hst1]; exact hiss
  have huna1 : (sndState inc.agreed (proj (entries inc.log ++ [rx]))).una =
      UInt32.ofNat c.send.una.val := by
    rw [TcpLayerTopDataRfcRx.proj_snoc_received, hproj,
      TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x
        (hak.trans env.snd_una.symm)]
    exact env.snd_una
  have hl2 : lossEpisode inc.agreed ((entries inc.log ++ [rx]) ++ [ld]) =
      (some { recover := (sndState inc.agreed (proj (entries inc.log ++ [rx]))).nxt,
              segments := outstandingSegments inc.agreed (entries inc.log ++ [rx]),
              flight := if (sndState inc.agreed (proj (entries inc.log ++ [rx]))).iss.isSome then
                ((sndState inc.agreed (proj (entries inc.log ++ [rx]))).nxt -
                  (sndState inc.agreed (proj (entries inc.log ++ [rx]))).una).toNat else 0 },
        (lossEpisode inc.agreed (entries inc.log)).2) := by
    rw [lossEpisode_snoc_lossDetected _ _ _ _ (by rw [hloss1]; exact hnoEp), hloss1]
  have hlossE : lossEpisode inc.agreed (entries inc.log ++ rx :: ld :: q) =
      lossEpisode inc.agreed ((entries inc.log ++ [rx]) ++ [ld]) := by
    rw [hsplit, lossEpisode_append_congCwnd _ _ _ hqC]
  have hrtoE : rtoRecoveryPoint inc.agreed (entries inc.log ++ rx :: ld :: q) =
      rtoRecoveryPoint inc.agreed (entries inc.log) := by
    rw [hsplit, rtoRecoveryPoint_append_congCwnd _ _ _ hqC, rtoRecoveryPoint_snoc_lossDetected,
      rtoRecoveryPoint_snoc_received_old _ _ _ _ (by rw [hproj]; exact hnew)]
  have hsplit2 : entries inc.log ++ rx :: ld :: q =
      (((entries inc.log ++ [rx]) ++ [ld]) ++ [Entry.congestion t cv]) ++
        TcpLayerTopDataProcBurst.optCwnd reduced t := by
    simp [q]
  have hoptC : ∀ e ∈ TcpLayerTopDataProcBurst.optCwnd (Message := Msg) reduced t, CongCwnd e :=
    fun e he => hqC e (List.mem_cons_of_mem _ he)
  have hinRec : inRecovery inc.agreed (entries inc.log ++ rx :: ld :: q) = true := by
    rw [hsplit2]
    apply (inRecovery_append_congCwnd _ _ _ hoptC).1
    rw [TcpLayerTopCloseArriveOpenFinRfc.inRecovery_snoc_congestion,
      dupAcks_snoc_lossDetected, hdup1]
    simp
  have hcn : congestionNow (entries inc.log ++ rx :: ld :: q) = some cv := by
    rw [hsplit2]
    cases reduced
    · rw [TcpLayerTopDataProcBurst.optCwnd_false, List.append_nil,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
    · rw [TcpLayerTopDataProcBurst.optCwnd_true,
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong _ _
          (fun _ _ h => by cases h),
        TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_congestion]
  have hrxs : (rxs (inc.proto ++ [.received x] ++ proj q)).filter
      (fun r => r.d.action == .process && r.seg.header.flags.ack) =
      ((rxs inc.proto).filter (fun r => r.d.action == .process && r.seg.header.flags.ack)) ++
        [x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.rxs_cwnd _ _
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj (fun e he => by
          rcases hqC e he with h | h
          · exact Or.inr (Or.inr (Or.inl h))
          · exact Or.inr (Or.inr (Or.inr (Or.inl h))))),
      TcpLayerTopDataRfcRx.rxs_snoc_received, List.filter_append]
    simp [hact, hack]
  have hmax1 : 1 ≤ c.send.max.val := by
    have h1 := env.iss_lo
    have hc : seq.CYCLE.val = 4294967296 := by unfold seq.CYCLE; rfl
    have := env.iss_le_una; have := env.una_le_max
    omega
  have hqS : ∀ e ∈ ld :: q, ∀ s n, e ≠ .sent s n := by
    intro e he s n h
    rcases List.mem_cons.mp he with he | he
    · rw [he, hldd] at h; cases h
    · rcases hqC e he with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;> cases h
  refine ⟨⟨cv, hcn, rfl, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hagreed, hmss]; exact o2
  · rw [hagreed, hmss, hends]; exact o3
  · rw [hdupE, hdup]
  · rw [hdup]; intro h; omega
  · rw [hrecovery, hlossE, hl2]; simp
  · rw [hlossE, hl2]; intro _; rfl
  · -- the new loss episode
    rw [hlossE, hl2]
    intro ep hep
    obtain rfl := Option.some.inj hep
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show (sndState inc.agreed (proj (entries inc.log ++ [rx]))).nxt = _
      rw [hnxt1, hrecover]
      congr 1
      omega
    · show (if _ then _ else _) = _
      rw [ite_eq_left_of_eq_true _ _ (eq_true hiss1), hnxt1, huna1, hlf]
      exact TcpLayerTopDataProcPos.ofNat32_sub_toNat env.una_le_max
        (by have := env.flight_le; omega)
    · rw [huna, hrecover]; have := env.una_le_max; omega
    · rw [hrecover, hmax]; omega
    · exact hbudget
    · rw [hsent]; exact Nat.zero_le _
    · rw [huna, hrend]
    · rw [hrend, hmax]; exact env.una_le_max
    · intro i s n _ hget _ hle _
      exfalso
      obtain ⟨hi', -⟩ := sent_index_before hqS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hle
      exact hfresh i _ (Nat.le_of_lt hi') hle (by rw [hl2])
  · -- no post-RTO recovery point: the runtime's guard has SND.UNA past `recover + 1`
    have hnoRto : rtoRecoveryPoint inc.agreed (entries inc.log) = none := by
      cases h : rtoRecoveryPoint inc.agreed (entries inc.log) with
      | none => rfl
      | some _ =>
        have := o9.1 (by rw [h]; simp)
        omega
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
      exact prev
    · unfold rowAvoidanceHistory at avoid ⊢
      rw [hent, hagr]
      dsimp only at avoid ⊢
      intro i s n hi hget hss y hy1 hy2 hocc
      obtain ⟨hi', hget'⟩ := sent_index_before hqS (fun _ _ h => by rw [hrxd] at h; cases h) hget
      rw [List.take_append_of_le_length (Nat.le_of_lt hi')] at hss
      rw [huna] at hy1
      rw [hmax] at hy2
      have hlen : (entries inc.log ++ rx :: ld :: q).length =
          (entries inc.log).length + ((ld :: q).length + 1) := by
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
            cases j with
            | zero => rfl
            | succ j =>
              rw [List.getElem?_cons_succ, List.take_succ_cons]
              have hcg : caGrowth inc.agreed (entries inc.log ++ rx :: ld :: q.take j) = false := by
                rw [show entries inc.log ++ rx :: ld :: q.take j =
                  (entries inc.log ++ [rx]) ++ ld :: q.take j by simp]
                exact caGrowth_after_loss _ _ _ _ _ (fun e he => hqR e (List.mem_of_mem_take he))
              cases hj : q[j]? with
              | none => cases congestionNow _ <;> rfl
              | some e =>
                rcases hqC e (List.mem_of_getElem? hj) with ⟨t', cv', rfl⟩ | ⟨t', rfl⟩
                · cases congestionNow _ <;> simp [hcg]
                · cases congestionNow _ <;> rfl
      · unfold maxSmssInRange
        rw [hlen]
        exact foldl_max_range_add _ _ _ _ _ _ (fun k hk => by simp only [decide_eq_decide]; omega)
          (fun k hk => by rw [List.getElem?_append_left hk])
    · -- the repair history: the loss detection ends the premise of every earlier repair
      refine rowRepairHistory_of_kill ((entries inc.log).length + 1) ld ?_ (Or.inl ⟨_, _, hldd⟩) ?_
      · rw [hent, List.getElem?_append_right (by omega),
          show (entries inc.log).length + 1 - (entries inc.log).length = 1 by omega]
        rfl
      · intro i x' m' hi hget
        rw [hent] at hget
        obtain ⟨j, rfl⟩ : ∃ j, i = (entries inc.log).length + 2 + j :=
          ⟨i - (entries inc.log).length - 2, by omega⟩
        rw [List.getElem?_append_right (by omega),
          show (entries inc.log).length + 2 + j - (entries inc.log).length = j + 2 by omega,
          List.getElem?_cons_succ, List.getElem?_cons_succ] at hget
        rcases hqC _ (List.mem_of_getElem? hget) with ⟨_, _, h⟩ | ⟨_, h⟩ <;> cases h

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
  · obtain ⟨_, _, h⟩ := bind_ok_inv h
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
    d.send_cold = x.send_cold ∧ d.congestion = x.congestion := by
  obtain ⟨mask, hm, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM x
  rw [hm] at h
  rw [← ok_inj h]; exact ⟨rfl, rfl⟩

theorem init_recovery_budget_cold {x d : conn.Conn B E} {fl una nx : U64}
    (h : arrive.Conn.init_recovery_budget iR iM eR eM x fl una nx = ok d) :
    d.send_cold.ep_seg_sent.val = 0 ∧ d.send_cold.ep_round_end = una ∧
      d.send_cold.prev_loss_start = x.send_cold.prev_loss_start ∧
      d.send_cold.prev_loss_end = x.send_cold.prev_loss_end ∧ d.congestion = x.congestion := by
  unfold arrive.Conn.init_recovery_budget at h
  obtain ⟨⟨f, fin_len⟩, -, h⟩ := bind_ok_inv h
  iterate 6 (obtain ⟨_, _, h⟩ := bind_ok_inv h)
  rw [← ok_inj h]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- `duplicate` when it starts fast retransmit (`DupFirstGuard` at SND.UNA on
the last window heard): three duplicate ACKs, `round_end` kept, the new
episode's budget initialised with no segment sent and its round at SND.UNA,
and the previous loss window kept. -/
theorem duplicate_first_cold {c d : conn.Conn B E} {window : U16} {ece : Bool}
    (hmss : c.congestion.mss.val ≤ 65535)
    (hhas : c.has_rx_ack_window = true) (hlast : c.last_rx_ack_window = window)
    (hguard : TcpLayerTopCloseArriveCcSpec.DupFirstGuard c.congestion c.send.una)
    (h : arrive.Conn.duplicate iR iM eR eM c window ece = ok d) :
    d.congestion.duplicate_acks.val = 3 ∧ d.congestion.round_end = c.congestion.round_end ∧
      d.send_cold.ep_seg_sent.val = 0 ∧ d.send_cold.ep_round_end = c.send.una ∧
      d.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      d.send_cold.prev_loss_end = c.send_cold.prev_loss_end := by
  unfold arrive.Conn.duplicate at h
  have hw : ((¬ c.has_rx_ack_window) || (c.last_rx_ack_window != window)) = false := by
    simp [hhas, hlast]
  simp only [hw, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨flight, hfl, h⟩ := bind_ok_inv h
  obtain ⟨⟨r, wasFast⟩, hr, h⟩ := bind_ok_inv h
  have hrec : r = c.congestion.recovery ∧ wasFast = false := by
    obtain ⟨g1, -, -⟩ := hguard
    cases hc : c.congestion.recovery
    · rw [hc] at hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr); exact ⟨rfl, rfl⟩
    · exact absurd hc g1
    · rw [hc] at hr; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hr); exact ⟨rfl, rfl⟩
  obtain ⟨hr1, hwf0⟩ := hrec
  subst hr1 hwf0
  have hcg : ({ c.congestion with recovery := c.congestion.recovery } : congestion.Congestion) =
      c.congestion := rfl
  obtain ⟨⟨cA, cbA, algo, res⟩, hA, h⟩ := bind_ok_inv h
  have hstep : cA.duplicate_acks.val = 3 ∧ cA.round_end = c.congestion.round_end ∧
      res = conn.Resend.First := by
    cases halg : c.cc.algorithm <;> rw [halg] at hA
    · obtain ⟨⟨c2, r1⟩, h2, hA⟩ := bind_ok_inv hA
      rw [hcg] at h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, -, -, e4⟩ := e
      obtain ⟨c2', r1', hrun, -, -, -, -, -, hfirst, hfa⟩ :=
        TcpLayerTopCloseArriveCcSpec.duplicate_ack_total_spec c.congestion flight
          c.send.una c.send.max hmss
      have hround := duplicate_ack_round h2
      rw [hrun] at h2
      obtain ⟨h2a, h2b⟩ := Prod.mk.inj (ok_inj h2)
      have hF : r1' = conn.Resend.First := hfirst.mpr hguard
      refine ⟨?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (hfa hF).2.1
      · rw [← e1, hround]
      · rw [← e4, ← h2b]; exact hF
    · obtain ⟨⟨c2, cb, r1⟩, h2, hA⟩ := bind_ok_inv hA
      rw [hcg] at h2
      have e := ok_inj hA
      simp only [Prod.mk.injEq] at e
      obtain ⟨e1, -, -, e4⟩ := e
      obtain ⟨c2', cb', r1', hrun, -, -, -, -, -, hfirst, hfa⟩ :=
        TcpLayerTopCloseArriveCcSpec.cubic_duplicate_ack_total_spec c.congestion c.cc.cubic
          flight c.send.una c.send.max hmss
      have hround := cubic_duplicate_ack_round h2
      rw [hrun] at h2
      have e' := ok_inj h2
      simp only [Prod.mk.injEq] at e'
      obtain ⟨h2a, -, h2c⟩ := e'
      have hF : r1' = conn.Resend.First := hfirst.mpr hguard
      refine ⟨?_, ?_, ?_⟩
      · rw [← e1, ← h2a]; exact (hfa hF).2.1
      · rw [← e1, hround]
      · rw [← e4, ← h2c]; exact hF
  obtain ⟨hdA, hrA, hres⟩ := hstep
  subst hres
  -- the ECN-Echo minimum
  obtain ⟨cE, hE, h⟩ := bind_ok_inv h
  have hEf : cE.duplicate_acks = cA.duplicate_acks ∧ cE.round_end = cA.round_end := by
    split at hE
    · obtain ⟨_, _, hE⟩ := bind_ok_inv hE
      obtain ⟨_, _, hE⟩ := bind_ok_inv hE
      rw [← ok_inj hE]; exact ⟨rfl, rfl⟩
    · rw [← ok_inj hE]; exact ⟨rfl, rfl⟩
  obtain ⟨b, hb, h⟩ := bind_ok_inv h
  obtain rfl : b = true := (ok_inj hb).symm
  simp only [↓reduceIte] at h
  obtain ⟨self1, hs1, h⟩ := bind_ok_inv h
  have h1 : self1.congestion.duplicate_acks.val = 3 ∧
      self1.congestion.round_end = c.congestion.round_end ∧
      self1.send_cold.ep_seg_sent.val = 0 ∧ self1.send_cold.ep_round_end = c.send.una ∧
      self1.send_cold.prev_loss_start = c.send_cold.prev_loss_start ∧
      self1.send_cold.prev_loss_end = c.send_cold.prev_loss_end := by
    obtain ⟨sB, hsB, hs1⟩ := bind_ok_inv hs1
    simp only [Bool.false_eq_true, ↓reduceIte] at hsB
    obtain ⟨b1, b2, b3, b4, b5⟩ := init_recovery_budget_cold hsB
    obtain ⟨c3, hc3, hs1⟩ := bind_ok_inv hs1
    have hc3f : c3.duplicate_acks = sB.congestion.duplicate_acks ∧
        c3.round_end = sB.congestion.round_end := by
      split at hc3
      · iterate 6 (obtain ⟨_, _, hc3⟩ := bind_ok_inv hc3)
        rw [← ok_inj hc3]; exact ⟨rfl, rfl⟩
      · rw [← ok_inj hc3]; exact ⟨rfl, rfl⟩
    obtain ⟨⟨e, b1'⟩, -, hs1⟩ := bind_ok_inv hs1
    obtain ⟨⟨s', es⟩, -, hs1⟩ := bind_ok_inv hs1
    obtain ⟨k1, k2⟩ := refresh_cold_mask_cold (iR := iR) (iM := iM) (eR := eR) (eM := eM) hs1
    rw [k1, k2]
    dsimp only
    rw [b5] at hc3f
    refine ⟨?_, ?_, b1, b2, b3, b4⟩
    · rw [hc3f.1, hEf.1]; exact hdA
    · rw [hc3f.2, hEf.2, hrA]
  obtain ⟨⟨r1, b1⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨r2, b2⟩, -, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  split at h
  · obtain ⟨s2, hs2, h⟩ := bind_ok_inv h
    obtain ⟨hcg2, -, -⟩ := TcpLayerTopDataGeneralGoReactCong.sack_recovery_congestion hs2
    obtain ⟨k1, k2, k3, k4, k5, k6⟩ := sack_recovery_cold hs2
    have hdup2 : s2.congestion.duplicate_acks = self1.congestion.duplicate_acks ∧
        s2.congestion.round_end = self1.congestion.round_end := by
      rw [hcg2]; exact ⟨rfl, rfl⟩
    split at h
    · rw [← ok_inj h]
      exact ⟨by rw [hdup2.1]; exact h1.1, by rw [hdup2.2]; exact h1.2.1,
        by rw [k3]; exact h1.2.2.1, by rw [k4]; exact h1.2.2.2.1,
        by rw [k5]; exact h1.2.2.2.2.1, by rw [k6]; exact h1.2.2.2.2.2⟩
    · rw [← ok_inj h]
      exact ⟨by rw [hdup2.1]; exact h1.1, by rw [hdup2.2]; exact h1.2.1,
        by rw [k3]; exact h1.2.2.1, by rw [k4]; exact h1.2.2.2.1,
        by rw [k5]; exact h1.2.2.2.2.1, by rw [k6]; exact h1.2.2.2.2.2⟩
  · rw [← ok_inj h]
    exact h1

/-- The ACK check on an ESTABLISHED row whose segment acknowledges SND.UNA,
split at `duplicate`: `self2` is the row after the SACK and ECN-Echo steps
(congestion only lowered, `round_end` kept or at SND.MAX, the cold send state,
SND.UNA, SND.MAX and the window heard kept), `self3` is `duplicate`'s row on a
segment it handles and `self2` otherwise, and the returned row has `self3`'s
cold send state and congestion state. Read from the translated
`arrive_ack_with`. -/
theorem same_ack_walk (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked c.send.una.val c.send.max.val)
    (hlim : c.send.una.val < seq.LIMIT.val)
    (hwf : TcpLayerTopInv.CongestionWf c.congestion c.cc.cubic)
    (hest : c.state = .Established)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok c.send.una) :
    ∃ (self2 self3 : conn.Conn B E) (ece : Bool),
      TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧
      self2.send_cold = c.send_cold ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧ self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window ∧
      ((seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) →
        arrive.Conn.duplicate iR iM eR eM self2 seg.window ece = ok self3) ∧
      (¬ (seg.text = 0#usize ∧ ((seg.flags &&& arrive.FIN) != 0#u8) = false ∧
          c.send.una.val < c.send.max.val) → self3 = self2) ∧
      c2.send_cold = self3.send_cold ∧ c2.congestion = self3.congestion := by
  unfold arrive.Conn.arrive_ack_with at hgo
  rw [hlift, bind_ok] at hgo
  obtain ⟨low, -, hgo⟩ := bind_ok_inv hgo
  split at hgo
  · cases (Prod.mk.inj (ok_inj hgo)).1
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
    Bool.false_or, lt_self_iff_false, decide_false, Bool.and_false] at hgo
  have hc : ({ c with state := conn.State.Established } : conn.Conn B E) = c := by rw [← hest]
  rw [hc] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨i, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨offered, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := bind_ok_inv hgo
  rw [hest] at hgo
  simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, b1⟩, hs1, hgo⟩ := bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;> exact (Prod.mk.inj (ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨self1, h1, hgo⟩ := bind_ok_inv hgo
  have hself1 : self1.congestion = c.congestion ∧ self1.send_cold = c.send_cold ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.cc = c.cc ∧
      self1.state = .Established ∧ self1.has_rx_ack_window = c.has_rx_ack_window ∧
      self1.last_rx_ack_window = c.last_rx_ack_window := by
    split at h1
    · obtain ⟨sk, cm, hrun, -⟩ := TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec
        iR iM eR eM lwE
        ({ c with
            state := conn.State.Established, agreed := { c.agreed with sack := c.agreed.sack },
            send := { c.send with max_window := mw } } : conn.Conn B E) sack sack_len hsacked hlim
      rw [hrun] at h1
      rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← ok_inj h1]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := bind_ok_inv hgo
  have hee : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;> exact (Prod.mk.inj (ok_inj he)).1.symm
  subst hee
  have hs1eta : ({ self1 with agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  obtain ⟨b3, -, hgo⟩ := bind_ok_inv hgo
  obtain ⟨self2, h2, hgo⟩ := bind_ok_inv hgo
  rw [hs1eta] at h2
  have hwf1 : TcpLayerTopInv.CongestionWf self1.congestion self1.cc.cubic := by
    rw [hself1.1, hself1.2.2.2.2.1]; exact hwf
  have hself2 : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion self2.congestion ∧
      (self2.congestion.round_end = c.congestion.round_end ∨
        self2.congestion.round_end = c.send.max) ∧
      self2.send_cold = c.send_cold ∧ self2.send.una = c.send.una ∧
      self2.send.max = c.send.max ∧ self2.state = .Established ∧
      self2.has_rx_ack_window = c.has_rx_ack_window ∧
      self2.last_rx_ack_window = c.last_rx_ack_window := by
    split at h2
    · obtain ⟨hround, hcold, -⟩ := handle_ece_round_cold (by rw [hself1.1]; exact hwf.1) h2
      obtain ⟨cm, tm, cg, ecn', cb, hrun, -, -, -, -, -, -, -, -, -, -, -, -, hframe⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      have hs2 := ok_inj h2
      subst hs2
      rw [hself1.1] at hframe
      rw [hself1.1, hself1.2.2.2.1] at hround
      exact ⟨hframe, hround, hcold.trans hself1.2.1, hself1.2.2.1, hself1.2.2.2.1,
        hself1.2.2.2.2.2.1, hself1.2.2.2.2.2.2.1, hself1.2.2.2.2.2.2.2⟩
    · rw [← ok_inj h2]
      exact ⟨by rw [hself1.1]; exact ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl⟩,
        by rw [hself1.1]; exact Or.inl rfl, hself1.2.1, hself1.2.2.1, hself1.2.2.2.1,
        hself1.2.2.2.2.2.1, hself1.2.2.2.2.2.2.1, hself1.2.2.2.2.2.2.2⟩
  obtain ⟨hframe, hround2, hcold2, huna, hmax, hst2, hhas, hlast⟩ := hself2
  obtain ⟨self3, h3, hgo⟩ := bind_ok_inv hgo
  have hnoadv : ((self2.send.una < c.send.una) && (c.send.una <= self2.send.max)) = false := by
    rw [huna]; simp
  rw [hnoadv] at h3
  simp only [Bool.false_eq_true, ↓reduceIte, TcpLayerTopCloseArriveSpec.arrive_has_spec,
    bind_ok] at h3
  have hst3 : self3.state = .Established := by
    split at h3
    · rw [(TcpLayerArrive.duplicate_frame iR iM eR eM _ _ _ _ h3).2.1]; exact hst2
    · rw [← ok_inj h3]; exact hst2
  -- the rest of the ACK check keeps the cold send state and the congestion state
  have hrest : c2.send_cold = self3.send_cold ∧ c2.congestion = self3.congestion := by
    obtain ⟨self4, h4, hgo⟩ := bind_ok_inv hgo
    have s4 : self4.state = .Established := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        rw [(TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1]; exact hst3
      · rw [← ok_inj h4]; exact hst3
    have e4 : self4.send_cold = self3.send_cold ∧ self4.congestion = self3.congestion := by
      split at h4
      · obtain ⟨_, _, h4⟩ := bind_ok_inv h4
        have := take_window_cold h4
        exact this
      · rw [← ok_inj h4]; exact ⟨rfl, rfl⟩
    obtain ⟨self5, h5, hgo⟩ := bind_ok_inv hgo
    have e5 : self5.send_cold = self4.send_cold ∧ self5.congestion = self4.congestion := by
      split at h5
      · have := zwp_acked_cold h5
        exact this
      · rw [← ok_inj h5]; exact ⟨rfl, rfl⟩
    obtain ⟨b4, -, hgo⟩ := bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := bind_ok_inv hgo
    have e6 : self6.send_cold = self5.send_cold ∧ self6.congestion = self5.congestion ∧
        self6.state = self5.state := by
      split at h6
      · obtain ⟨idl, w, hrun, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl⟩
      · rw [← ok_inj h6]; exact ⟨rfl, rfl, rfl⟩
    have s5 : self5.state = .Established := by
      split at h5
      · rw [(TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1]; exact s4
      · rw [← ok_inj h5]; exact s4
    rw [after_ack_cold hgo (by rw [e6.2.2]; exact s5)]
    exact ⟨e6.1.trans (e5.1.trans e4.1), e6.2.1.trans (e5.2.trans e4.2)⟩
  by_cases hd : ((((c.send.una = self2.send.una) && (seg.text = 0#usize)) &&
      (¬ ((seg.flags &&& arrive.FIN) != 0#u8))) && (self2.send.max > self2.send.una)) = true
  · simp only [hd, ↓reduceIte] at h3
    refine ⟨self2, self3, _, hframe, hround2, hcold2, huna, hmax, hhas, hlast, fun _ => h3,
      fun hA => ?_, hrest.1, hrest.2⟩
    exfalso; apply hA
    have hdv := hd
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hdv
    refine ⟨hdv.1.1.2, ?_, ?_⟩
    · cases hx : ((seg.flags &&& arrive.FIN) != 0#u8)
      · rfl
      · simp [hx] at hd
    · have := hdv.2; rw [hmax, huna] at this; exact this
  · simp only [Bool.eq_false_iff.mpr hd, Bool.false_eq_true, ↓reduceIte] at h3
    have h3e := ok_inj h3
    refine ⟨self2, self3, false, hframe, hround2, hcold2, huna, hmax, hhas, hlast,
      fun hA => ?_, fun _ => h3e.symm, hrest.1, hrest.2⟩
    exfalso; apply hd
    obtain ⟨ht, hf, hfl⟩ := hA
    simp only [Bool.and_eq_true, decide_eq_true_eq, huna, hmax, ht, hf]
    exact ⟨⟨⟨trivial, trivial⟩, by simp⟩, hfl⟩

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
record's new log with `lossSuffix` after the receive. The row facts come from
the translated ACK check (`same_ack_decision`, `same_ack_walk`,
`duplicate_first_cold`) and the receive tail. Two premises remain about the new
loss episode: `hbudget` (the segment budget `init_recovery_budget` sets, half
the flight in SMSS segments, against half the log's outstanding segments) and
`hfresh` (no earlier prefix of the log is in an episode equal to the new one). -/
theorem same_ack_cong_sync_slice_third (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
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
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hfin : x.seg.header.flags.fin = false) (hverd : rxVerd c x.seg = .accept)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hact : x.d.action = .process)
    (hak : x.seg.header.ack = UInt32.ofNat c.send.una.val)
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      DuplicateFirstGuard c sg.window)
    (reduced : Bool)
    (hbudget : c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hfresh : ∀ i ep, i ≤ (entries inc.log).length →
      (lossEpisode inc.agreed ((entries inc.log).take i)).1 = some ep →
      (lossEpisode inc.agreed ((entries inc.log ++ [Entry.received x m]) ++
        [Entry.lossDetected x.t (UInt32.ofNat c.send.una.val)])).1 ≠ some ep) :
    Fld.cong_sync.holds lwB lwE l' nm' c'
      (procInc inc (Entry.received x m ::
        TcpLayerTopDataGeneralGoReact.lossSuffix c c' x.t reduced)) := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hestL : established inc.agreed inc.proto = true := by
    have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
      have hss := hm.snd_sync hft (by have := env.una_le_max; omega)
      rw [hss.2.2.2.1]; exact decide_eq_true hiu
    unfold established; rw [env.peer_syn, hsynA]; rfl
  -- the receive tail after the ACK check
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    go_slice_ack_view_with_retransmit lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  obtain ⟨-, vsend, -, -, vcong, -, vends, -⟩ := view
  obtain ⟨vcold, vagr, vhas, vlast⟩ :=
    go_slice_cold_kept lwB lwE env hm hwf hruns hroom hle hedge
      hseg hrst hsyn hack hgo hrun hest hrfin hfin hverd hbytes
  -- the ACK check's row
  have lifted := TcpLayerTopDataGeneralGoReact.same_ack_lift lwB lwE env hseg hak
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
      (by rw [← hfl']; exact hfin)
  have hfinB : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by simp [hfin0]
  obtain ⟨before, hbu, hbm, -, -, -, hframeB, hiffB, hout⟩ :=
    TcpLayerTopDataGeneralGoReact.same_ack_decision lwB lwE env hest hgo hseg hak
  have hdupT := TcpLayerTopDataGeneralGoReact.same_ack_duplicate_test hseg hfin hbu hbm ht hfl
  obtain ⟨-, -, -, hfirst, -⟩ := hout
  obtain ⟨-, -, -, hlf, hrecovery, hrecover, hmssB, -⟩ := hfirst hdupT (hiffB.mpr hgd)
  obtain ⟨self2, self3, ece, hframe2, hround2, hcold2, huna2, hmax2, hhas2, hlast2, hdupC, -,
    hc2cold, hc2cong⟩ := same_ack_walk lwE env.sacked hlim env.cong hest hgo lifted
  obtain ⟨fmss, frec, frecov, fdup, -, -⟩ := hframe2
  obtain ⟨gh, gl, g1, g2, g3⟩ := hgd
  have hguard2 : TcpLayerTopCloseArriveCcSpec.DupFirstGuard self2.congestion self2.send.una := by
    refine ⟨by rw [frecov]; exact g1, by rw [fdup]; exact g2, by rw [frec, huna2]; exact g3⟩
  obtain ⟨d1, d2, d3, d4, d5, d6⟩ := duplicate_first_cold (by rw [fmss]; exact env.cong.1)
    (by rw [hhas2]; exact gh) (by rw [hlast2]; exact gl) hguard2 (hdupC ⟨ht, hfinB, hfl⟩)
  -- the log
  have hack_una : x.seg.header.ack = (sndState inc.agreed inc.proto).una :=
    hak.trans env.snd_una.symm
  have hun := TcpLayerTopDataGeneralGo.sndState_una_snoc_rx_at_una inc.agreed inc.proto x hack_una
  have hnew : acksNew inc.agreed inc.proto x = false := by
    unfold acksNew; rw [hun, TcpProtoSpec.SendStream.lt32_self]
  have hisdup : isDuplicateAck inc.agreed inc.proto x = true :=
    (same_ack_dup_iff lwB lwE env hm hft hseg hiu hact hack hsyn hfin hak).mpr
      ⟨ht, hfinB, hfl, gh, gl⟩
  have hc'cong : c'.congestion = self3.congestion := vcong.trans hc2cong
  have hc'cold : c'.send_cold = self3.send_cold := vcold.trans hc2cold
  refine same_ack_cong_sync_third env hm hft hestL hiu hact hack hnew hisdup ⟨g1, g2, g3⟩
    (by rw [vsend, una2]) (by rw [vsend, max2]) (by rw [vagr, agr2]) (by rw [vends, ends2])
    (by rw [vcong, hmssB]; exact hframeB.1)
    (by rw [vcong]; exact hrecovery) (by rw [vcong, hrecover, hbm])
    (by rw [hc'cong]; exact d1)
    (by rw [hc'cong, d2]; exact hround2)
    (by rw [vcold, hlf, hbm, hbu])
    (by rw [hc'cold]; exact d3) (by rw [hc'cold, d4, huna2])
    (by rw [hc'cold, d5, hcold2]) (by rw [hc'cold, d6, hcold2])
    (by rw [vhas, has2]) ?_ hbudget hak hfresh
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms same_ack_cong_sync_slice_third

end SliceThird

end TcpLayerTopDataGeneralGoSameAckCong
