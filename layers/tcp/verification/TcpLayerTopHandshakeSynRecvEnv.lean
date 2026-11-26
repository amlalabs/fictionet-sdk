import TcpLayerTopHandshakeSynRecvClassifyEnv
import TcpLayerTopDataGeneralEnvTrace

/-! # The SYN-RECEIVED classifier's facts from the invariant (`TcpLayerTopHandshakeSynRecvEnv`)

`synRecvEnv_of_slot`: a SYN-RECEIVED row in a slot of a host meeting
`RowsInv` and `HostReads`, whose record's last log `inc` it matches, meets
`SynRecvEnv` for that log, with its clock moved forward to any `n` at or past
its own (the row the take hands the classifier), given two facts the
invariant does not carry:

* `hsent`: the <SYN,ACK> was sent (SND.ISS < SND.MAX). Before it goes out the
  log has no SYN of ours, so Timestamps and the window shift are not yet in
  force for the log while the row has them on, and `snd_sync` says nothing.
* `hco`: `CrossingOffers`, the case `RowMatchesInc.agreed_sync` leaves open
  after a simultaneous open, as for an open row
  (`TcpLayerTopDataGeneralEnvTrace`).

Every other field comes from `RowsInv.slot_wf`, `RowMatchesInc`,
`syn_una_iss_sync`, `reopen_saved_sync`, `receive_shift_sync` and the log's
`ValidTraceUntimed` (`HostReads`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataGeneralRx
open TcpLayerTopHandshakeSynRecvClassifyEnv TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopDataTake (OpenRowWf)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopHandshakeSynRecvEnv

variable {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}

private theorem stamps_on_of {row : conn.Conn Bf Rn} (h : rxTsOn row = true) :
    row.agreed.stamps = .On := by
  unfold rxTsOn at h
  cases hs : row.agreed.stamps
  · rw [hs] at h; cases h
  · rfl

/-- A log in SYN-RECEIVED has not sent our FIN. -/
private theorem ourFinSeq_none_of_sr (a : Agreed) (p : List Event) (hph : phase a p = .synReceived) :
    ourFinSeq p = none := by
  have hps := peerSyn_of_sr a p hph
  cases h : ourFinSeq p with
  | none => rfl
  | some f =>
    unfold phase at hph
    rw [hps, h] at hph
    simp at hph

/-- Before the local SYN goes out, the row and history both have an empty
send flight. An arriving ACK within the sent interval cannot advance UNA. -/
theorem unsent_synRecv_of_slot
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hunsent : ¬ row.send.iss.val < row.send.max.val) :
    ourSyns inc.proto = [] ∧ row.send.una = row.send.iss ∧
      row.send.next.val = row.send.max.val ∧
      ∀ ack : U64, ack.val ≤ row.send.max.val → ack.val ≤ row.send.una.val := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := hRows.slot_wf i row hslot
  obtain ⟨_, hi, hu, hn, _⟩ := bounds hft
  have hmax : row.send.max.val = row.send.iss.val := by omega
  have huna := (hRows.syn_una_iss_sync i row hslot hft).1 (Or.inr hsr)
  exact ⟨hm.unsent_syn_no_syns hft hmax, huna, by omega, fun ack hAck => by omega⟩

/-- The selected row still has no advancing ACK branch after the take
moves its clock to the receive time. -/
theorem before_synAck_spec_of_slot
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hunsent : ¬ row.send.iss.val < row.send.max.val)
    (n : U64) (sg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) :
    let current := { row with now := n }
    let out := arrive.Conn.arrive_ack_with
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      current sg sack sackLen
    out = ok (.Drop, { current with ack_owed := true }) ∨
      out = ok (.Reset (.Reset sg.ack), current) := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, bounds⟩ := hRows.slot_wf i row hslot
  obtain ⟨_, _, hsendNext, hsendMax, hsendLimit, _, _, _, hshift, _, _, _, hrecvEdge, _, _,
    hrecvLimit, _⟩ := bounds hft
  have hlimit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  have hu : row.send.una.val < 2 ^ 62 := by omega
  have hr : row.recv.next.val < 2 ^ 62 := by omega
  have noAdvance := (unsent_synRecv_of_slot hRows hslot hsr hm hunsent).2.2.2
  exact TcpLayerTopHandshakeSynRecvClassifyAck.arrive_ack_with_before_synAck_spec
    _ _ _ _ { row with now := n } sg sack sackLen hsr hu hr hshift
    (noAdvance row.send.max (Nat.le_refl _))

theorem synRecvEnv_of_slot
    (hRows : RowsInv mem laws config key s cs l)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hslot : SlotSome mem s i row)
    (hsr : row.state = .SynReceived)
    (hlast : (cs (slotRecordId i row)).getLast? = some inc)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId i row) row inc)
    (hsent : row.send.iss.val < row.send.max.val)
    (hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row inc.agreed inc.proto)
    (n : U64) (hn : row.now.val ≤ n.val) :
    ∃ rs, SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := n } inc.agreed inc.proto rs := by
  have hft : HasFourTuple row.state := by rw [hsr]; trivial
  have hnss : row.state ≠ .SynSent := by rw [hsr]; intro h; cases h
  have hwf := hRows.slot_wf i row hslot
  obtain ⟨hrx_wf, htx_wf, -, -, -, -, hsack, hearly, -, hchal, -, -, -, -, -, hY⟩ := hwf
  obtain ⟨hiss_lo, hiss_una, huna_nxt, hnxt_max, hmax_lim, hflight, hwin, hmaxw, hsh, hrsh,
    hirs_lo, hirs_nxt, hnxt_edge, hW_le, hW_sh, hedge_lim, hrtt_v, hrtt_b, -, -, -, -, -, -, htxc,
    hcong, -⟩ := hY hft
  have hcold := hRows.cold_mask_sound i row hslot
  have hph : phase inc.agreed inc.proto = .synReceived := by
    rw [hm.phase_eq]; unfold rowPhase; rw [hsr]
  have hps := peerSyn_of_sr _ _ hph
  have htw : timeWait inc.agreed inc.proto = false := by
    rw [(hm.state_sync hft).1, hsr]
  obtain ⟨rs, hrs, hrs_nxt, -, -, -, -, hrem, -⟩ := hm.rcv_sync hft hnss
  obtain ⟨hs_iss, hs_una, hs_nxt, -, hs_mw, -⟩ := hm.snd_sync hft hsent
  obtain ⟨-, hag_rcv, -, hag_ts, hpaws, hag_set⟩ := hm.agreed_sync hft hnss
  -- The log's trace: valid, our SYN in it, the handshake seen.
  obtain ⟨net0, -, -, het0⟩ :=
    (hR.1 (slotRecordId i row) hm.in_names).2.2.2.2.2.2.2.2 inc (List.mem_of_getLast? hlast)
  have hvu : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net0 0
      inc.agreed inc.proto := het0.2.2.2.2.1
  have hsyns : ourSyns inc.proto ≠ [] := by
    intro hnil
    have := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
    rw [hs_iss] at this; cases this
  have hhs : handshakeSeen inc.proto = true := by
    unfold handshakeSeen
    rw [hps]
    cases h : ourSyns inc.proto with
    | nil => exact absurd h hsyns
    | cons _ _ => rfl
  have hAg := TcpLayerTopDataGeneralEnvTraceSyn.agreedOk_of_valid hvu
    (by intro h; rw [h] at hps; simp [peerSyn, rxs] at hps)
  obtain ⟨hws, hts⟩ := hAg.2 hhs
  have hopen : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = false →
      established inc.agreed inc.proto = false := by
    intro hcs hset
    cases he : established inc.agreed inc.proto
    · rfl
    · have := hag_set he hcs; rw [hset] at this; cases this
  -- Timestamps in force (as `ts_now_rcv_shift_of_slot_of_crossingOffers`).
  have hts_now : tsOkNow inc.agreed inc.proto = rxTsOn row := by
    have hon : rxTsOn row = inc.agreed.tsOk := by unfold rxTsOn; exact hag_ts.symm
    rw [hon]
    unfold tsOkNow
    rw [hhs, Bool.true_and]
    cases htk : inc.agreed.tsOk
    · simp
    · simp only [Bool.true_and]
      cases hcs : crossingSyns inc.proto
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hts
        rcases hts with ⟨hf, -⟩ | ⟨-, hth, hou⟩
        · rw [htk] at hf; cases hf
        · rw [hth, hou]; rfl
      · simp only [hcs, ↓reduceIte] at hts
        cases hb : ((peerSyns inc.proto).any (fun o => !o.tsValues.isEmpty) &&
            (ourSyns inc.proto).any (fun o => !o.tsValues.isEmpty))
        · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hts
          cases hset : crossingOptionsSettled inc.proto
          · have hst_on : row.agreed.stamps = .On := by
              cases hs : row.agreed.stamps with
              | On => rfl
              | Off => rw [hs, htk] at hag_ts; cases hag_ts
            obtain ⟨h1, h2⟩ := (hco (hopen hcs hset) hcs hset).2 hst_on
            rw [h1, h2] at hb; cases hb
          · simp only [hset, ↓reduceIte] at hts; rw [htk] at hts; cases hts
        · rfl
  -- The receive shift in force.
  have hrcv_sh : rcvShiftNow inc.agreed inc.proto = row.agreed.receive_shift.val := by
    unfold rcvShiftNow
    rw [hhs, Bool.true_and]
    by_cases hw : windowScaleSeen inc.proto = true
    · simp only [hw, ↓reduceIte]; exact hag_rcv
    · simp only [hw, Bool.false_eq_true, ↓reduceIte]
      cases hcs : crossingSyns inc.proto
      · simp only [hcs, Bool.false_eq_true, ↓reduceIte] at hws
        rcases hws with ⟨⟨h0, -⟩, -⟩ | ⟨-, ⟨ps, hps', sc, hsc, -⟩, hours⟩
        · rw [← hag_rcv, h0]
        · exfalso
          apply hw
          unfold windowScaleSeen
          rw [Bool.and_eq_true]
          exact ⟨hours, List.any_eq_true.mpr ⟨ps, hps', by cases h : ps.wsValues <;> simp_all⟩⟩
      · simp only [hcs, hw, Bool.false_eq_true, ↓reduceIte] at hws
        cases hset : crossingOptionsSettled inc.proto
        · have hours := (hco (hopen hcs hset) hcs hset).1
          have hpeer : ¬ (peerSyns inc.proto).any (fun s => !s.wsValues.isEmpty) = true := by
            intro hpeer; apply hw; unfold windowScaleSeen; rw [hours, hpeer]; rfl
          have hoff : row.agreed.scaling = .Off := by
            cases hsc : row.agreed.scaling with
            | On => exact absurd ((hm.agreed_scaling_sync hft hnss).mp hsc) hpeer
            | Off => rfl
          have h := hRows.receive_shift_sync i row hslot hft
          rw [hoff, hsr] at h
          exact h.symm
        · simp only [hset, ↓reduceIte] at hws; rw [← hag_rcv, hws.1]
  -- SYN-RECEIVED: SND.UNA is ISS, no FIN sent.
  have huna : row.send.una = row.send.iss := (hRows.syn_una_iss_sync i row hslot hft).1 (Or.inr hsr)
  have hfin : row.send.fin = .None ∨ row.send.fin = .Queued := by
    cases hf : row.send.fin with
    | None => exact Or.inl rfl
    | Queued => exact Or.inr rfl
    | Sent at' =>
      have h1 := (hm.fin_sent_iff hft).1 at' hf
      rw [ourFinSeq_none_of_sr _ _ hph] at h1
      cases h1
  have hne_cl : row.state ≠ .Closed := by rw [hsr]; intro h; cases h
  refine ⟨rs, ?_⟩
  exact
    { state := hsr
      open_wf :=
        { open_state := trivial
          wf_tx := htx_wf
          wf_rx := hrx_wf
          sack_inv := hsack
          sack_sync := by
            have h := TcpLayerTopDataTake.sackColdSync_of_coldMaskSound hcold
            exact h
          early_inv := hearly
          send_cycle := hiss_lo
          send_iss_una := hiss_una
          send_una_nxt := huna_nxt
          send_nxt_max := hnxt_max
          send_max_lim := hmax_lim
          send_span := hflight
          send_win := hwin
          send_max_win := hmaxw
          send_shift := hsh
          recv_shift := hrsh
          recv_cycle := hirs_lo
          recv_irs_nxt := hirs_nxt
          recv_nxt_edge := hnxt_edge
          recv_win := hW_le
          recv_nxt_lim := by
            show row.recv.next.val < seq.LIMIT.val
            have : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
            omega
          rtt_cfg := hrtt_v
          rtt_b := hrtt_b
          cong_wf := hcong
          tx_cache := htxc }
      cold := hcold
      challenge_le := hchal
      una_iss := huna
      fin := hfin
      reopen_saved := fun hftw =>
        (hRows.reopen_saved_sync i row inc ⟨hslot, hne_cl, hlast, hm⟩ hftw).2.1
      phase := hph
      time_wait := htw
      passive := hm.syn_recv_passive hsr
      paws := hpaws
      ts_now := hts_now
      ts_some := fun hon => (hm.ts_sync hft (stamps_on_of hon)).1 hnss
      ts_sync := by
        intro hon tc htc
        obtain ⟨h1, h2, h3, h4, -, -⟩ := (hm.ts_sync hft (stamps_on_of hon)).2.2.2.2.2.2 tc htc
        refine ⟨h1, h2, h3, fun hv => ?_⟩
        have := h4 hv
        show tsIdleLimitMs < n.val - row.recv_cold.ts_recent_at.val
        omega
      lr_le := fun tc htc =>
        (TcpLayerTopDataProcRecvOk.tsState_lastRecord_le_lastSegment _ _ hvu.2.2.2.2.2.2.1 tc htc).1
      rcv := hrs
      rcv_next := hrs_nxt
      in_window := fun sg =>
        TcpLayerTopDataProcRecvOk.inWindowOk_of_remainingWindow_le _ sg hrem
      windows := hrem
      eff_wnd := by
        intro x hxn hxw
        have hxn' : x.d.rcvNxt = rxRcvNxt row := hxn
        have hxw' : x.d.rcvWnd = rxRcvWnd row := hxw
        show effectiveRcvWnd inc.agreed inc.proto x = rxRcvWnd row
        rw [← hxw']
        apply TcpLayerTopDataProcRecvOk.effectiveRcvWnd_eq_of_remainingWindow_le
        rw [hxn', hxw']
        exact hrem
      wnd_bound := by
        show rxRcvWnd row < 65536 * 2 ^ rcvShiftNow inc.agreed inc.proto
        rw [hrcv_sh]
        unfold rxRcvWnd
        have : 65535 * 2 ^ row.agreed.receive_shift.val < 65536 * 2 ^ row.agreed.receive_shift.val :=
          Nat.mul_lt_mul_of_pos_right (by decide) (Nat.two_pow_pos _)
        omega
      snd_una := hs_una
      snd_nxt := hs_nxt
      snd_max_wnd := hs_mw }

#print axioms synRecvEnv_of_slot

end TcpLayerTopHandshakeSynRecvEnv
