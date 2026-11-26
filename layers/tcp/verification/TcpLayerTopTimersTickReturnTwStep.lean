import TcpLayerTopTimersTickReturnListenStep
import TcpLayerTopTimersTickReturnTwSlot
import TcpLayerTopHandshakeConnRstRows
import TcpLayerTopHandshakeStatusSet
import TcpLayerTopHandshakeSynRecvEndNextCases

/-! # Phase 4 (`TcpLayerTopTimersTickReturnTwStep`): an R2 return to TIME-WAIT keeps `TcpTopRel`

RFC 9293 section 3.6.1 (MAY-2) and RFC 6191: a SYN-RECEIVED row reopened from TIME-WAIT whose
SYN,ACK went unacknowledged until R2 goes back to the TIME-WAIT it was reopened from.
`Conn::tick` takes the R1 marks and `restore_time_wait` puts the saved TIME-WAIT connection
back in the row (`twOf`). The record's log ends with the R1 negative advice, the R1 report when
fresh, the expiry and the deletion `toListenTimeout`; its next log resumes the TIME-WAIT log
`prev` without the SYN that reopened it (`resumedNext prev inc`).

`tw_record`: the record's last two logs (the TIME-WAIT log `prev` and the reopened log `inc`),
and the log the return ends (`Inc.Ok`, `ClosedIncOk` after the tick, `IncFacts`).

`return_tw_keep_step`: the host with the TIME-WAIT row written back and the report and advice
flags raised keeps `TcpTopRel` with the log grown by the return's events (Frame D,
`TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate`), all at the host clock and all the
host's own.

The named premise `hsyn_pa` is shared with `TcpLayerTopTimersTickReturnListenStep`.
The TIME-WAIT log's path MTU bounds come from the same saved predecessor in
`reopen_saved_sync`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersTickSlot
open TcpLayerTopTimersTickFrame
open TcpLayerTopTimersTickLogParts
open TcpLayerTopTimersTickTake
open TcpLayerTopTimersTickHost
open TcpLayerTopTimersTickCalmIdle (IdleKept IdleNoClose)
open TcpLayerTopTimersTickCloseLog (closeEv closeEvs_frame)
open TcpLayerTopTimersTickReads (extendMany)
open TcpLayerTopTimersTickReturnRun
open TcpLayerTopTimersTickReturnRows (r1Reports r1Fresh idleKept_eq)
open TcpLayerTopTimersTickReturnReads (endInc endInc_eq csEnd closedTL)
open TcpLayerTopTimersTickReturnEnded (retEntries retAll retAll_close retEntries_quiet
  retEntries_time proj_retEntries proto_endInc)
open TcpLayerTopTimersTickReturnListenStep (retEvs)
open TcpLayerTopTimersTickReturnTwSlot (twOf)
open TcpLayerTopHandshakeSynRecvResumed (resumedNext)
open TcpLayerTopHandshakeSynRecvEndNextResumed (SavedTw)

set_option autoImplicit false

namespace TcpLayerTopTimersTickReturnTwStep

section

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The record of a reopened SYN-RECEIVED row at its R2 return.** Its last two logs: the
TIME-WAIT log `prev` and the reopened log `inc`, the saved TIME-WAIT state against `prev`, and
the log the return ends (`Inc.Ok`, `ClosedIncOk` after the tick, `IncFacts`), whichever reports
the R1 marks raise. -/
theorem tw_record {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {clk : U64} {ro ao : Bool} {at_ : Usize} {row : conn.Conn Bf Rn} {now : U64}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hold : SlotInv laws config key cs l clk ro ao at_ row)
    (hclk : clk = now)
    (hlat : (tcpHostForm config.receive_bytes key).latest l = now.val)
    (hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ now.val)
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hrt : row.timers.retransmit.val ≤ now.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    ∃ pre prev inc net y my,
      cs (slotRecordId at_ row) = pre ++ [prev, inc] ∧
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc ∧
      network inc.pair = some net ∧
      EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
        inc.agreed (entries inc.log) inc.start.isReopened ∧
      inc.start = .reopened ∧
      SavedTw laws config key row inc prev ∧
      prev.log.getLast? = some (.entry (.received y my)) ∧
      phase inc.agreed inc.proto ≠ .start ∧
      ∀ fresh,
        (endInc inc (retEntries now.val fresh) now.val).Ok (tcpLocalConfigOf config.receive_bytes)
          key 0 tcpEndpointConfig ∧
        ClosedIncOk config key (l ++ retEvs at_ row now fresh) (slotRecordId at_ row)
          (endInc inc (retEntries now.val fresh) now.val) ∧
        TcpLayerTopTimersTickFrameRe.IncFacts (endInc inc (retEntries now.val fresh) now.val) := by
  set nm := slotRecordId at_ row with hnm_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hle : row.now.val ≤ now.val := by rw [← hclk]; exact hold.row_now_le
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, a12, a13, _, _, hF⟩ := hold.slot_wf
  obtain ⟨_, _, _, _, _, b6, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b22, _, _, _, _, _,
    _, b29, inc, hlast, hm, _⟩ := hF hft
  obtain ⟨_, _, hreop, pre, prev, hcs, hsv⟩ := hold.reopen_saved_sync inc
    ⟨(by rw [hst]; exact fun h0 => by cases h0), hlast, hm⟩ hftw
  have hcs' : cs nm = (pre ++ [prev]) ++ [inc] := by rw [hcs]; simp
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hmem : inc ∈ cs nm := by rw [hcs']; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨net, hnet, _, htr0⟩ := (hR.1 nm hnm).2.2.2.2.2.2.2.2 inc hmem
  have htimes := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm inc hmem
  -- the TIME-WAIT log ended with the SYN that reopened it
  have hlk : Linked none ((pre ++ [prev, inc]).map Inc.toConn) := by
    have := (hR.1 nm hnm).2.1
    rw [hcs] at this
    exact this
  have hfol := TcpLayerTopHandshakeSynRecvEndNextRestoreSlot.linked_last_follows none pre prev inc
    hlk
  obtain ⟨y, _, my, hlastp, _⟩ : ∃ y z my, prev.log.getLast? = some (.entry (.received y my)) ∧
      inc.carried = [.entry (.received z my)] := by
    have h3 := hfol.2.2
    rw [show inc.toConn.start = .reopened from hreop] at h3
    exact h3
  have huna_iss : row.send.una = row.send.iss := (hold.syn_una_iss_sync hft).1 (Or.inr hst)
  have hph : phase inc.agreed inc.proto ≠ .start := by
    rw [hm.phase_eq]; simp [rowPhase, hst]
  have hntw : row.state ≠ conn.State.TimeWait := by rw [hst]; exact fun h0 => by cases h0
  have o1 := TcpLayerTopTimersTickReturnRfc.no_pa_of_syn_pa hm hft hntw hsyn_pa
  have o4 := TcpLayerTopTimersTickReturnRfc.ece_ok_of_retransmit_due now hm hft hntw hrt
  obtain ⟨hl1, hl2, hl3⟩ := hold.retrans_limits_wf
  have hut_false := TcpLayerTopTimersTickReturnRfc.hut_false_of_idleNoClose now hm hst huna_iss
    (Nat.le_of_lt hmax) b6 a12 a13 (fun hon => (hold.idle_deadlines_exact.2.2.2 hon).2) hno
  refine ⟨pre, prev, inc, net, y, my, hcs, hm, hnet, htr0, hreop, hsv, hlastp, hph,
    fun fresh => ?_⟩
  obtain ⟨htr', hno', hret', hact'⟩ := TcpLayerTopTimersTickReturnRfc.return_entries_rfc now fresh
    hm hst ((hm.syn_recv_passive hst).2 (Or.inr hftw)) huna_iss hmax b6
    (Nat.le_trans b22 hle) (b29.imp id (fun h0 => Nat.le_trans h0 hle)) hl1 hl2 hl3 o1
    hut_false o4 hr2 htr0 htimes
  exact TcpLayerTopTimersTickReturnEnded.ended_record (config := config)
    (p := endsToPair row.ends) hR hnm hcs' (hRows.reopen_no_syn_data _ hnm)
    (hRows.listen_start_clean _ hnm) (hRows.all_syns_ws _ hnm inc hmem) hm.not_ended hlat hhost_t
    (retAll_close now.val fresh) (proj_retEntries now.val fresh) hnet htr' hno' hret' hact'
    (fun h0 => by
      rw [endInc_eq, TcpLayerTopTimersTickShared.nextStart_toListenTimeout_reopened
        (c := extendMany inc ((retEntries now.val fresh).map Ev.entry)) hreop] at h0
      cases h0)

/-- **An R2 return to the saved TIME-WAIT.** -/
theorem return_tw_keep_step_onTime {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cm : U8} {tws : conn.TimeWaitSaved} {mask : U8}
    {w : U64}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hw : w.val = rowI.reopen.saved.time_wait_at.val)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold : ColdMaskSound (twOf rowI cm tws mask w))
    (hrt : row.timers.retransmit.val ≤ now.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    (TcpTopRel mem laws config key
        (raiseFlags (twOf rowI cm tws mask w)
          { s with rows := back (some (twOf rowI cm tws mask w)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (twOf rowI cm tws mask w) { s with rows := back (some (twOf rowI cm tws mask w)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (twOf rowI cm tws mask w) { s with rows := back (some (twOf rowI cm tws mask w)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧ DueInv mem laws (raiseFlags (twOf rowI cm tws mask w) { s with rows := back (some (twOf rowI cm tws mask w)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n) ∧
    OnTime (tcpHostForm config.receive_bytes key) l
      (retEvs at_ row now (r1Fresh rowI)) now.val now.val := by
  obtain ⟨kao, kaf, ka, ut, it, wt, rfl⟩ := idleKept_eq hk
  set nm := slotRecordId at_ row with hnm_def
  set p := endsToPair row.ends with hp_def
  set t := now.val with ht_def
  set rI : conn.Conn Bf Rn := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn) with
    keep_alive_owed := kao, keep_alive_from := kaf,
    timers := { ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true } :
      conn.Conn Bf Rn).timers with idle := it, wake := wt },
    keep_alive_at := ka, user_timeout_at := ut } with hrI_def
  set fresh := r1Fresh rI with hfresh_def
  have hft : HasFourTuple row.state := by rw [hst]; trivial
  have hci := hRel.clock_inv
  have hlat : (tcpHostForm config.receive_bytes key).latest l = t := by rw [← hci.clock_eq, hnow]
  have hhost_t : ∀ e ∈ toHostLog l, ∀ ta, e.time = some ta → ta ≤ t := by
    rw [ht_def, ← hnow]; exact hci.host_time_le
  have hle : row.now.val ≤ now.val := by rw [← hnow]; exact hci.row_now_le at_ row hslot
  have hup := slotUpdate_raise (laws := laws) (row1 := twOf rI cm tws mask w) hmut
  have hE := retAll_close t fresh
  obtain ⟨hhost, hxopen, hxtime, hsilent, htime, howed⟩ :=
    closeEvs_frame (nm := nm) (p := p) hE
  -- the queued reports (`restore_time_wait` changes only the reports switch)
  obtain ⟨prs0, _, _, hp2, _⟩ := hRel.host_queue.pending_reports_match
  have hrpr : ∀ x, x ∈ rowPendingReports (twOf rI cm tws mask w) ↔
      x ∈ rowPendingReports rI ∨ (r1Fresh rI = true ∧ x = .excessiveRetransmission) :=
    TcpLayerTopTimersTickReturnEvents.rowPendingReports_r1 (A := rI)
      (B := { rI with
        retrans := { rI.retrans with r1_advised := true, negative_advice_owed := true },
        reports := r1Reports rI, cold_mask := cm }) rfl
  have hpend : (twOf rI cm tws mask w).reports.pending = true ↔
      rowPendingReports (twOf rI cm tws mask w) ≠ [] :=
    TcpLayerTopTimersTickReturnEvents.pending_r1 (A := rI)
      (B := { rI with
        retrans := { rI.retrans with r1_advised := true, negative_advice_owed := true },
        reports := r1Reports rI, cold_mask := cm }) rfl (hp2 at_ row hslot)
  have hold := slotInv_of_invs hRel.clock_inv hRel.host_queue hRows hnb hdueBefore hslot
  obtain ⟨pre, prev, inc, net, y, my, hcs, hm, hnet, htr0, hreop, hsv, hlastp, hph, hend⟩ :=
    tw_record hR hRows hold hnow hlat hhost_t hst hftw hmax hr2 hno hrt hsyn_pa
  obtain ⟨hokE, hclE, hfE⟩ := hend fresh
  have hnm : nm ∈ names (toHostLog l) := hm.in_names
  have hcs' : cs nm = (pre ++ [prev]) ++ [inc] := by rw [hcs]; simp
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hF⟩ := hold.slot_wf
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, b21, _⟩ := hF hft
  have hsv' := hsv
  unfold SavedTw at hsv'
  dsimp only at hsv'
  obtain ⟨s1, _, s3, _, _, _, _, _, _, s10, _, _, _, s14, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hphase, _,
    _, _, _, _, _, _, _, hsyns, savedPath⟩ := hsv'
  obtain ⟨netP, hnetP, hetu⟩ := s10
  have hnet_inc : network inc.pair = some netP := by rw [← s1]; exact hnetP
  have hJ : proj (entries prev.log.dropLast) = prev.proto.dropLast :=
    TcpLayerTopHandshakeSynRecvResumed.proj_entries_dropLast_rx prev.log y my hlastp
  -- the resumed TIME-WAIT log
  have hnot_end_new : ended (resumedNext prev inc).proto = false :=
    TcpLayerTopHandshakeSynRecvResumed.resumedNext_not_ended prev inc y my hlastp s3
  have hokN := TcpLayerTopHandshakeSynRecvResumed.incOk_resumedNext
    (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig netP prev inc hnet_inc hetu
  have hfN : TcpLayerTopTimersTickFrameRe.IncFacts (resumedNext prev inc) := by
    refine ⟨fun z mz hcar => ?_, fun hns => absurd hns
      (TcpLayerTopHandshakeConnRstRows.nextStart_ne_listen _ hnot_end_new), fun hc => ?_⟩
    · exfalso
      have h14 := s14
      have hc : entries prev.log.dropLast = [.received z mz] := by
        have : (resumedNext prev inc).carried = prev.log.dropLast := rfl
        rw [← this, hcar]; rfl
      rw [hc] at h14
      simp [Entry.closeCall] at h14
    · rw [TcpLayerTopHandshakeSynRecvResumed.resumedNext_proto prev inc y my hlastp] at hc ⊢
      exact hsyns hc
  have hro0 : IncReopens (tcpLocalConfigOf config.receive_bytes) key 0 (pre ++ [prev, inc]) := by
    have h0 := (hR.1 nm hnm).2.2.2.1
    rw [hcs] at h0; exact h0
  have hv' : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 inc.agreed
      (inc.proto ++ [.closed t .toListenTimeout]) := by
    obtain ⟨net1, hnet1, _, htr1⟩ := hokE
    have hnet1' : network inc.pair = some net1 := hnet1
    rw [hnet_inc] at hnet1'
    obtain rfl := Option.some.inj hnet1'
    have h0 : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 inc.agreed
        (endInc inc (retEntries t fresh) t).proto := htr1.2.2.2.2.1
    rwa [proto_endInc inc t (proj_retEntries t fresh)] at h0
  have hvold : ValidTraceUntimed (tcpLocalConfigOf config.receive_bytes) key netP 0 prev.agreed
      prev.proto.dropLast := by
    have h0 := hetu.2.2.2.2.1
    rwa [hJ] at h0
  have hre := TcpLayerTopTimersTickReturnTwLog.tw_reopens (config := config) (t := t)
    (fresh := fresh) netP hro0 hreop (hm.syn_recv_not_resumed hst) hnetP hv' hvold
  have hfolN : Follows (((pre ++ [prev]).getLast?).map Inc.toConn)
      (endInc inc (retEntries t fresh) t).toConn (resumedNext prev inc).toConn := by
    rw [List.getLast?_concat]
    exact TcpLayerTopTimersTickReturnTwLog.follows_resumedNext_tick prev inc t fresh hreop
  -- the resumed log listens nowhere and holds the same TCB
  have hnl : ∀ w0 ∈ (stateOf ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t,
      resumedNext prev inc])
      (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).listening, ¬ otherListenerAt cs (toHostLog l) nm w0 := by
    intro w0 hw0
    exfalso
    unfold stateOf at hw0
    rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hw0
    simp [resumedNext, hJ, s3, hphase] at hw0
  have hne' : ended (proj (entries (inc.carried ++ inc.own))) = false := hm.not_ended
  have hph' : (phase inc.agreed (proj (entries (inc.carried ++ inc.own))) == .start) = false := by
    have h0 : phase inc.agreed (proj (entries (inc.carried ++ inc.own))) ≠ .start := hph
    simpa using h0
  have htcb : ∀ q, q ∈ (stateOf ((pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t,
      resumedNext prev inc])
      (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length + (retEntries t fresh).length + 1)
      (awaitsAt nm (toHostLog l))).tcbs →
      q ∈ (stateOf ((pre ++ [prev]) ++ [inc])
        (TcpLayerTopRecoverable.total (pre ++ [prev]) + inc.own.length)
        (awaitsAt nm (toHostLog l))).tcbs := by
    intro q hq
    have hq' : q = inc.pair := by
      unfold stateOf at hq
      rw [TcpLayerTopTimersTickReturnReads.current_endInc_new] at hq
      simpa [resumedNext, hJ, s3, hphase] using hq
    unfold stateOf
    rw [TcpLayerTopRecoverable.current_last]
    simp [hne', hph', hq']
  have hR' := TcpLayerTopTimersTickReturnReads.hostReads_append_reincarnate
    (c_new := resumedNext prev inc) hR hnm hcs'
    (hm.pair_eq hft) (retEntries t fresh) hhost_t (retEntries_time t fresh)
    (retEntries_quiet t fresh) rfl rfl hnot_end_new hfolN (fun h0 => by cases h0)
    (fun h0 => by cases h0) hnl htcb hokE hokN hre
  -- the TIME-WAIT row matches the resumed log
  have hmI := TcpLayerTopTimersTickCalmIdle.rmi_idle_kept
    (TcpLayerTopTimersTickRfc.rmi_owes_true (TcpLayerTopTimersTickRfc.rmi_now_bump hm hle))
    (Nat.le_refl _) (fun _ => Nat.le_trans b21 hle) hk
  have hI : SlotInv laws config key cs l s.clock s.reports_owed s.advice_owed at_ rI :=
    TcpLayerTopTimersTickCalmIdle.slotInv_idle_kept
      (TcpLayerTopTimersTickCalmIdle.slotInv_owes_true
        (TcpLayerTopTimersTickNow.slotInv_now_bump hold hle (by show now.val ≤ s.clock.val; rw [hnow]))
        hft) hft rfl hk
  have hsvI : SavedTw laws config key rI inc prev :=
    TcpLayerTopTimersTickSlot.reopenBody_now_mono (config := config) (key := key) (inc := inc)
      (prev := prev) (sv := row.reopen.saved) (prevMax := row.reopen.prev_max) (ends := row.ends)
      (storLen := ((bufLaw laws).view row.recv.buffer.storage).length) (n' := now.val) hsv hle
  have hprev_mem : prev ∈ cs nm := by rw [hcs]; simp
  have hpt := TcpLayerTopRecoverable.entries_time_le_of_hostReads hR hhost_t hnm prev hprev_mem
  have hrx_t : ∀ r ∈ rxs prev.proto.dropLast, r.t ≤ rI.now.val := by
    intro r hr
    have hev := TcpLayerTopHandshakeStatusSet.mem_rxs_event hr
    obtain ⟨e0, he0, he0t⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries prev.log) _
      (List.dropLast_subset _ hev)
    have h0 := hpt e0 he0
    change e0.time = r.t at he0t
    show r.t ≤ t
    omega
  have hka_t : ∀ t0, lastKeepAliveTime prev.agreed prev.proto.dropLast = some t0 →
      t0 ≤ rI.now.val := by
    intro t0 ht0
    obtain ⟨x0, hx0, hxt⟩ := TcpLayerTopHandshakeStatusSet.lastKeepAliveTime_mem ht0
    obtain ⟨e0, he0, he0t⟩ := TcpLayerTopHandshakeStatusSet.mem_proj_time (entries prev.log) _
      (List.dropLast_subset _ hx0)
    have h0 := hpt e0 he0
    change e0.time = x0.t at he0t
    show t0 ≤ t
    omega
  have hnames' : nm ∈ names (toHostLog (l ++ retEvs at_ row now fresh)) := by
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append]
    exact List.mem_append_left _ hnm
  have hr1 : rI.retrans.r1_ms.val = 3000 := by
    show row.retrans.r1_ms.val = 3000
    rw [hold.retrans_limits_wf.1]; rfl
  have hm' := TcpLayerTopTimersTickReturnTwSlot.restored_match
    (l' := l ++ retEvs at_ row now fresh) cm tws mask w hsvI hmI hst hr1 y my hlastp hnames'
    savedPath hrx_t hka_t
  have hlastN : (csEnd cs nm (pre ++ [prev]) (endInc inc (retEntries t fresh) t)
      [resumedNext prev inc] nm).getLast? = some (resumedNext prev inc) := by
    simp [csEnd]
  let endedRecord := endInc inc (retEntries t fresh) t
  let records := csEnd cs nm (pre ++ [prev]) endedRecord [resumedNext prev inc]
  let suffix := retEvs at_ row now fresh
  have framed := (TcpLayerTopTimersTickFrameRe.rel_of_slot_reincarnate_with_records
    (cs' := records) (ie := endedRecord) (cn := resumedNext prev inc) hRel hR hRows hnb hdueBefore hslot hup raiseFlags_ro
    raiseFlags_ao rfl rfl rfl rfl hst (Or.inr (Or.inl rfl)) (fun h0 => by cases h0)
    (fun _ hb => by
      have hb' : (mask.val &&& conn.COLD_DEFERRED.val) ≠ 0 := hb
      rw [hmask] at hb'
      exact hb')
    hhost (TcpLayerTopTimersTickCloseLog.closeEvs_no_wire_close_of_close
      (TcpLayerTopTimersTickReturnEnded.retAll_close now.val fresh))
    hxopen (by rw [hnow]; exact hxtime) hsilent (by rw [hnow]; exact htime) howed
    (TcpLayerTopTimersTickReturnEvents.retEvs_prs hrpr) hpend (by
    refine ⟨?_, fun n hn => by
      change (if n = nm then _ else cs n) = cs n
      exact ite_eq_right hn, ?_, hfE, hfN, ?_, hclE,
      fun _ => hm', fun h0 => by cases h0⟩
    · rw [toHostLog_append, hhost]; exact hR'
    · intro c hc
      have hc' : c ∈ (pre ++ [prev]) ++ [endInc inc (retEntries t fresh) t, resumedNext prev inc] := by
        simpa [records, endedRecord, csEnd, hnm_def] using hc
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hc'
      rcases hc' with hc | rfl | rfl
      · left; rw [hcs', List.dropLast_concat]; simpa using hc
      · right; left; rfl
      · right; right; rfl
    · have pending : rI.reopen.from_tw = true := by
        have reopen := (TcpLayerTopTimersTickRtoShape.idleKept_more hk).2.2.2.2.2.2.2.2.1
        rw [reopen]
        exact hftw
      exact TcpLayerTopTimersTickReturnTwSlot.slotInv_restored hI hst pending hsvI y my hlastp hw hmask
        hcold (by show now.val ≤ s.clock.val; rw [hnow])
        (fun h0 => by simp only [raiseFlags, Bool.or_eq_false_iff] at h0; exact h0.1)
        (fun h0 => by simp [raiseFlags, twOf, TcpLayerTopHandshakeSynRecvEndNextResumed.restoredRow] at h0)
        hlastN hm'
  ))
  have postReads := framed.2.1
  have postRows := framed.2.2.1
  have otherRecords := framed.2.2.2.2.2
  have namesKept : ∀ n, n ∈ names (toHostLog (l ++ suffix)) → n ∈ names (toHostLog l) := by
    intro n named
    rw [toHostLog_append, hhost, TcpLayerTopRecoverable.names_append, List.mem_append] at named
    rcases named with old | added
    · exact old
    · obtain rfl := TcpLayerTopTimersTickFrameLog.names_conns added
      exact hm.in_names
  have temporal : OnTime (tcpHostForm config.receive_bytes key) l suffix t t := by
    intro recoverable
    have clockBound : s.clock.val ≤ t := by rw [hnow]
    obtain ⟨oldDeadlines, _, oldFresh⟩ :=
      TcpLayerTopRecoverable.ackDeadlines_and_live_of_rel_recoverable
        hRel.clock_inv hR hRows clockBound recoverable
    have oldMember : inc ∈ cs nm := by rw [hcs]; simp
    have oldActive : ActiveRowInc mem laws s cs l at_ row inc := by
      refine ⟨hslot, ?_, ?_, hm⟩
      · rw [hst]; intro impossible; cases impossible
      · rw [hcs]; simp
    have endProto : endedRecord.proto = inc.proto ++ [.closed t .toListenTimeout] :=
      TcpLayerTopTimersTickReturnEnded.proto_endInc inc t (proj_retEntries t fresh)
    have timedEnded : AckDeadlinesOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm endedRecord.agreed endedRecord.proto := by
      change AckDeadlinesOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto ∧
        FinishedAckOkCalls (l ++ suffix) nm inc.agreed endedRecord.proto
      rw [endProto]
      apply TcpLayerTopCloseHelpers.ack_and_fin_snoc_close_at_t
        (oldDeadlines nm hm.in_names inc oldMember) (oldFresh at_ row inc oldActive)
      · intro e member rx eq
        obtain rfl := List.mem_singleton.mp member
        cases eq
      · intro e member
        obtain rfl := List.mem_singleton.mp member
        rfl
      · simp
      · rw [← endProto]; exact hclE.1
    have prevMember : prev ∈ cs nm := by rw [hcs]; simp
    have prevAck := oldDeadlines nm hm.in_names prev prevMember
    have noPending := hsv
    unfold SavedTw at noPending
    dsimp only at noPending
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, noAckNeeded, -, -, -, -, -⟩ := noPending
    have resumedTimed := TcpLayerTopHandshakeSynRecvEndNextCases.resumedNext_ack
      (l' := l ++ suffix) (t := t)
      prev inc y my hlastp (fun _ member => List.mem_append_left _ member) prevAck noAckNeeded
    apply TcpLayerTopDataRelOnTime.recoverable_of_tcpTopInv_step recoverable
      hRel.clock_inv hR hRows framed.1.clock_inv framed.1.host_queue postReads postRows
      (fun e member => List.mem_append_left _ member) hlat.le ?_ ?_ ?_
    · rw [← framed.1.clock_inv.clock_eq]
      exact clockBound
    · intro j actual current active
      rcases (slot_cases hup hslot j actual).mp active.1 with ⟨rfl, rfl⟩ | ⟨other, _⟩
      · right
        have lastFixed : (records nm).getLast? = some (resumedNext prev inc) := hlastN
        have lastActual : (records nm).getLast? = some current := active.2.2.1
        have same : current = resumedNext prev inc := Option.some.inj (lastActual.symm.trans lastFixed)
        subst current
        exact resumedTimed
      · left
        have different : slotRecordId j actual ≠ nm :=
          fun same => other (TcpLayerTopTimersTickFrameLog.slotRecordId_eq_iff same)
        exact ⟨otherRecords _ different, namesKept _ active.2.2.2.in_names⟩
    · intro n named current member notOwned
      have ended := (postRows.closed_inc_ended n named current member notOwned).1
      have oldNotOwned : ¬ ActiveRowOwns mem laws s l n current := by
        rintro ⟨j, actual, _, _, _, matched⟩
        rw [matched.not_ended] at ended
        cases ended
      by_cases same : n = nm
      · subst n
        have casesCurrent : current ∈ (pre ++ [prev]) ++ [endedRecord, resumedNext prev inc] := by
          simpa only [records, csEnd, ↓reduceIte] using member
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at casesCurrent
        rcases casesCurrent with old | rfl | rfl
        · left
          refine ⟨hm.in_names, ?_, oldNotOwned⟩
          rw [hcs']
          simp only [List.mem_append, List.mem_singleton]
          exact Or.inl old
        · exact Or.inr timedEnded
        · rw [hnot_end_new] at ended
          cases ended
      · left
        refine ⟨namesKept n named, ?_, oldNotOwned⟩
        rw [← otherRecords n same]
        exact member
  exact ⟨⟨framed.1, TcpLayerTopTimersTickShared.at_of_time_list _ htime,
    (fun e he => ⟨(hsilent e he).1, (hsilent e he).2.1⟩), records, framed.2⟩, temporal⟩

theorem return_tw_keep_step {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {row rowI : conn.Conn Bf Rn} {now : U64}
    {back : Option (conn.Conn Bf Rn) → Rw} {cm : U8} {tws : conn.TimeWaitSaved} {mask : U8}
    {w : U64}
    (hRel : TcpTopRel mem laws config key s l h)
    {cs : Nat → List (Inc Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hnb : NotBeforeInv mem laws s cs l)
    (hdueBefore : DueInv mem laws s cs l)
    (hnow : s.clock = now)
    (hslot : SlotSome mem s at_ row)
    (hmut : mem.fictionet_corelayerRowsSelf_RowsConnInst.row_mut s.rows at_ = ok (some row, back))
    (hst : row.state = .SynReceived)
    (hftw : row.reopen.from_tw = true)
    (hmax : row.send.una.val < row.send.max.val)
    (hr2 : R2Hit row now)
    (hno : IdleNoClose row now)
    (hk : IdleKept ({ ({ row with now := now } : conn.Conn Bf Rn) with owes := true }) rowI now)
    (hw : w.val = rowI.reopen.saved.time_wait_at.val)
    (hmask : (mask.val &&& conn.COLD_DEFERRED.val) = (rowI.cold_mask.val &&& conn.COLD_DEFERRED.val))
    (hcold : ColdMaskSound (twOf rowI cm tws mask w))
    (hrt : row.timers.retransmit.val ≤ now.val)
    (hsyn_pa : HasFourTuple row.state → row.send.una = row.send.iss →
      ¬ (row.send.window = 0#u64 ∧ row.probe_answered = conn.Answered.Yes)) :
    TcpTopRel mem laws config key
        (raiseFlags (twOf rowI cm tws mask w)
          { s with rows := back (some (twOf rowI cm tws mask w)) })
        (l ++ retEvs at_ row now (r1Fresh rowI)) h ∧
      (tcpHostForm config.receive_bytes key).At now.val (retEvs at_ row now (r1Fresh rowI)) ∧
      (∀ e ∈ retEvs at_ row now (r1Fresh rowI), (tcpHostForm config.receive_bytes key).Own e) ∧
      ∃ cs',
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog (l ++ retEvs at_ row now (r1Fresh rowI))) cs' ∧
      RowsInv mem laws config key (raiseFlags (twOf rowI cm tws mask w) { s with rows := back (some (twOf rowI cm tws mask w)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      NotBeforeInv mem laws (raiseFlags (twOf rowI cm tws mask w) { s with rows := back (some (twOf rowI cm tws mask w)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧ DueInv mem laws (raiseFlags (twOf rowI cm tws mask w) { s with rows := back (some (twOf rowI cm tws mask w)) }) cs' (l ++ retEvs at_ row now (r1Fresh rowI)) ∧
      ∀ n, n ≠ slotRecordId at_ row → cs' n = cs n := by
  exact (return_tw_keep_step_onTime hRel hR hRows hnb hdueBefore hnow hslot hmut hst hftw
    hmax hr2 hno hk hw hmask hcold hrt hsyn_pa).1


end

end TcpLayerTopTimersTickReturnTwStep

#print axioms TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step_onTime
#print axioms TcpLayerTopTimersTickReturnTwStep.return_tw_keep_step
