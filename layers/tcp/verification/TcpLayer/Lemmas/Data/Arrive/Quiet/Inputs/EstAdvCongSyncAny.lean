import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Calls.TakeSegSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.CloseRun
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Arrive.Untaken.Be32HdrPortsFlags
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvRtoHold
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.AdvCongSyncSliceAny
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe.ZwpOfProbeSync
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.AdvKeptAckAdv
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.OpenBranch.Forgotten

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq tcpTopRel_of_obsEq_with_records)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoHost (ackView takeSeg takeSeg_spec)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep reactionStep_nil reactCall lossSuffix)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs tailEs advRest procOut_of_adv)
open TcpLayerTopDataGeneralGoAdvCong (OpenAck headEs open_ack_step adv_open_congestion)
open TcpLayerTopDataGeneralGoAdvCongCc (advEntered entryReaction)
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact (QuietReact quietReact_reaction quietReact_react
  quietReaction_quiet lossSuffix_quiet react_kept react_frame procInc_cons_split reads_kept
  QuietEntry quietEntry_react urgent_quiet_entries)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs w_rtt_native_of)
open TcpLayerTopDataGeneralGoReactInputs (routes_of_rel hcap_open adv_reaction_rest_open
  adv_reaction_ok_open_all no_further_reactions)
open TcpLayerTopDataGeneralGoAckInputs (old_ack_deadlines)
open TcpLayerTopDataProcBurst (optEntry optCwnd ReceiveRttWitness)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopDataArriveQuiet (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow
  effNow_route_eq una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopDataArriveQuietInputs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! # Discharged Go inputs and `RowsInvPlus` producers for quiet open-data arrivals

`TcpLayerTopDataArriveQuiet` reduces non-FIN (`FIN = false`) arrivals on open-data
rows (`Established`, `FinWait1`, `FinWait2`, `CloseWait`) to `DataQuietGoInputs` /
`DataQuietGoStep`, `challengeCountOk`, and `unaIssCrossingOffers`.

This module wires all landed producers into that boundary:

1. **`CloseRun` CE alignment & `RecordsInv` / `TcpTopInvPlus` frames**:
   - `sackUsed_ce_back` & `ce_and_ecnOn_eq`: the native `sackUsed` gate preserves
     CE whenever `row.agreed.ecn = .On`, so `(ce && ecnOn c) = (arv.ce && ecnOn c)`.
   - `rowRecords_of_now_bump`, `recordsInv_of_now_bump`, `recordsInv_of_obsEq`,
     `tcpTopInvPlus_of_obsEq`, `tcpTopInvPlus_clock_step`: host-clock and row-clock
     steps preserve `RowRecords`, `RecordsInv`, and `TcpTopInvPlus`.
2. **Universal open-data `.Go` readbacks & RTT/TS/`RowRecords` bundles** (across all
   four `IsOpenDataState` states):
   - `open_go_ack_lift`: extracts the lifted `ack` and its window bounds from
     `arrive_ack_with = ok (.Go, c2)`.
   - `open_go_rtt_bundle`: constructs `sampOf` and `rttOf`, proving the timestamp
     sample witness, `ReceiveRttWitness`, `w_rtt_native`, and `samp = none ∧ optRtt = none`
     when `¬ c.send.una.val < ack.val`.
   - `open_go_records_bundle`: reads `w_rtt_contained`, `ecn_off_quiet`, `ecn_may_mark`,
     `ka_off_probes`, `ProbeSync`, `smss_le_smssCap`, `newreno`, `limited_sync`, and
     `old_ack_deadlines` off `RowRecords` and `TcpTopRel`.
   - `open_go_settled_of_not_finWait1`: unconditionally discharges settled crossing
     options whenever `c.state ≠ .FinWait1` (`Established`, `FinWait2`, `CloseWait`).
3. **Unconditional `Established` pre-FIN `.accept` discharges**:
   - `est_adv_karn_covered`: `goStep_adv`'s `w_karn_covered` from
     `arrive_ack_with_karn_kept` and `go_slice_ack_view_with_retransmit`.
   - `est_adv_rto_hold`: `goStep_adv`'s `w_rto_hold` from
     `arrive_ack_with_full_held_deadline` and ECN hold preservation across `accept_ack`.
   - `adoptedZero_of_snd_sync`, `est_tail_alive_fields`, `est_proc_alive_sync`:
     unconditional `Fld.alive_sync` on both advancing and same-ACK `Established` slices
     from `RowReads.probe_sync`, `RowReads.ka_off_probes`,
     `arrive_ack_with_probe_answer_spec`, `zwp_of_probeSync`, `go_snd_sync`, and
     `alive_sync_proc`.
4. **Discharged `Established` reaction & `ProcOut` producers**:
   - `est_adv_procOut`: `goStep_adv` wired with `open_go_rtt_bundle`, `open_go_records_bundle`,
     `est_adv_rto_hold`, `est_adv_karn_covered`, `advancing_ack_rto_sync`,
     `adv_cong_sync_slice_any`, `adv_kept_fin_backed`, `adv_tail_fields`,
     `est_proc_alive_sync`, `adv_owed_sync`, and `adv_ecn_sync_slice_nocut`.
   - `est_same_ack_procOut_react`, `est_same_ack_quiet_procOut`, `est_same_ack_third_procOut`:
     `ProcOut`-level same-ACK producers for any `net : Network` (including
     `netSwap (TcpSegmentRfc.netOf netR)`), discharging `ReactionStep` on the third
     duplicate ACK (`go_slice_third_duplicate_step`), `alive_sync`, `ecn_off_quiet`,
     `ecn_may_mark`, `newreno`, `limited_sync`, `smss_le_smssCap`, `karn_sync`,
     `ack_allowance_sync`, `owed_sync`, and `retrans_timer_ge_lastSend`.
5. **Quiet arrivals over `TcpTopInvPlus` and `TcpTopRel`**:
   - `dataQuiet_open_step_plus` uses the shared `DataQuietGoPlusStep`, reading the
     challenge count and crossing offers from the selected row records.
   - `DataQuietGoInputsResidual`, `dataQuietGoInputs_of_inputsResidual`,
     `dataQuietOther_of_inputsResidual`, `dataArrive_of_due_and_inputsResidual`
     (drop-in `TcpTopRel` producers, also eliminating `unaIssCrossingOffers`).
-/

/-! ## Section 1: `CloseRun` CE alignment & `RecordsInv` / `TcpTopInvPlus` frames -/

/-- `sackUsed` honors the CE bit whenever ECN is agreed on the row. -/
theorem sackUsed_ce_back {B E : Type} (row : conn.Conn B E)
    (decoded : fictionet_proto_tcp.segment.Decoded) (sg : arrive.Seg) (ce : Bool)
    (hce : ce = true) (hecn : row.agreed.ecn = .On) :
    (if sackUsed row decoded sg ce = true then ce else false) = true := by
  have hs : sackUsed row decoded sg ce = true := by
    unfold sackUsed
    simp [hce, hecn]
  rw [hs, hce]
  rfl

section EstablishedDischarges

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Unconditional `Fld.alive_sync` on the `Established` pre-FIN `.accept` `.Go` slice**
(both advancing and same-ACK), proved from `RowReads` (`probe_sync` and `ka_off_probes`),
`arrive_ack_with_probe_answer_spec`, `zwp_of_probeSync`, `go_snd_sync`, and `alive_sync_proc`. -/
theorem est_proc_alive_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hreads : RowReads deviceMtu c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (harr_x : x.arrival = arv) (hact_x : x.d.action = .process) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.alive_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: es)) := by
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_kaf := (hwf.connected hft).keep_alive_from
  have o_lh := (hwf.connected hft).last_heard
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have o_iff := hwf.idle_off_iff
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrangeInside.window_range
  have inRangeFacts := hin2 hrangeInside
  have a_iss := inRangeFacts.iss_kept
  have a_una := inRangeFacts.una_after
  have a_max := inRangeFacts.max_kept
  have a_now := inRangeFacts.clock_kept
  have a_idle := inRangeFacts.idle_kept
  have a_pu := inRangeFacts.probes_unanswered_kept
  obtain ⟨hans2, hzero2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.flight.planning env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight hgo
  obtain ⟨t_st, t_idle, t_send, t_pa, t_off, t_on⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest hkf1
      hrfin hgeometry hfin hverd hbytes
  have hmove := TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env hest hgo
  have k_idle : c'.idle = c.idle := t_idle.trans a_idle
  have hprobes : c'.probes_unanswered = 0#u8 := by
    cases hid : c.idle with
    | On =>
      exact (t_on (a_idle.trans hid)).1
    | Off =>
      have hfar_ka : c.keep_alive_ms = seq.FAR := (o_iff.mp hid).1
      have h0 : c.probes_unanswered = 0#u8 := hreads.ka_off_probes hft hfar_ka
      exact (t_off (a_idle.trans hid)).trans (a_pu.trans h0)
  have hheard : c'.idle = .On → c'.last_heard = c.now ∧ c'.keep_alive_from = c.now := by
    intro hon'
    have hon2 : c2.idle = .On := t_idle.symm.trans hon'
    obtain ⟨_, hlh, hkaf⟩ := t_on hon2
    exact ⟨hlh.trans a_now, hkaf.trans a_now⟩
  have hans' : c'.probe_answered = c.probe_answered ∨
      (c'.probe_answered = .Yes ∧ c.retrans.probe_seen = true) := by
    rw [t_pa]; exact hans2
  have hzwp : c'.state ≠ .TimeWait →
      ((c'.send.window = 0#u64 ∧ c'.probe_answered = .Yes) ↔
        (adoptedZero inc.agreed (inc.proto ++ [.received x]) &&
          TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto) = true) := by
    by_cases hsa : c.send.iss.val < c.send.una.val
    swap
    · -- SND.UNA = ISS (the FIN-WAIT-1 row a CLOSE in SYN-RECEIVED left): no zero-window probe
      -- was seen (`RowReads.syn_unseen`), so none was sent and none is answered.
      have heq : c.send.una = c.send.iss :=
        UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
      have hntw : c.state ≠ .TimeWait := by
        rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
      have hunseen : c.retrans.probe_seen = false := hreads.syn_unseen hntw hft heq
      have hno : c.probe_answered = conn.Answered.No := hmatch0.syn_probe_unanswered hft heq
      have hsent : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto = false := by
        cases h0 : TcpLayerTopDataGeneralGoProcAlive.effProbeSent inc.agreed inc.proto
        · rfl
        · have := ((hreads.probe_sync hft).1.mpr h0)
          rw [hunseen] at this; cases this
      have hno' : c'.probe_answered = conn.Answered.No := by
        rcases hans' with h0 | ⟨-, h0⟩
        · rw [h0, hno]
        · rw [hunseen] at h0; cases h0
      intro _
      rw [hsent, Bool.and_false]
      constructor
      · rintro ⟨-, h0⟩; rw [hno'] at h0; cases h0
      · intro h0; cases h0
    have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest)
      (by rw [hcs_nm]; simp) hmatch0 hsa env.una_le_max
    have hsnd1 : Fld.snd_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc [Entry.received x m]) :=
      TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (m := m) (x := x)
        (bufLaw laws) (runsLaw laws) env hmatch0 hest hsa hshift hseg hsyn hack harr_x hact_x
        hgo t_send
    have hiu' : c'.send.iss.val < c'.send.una.val := by
      rw [t_send, a_iss, a_una]
      split <;> omega
    have hum' : c'.send.una.val ≤ c'.send.max.val := by
      rw [t_send, a_una, a_max]
      split
      · exact hrange.2
      · exact env.una_le_max
    have hwnd : adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔
        c'.send.window = 0#u64 :=
      adoptedZero_of_snd_sync hsnd1 (by rw [t_st]; exact (hmove.takesText hest).hasFourTuple)
        (by rw [t_st]; rcases hmove.takesText hest with e | e | e <;> rw [e] <;> intro h <;> cases h)
        hiu' hum'
    have hzero' : c'.send.window = 0#u64 → c.retrans.probe_seen = true →
        c'.probe_answered = .Yes := by
      intro hw0 hps0
      rw [t_pa]
      exact hzero2 rfl (by rw [← t_send]; exact hiu') (by rw [← t_send]; exact hw0) hps0
    exact TcpLayerTopDataGeneralGoProcProbe.zwp_of_probeSync hreads.probe_sync hft
      hans' hzero' hwnd
  have hack_x : x.seg.header.flags.ack = true := by
    show x.arrival.segment.header.flags.ack = true
    rw [harr_x]; exact hack
  exact TcpLayerTopDataGeneralGoProcAlive.alive_sync_proc
    (l := l) (l' := l') (nm := slotRecordId at_ c) (nm' := slotRecordId at_ c')
    hmatch0.alive_sync hft
    (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes) hact_x hack_x hxt o_lh o_kaf k_idle
    hprobes hheard
    (TcpLayerTopDataGeneralGo.go_forgets_keep_alive hseg hrst hsyn hack
      (TcpLayerTopDataGeneralGo.go_checks_any (bufLaw laws) (runsLaw laws) env hseg hsyn hverd).1
        hgo hrun)
    hzwp

end EstablishedDischarges

section EstablishedProcOut

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Discharged wrapper around `TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any`
for both `¬ advEntered` and `advEntered` (`entryReaction`), using the validity of
the selected active log to recover the round's saved loss-flight bound. -/
theorem est_adv_cong_sync_any {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg x.seg)
    (hrst : x.seg.header.flags.rst = false) (hsyn : x.seg.header.flags.syn = false)
    (hack : x.seg.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' x.seg) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c x.seg ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hact : x.d.action = .process)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val)
    (hbudget : advEntered c c2 ack → c'.send_cold.ep_seg_budget.val ≤
      max (outstandingSegments inc.agreed
        (entries inc.log ++ Entry.received x m :: headEs t optRtt optUrg) / 2) 1)
    (hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := by assumption) :
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          entryReaction c' t reduced)))) := by
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := hest.textIss_of hni
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    exact (hkiss.not_una_iss (fun he => by rcases hne heq with h0 | h0 | h0 | h0 <;> rw [he] at h0 <;> cases h0) heq).elim
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have valid := (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any
    (l' := l') (nm' := slotRecordId at_ c') (m := m) (t := t) (optRtt := optRtt)
    (optUrg := optUrg) (reduced := reduced)
    (laws := laws) env hmatch0 valid hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv
    huna' hbudget

end EstablishedProcOut

/-- The SACK arguments a run hands the ACK check are the decoded blocks, or none
(`TcpLayerTopCloseArriveClosingGo.runSack_arg`), for a taken segment with the ACK flag. -/
theorem runSack_arg_of_take {B E : Type} (row : conn.Conn B E)
    {netR : fictionet_proto_tcp.segment.Network} {bytes : Slice U8}
    {decoded : fictionet_proto_tcp.segment.Decoded} {sg : arrive.Seg} (ce : Bool)
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hack : (takeSeg hdec).header.flags.ack = true) :
    (TcpLayerTopCloseArriveClosingGo.runSack row decoded sg ce = decoded.options.sack ∧
        TcpLayerTopCloseArriveClosingGo.runSackLen row decoded sg ce = decoded.options.sack_len) ∨
      (TcpLayerTopCloseArriveClosingGo.runSackLen row decoded sg ce = 0#u8 ∧
        (row.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8)) := by
  obtain ⟨_, _, hsr, _, _⟩ := TcpLayerTopCloseArriveClosingGo.takeSeg_facts hdec hsg
  exact TcpLayerTopCloseArriveClosingGo.runSack_arg row decoded sg ce (by
    have h1 := TcpLayerArrive.has_ack sg.flags
    rw [TcpLayerHas.has_eq] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hsr.flags]; exact hack))

#print axioms sackUsed_ce_back
#print axioms est_proc_alive_sync
#print axioms est_adv_cong_sync_any
end TcpLayerTopDataArriveQuietInputs
