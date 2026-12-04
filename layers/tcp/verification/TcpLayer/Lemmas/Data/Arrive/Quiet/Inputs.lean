import TcpLayer.Lemmas.Row.Recovery.Frame
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut
import TcpLayer.Lemmas.Data.Arrive.Quiet
import TcpLayer.Lemmas.Data.Arrive.Due.Close
import TcpLayer.Lemmas.Data.Arrive.Due.Keep
import TcpLayer.Lemmas.Data.General.Go.RttInputs
import TcpLayer.Lemmas.Data.General.Go.React.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.React
import TcpLayer.Lemmas.Data.General.Go.Adv.Row
import TcpLayer.Lemmas.Data.General.Go.Adv.Rtt
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry
import TcpLayer.Lemmas.Data.General.Go.Adv.Ecn
import TcpLayer.Lemmas.Data.General.Go.Adv.Tail.Fields
import TcpLayer.Lemmas.Data.General.Go.Proc.Fields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields
import TcpLayer.Lemmas.SndShift
import TcpLayer.Lemmas.Data.General.Go.Proc.Alive
import TcpLayer.Lemmas.Data.General.Go.Proc.Probe
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Host
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row
import TcpLayer.Lemmas.Data.User.Helpers
import TcpLayer.Lemmas.Timers.Tick.Rto.Rmi.Log
import TcpLayer.Lemmas.Challenge.Wire
import TcpLayer.Lemmas.Close.Arrive.Una.IssOffers
import TcpLayer.Lemmas.RowsInvPlus
import TcpLayer.Lemmas.Stream.Closed.Rx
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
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
open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceCut open_fields quietReaction_time)
open TcpLayerTopDataGeneralGoSameAckCong (quietReaction)
open TcpLayerTopDataGeneralGoSameAckReact
  (QuietReact quietReact_reaction quietReact_react quietReaction_quiet lossSuffix_quiet
   react_kept react_frame procInc_cons_split reads_kept same_ack_procRowOk_react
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
open TcpLayerTopDataArriveQuiet
  (DataQuietGoStep DataQuietGoInputs arrivalClock_eq_effNow effNow_route_eq
   una_ne_iss_of_not_finWait1 fin_bit_u8_false_of_nat flags_fin_false_of_u8
   arrive_open_with_open_data_reduce_and_total dataQuietEst_live dataQuietOther_live
   dataArrive_of_due_and_go)
open TcpLayerStepClock (effNow)
open TcpLayerTopRowRecovery (RowRecovery)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowPath (RowPathCong)
open TcpLayerTopRowSack (RowSackCong)
open TcpLayerTopRowsInvPlus
  (RowRecords SavedEst LastRecords RecordsInv RowsInvPlus TcpTopInvPlus)
open TcpLayerSackInv (boardOf)
open TcpLayerTopDataRunsMem (boardSeqs)

set_option autoImplicit false

namespace TcpLayerTopDataArriveQuietInputs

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

/-- When `ce = true → arvCe = true` and `arvCe = true → c.agreed.ecn = .On → ce = true`,
`(ce && ecnOn c)` agrees with `(arvCe && ecnOn c)`. -/
theorem ce_and_ecnOn_eq {B E : Type} (c : conn.Conn B E) {ce arvCe : Bool}
    (hfwd : ce = true → arvCe = true)
    (hback : arvCe = true → c.agreed.ecn = .On → ce = true) :
    (ce && ecnOn c) = (arvCe && ecnOn c) := by
  cases hecn : c.agreed.ecn with
  | Off =>
    simp [ecnOn, hecn]
  | On =>
    simp only [ecnOn, hecn, Bool.and_true]
    cases h1 : ce <;> cases h2 : arvCe
    · rfl
    · exact absurd (hback h2 hecn) (by simp [h1])
    · exact absurd (hfwd h1) (by simp [h2])
    · rfl

/-- Moving a row's clock forward preserves `RowRecovery` against the same incarnation. -/
theorem rowRecovery_of_now_bump {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64} (h : RowRecovery row inc) :
    RowRecovery { row with now := now' } inc :=
  TcpLayerTopRowRecovery.rowRecovery_frame h [] (by rr_parts_by []) TcpLayerTopRowRecovery.RFld.all
    (fun f _ => TcpLayerTopRowRecovery.RFld.logKept_same rfl f) (by rr_fields)

/-- Moving a row's clock forward preserves `RowPathCong` against the same incarnation. -/
theorem rowPathCong_of_now_bump {Bf Rn : Type} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {now' : U64} (h : RowPathCong row inc) :
    RowPathCong { row with now := now' } inc :=
  ⟨h.path_sync, h.mss_path, h.path_floor⟩

/-- Moving a row's clock forward preserves `RowSackCong` against the same incarnation. -/
theorem rowSackCong_of_now_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (h : RowSackCong lwE row inc) :
    RowSackCong lwE { row with now := now' } inc :=
  ⟨h.sack_board, h.sack_right, h.sack_above, h.sack_hist, h.sack_crossed, h.first_owed⟩

/-- Moving a row's clock forward preserves `SavedEst` against the same record list. -/
theorem savedEst_of_now_bump {Bf Rn : Type} {row : conn.Conn Bf Rn} {L : List (Inc Msg)}
    {now' : U64} (h : SavedEst row L) (hle : row.now.val ≤ now'.val) :
    SavedEst { row with now := now' } L :=
  fun st ftw sv pre prev inc hsv hL =>
    let h0 := h st ftw sv pre prev inc hsv hL
    ⟨h0.1, h0.2.mono hle⟩

/-- Moving a row's clock forward preserves `RowRecords` against the same incarnation. -/
theorem rowRecords_of_now_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {inc : Inc Msg} {now' : U64}
    (h : RowRecords lwE row inc) (hle : row.now.val ≤ now'.val) :
    RowRecords lwE { row with now := now' } inc :=
  ⟨rowRecovery_of_now_bump h.1,
    TcpLayerTopChallengeWire.rowReads_of_now_bump h.2.1 hle,
    rowPathCong_of_now_bump h.2.2.1,
    rowSackCong_of_now_bump h.2.2.2⟩

/-- Moving a row's clock forward preserves `LastRecords` against the same record list. -/
theorem lastRecords_of_now_bump {Bf Rn : Type}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM}
    {row : conn.Conn Bf Rn} {L : List (Inc Msg)} {now' : U64}
    (h : LastRecords lwE row L) (hle : row.now.val ≤ now'.val) :
    LastRecords lwE { row with now := now' } L :=
  ⟨fun inc hlast => rowRecords_of_now_bump (h.last inc hlast) hle,
    savedEst_of_now_bump h.saved hle⟩

/-- Bumping slot `at_`'s row clock to `now'` while keeping all other slots and
all `cs` records preserves `RecordsInv`. -/
theorem recordsInv_of_now_bump {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {at_ : Usize} {row : conn.Conn Bf Rn} {now' : U64}
    (hold : RecordsInv laws s cs)
    (hslot : SlotSome mem s at_ row)
    (hle : row.now.val ≤ now'.val)
    (count : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows)
    (other : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j)
    (at_row : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ =
      ok (some { row with now := now' })) :
    RecordsInv laws s' cs :=
  TcpLayerTopRowsInvPlus.recordsInv_step hold count other (fun _ _ => rfl) hslot at_row
    (fun hlast => lastRecords_of_now_bump hlast hle)

/-- Observational row-table equality (`TcpObsEq`) preserves `RecordsInv`. -/
theorem recordsInv_of_obsEq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {a b : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    (hobs : TcpObsEq mem a b) (hrec : RecordsInv laws b cs) :
    RecordsInv laws a cs := by
  intro i row ⟨n, hcnt, hi, hrow⟩
  exact hrec i row ⟨n, hobs.2.1.symm.trans hcnt, hi, (hobs.2.2 i).symm.trans hrow⟩

/-- Observational row-table equality (`TcpObsEq`) preserves `TcpTopInvPlus`. -/
theorem tcpTopInvPlus_of_obsEq {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {a b : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (hobs : TcpObsEq mem a b) (hRel : TcpTopInvPlus mem laws config key b l h) :
    TcpTopInvPlus mem laws config key a l h := by
  obtain ⟨cs, hR, hRows, hNb, hDue, hRec⟩ := hRel.witness_records
  obtain ⟨relA, rowsA, nbA, dueA⟩ :=
    tcpTopRel_of_obsEq_with_records hobs hRel.toRel hR hRows hNb hDue
  exact ⟨relA.kept, relA.clock_inv, relA.host_queue,
    ⟨cs, hR, ⟨rowsA, recordsInv_of_obsEq hobs hRec⟩, nbA, dueA⟩, relA.no_wire_close, relA.no_rtt_cleared, relA.open_first⟩

/-- Advancing the host clock to `max now s.clock` with `.clockTick` preserves
`TcpTopInvPlus`. -/
theorem tcpTopInvPlus_clock_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    (hRel : TcpTopInvPlus mem laws config key s l h) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let sClk := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
    TcpTopInvPlus mem laws config key sClk (l ++ [.clockTick t]) h ∧
      r.At t [.clockTick t] ∧ OnTime r l [.clockTick t] t t := by
  intro r t sClk
  obtain ⟨cs, hR, hRows, hNb, hDue, hRec⟩ := hRel.witness_records
  obtain ⟨relC, atC, onC, hRC, hRowsC, hNbC, hDueC⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with now []
      (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
      hRel.toRel hR hRows hNb hDue
  have relC' : TcpTopRel mem laws config key sClk (l ++ [.clockTick t]) h := by
    simpa only [List.append_nil, TcpLayerStepClock.stepped] using relC
  have hRecC : RecordsInv laws sClk cs := by
    dsimp only [sClk]
    split <;> exact hRec
  exact ⟨⟨relC'.kept, relC'.clock_inv, relC'.host_queue,
    ⟨cs, hRC, ⟨hRowsC, hRecC⟩, hNbC, hDueC⟩, relC'.no_wire_close, relC'.no_rtt_cleared, relC'.open_first⟩, atC, onC⟩

/-! ## Section 2: Universal open-data `.Go` readbacks & RTT/TS/`RowRecords` bundles -/

section OpenGoUniversal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Bundled RTTM timestamp witness (`samp`), RFC 6298 / RFC 7323 RTT reaction witness
(`optRtt`), and `w_rtt_native` for any open-data `.Go` arrival. -/
structure OpenGoRttBundle (config : memory.Config) (key : Std.Array U8 32#usize)
    (c : conn.Conn Bf Rn) (inc : Inc Msg) (net : Network) (bts : Bytes)
    (arv : Arrival) (sg : arrive.Seg) (ack : U64) : Prop where
  exists_samples : ∃ (samp : Option UInt32) (optRtt : Option Nat),
    (∀ (ceHon : Bool) (q : List UInt32) sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧
      acksNew inc.agreed inc.proto (openRx c c.now.val bts arv .process ceHon q samp) = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
    (∀ (ceHon : Bool) (q : List UInt32) r, optRtt = some r →
      ReceiveRttWitness inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process ceHon q samp) r) ∧
    (c.send.una.val < ack.val →
      ∀ tv' : U32, conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv' →
        optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv').map
          fun sample => sample.acknowledged_at.val - sample.sent_at.val) ∧
    (¬ c.send.una.val < ack.val → samp = none ∧ optRtt = none)

/-- Unconditional discharge of `OpenGoRttBundle` for all four `IsOpenDataState` states. -/
theorem open_go_rtt_bundle {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {net : Network} {bts : Bytes}
    {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) :
    OpenGoRttBundle (mem := mem) config key c inc net bts arv sg ack := by
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hsamp, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  refine ⟨⟨sampOf c sg.stamps ack tv, rttOf c sg.stamps ack tv,
    fun ceHon q sample hs => hsamp bts ceHon q sample hs,
    fun ceHon q r hr => hrtt bts ceHon q r hr,
    fun hadv => w_rtt_native_of hadv htv,
    fun hnadv => by simp [sampOf, rttOf, hnadv]⟩⟩

/-- Bundled per-row facts read off `RowRecords` (`RowsInvPlus`) and `TcpTopRel`
for any `IsOpenDataState` row. -/
structure OpenGoRecordsBundle (_s : Tcp M Bf Rn Rw Ow) (l : List (CallsEv Msg))
    (now : U64) (at_ : Usize) (c : conn.Conn Bf Rn) (inc : Inc Msg)
    (net : Network) (bts : Bytes) (arv : Arrival) (m : RecvMore) (sg : arrive.Seg) : Prop where
  w_rtt_contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
    (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate
  ecn_off_quiet : c.agreed.ecn = .Off → c.ecn.ece_owed = false
  ecn_may_mark : eceCut c sg → ecnMayMark inc.proto = true
  ka_off_probes : c.keep_alive_ms = seq.FAR → c.probes_unanswered = 0#u8
  probe_sync : TcpLayerTopDataGeneralGoProcProbe.ProbeSync c inc
  routes_empty : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none
  smss_cap : established inc.agreed inc.proto = true →
    arv.returnRoute = none →
    ∀ (ceHon : Bool) (samp : Option UInt32) (optRtt optUrg : Option Nat) (q : List UInt32),
      c.congestion.mss.val ≤ smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++
          Entry.received (openRx c c.now.val bts arv .process ceHon q samp) m ::
          headEs c.now.val optRtt optUrg)
  newreno : c.send.iss.val < c.send.max.val →
    ∀ e, newRenoRecoveryEnd inc.agreed (entries inc.log) = some e →
      c.send.una.val ≤ c.congestion.recover.val + 1
  limited : established inc.agreed inc.proto = true →
    (lossEpisode inc.agreed (entries inc.log)).1 = none →
    dupAcks inc.agreed (entries inc.log) < 3 →
    limitedSent inc.agreed (entries inc.log) ≤ c.send_cold.limited_sent.val
  old_deadlines : (tcpHostForm config.receive_bytes key).Recoverable l
      ((tcpHostForm config.receive_bytes key).clock l now) →
    ∀ idx r, inc.proto[idx]? = some (.received r) →
      needsAck inc.agreed (inc.proto.take idx) r = true →
      r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
      (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
        tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
      AckDeferredBelow l (slotRecordId at_ c) r

/-- Unconditional discharge of `OpenGoRecordsBundle` from `RowRecords` and `TcpTopRel`. -/
theorem open_go_records_bundle {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state ∨ c.state = .Closing ∨ c.state = .LastAck)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (hnet : network inc.pair = some net)
    (hsyn : arv.segment.header.flags.syn = false) :
    OpenGoRecordsBundle (config := config) (key := key)
      s l now at_ c inc net bts arv m sg := by
  have hft : HasFourTuple c.state := by
    rcases hst with h0 | h0 | h0
    · exact open_data_has_four_tuple h0
    all_goals (rw [h0]; trivial)
  have hne : c.state ≠ .Closed ∧ c.state ≠ .TimeWait ∧ c.state ≠ .Listen ∧
      c.state ≠ .SynReceived ∧ c.state ≠ .SynSent := by
    rcases hst with h0 | h0 | h0
    · exact open_data_state_ne h0
    all_goals (rw [h0]; simp)
  have hroutes := routes_of_rel hrel hR hcs_nm hmatch0
  refine
    { w_rtt_contained := hrec.1.rto_est_sync hft
      ecn_off_quiet := hrec.2.1.ecn_off_quiet hft
      ecn_may_mark := fun hcut => by
        have hon : c.agreed.ecn = .On := by
          have hb := hcut.1
          unfold eceBlock ecnOn at hb
          cases he : c.agreed.ecn <;> simp [he] at hb
          rfl
        exact hrec.2.1.ecn_may_mark hft hne.2.2.2.2
          (TcpLayerTopRowReads.ecnMayMarkReady_of_not_synRecv hne.2.2.2.1) hon
      ka_off_probes := hrec.2.1.ka_off_probes hft
      probe_sync := hrec.2.1.probe_sync
      routes_empty := hroutes
      smss_cap := fun hestL hrr ceHon samp optRtt optUrg q =>
        hcap_open config.receive_bytes key net
          (xOf := fun q0 => openRx c c.now.val bts arv .process ceHon q0 samp)
          m optRtt hmatch0 hrec.2.2.1 hroutes hft hne.2.1 hne.2.2.2.2 hestL hnet
          (fun _ => hsyn) (fun _ => hrr) q optUrg
      newreno := hrec.1.newreno hft
      limited := hrec.1.limited_sync hft
      old_deadlines := old_ack_deadlines hrel hR hRows hslot hne.1 hcs_nm hmatch0 }

/-- Outside `FinWait1` (`Established`, `FinWait2`, `CloseWait`), `SND.UNA = ISS` is
impossible, so settled crossing options while `SND.UNA = ISS` holds vacuously. -/
theorem open_go_settled_of_not_finWait1 {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hnfw1 : c.state ≠ .FinWait1) :
    c.send.una = c.send.iss →
      crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true :=
  fun hu => absurd hu (una_ne_iss_of_not_finWait1 hRows hslot hst hnfw1)

end OpenGoUniversal

/-! ## Section 3: Unconditional `w_karn_covered`, `w_rto_hold`, and `Fld.alive_sync` -/

section EstablishedDischarges

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`w_karn_covered` for `goStep_adv`**: an active Karn marker with Timestamps off
that is cleared on the processed `Established` row was covered by `ack`. -/
theorem est_adv_karn_covered {c c2 c' : conn.Conn Bf Rn}
    {l : List (CallsEv Msg)} {nm : Nat} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (hwf : RingWf (bufLaw laws) c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val +
          (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hack_le : ack.val ≤ c.send.max.val) :
    c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack.val := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hkept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
    (bufLaw laws) (runsLaw laws) c sg sack sack_len ack env.cold env.send_buf env.sacked
    env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
    env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
    (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
    env.cong env.rtt_valid env.rtt_bounded hflight c2 hest.takesText.openEnvState hiu hadv hack_le hlift hgo
  obtain ⟨-, -, -, -, -, hkarn_eq, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes
  obtain ⟨tagr, -, -⟩ :=
    TcpLayerTopDataGeneralGoSameAckFields.go_slice_ecn_tail (bufLaw laws) (runsLaw laws)
      env hm hwf hruns hroom hle hedge hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin hgeometry hfin hverd
      hbytes
  intro hoff' hact' hact0
  have hoff0 : c.agreed.stamps = .Off := by
    obtain ⟨_, _, _, hstep', hlift', hout, hin, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
        (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
        env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
        env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
        (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
        env.cong env.rtt_valid env.rtt_bounded hflight
    rw [hgo] at hstep'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
    rw [hlift] at hlift'
    obtain rfl := TcpLayerArrive.ok_inj hlift'
    have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
      by_contra hn; cases (hout (by omega)).1
    have hagr2 : c2.agreed = c.agreed :=
      TcpLayerTopCloseArriveAckSyncSpec.AckInRange.agreed_eq _ _ _ _ (hin hrng)
    rw [tagr, hagr2] at hoff'
    exact hoff'
  by_contra hlt
  have hlt' : ack.val < c.karn.seq.val := by omega
  have hc2 := hkept hoff0 hact0 hlt'
  rw [hkarn_eq, hc2] at hact'
  cases hact'

/-- `arrive_ack_with` on an `Established` advancing ACK preserves `ecn.timer_hold = true`
unconditionally (even without a clock-margin premise). -/
private theorem est_arrive_ack_with_hold_kept {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {seg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ack : U64}
    (hcms : ColdMaskSound c) (hsend_buf : RingWf lwB c.send_buffer)
    (hsacked : TcpLayerSackInv.RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hiss_lo : seq.CYCLE.val ≤ c.send.iss.val) (hmlim : c.send.max.val < seq.LIMIT.val)
    (hwfc : CongestionWf c.congestion c.cc.cubic)
    (hvalid : (RttProofs.config c.rtt_config).Valid) (hbound : (RttProofs.tcp c.rtt).Bounded)
    (hflight : c.send.max.val - c.send.una.val ≤ 1073741826)
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c seg) (hiu : c.send.iss.val < c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una seg.ack = ok ack)
    (hadv : c.send.una.val < ack.val) (hle : ack.val ≤ c.send.max.val)
    (hhold : c.ecn.timer_hold = true) :
    c2.ecn.timer_hold = true := by
  have hlim : c.send.una.val < seq.LIMIT.val := by omega
  obtain ⟨low, lowRun, lowVal⟩ := TcpLayerTopCloseArriveSyncSpec.seq_sub0_spec c.send.una
    c.send.max_window
  have inside : ((ack < low) || (ack > c.send.max)) = false := by
    have below : ¬ ack < low := by change ¬ ack.val < low.val; omega
    have above : ¬ ack > c.send.max := by change ¬ c.send.max.val < ack.val; omega
    simp [below, above]
  have notSynReceived : c.state ≠ .SynReceived := by
    rcases hest.1 with he | he <;> rw [he] <;> intro h <;> cases h
  have notInitial : ¬ (c.send.una = c.send.iss ∧ c.send.una.val < ack.val) := by
    rintro ⟨same, _⟩; rw [same] at hiu; exact Nat.lt_irrefl _ hiu
  obtain ⟨wrapper, _⟩ := TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
    iR iM eR eM c seg sack sack_len ack low hlift lowRun inside notSynReceived
  rw [wrapper notInitial] at hgo
  unfold arrive.Conn.accept_ack at hgo
  obtain ⟨_, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨_, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨mw, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  obtain ⟨⟨st, timeWait⟩, stateRun, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have stateResult : (st, timeWait) = (c.incarnation.state, false) := by
    cases read : c.incarnation.state <;> rw [read] at stateRun <;>
      first
        | exact False.elim (hest.takesText.ne_timeWait read)
        | exact (TcpLayerArrive.ok_inj stateRun).symm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj stateResult
  simp only [uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hgo
  obtain ⟨⟨s1, _⟩, hs1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1e : s1 = c.agreed.sack := by
    cases hk : c.agreed.sack <;> rw [hk] at hs1 <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj hs1)).1.symm
  subst hs1e
  obtain ⟨⟨self1, _⟩, h1, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  simp only [uncurry_apply_pair] at hgo
  have hself1 : self1.ecn = c.ecn ∧ self1.congestion = c.congestion ∧
      self1.send.una = c.send.una ∧ self1.send.max = c.send.max ∧ self1.send.iss = c.send.iss ∧
      self1.rtt = c.rtt ∧ self1.rtt_config = c.rtt_config ∧ self1.cc = c.cc ∧
      self1.state = c.state ∧ self1.send_buffer = c.send_buffer ∧ ColdMaskSound self1 ∧
      TcpLayerSackInv.RunsInv lwE self1.sacked (self1.send.una.val + 1) self1.send.max.val := by
    split at h1
    · obtain ⟨⟨_, _⟩, ingested, h1⟩ := TcpLayerArrive.bind_ok_inv h1
      obtain ⟨_, _, _, _, hrun, hinv, -, -, hsound⟩ :=
        TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec iR iM eR eM lwE
          ({ c with
            incarnation.agreed := { c.agreed with sack := c.agreed.sack },
            incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len _ hsacked hlim
      rw [hrun] at ingested
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj ingested)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsound, hinv⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h1)
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hcms, hsacked⟩
  obtain ⟨e1ecn, e1cong, e1una, e1max, e1iss, e1rtt, e1cfg, e1cc, e1st, e1buf, e1cms, e1runs⟩ :=
    hself1
  obtain ⟨⟨e, b2⟩, he, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hee1 : e = self1.agreed.ecn := by
    cases hk : self1.agreed.ecn <;> rw [hk] at he <;>
      exact (Prod.mk.inj (TcpLayerArrive.ok_inj he)).1.symm
  subst hee1
  obtain ⟨b3, hb3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at hb3
  obtain rfl := (TcpLayerArrive.ok_inj hb3).symm
  obtain ⟨self2, h2, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hs1eta : ({ self1 with incarnation.agreed := { self1.agreed with ecn := self1.agreed.ecn } } :
      conn.Conn B E) = self1 := rfl
  rw [hs1eta] at h2
  have hwf1 : CongestionWf self1.congestion self1.cc.cubic := by rw [e1cong, e1cc]; exact hwfc
  have hself2 : self2.send = self1.send ∧ self2.sacked = self1.sacked ∧
      self2.send_buffer = self1.send_buffer ∧ self2.rtt = self1.rtt ∧
      self2.rtt_config = self1.rtt_config ∧ self2.state = self1.state ∧
      ColdMaskSound self2 ∧ CongestionWf self2.congestion self2.cc.cubic ∧
      self2.ecn.timer_hold = true := by
    by_cases hb : (b2 && ((seg.flags &&& arrive.ECE) != 0#u8)) = true
    · simp only [hb, ↓reduceIte] at h2
      obtain ⟨-, ho2, -⟩ := TcpLayerTopCloseArriveAckSpec.handle_ece_hold h2
      obtain ⟨_, _, _, _, _, hrun, hwf', -, hsnd, -⟩ :=
        TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec iR iM eR eM self1 hwf1
      rw [hrun] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, hsnd e1cms, hwf', ho2 (by rw [e1ecn]; exact hhold)⟩
    · simp only [Bool.eq_false_iff.mpr hb, Bool.false_eq_true, ↓reduceIte] at h2
      obtain rfl := TcpLayerArrive.ok_inj h2
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, e1cms, hwf1, by rw [e1ecn]; exact hhold⟩
  obtain ⟨f1, f2, f3, f5, f6, f7, f8, f9, fhold⟩ := hself2
  obtain ⟨self3, h3, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have hadv3 : ((self2.incarnation.send.una < ack) && (ack <= self2.incarnation.send.max)) =
      true := by
    rw [show self2.incarnation.send.una = c.incarnation.send.una from
        (congrArg conn.Sending.una f1).trans e1una,
      show self2.incarnation.send.max = c.incarnation.send.max from
        (congrArg conn.Sending.max f1).trans e1max]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hadv, hle⟩
  simp only [hadv3, ↓reduceIte] at h3
  have hu2 : self2.incarnation.send.una.val = c.send.una.val :=
    congrArg UScalar.val ((congrArg conn.Sending.una f1).trans e1una)
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨d1, -, -⟩ := TcpLayerTopDataGeneralGoAdvEcn.advance_una_inner_hold lwB lwE h3 f8
    (by rw [f3, e1buf]; exact hsend_buf) (by rw [f2, f1]; exact e1runs)
    (by rw [f1, e1iss]; exact hiss_lo) (by rw [f1, e1iss]; omega)
    (by rw [f1, e1iss, e1una]; exact Nat.le_of_lt hiu) (by rw [f1, e1una]; exact hadv)
    (by rw [f1, e1max]; exact hle) (by rw [f1, e1max]; omega) f9
    (by rw [f6, e1cfg]; exact hvalid) (by rw [f5, e1rtt]; exact hbound)
    (by omega)
  have advanceFrame := TcpLayerArrive.advance_una_inner_frame iR iM eR eM _ _ _ _ _ h3
  have hst3 : self3.state = c.state := advanceFrame.2.1.trans (f7.trans e1st)
  obtain ⟨entered, entryRun, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
  have e9 : entered.ecn.timer_hold = self3.ecn.timer_hold ∧ entered.state = self3.state := by
    split at entryRun
    · split at entryRun
      · split at entryRun
        · exact ⟨TcpLayerTopDataGeneralGoAdvEcn.enter_sack_recovery_hold entryRun,
            (TcpLayerTopDataGeneralGoAdvEcn.enter_sack_recovery_tk entryRun).2⟩
        · rw [← TcpLayerArrive.ok_inj entryRun]
          exact ⟨rfl, rfl⟩
      · rw [← TcpLayerArrive.ok_inj entryRun]
        exact ⟨rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj entryRun]
      exact ⟨rfl, rfl⟩
  have hrest : TcpLayerTopDataGeneralGoAdvEcn.TailKeep entered c2 := by
    have enteredState : entered.state = c.state := e9.2.trans hst3
    obtain ⟨self4, h4, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    have s4 : self4.state = c.state := by
      split at h4
      · obtain ⟨_, _, h4⟩ := TcpLayerArrive.bind_ok_inv h4
        exact (TcpLayerArrive.take_window_frame iR iM eR eM _ _ _ _ _ _ h4).2.1.trans enteredState
      · rw [← TcpLayerArrive.ok_inj h4]; exact enteredState
    have e4 : TcpLayerTopDataGeneralGoAdvEcn.TailKeep entered self4 := by
      split at h4
      · obtain ⟨_, _, h4⟩ := TcpLayerArrive.bind_ok_inv h4
        have k := TcpLayerTopDataGeneralGoAdvEcn.take_window_tk h4
        exact ⟨k.1, k.2.1, k.2.2⟩
      · rw [← TcpLayerArrive.ok_inj h4]
        exact TcpLayerTopDataGeneralGoAdvEcn.TailKeep.refl _
    obtain ⟨self5, h5, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    have e5 : TcpLayerTopDataGeneralGoAdvEcn.TailKeep self4 self5 := by
      split at h5
      · exact TcpLayerTopDataGeneralGoAdvEcn.zwp_acked_tk h5
      · rw [← TcpLayerArrive.ok_inj h5]
        exact TcpLayerTopDataGeneralGoAdvEcn.TailKeep.refl _
    obtain ⟨_, -, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    obtain ⟨self6, h6, hgo⟩ := TcpLayerArrive.bind_ok_inv hgo
    have e6 : TcpLayerTopDataGeneralGoAdvEcn.TailKeep self5 self6 ∧ self6.state = self5.state := by
      split at h6
      · obtain ⟨_, _, hrun, -⟩ :=
          TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM self5
        rw [hrun] at h6
        rw [← TcpLayerArrive.ok_inj h6]; exact ⟨⟨rfl, rfl, rfl⟩, rfl⟩
      · rw [← TcpLayerArrive.ok_inj h6]
        exact ⟨TcpLayerTopDataGeneralGoAdvEcn.TailKeep.refl _, rfl⟩
    have s5 : self5.state = c.state := by
      split at h5
      · exact (TcpLayerArrive.zwp_acked_frame iR iM eR eM _ _ h5).2.1.trans s4
      · rw [← TcpLayerArrive.ok_inj h5]; exact s4
    exact ((e4.trans e5).trans e6.1).trans
      (TcpLayerTopDataGeneralGoAdvEcn.after_ack_tailKeep hgo
        (by rw [e6.2, s5]; exact hest.ne_closing) (by rw [e6.2, s5]; exact hest.ne_lastAck))
  have hk1 : c2.ecn.timer_hold = self3.ecn.timer_hold := by rw [hrest.1]; exact e9.1
  rw [hk1, d1]
  exact fhold

/-- **`w_rto_hold` for `goStep_adv`**, proved unconditionally (no clock-margin needed)
from `arrive_ack_with_full_held_deadline`, `est_arrive_ack_with_hold_kept`, and
`go_slice_rto_range`. -/
theorem est_adv_rto_hold {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64}
    (hRows : RowsInv mem laws config key s cs l)
    (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    (hest : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hiu : c.send.iss.val < c.send.una.val)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (hadv : c.send.una.val < ack.val)
    (hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val) :
    ack = c.send.max → c.ecn.timer_hold = true →
      c2.timers.retransmit = c.timers.retransmit → c2.timers.retransmit ≠ seq.FAR →
      ∃ t_arm, t_arm ≤ c.now.val ∧
        min (t_arm + max 1000 c2.rtt.rto.val) seq.FAR.val ≤ c2.timers.retransmit.val := by
  intro full hold _ _
  have hft : HasFourTuple c.state := hest.hasFourTuple
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have o_rlo := (hwf.connected hft).rto_min
  have o_rhi := (hwf.connected hft).rto_max
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hold2 : c2.ecn.timer_hold = true :=
    est_arrive_ack_with_hold_kept (bufLaw laws) (runsLaw laws) env.cold env.send_buf env.sacked
      env.iss_lo env.max_lim env.cong env.rtt_valid env.rtt_bounded env.flight_le hest hiu hgo
      hlift hadv hrange.2 hold
  have hdl := (TcpLayerTopDataGeneralGoTakesText.advKept_ack_adv (bufLaw laws) (runsLaw laws) env
    hgo ⟨hest.1, hest.kept⟩ hlift hrange (fun _ => hiu)).2.1 hadv full (Or.inr hold2)
  obtain ⟨_, _, _, hstep', hlift', -, hin, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have a_now : c2.now = c.now :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.now_eq _ _ _ _ (hin hrange)
  obtain ⟨-, t_rtt, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hm hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin
      hgeometry hfin hverd hbytes
  have rtoRange := TcpLayerTopDataGeneralGoHost.go_slice_rto_range (bufLaw laws) (runsLaw laws)
    env hm hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun hest.takesText hest.kept hrfin
    hgeometry hfin hverd hbytes hiu (hNB.rtt_min_floor at_ c hslot).2 o_rlo o_rhi
  have lo : 1000 ≤ c2.rtt.rto.val := by rw [← t_rtt]; exact rtoRange.1
  refine ⟨c.now.val, Nat.le_refl _, ?_⟩
  rw [a_now, core.num.U64.saturating_add_val_eq,
    TcpLayerTopDataGeneralGo.connRtoU64_val_far] at hdl
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp [seq.FAR, core.num.U64.MAX, U64.rMax]
  have hmax : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    simp [U64.max, U64.numBits]
  rw [hmax] at hdl
  rw [hfar] at hdl ⊢
  omega

/-- Once `Fld.snd_sync` holds on `procInc inc [Entry.received x m]` for a non-`TimeWait`
row whose SYN is acknowledged (`ISS < SND.UNA ≤ SND.MAX`), `adoptedZero` on
`inc.proto ++ [.received x]` agrees with `c'.send.window = 0#u64`. -/
theorem adoptedZero_of_snd_sync {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c' : conn.Conn B E} {l1 : List (CallsEv Msg)} {nm' : Nat}
    {inc : Inc Msg} {x : Rx} {m : RecvMore}
    (hsnd1 : Fld.snd_sync.holds lwB lwE l1 nm' c'
      (procInc inc [Entry.received x m]))
    (hft' : HasFourTuple c'.state) (hnot_tw : c'.state ≠ .TimeWait)
    (hiu' : c'.send.iss.val < c'.send.una.val)
    (hum' : c'.send.una.val ≤ c'.send.max.val) :
    adoptedZero inc.agreed (inc.proto ++ [.received x]) = true ↔ c'.send.window = 0#u64 := by
  have hp1 : (procInc inc [Entry.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoProcAlive.proto_procInc inc x m []]; exact List.append_nil _
  have ha1 : (procInc inc [Entry.received x m]).agreed = inc.agreed := rfl
  have hss := hsnd1 hft' (Nat.lt_of_lt_of_le hiu' hum')
  rw [hp1, ha1] at hss
  have hsa_t : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
    rw [hss.2.2.2.1]; exact decide_eq_true hiu'
  have hwnd_some :=
    TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked inc.agreed
      (inc.proto ++ [.received x]) hsa_t
  cases hw : (sndState inc.agreed (inc.proto ++ [.received x])).wnd with
  | none => rw [hw] at hwnd_some; cases hwnd_some
  | some w =>
    obtain ⟨_, _, hw_eq⟩ := hss.2.2.2.2.2.1 hnot_tw w.1 w.2.1 w.2.2 hw
    have hadz : adoptedZero inc.agreed (inc.proto ++ [.received x]) =
        (c'.send.window.val == 0) := by
      unfold adoptedZero effectiveWindow
      dsimp only
      rw [hw]
      simp only [Option.map_some, Option.any_some]
      rw [hw_eq]
    rw [hadz]
    constructor
    · intro hz
      have hzv : c'.send.window.val = 0 := by simpa using hz
      exact UScalar.eq_of_val_eq hzv
    · intro hz
      rw [hz]; rfl

/-- Receive-tail keep-alive and zero-window probe readback on an `Established` pre-FIN
`.accept` `.Go` slice (`heard` + `note_timestamp` + ECN + `arrive_text` + `owes`):
extracts `probes_unanswered`, `probe_answered`, `last_heard`, `keep_alive_from`, `idle`,
`send`, and `state` unconditionally via `IdleView`. -/
theorem est_tail_alive_fields {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l : List (CallsEv Msg)} {nm : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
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
    c'.state = c2.state ∧ c'.idle = c2.idle ∧ c'.send = c2.send ∧
      c'.probe_answered = c2.probe_answered ∧
      (c2.idle = .Off → c'.probes_unanswered = c2.probes_unanswered) ∧
      (c2.idle = .On →
        c'.probes_unanswered = 0#u8 ∧ c'.last_heard = c2.now ∧ c'.keep_alive_from = c2.now) := by
  open TcpLayerTopDataGeneralGo in
  open TcpLayerTopDataGeneralOpenBranch in
  open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec in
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
  obtain ⟨hkeep, -, -, -, -, -, h52⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, -, -, -, -, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  have h2recv : c2.recv = c.recv :=
    TcpLayerTopCloseArriveAckSyncSpec.AckInRange.recv_eq _ _ _ _ (hin2 hrange)
  obtain ⟨c3', hc3', hc3eq, -, -, -, -, -⟩ :=
    TcpLayerTopDataArriveAck.alive_heard_wake_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3base : c3.idle = c2.idle ∧ c3.send = c2.send ∧ c3.probe_answered = c2.probe_answered := by
    rw [hc3eq]; exact ⟨rfl, rfl, rfl⟩
  have v34 : IdleView c3 c4 := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hnext : c3.recv.next.val < seq.LIMIT.val := by
        rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact env.next_lim
      obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg hnext
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none =>
        intro hform; rw [hform]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | some q0 =>
        rcases q0 with ⟨_, _⟩
        rintro ⟨_, -, hform⟩
        rw [hform]
        split <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have v45 : IdleView c4 c5 := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨-, h54e⟩
    · obtain ⟨_, hm5, _, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [h54e]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  obtain ⟨shape, -, -, -, -, -, -, rt, -, -, idle6, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      ((TcpLayerTopDataGeneralGo.go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
      hwf hruns hroom hle hedge hrfin hsyn0
      (TcpLayerTopDataGeneralGo.fin0_any hseg hfin (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ))
      hbytes hgeometry hc6
  have h6st : c6.state = c2.state := by rw [shape]; exact h52
  have v56 : IdleView c5 c6 := by
    rw [shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, idle6, rt, rfl, rfl, rfl, rfl⟩
  obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
    have hcl6 : c6.state ≠ .Closed := by rcases (h5st.trans_eq (h6st.trans h52.symm)).takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl6)⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
  have v : IdleView c3 { c6 with incarnation.ack_owed := ao, owes := ow } :=
    ((v34.trans v45).trans v56).trans
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl⟩
  refine ⟨h6st, v.idle.trans h3base.1, v.send.trans h3base.2.1,
    v.probe_answered.trans h3base.2.2, fun hoff => ?_, fun hon => ?_⟩
  · have hc32 : c3 = c2 := by
      have h := hc3
      unfold alive.Conn.heard at h
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok] at h
      simp only [hoff, Bool.false_eq_true, ↓reduceIte] at h
      exact (TcpLayerArrive.ok_inj h).symm
    rw [v.probes_unanswered, hc32]
  · let heardRow : conn.Conn B E :=
      { c2 with incarnation := {
          c2.incarnation with
          keep_alive_owed := .No
          probes_unanswered := 0#u8
          last_heard := c2.now
          keep_alive_from := c2.now } }
    have hheard : alive.Conn.heard iR iM eR eM c2 c2.now =
        alive.Conn.arm_idle iR iM eR eM heardRow := by
      unfold alive.Conn.heard
      rw [TcpLayerTopDataArriveAck.alive_idle_on_spec, bind_ok]
      simp only [hon, ↓reduceIte, heardRow]
    have h := hc3
    rw [hheard] at h
    obtain ⟨_, _, harm, -⟩ := TcpLayerTopCloseArriveSpec.arm_idle_general_spec iR iM eR eM heardRow
    rw [harm] at h
    obtain rfl := (TcpLayerArrive.ok_inj h).symm
    exact ⟨v.probes_unanswered, v.last_heard, v.keep_alive_from⟩

/-- **Unconditional `Fld.alive_sync` on the `Established` pre-FIN `.accept` `.Go` slice**
(both advancing and same-ACK), proved from `RowReads` (`probe_sync` and `ka_off_probes`),
`arrive_ack_with_probe_answer_spec`, `zwp_of_probeSync`, `go_snd_sync`, and `alive_sync_proc`. -/
theorem est_proc_alive_sync {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hreads : RowReads c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
    Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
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
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, a_iss, a_una, a_max, -, -, -, a_now, -, -, -, -, -, a_idle,
    -, -, -, -, -, -, a_pu, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -⟩ := hin2 hrange
  obtain ⟨hans2, hzero2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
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
    have hsnd1 : Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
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
    hprobes hheard hzwp

end EstablishedDischarges

/-! ## Section 4: Discharged `Established` reaction & `ProcOut` producers -/

section EstablishedProcOut

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **`AdvReactionOk` for Reno advancing ACKs outside fast recovery** (`algorithm = .Reno`,
`ecn = .Off`, `prev_loss_end = 0`, `c.congestion.recovery ≠ .Fast`,
`c2.congestion.recovery ≠ .Fast`): discharged from `RowRecords` (`RowPathCong`) and
`open_go_rtt_bundle`, leaving only `honce` (`RttSamplingPossible`). -/
theorem est_adv_reno_reaction_ok {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hquiet : c2.congestion.recovery ≠ .Fast)
    (honce : ∀ (q : List UInt32) i s0 n,
      let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received xq])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received xq m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r) :
    ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false := by
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, cg, hcg, hc2cong, -, -⟩ := adv_open_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runsLaw laws) env.sacked hlim env.cong.1 hest hiu hgo hlift hadv hack_le hreno hnf hecn hprev
    hquiet
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin hverd hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc'cong : c'.congestion = c2.congestion := view.2.2.2.2.1
  have hopen : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val := by
    rw [hc'cong, hc2cong]; exact open_ack_step hcg
  have hcub : cubicOn (entries inc.log) = false := by
    rw [hmatch0.settings_sync.2.1, hreno]
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState (Or.inl hest))
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (ho0 (by omega)).1
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin hverd hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env (Or.inl hest) hgo).takesText (Or.inl hest)).hasFourTuple
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrng).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrng).2.2.2.2.2.2.2.2.2.2.1
  have max2 : c2.send.max = c.send.max := (hi0 hrng).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by
    rw [view.2.1, una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hnew : ∀ q, acksNew inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)) = true := by
    intro q
    let xq := openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv)
    have hsndq := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
      (m := m) (x := xq) (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) hiu hshift hseg hsyn hack
      rfl rfl hgo view.2.1 hft' hc'im
    have hunaq : (sndState inc.agreed (inc.proto ++ [.received xq])).una = UInt32.ofNat ack.val := by
      have h1 := hsndq.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc xq m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
      exact h1
    unfold acksNew
    rw [env.snd_una, hunaq, ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  obtain ⟨_, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec hnet hsyn
  exact adv_reaction_ok_open_all (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL
    hnf hnew hcub hopen
    (fun q optUrg => hrb.smss_cap hestL hrr (ce && ecnOn c) (sampOf c sg.stamps ack tv)
      (rttOf c sg.stamps ack tv) optUrg q)
    hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega)
    (fun q optUrg => adv_reaction_rest_open hmatch0 hft hestL
      (by rw [hest]; intro h0; cases h0) hcub hopen hss0.2.1 hss0.2.2.1 env.una_le_max
      (by have := env.flight_le; omega)
      (fun r hr => hrtt bts (ce && ecnOn c) q r hr) (honce q))

/-- Unconditional bound `c.send_cold.loss_flight ≤ 1073741821` for any established row in
fast recovery, read from the active loss episode's detection prefix in `HostReads`. -/
theorem est_adv_saved_loss_flight {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hft : HasFourTuple c.state)
    (hestL : established inc.agreed inc.proto = true)
    (hfast : c.congestion.recovery = .Fast) :
    c.send_cold.loss_flight.val ≤ 1073741821 := by
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  obtain ⟨_, _, _, _, _, fastEq, recovery, episodeSync, _⟩ := hmatch0.cong_sync hft hestL
  have active : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fastEq.mp hfast with recovering | episode
    · exact recovery recovering
    · exact episode
  obtain ⟨ep, recorded⟩ := Option.isSome_iff_exists.mp active
  have saved := (episodeSync ep recorded).2.1
  obtain ⟨before, _, _, occurrence, readFlight⟩ :=
    TcpLayerTopTimersTickRtoRmiLog.lossEpisode_flight_source inc.agreed (entries inc.log) recorded
  obtain ⟨_, log⟩ := TcpProtoSpec.SendStream.prefixes_split occurrence
  obtain ⟨net0, _, _, endpoint⟩ := valid
  have wire := endpoint.2.2.2.2.1
  have beforeEvents : ∀ pe ∈ withPrefix (proj before),
      EventOk net0 (tcpLocalConfigOf config.receive_bytes key) inc.agreed pe := by
    intro pe member
    apply wire.2.2.2.2.2.2.2.2.2.2
    rw [log, TcpProtoSpec.SendStream.proj_append]
    exact TcpProtoSpec.SendStream.withPrefix_append_mem member
  rw [← saved, readFlight]
  unfold flightSize
  dsimp only
  split
  · rename_i selected
    have width := TcpLayerTopDataUserHelpers.sndFlight_le_window_max_of_eventOk beforeEvents
      selected
    have control : (if (ourFinSeq (proj before)).isSome then (1 : Nat) else 0) ≤ 1 := by
      split <;> decide
    exact width.trans (by omega)
  · omega

/-- Discharged wrapper around `TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any`
for both `¬ advEntered` and `advEntered` (`entryReaction`), using the validity of
the selected active log to recover the round's saved loss-flight bound. -/
theorem est_adv_cong_sync_any {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l l' : List (CallsEv Msg)} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {x : Rx} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {ack : U64} {t : Nat} {optRtt optUrg : Option Nat} {reduced : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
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
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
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
  have valid : inc.Ok (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig :=
    (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_slice_any
    (l' := l') (nm' := slotRecordId at_ c') (m := m) (t := t) (optRtt := optRtt)
    (optUrg := optUrg) (reduced := reduced)
    (laws := laws) env hmatch0 valid hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun hest hrfin hgeometry hfin hverd hbytes hiu hact hlift hadv
    huna' hbudget

/-- Advance the CUBIC epoch across the ordinary ACK record or show that fast
recovery kept the epoch inactive. -/
theorem est_adv_cubic_sync {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {sg : arrive.Seg} {ack : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (last : cs (slotRecordId at_ c) = init ++ [inc])
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    (state : TcpLayerTopDataGeneralGoTakesText.AdvKept c sg) (issued : c.send.iss.val < c.send.una.val)
    (establishedOld : established inc.agreed inc.proto = true)
    (establishedRx : established inc.agreed (inc.proto ++ [.received x]) = true)
    (go : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (advances : c.send.una.val < ack.val) (within : ack.val ≤ c.send.max.val)
    (noEntry : ¬ advEntered c c2 ack) (noCut : ¬ eceCut c sg)
    (congestion : c'.congestion = c2.congestion) (cc : c'.cc = c2.cc)
    (algorithm : c'.settings.algorithm = c.settings.algorithm)
    (iss : c'.send.iss = c.send.iss) (una : c'.send.una = ack)
    (unaRx : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val) :
    rowCubicSync c' (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++
      [.congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩]))) := by
  have four : HasFourTuple c.state := state.hasFourTuple
  have live : c.state ≠ .TimeWait := state.takesText.ne_timeWait
  have notSynReceived : c.state ≠ .SynReceived := state.takesText.ne_synReceived
  have limit := env.una_le_max.trans_lt env.max_lim
  by_cases fast : c.congestion.recovery = .Fast
  · have saved := est_adv_saved_loss_flight reads last matched four establishedOld fast
    have sum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      have maximum := env.max_lim
      have bound : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
      rw [bound] at maximum
      omega
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, epoch, -⟩ :=
      TcpLayerTopDataGeneralGoAdvCongCc.adv_ack_fast_cases (runsLaw laws) env.sacked limit env.cong
        notSynReceived live issued go lifted advances within fast env.cold sum
    intro _ _ active
    rw [cc] at active
    exact ((matched.cubic_sync four live (epoch active)).2.2.1 fast).elim
  have quiet : c2.congestion.recovery ≠ .Fast := fun h => noEntry ⟨h, fun ⟨h0, _⟩ => fast h0⟩
  obtain ⟨⟨old, oldRecord, oldWindow, oldThreshold, oldMss⟩, _, _, _, _, syncFast, _⟩ :=
    matched.cong_sync four establishedOld
  have noLoss := fun h => fast (syncFast.mpr h)
  have noRecovery : inRecovery inc.agreed (entries inc.log) = false := by
    cases recovery : inRecovery inc.agreed (entries inc.log)
    · rfl
    · exact (noLoss (Or.inl recovery)).elim
  have noEpisode : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases episode : (lossEpisode inc.agreed (entries inc.log)).1
    · rfl
    · exact (noLoss (Or.inr (by rw [episode]; rfl))).elim
  have counted : ((sndState inc.agreed (inc.proto ++ [.received x])).una -
      (sndState inc.agreed inc.proto).una).toNat = ack.val - c.send.una.val := by
    rw [unaRx, env.snd_una]
    exact TcpLayerTopDataProcPos.ofNat32_sub_toNat advances.le (by have := env.flight_le; omega)
  have newAck : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32, counted, Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have enable : c.settings.algorithm = .Cubic → cubicOn (entries inc.log) = true := by
    intro cubic
    have read := matched.settings_sync.2.1
    rw [cubic] at read
    exact read
  let head : List (Entry Msg) := headEs x.t optRtt optUrg
  let record : Entry Msg :=
    .congestion x.t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  let inc' := procInc inc (Entry.received x m :: (head ++ [record]))
  have quietHead (e : Entry Msg) (member : e ∈ head) :
      (∀ y n, e ≠ .received y n) ∧ (∀ k cv, e ≠ .congestion k cv) ∧
      (∀ k, e ≠ .timerExpired k) ∧ (∀ k cv, e ≠ .idleRestart k cv) := by
    obtain ⟨kind, noRecord⟩ :=
      TcpLayerTopDataGeneralGoAdvCong.headEs_quiet3 x.t optRtt optUrg e member
    rcases kind with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact ⟨(fun _ _ => nofun), noRecord, (fun _ => nofun), (fun _ _ => nofun)⟩
    · exact (noRecord _ _ rfl).elim
  have beforeRecord : congestionNow (entries inc.log ++ Entry.received x m :: head) = some old := by
    rw [show entries inc.log ++ Entry.received x m :: head =
        (entries inc.log ++ [Entry.received x m]) ++ head by simp,
      TcpLayerTopDataGeneralGoAdvCong.congestionNow_append_noCong _ head
        (fun e member => (quietHead e member).2.1) (fun e member => (quietHead e member).2.2.2),
      TcpLayerTopDataProcSnd.congestionNow_snoc_rx]
    exact oldRecord
  have log : entries inc'.log = (entries inc.log ++ Entry.received x m :: head) ++ [record] := by
    rw [show inc' = procInc inc (Entry.received x m :: (head ++ [record])) from rfl,
      TcpLayerTopDataGeneralGoLog.procInc_entries]
    simp [List.append_assoc]
  have establishedNew : established inc'.agreed inc'.proto = true := by
    change established inc.agreed (proj (entries inc'.log)) = true
    rw [log, show (entries inc.log ++ Entry.received x m :: head) ++ [record] =
        (entries inc.log ++ [Entry.received x m]) ++ (head ++ [record]) by simp]
    apply TcpLayerTopDataGeneralGoAdvRtt.established_append_react
    · intro e member
      rcases List.mem_append.mp member with headMember | tailMember
      · simp only [head, headEs, List.mem_append] at headMember
        rcases headMember with sample | urgent
        · cases optRtt with
          | none => simp [optEntry] at sample
          | some rtt => exact Or.inl ⟨x.t, rtt, List.mem_singleton.mp sample⟩
        · exact TcpLayerTopDataGeneralGo.reactEntry_optUrgent optUrg x.t e urgent
      · have eq := List.mem_singleton.mp tailMember
        exact Or.inr (Or.inr (Or.inl ⟨_, _, eq⟩))
    · rw [TcpProtoSpec.SendStream.proj_append]
      exact establishedRx
  have retained : c'.congestion.recovery ≠ .Fast := by rwa [congestion]
  change rowCubicSync c' inc'
  refine TcpLayerTopCubicSync.rowCubicSync_ack_record (inc' := inc') (t := x.t)
    matched.cubic_sync four live fast retained
    oldRecord oldWindow oldThreshold oldMss enable newAck noRecovery noEpisode
    (fun e member => ⟨(quietHead e member).1, (quietHead e member).2.1, (quietHead e member).2.2.1⟩)
    beforeRecord rfl log establishedNew algorithm iss (by rw [una]; exact advances.le)
    (by rw [una]; omega) ?_
  rcases TcpLayerTopDataGeneralGoAdvCongCc.adv_open_epoch (runsLaw laws) env.sacked limit env.cong
      notSynReceived live env.next_lim env.send_shift go lifted advances within fast quiet env.cold
      noCut with ⟨epoch, window⟩ | ⟨reno, epoch⟩ | ⟨bytes, cubic, bound, ack', rtt, now', app, call⟩
  · exact Or.inl ⟨by rw [cc]; exact epoch, by rw [congestion]; exact window⟩
  · exact Or.inr (Or.inl ⟨reno, by rw [cc]; exact epoch⟩)
  · exact Or.inr (Or.inr ⟨bytes, ack', rtt, now', app, cubic,
      by rw [congestion, cc]; exact call, by rwa [counted]⟩)

theorem adv_open_fields {P : Fld → Prop} (haor : P .ack_owed_read)
    (h1 : P .cong_sync) (h2 : P .ecn_sync) (h3 : P .owed_sync) (h4 : P .alive_sync)
    (h5 : P .tw_retransmit_clear) (h6 : P .settings_reads) (h7 : P .crossing_offers)
    (h8 : P .kept_fin_backed) (h9 : P .syn_recv_crossing_offer) (cubic : P .cubic_sync)
    (h10 : P .early_fin_below_edge) (hsc : P .stream_closed) (hsato : P .syn_ack_ts_offer) :
    ∀ f : Fld, f ≠ .snd_sync → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .karn_sync → f ≠ .in_names → f ≠ .pair_eq → f ≠ .early_above_next →
      f ≠ .receive_mss_ok → f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max → f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack →
      f ≠ .syn_probe_unanswered →
      f ≠ .sent_le_now → f ≠ .fin_sent_iff → f ≠ .no_abort_call → f ≠ .fin_called_iff →
      f ≠ .settings_sync → f ≠ .path_room → f ≠ .our_syns_ws → f ≠ .rx_ack_window_sync →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_owed_rst →
      f ≠ .listening_eq → f ≠ .phase_eq →
      f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync →
      f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor → f ≠ .state_sync →
      f ≠ .live_sync → f ≠ .agreed_sync → f ≠ .ts_sync → f ≠ .ack_timer_unacked →
      f ≠ .no_pending_obl → f ≠ .ack_allowance_sync → f ≠ .sent_before →
      f ≠ .rto_sync → f ≠ .retrans_timer_ge_lastSend → f ≠ .retrans_sync → f ≠ .urgent_sync →
      f ≠ .last_send_rto → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest →
      P f := by
  intro f
  cases f <;> intros <;> first | assumption | contradiction

/-- **Discharged `ProcOut` + `ContainsEstimate` producer on the `Established` pre-FIN
`.accept` advancing-ACK slice** (both outside and inside fast recovery when `¬ advEntered`,
without `eceCut`): wires `goStep_adv` with `open_go_rtt_bundle`, `open_go_records_bundle`,
`est_adv_rto_hold`, `est_adv_karn_covered`, `advancing_ack_rto_sync`,
`est_adv_cong_sync_any`, `adv_kept_fin_backed`, `adv_tail_fields`, `est_proc_alive_sync`,
`adv_owed_sync`, and `adv_ecn_sync_slice_nocut`, leaving only `hreact` (`AdvReactionOk`)
and `hclock` (clock RTO margins). -/
theorem est_adv_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net bts (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (hbts : bts = tcpOcts bytes.val)
    (hrep : TcpSegmentRfc.Rep decoded.options arv.segment.options)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hno_ent : ¬ advEntered c c2 ack)
    (hncut : ¬ eceCut c sg)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- Remaining slice sub-obligations:
    (hreact : ∀ q (optUrg : Option Nat),
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        (openRx c c.now.val bts arv .process (ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        m (rttOf c sg.stamps ack tv) optUrg
        (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
        false)
    (_hclock : c.now.val + c.rtt.rto.val < seq.FAR.val ∧
      c.now.val + c'.rtt.rto.val < seq.FAR.val) :
    ∃ (c5 c6 : conn.Conn Bf Rn),
      let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)
      let samp := sampOf c sg.stamps ack tv
      let optRtt := rttOf c sg.stamps ack tv
      let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
      let cv : CongestionVars :=
        ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
      let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
      let es := burstEs x.t optRtt optUrg (some cv) false
      let rest := advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false []
      let inc' := procInc inc (Entry.received x m :: es)
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m rest inc' optUrg ∧
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hwf := hRows.slot_wf at_ c hslot
  have hun_nx := (hwf.connected hft).una_le_next
  have hle := (hwf.connected hft).next_le_edge
  have hedge := (hwf.connected hft).edge_lt_limit
  have hroom := (hwf.connected hft).window_storage
  have hedge' : c.recv.edge.val < seq.LIMIT.val := Nat.lt_of_lt_of_le hedge (Nat.sub_le _ _)
  have hiu : c.send.iss.val < c.send.una.val := by
    have hne := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra hge
    have heq : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases hne heq with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  obtain ⟨hseg, hbytes, hdata, -⟩ :=
    segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec hnet hsyn
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  let samp := sampOf c sg.stamps ack tv
  let optRtt := rttOf c sg.stamps ack tv
  let cv : CongestionVars :=
    ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩
  have hnfr := no_further_reactions config.receive_bytes key net inc.agreed inc.start.isReopened
  have hhold := est_adv_rto_hold hRows hNB hslot hmatch0 env hseg hrst hsyn hack hgo hrun
    (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hiu hlift hadv ⟨hlo, hhi⟩
  have hkarn := est_adv_karn_covered env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hiu hlift hadv hhi
  obtain ⟨c5, c6, h6, hk, hearly, -, hstep_adv⟩ :=
    TcpLayerTopDataGeneralGoAdvReact.goStep_adv (s' := s')
      hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
      hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) hlift hadv (fun h _ => hce_back h) hnet m
      hlocal hret samp (fun q sample hs => hsamp bts (ce && ecnOn c) q sample hs)
      (fun q => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩)
      ⟨hdst, hsrc, hloc⟩ hdispatch hrb.old_deadlines optRtt (some cv) false hreact []
      (hnfr [] c.now.val).1 (fun _ _ => (hnfr _ 0).2.2) hhold hkarn (w_rtt_native_of hadv htv)
      (hnfr [] 0).2.1 hrb.w_rtt_contained hclk hnow' hrec.2.1.shift_off (fun _ _ h => nomatch h)
  rw [TcpLayerTopDataGeneralGo.text_keeps_no_fin (bufLaw laws) (runsLaw laws) hmatch0 hk (Or.inl hest)
    hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hsyn hfin0 hrfin hbytes hnoKept h6,
    Option.toList, List.append_nil] at hstep_adv
  refine ⟨c5, c6, ?_⟩
  obtain ⟨_, hfinish0⟩ := hstep_adv
  have hfinish := fun hf => hfinish0 hf (fun hia' => absurd hia' (TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest))
  let q := boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len)
  let optUrg := TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg
  let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
  let es := burstEs x.t optRtt optUrg (some cv) false
  have hes_eq : burstEs x.t optRtt optUrg (some cv) false ++ ([] : List (Entry Msg)) =
      headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] := by
    simp [burstEs, headEs, optEntry, optCwnd, List.append_assoc]
  have hreact_es : ∀ e ∈ headEs x.t optRtt optUrg ++ [Entry.congestion (Message := Msg) x.t cv],
      ReactEntry e := by
    intro e he
    simp only [headEs, List.mem_append, List.mem_singleton] at he
    rcases he with (he | he) | rfl
    · cases hr : optRtt with
      | none => simp only [hr, optEntry] at he; cases he
      | some r =>
        simp only [hr, optEntry, List.mem_singleton] at he
        exact Or.inl ⟨x.t, r, he⟩
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        exact Or.inr (Or.inl ⟨x.t, n, he⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x.t, cv, rfl⟩))
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState (Or.inl hest))
    (by rw [hcs_nm]; simp) hmatch0 hiu env.una_le_max
  obtain ⟨t_st, -⟩ :=
    est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
      hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  have hft' : HasFourTuple c'.state := by rw [t_st]; exact ((TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env (Or.inl hest) hgo).takesText (Or.inl hest)).hasFourTuple
  obtain ⟨view, t_rtt, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest)
      hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  obtain ⟨_, _, _, _, _, _, _, _, _, _, observation⟩ :=
    TcpLayerTopDataGeneralGoHost.advancing_ack_send_readback
      (bufLaw laws) (runsLaw laws) env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hgo hlift hadv view
  have observed : TcpLayerTopCloseArriveAckSpec.AckRttObservation
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg.stamps ack c'.rtt env.rtt_valid := by
    rw [t_rtt]; exact (observation hiu).2
  simp only [ackView, Prod.mk.injEq] at view
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, _, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hfl
  rw [hgo] at hs0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [hlift] at hl0; obtain rfl := TcpLayerArrive.ok_inj hl0
  have iss2 : c2.send.iss = c.send.iss := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.1
  have una2 : c2.send.una = ack := by
    rw [(hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.1]; simp [hadv]
  have max2 : c2.send.max = c.send.max := (hi0 ⟨hlo, hhi⟩).2.2.2.2.2.2.2.2.2.2.2.1
  have hc'una : c'.send.una = ack := by rw [view.2.1]; exact una2
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [view.2.1, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := TcpLayerTopDataGeneralGoAckSndRow.go_snd_sync (l := l) (nm := slotRecordId at_ c)
    (m := m) (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) hiu hshift hseg hsyn hack
    rfl rfl hgo view.2.1 hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hestAfter : established inc.agreed (inc.proto ++ [.received x]) = true := by
    have hsa' : (sndState inc.agreed (inc.proto ++ [.received x])).synAcked = true := by
      have h1 := hsnd1.2.2.2.1
      rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
        show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una,
        view.2.1, iss2] at h1
      exact h1.trans (decide_eq_true (hiu.trans hadv))
    obtain ⟨hpeer, -⟩ := TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x
      hsyn
    unfold established; rw [hpeer, env.peer_syn, hsa']; rfl
  let suffix : List (Entry Msg) := optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
    [Entry.congestion x.t cv]
  have hsuf_react : ∀ e ∈ suffix, ReactEntry e := by
    intro e he
    apply hreact_es e
    simp only [headEs, suffix, List.append_assoc] at he ⊢
    exact List.mem_append_right _ he
  have hsuf_nortt : ∀ e ∈ suffix, e.isRtt = false := by
    intro e he
    simp only [suffix, List.mem_append, List.mem_singleton] at he
    rcases he with he | rfl
    · cases hu : optUrg with
      | none => simp only [hu, optEntry] at he; cases he
      | some n =>
        simp only [hu, optEntry, List.mem_singleton] at he
        rw [he]; rfl
    · rfl
  have hrto_est := TcpLayerTopDataGeneralGoAdvRtt.advancing_ack_rto_sync
    (l' := l) (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (es2 := suffix)
    hmatch0 hft hestL hestAfter hsuf_react hsuf_nortt observed htv (w_rtt_native_of hadv htv tv htv)
    (hNB.rtt_min_floor at_ c hslot).2 hrb.w_rtt_contained
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs x.t optRtt optUrg ++
        [Entry.congestion x.t cv]))).rto ≤ (c'.rtt.rto.val : Rat) := by
    have h0 := (hrto_est.1 hft').1
    have hsp : optEntry optRtt (Entry.rtt x.t) ++ suffix =
        headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] := by
      simp [headEs, suffix, List.append_assoc]
    rw [TcpLayerTopDataGeneralGoLog.procInc_entries, hsp] at h0
    exact h0
  obtain ⟨hst', hset_reads, htw_clear, hAlgorithm⟩ :=
    TcpLayerTopDataGeneralGoAdvTailFields.adv_tail_fields (l' := l ++ procEv (slotRecordId at_ c)
      inc.pair x m :: advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (nm' := slotRecordId at_ c') (x := x) (m := m)
      (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
      (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge' hseg
      hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hreact_es
  have hni : ¬ TcpLayerTopDataGeneralGoTakesText.IssAdv c sg := TcpLayerTopDataGeneralGoTakesText.IssAdv.not_of_established hest
  have hcong := (est_adv_cong_sync_any
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (reduced := false)
    hR hRows hslot hcs_nm hmatch0 env hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin
    (Or.inl hverd) hbytes rfl hlift hadv huna'
    (fun hent => absurd hent hno_ent)).1 hno_ent
  have hecn := TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_sync_slice_nocut
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg)
    (cv := cv) (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hiu rfl rfl rfl hlift hadv
    huna' hrb.ecn_off_quiet hncut hrto' hno_ent rfl
  have howed := TcpLayerTopDataGeneralGoProcFields.adv_owed_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (nm' := slotRecordId at_ c') (x := x) (m := m)
    (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring hwf.early_runs hroom hle hedge'
    hseg hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hun_nx
      (hrec.2.1.synack_head hft (by rw [hest]; intro h0; cases h0))
      (by have := env.iss_le_una; omega) rfl rfl rfl
    hreact_es
  have halive := est_proc_alive_sync
    (l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
      advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
    (x := x) (m := m) (es := headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv])
    hR hRows hslot hcs_nm hmatch0 hrec.2.1 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
    hfin (Or.inl hverd) hbytes rfl rfl rfl hreact_es
  have hkept := TcpLayerTopDataGeneralGoProcFields.adv_kept_fin_backed hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) (fun h _ => hce_back h) hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hefin := TcpLayerTopDataGeneralGoProcFields.adv_early_fin_below_edge hRows hslot hmatch0 env
    hrecv hseg hdisc hce hrst hsyn hack hgo hrun (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) (fun h _ => hce_back h) hbytes
    hdata samp (fun q0 sample hs => hsamp bts (ce && ecnOn c) q0 sample hs)
  have hco : Fld.crossing_offers.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
    intro _ he
    have hestP : established inc.agreed
        (inc.proto ++ [.received x] ++
          proj (headEs x.t optRtt optUrg ++ [Entry.congestion (Message := Msg) x.t cv])) =
        established inc.agreed (inc.proto ++ [.received x]) := by
      unfold established
      have hcw := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact_es
      rw [TcpLayerTopDataGeneralGoAdvRow.peerSyn_cwnd _ _ hcw,
        TcpLayerTopDataGeneralGoAckObs.sndState_cwnd _ _ _ hcw]
    rw [show (procInc inc _).agreed = inc.agreed from rfl,
      TcpLayerTopDataGeneralGoAckObs.proto_procInc, hestP, hestAfter] at he
    cases he
  have hkept' : Fld.kept_fin_backed.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    hkept _ _ _
  have hefin' : Fld.early_fin_below_edge.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    hefin _ _ _
  have hsrco : Fld.syn_recv_crossing_offer.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m ::
        (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
    intro hsr
    rw [t_st, (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
      (Or.inl hest) hgo).eq_of_ne (by rw [hest]; intro e; cases e), hest] at hsr
    cases hsr
  have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
        advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
      (slotRecordId at_ c') c'
      (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) :=
    est_adv_cubic_sync hR hcs_nm hmatch0 env (TcpLayerTopDataGeneralGoTakesText.AdvKept.of_established hest) hiu hestL hestAfter hgo hlift hadv hhi hno_ent hncut
      view.2.2.2.2.1 view.2.2.2.2.2.1 hAlgorithm (by rw [view.2.1, iss2]) hc'una huna'
  have hres := hfinish (fun f => by
    rw [hes_eq]
    have hnew : acksNew inc.agreed inc.proto x = true := by
      unfold acksNew
      rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
      simp only [TcpProtoSpec.Before.lt32,
        TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
          (by have := env.flight_le; omega),
        Bool.and_eq_true, decide_eq_true_eq]
      have := env.flight_le
      constructor <;> omega
    have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
          advRest (slotRecordId at_ c) x.t optRtt optUrg (some cv) false [])
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))) := by
      show StreamClosed (network inc.pair) inc.agreed
        (entries (procInc inc (Entry.received x m ::
          (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv]))).log)
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries, show headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] =
        burstEs x.t optRtt optUrg (some cv) false by simpa using hes_eq.symm]
      have hne : c.state ≠ .TimeWait := fun h => by
        rw [hest] at h; cases h
      have hnsr : c.state ≠ .SynReceived := fun h => by
        rw [hest] at h; cases h
      refine TcpLayerTopStreamClosedRx.sc_rx_burst hmatch0 hft hne
        (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg hiu hncut rfl _)
        (Or.inr ?_)
      obtain ⟨⟨pc0, hpc0, hpcw, -, -⟩, -, -, -, -, hfast, -⟩ := hmatch0.cong_sync hft hestL
      by_cases hf : c.congestion.recovery = .Fast
      · right
        exact TcpLayerTopStreamClosedRx.deflation_of_recovery
          (TcpLayerTopStreamClosedRx.headEs_noCong _ _ _) hnew (hfast.mp hf)
      · left
        intro pc hpc
        rw [hpc0] at hpc
        cases hpc
        rw [hpcw]
        show c.congestion.cwnd.val ≤ c'.congestion.cwnd.val
        rw [view.2.2.2.2.1]
        exact TcpLayerTopStreamClosedRx.adv_noCut_cwnd_ge (runsLaw laws) env.sacked
          (Nat.lt_of_le_of_lt env.una_le_max env.max_lim) env.cong hnsr hne env.next_lim
          env.send_shift hgo hlift hadv hhi hf (fun h2 => hno_ent ⟨h2, fun h => hf h.1⟩) env.cold
          hncut (hrec.2.1.cwnd_le_largest hft).1
    exact adv_open_fields (hsc := hsc) (haor := TcpLayerTopDataGeneralGoAckObs.ackOwedRead_procInc _ _ _ _ hreact_es) (hsato := by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 : c'.send.iss.val = c.send.iss.val := by rw [view.2.1, iss2]
        have h4 := congrArg UScalar.val hc'una
        omega) hcong hecn howed halive htw_clear hset_reads hco hkept' hsrco hcubic hefin' f)
  dsimp only at hres ⊢
  rw [List.append_nil] at hres
  exact hres

/-- The host events of the optional urgent report and the reaction after a
receive are the connection events of their entries. -/
theorem toHostLog_urgentRest (nm t : Nat) (u : Option Nat) (rs : List (Entry Msg)) :
    toHostLog ((match u with
      | none => []
      | some n => [.queueReport nm t (.urgent n)] : List (CallsEv Msg)) ++
        rs.map (reactCall nm)) =
      (optEntry u (fun n => Entry.report t (.urgent n)) ++ rs).map
        fun e => HostEv.conn nm (TcpLayerTopDataGeneralGoReads.reactTag e) := by
  rw [toHostLog_append, TcpLayerTopDataGeneralGoReact.toHostLog_reactCalls, List.map_append]
  congr 1
  cases u <;> simp [optEntry, toHostLog, TcpLayerTopDataGeneralGoReads.reactTag]

/-- **`ProcOut` + `ContainsEstimate` on the `Established` same-ACK `.accept` slice** for
any `net : Network` (fixing `take_general_go_slice_react`'s network direction so
`net = netSwap (TcpSegmentRfc.netOf netR)` works directly). With or without URG:
the record's new last log is the arrival, its optional urgent report `u` (none
without URG) and the quiet reaction `rs`; `hfields` names the open fields for
every such `u`. -/
theorem est_same_ack_procOut_react {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {traceNet : Network}
    {tolPpm : Nat}
    {x : Rx} {rs : List (Entry Msg)}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment)
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg)
    (history : TcpLayerArrive.KeptFin c →
      ValidTraceUntimed cfgOf secret traceNet tolPpm inc.agreed inc.proto)
    (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hnoadv : lt32 (UInt32.ofNat c.send.una.val) arv.segment.header.ack = false)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hfresh : (tcpHostForm config.receive_bytes key).Recoverable l
        ((tcpHostForm config.receive_bytes key).clock l now) →
      ∀ idx r, inc.proto[idx]? = some (.received r) →
        needsAck inc.agreed (inc.proto.take idx) r = true →
        r.t + ackDelayMs ≤ (tcpHostForm config.receive_bytes key).clock l now →
        (∃ k tx, idx < k ∧ k < inc.proto.length ∧ inc.proto[k]? = some (.sent tx) ∧
          tx.t < r.t + ackDelayMs ∧ acksRx inc.agreed (inc.proto.take idx) r tx = true) ∨
        AckDeferredBelow l (slotRecordId at_ c) r)
    (hrs : ∀ e ∈ rs, QuietReact e) (hrt : ∀ e ∈ rs, e.time = c.now.val)
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs)
    (hx : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    (hfields : ∀ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) →
      ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f ≠ .in_names → f ≠ .pair_eq → f ≠ .no_pending_obl → f ≠ .no_owed_rst →
      f ≠ .not_ended → f ≠ .not_awaiting_rst → f ≠ .not_pending_abort → f ≠ .no_abort_call →
      f ≠ .sent_le_now → f ≠ .rcv_sync → f ≠ .recv_buf_bytes → f ≠ .recv_early_bytes →
      f ≠ .listening_eq → f ≠ .agreed_scaling_sync → f ≠ .agreed_sack_sync → f ≠ .repair_sack_sync → f ≠ .fin_called_iff → f ≠ .fin_sent_iff →
      f ≠ .phase_eq → f ≠ .live_sync →
      f ≠ .early_above_next → f ≠ .state_sync →
      f ≠ .rx_ack_window_sync → f ≠ .rx_urgent_sync → f ≠ .rx_urgent_floor →
      f ≠ .sent_before → f ≠ .written_eq → f ≠ .send_buf_bytes →
      f ≠ .listen_sync → f ≠ .syn_sent_syns → f ≠ .syn_recv_passive →
      f ≠ .syn_recv_reopened → f ≠ .syn_recv_not_resumed → f ≠ .syn_recv_listen_carried →
      f ≠ .fin_in_closing → f ≠ .syn_unacked_no_text → f ≠ .syn_unacked_fin_sent → f ≠ .syn_unacked_syn_acks → f ≠ .syn_ack_ts_stamps → f ≠ .syn_sent_edge → f ≠ .syn_ack_peer_sync →
      f ≠ .tw_una_max →
      f ≠ .unsent_syn_no_syns → f ≠ .ecn_setup_syn_ack → f ≠ .syn_probe_unanswered →
      f ≠ .receive_mss_ok → f ≠ .path_room → f ≠ .our_syns_ws →
      f ≠ .agreed_sync → f ≠ .rto_sync →
      f ≠ .settings_sync → f ≠ .urgent_sync → f ≠ .last_send_rto →
      f ≠ .kept_fin_backed → f ≠ .early_fin_below_edge → f ≠ .tw_retransmit_clear → f ≠ .settings_reads → f ≠ .crossing_offers →
      f ≠ .syn_recv_crossing_offer → f ≠ .unacked_rx_le → f ≠ .probe_at_sync →
      f ≠ .early_last_newest →
      f.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m ::
          ((match u with
            | none => []
            | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
            rs.map (reactCall (slotRecordId at_ c))))
        (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m ::
          (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))))
    (contained : TcpLayerTopRowRecovery.RtoEst c inc)
    (hreads : RowReads c inc)
    (hloss : ∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)
    (hsettle : c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      ∃ e ∈ rs, (∃ t r, e = .rtt t r) ∨ (∃ t y, e = .lossDetected t y)) :
    ∃ u : Option Nat, (arv.segment.header.flags.urg = false → u = none) ∧
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now)
        at_ c c' init inc x m
        ((match u with
          | none => []
          | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
          rs.map (reactCall (slotRecordId at_ c)))
        (procInc inc (Entry.received x m :: (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs)))
        u ∧
      (RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
        RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
          (rtoAfter tcpEndpointConfig.rto
            (procInc inc (Entry.received x m ::
              (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).agreed
            (entries (procInc inc (Entry.received x m ::
              (optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs))).log)).estimate) := by
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, hurgp⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have h_cold_mask_sound : ColdMaskSound c' := by
    have hwf := hRows.slot_wf at_ c hslot
    have hle := (hwf.connected hft).next_le_edge
    have hedge := (hwf.connected hft).edge_lt_limit
    exact TcpLayerTopDataGeneralGoHost.go_slice_cold_mask_sound (bufLaw laws) (runsLaw laws) env
      hwf.recv_ring hwf.early_runs hle (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hverd hbytes
  obtain ⟨hready, t_st, t_agr, t_reset, -, t_r2s, t_tso, t_ends, t_rep, t_gen, t_slen,
    t_fin, t_len, t_un, t_nm, -, -, -, -, t_iss, t_una, -, -, t_rtt, -, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history
      hfin hverd hnoadv hce_back hbytes hdata none (fun _ _ hs => nomatch hs)
  have hnss : c.state ≠ .SynSent := TcpLayerTopDataGeneralGoTakesText.TakesText.ne_synSent hest
  have hiss_max : c.send.iss.val < c.send.max.val :=
    TcpLayerTopDataGeneralEnvTrace.iss_lt_max_of_slot hRows hR hslot
      (TcpLayerTopDataGeneralGoTakesText.TakesText.openEnvState hest) (by rw [hcs_nm]; simp) hmatch0
  -- an ACK of nothing new leaves `established` as it was
  have hestSame : established inc.agreed (inc.proto ++ [.received x]) =
      established inc.agreed inc.proto :=
    TcpLayerTopDataProcRetransObs.established_snoc_rx_noadv _ _ _ (by rw [hx]; exact hsyn)
      (by rw [hx, env.snd_una]; exact hnoadv)
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have hports : ∀ q, ConnectionPortsOk (inc.proto ++
      [.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none)]) :=
    fun _ => connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩
  have hactive : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh), (by rw [hcs_nm]; simp), hmatch0⟩
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    TcpLayerTopDataArrivePrep.targetsRow_dispatch_tcb hR hactive
      (by rcases hest with e | e | e <;> simp [IsOpenDataState, e]) arv hingress
  have hlocal : m.localAddress = net.localAddress :=
    hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm
  obtain ⟨c5, c6, -, -, hearly, hkept, hout⟩ := TcpLayerTopDataGeneralGoReact.goStep_slice_react (s' := s')
    (hcompat := fun _ => TcpLayerTopDataGeneralGo.crossingAckCompatible_of_row hRows hslot hft hnss
      hmatch0 env (fun _ hoff => hreads.shift_off hft hnss hoff))
    hrel hR hRows hslot hcs_nm hmatch0 env hnow hrecv hseg hdisc hce hrst hsyn hack hgo hrun
    hest hkf1 hrfin hgeometry history hfin hverd hurgp hnoadv hce_back hbytes
    hdata hnet m hlocal hret none
    (fun _ _ hs => nomatch hs) hports ⟨hdst, hsrc, hloc⟩ hdispatch hfresh rs
    (fun e he => ⟨quietReact_reaction (hrs e he), hrt e he⟩) hstep hsettle hloss
  -- without URG there is no urgent report
  have hu_none : arv.segment.header.flags.urg = false →
      TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = none := by
    intro hurg
    have mask : (sg.flags &&& arrive.URG) = 0#u8 :=
      TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_urg sg.flags)
        (by rw [← hseg.flags]; exact hurg)
    unfold TcpLayerTopDataGeneralGoTextUrg.urgentReport TcpLayerTopDataGeneralGoTextUrg.urgentNotify
    simp [mask]
  have hx6 : x = openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c6.early.rows) c6.early.len) ++
          (keptPeerFin c6).toList) none := by
    rw [hx, hearly, hkept]
  rw [← hx6] at hout
  obtain ⟨-, hnp2, himp⟩ := hout
  generalize TcpLayerTopDataGeneralGoTextUrg.urgentReport c5 c6 sg = u at hu_none hnp2 himp
  -- the record's new last log and the host's events
  let es : List (Entry Msg) := optEntry u (fun n => Entry.report x.t (.urgent n)) ++ rs
  let rest : List (CallsEv Msg) :=
    (match (generalizing := false) u with
      | none => []
      | some n => [.queueReport (slotRecordId at_ c) x.t (.urgent n)] : List (CallsEv Msg)) ++
      rs.map (reactCall (slotRecordId at_ c))
  let inc' := procInc inc (Entry.received x m :: es)
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
  have hinc' : inc' = procInc inc (Entry.received x m :: es) := rfl
  have hl' : l' = l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest := rfl
  have hesQ : ∀ e ∈ es, QuietEntry e := urgent_quiet_entries x.t u rs hrs
  have hnp' : NoPendingEndpointObligations tcpEndpointConfig inc'.agreed
      (entries inc'.log) inc'.start.isReopened := hnp2
  have hact : x.d.action = .process := by rw [hx]; rfl
  have hphase : phase inc.agreed inc.proto = .synchronized := by
    rw [hmatch0.phase_eq]; unfold rowPhase; rcases hest with e | e | e <;> rw [e]
  obtain ⟨-, -, -, howed⟩ : ended (inc.proto ++ [.received x]) = false ∧
      awaitingRstClose (inc.proto ++ [.received x]) = false ∧
      (∀ o, TcpProtoSpec.Reply.rst o ∉
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x])) ∧
      (rxInWin c arv.segment = true →
        TcpProtoSpec.owedReplies inc.agreed (inc.proto ++ [.received x]) =
          TcpProtoSpec.owedReplies inc.agreed inc.proto) := by
    rcases hverd with hacc | ⟨hout, -⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_open
        inc.agreed inc.proto x hact (by rw [hx]; exact hacc) hphase hmatch0.not_ended
      exact ⟨a1, a2, by rw [a4]; exact hmatch0.no_owed_rst, fun _ => a4⟩
    · obtain ⟨a1, a2, -, a4⟩ := TcpLayerTopDataProcSnd.ended_and_owed_snoc_process_outside
        inc.agreed inc.proto x hact (by rw [hx]; exact hout) hphase hmatch0.not_ended
      refine ⟨a1, a2, fun o ho => ?_, fun h0 => by rw [rxInWin_of_outside hout] at h0; cases h0⟩
      rw [a4, List.mem_append] at ho
      rcases ho with ho | ho
      · exact hmatch0.no_owed_rst o ho
      · simp at ho
  have hreact : ∀ e ∈ es, ReactEntry e := fun e he => quietEntry_react (hesQ e he)
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hreact
  have hproto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
    rw [hinc', TcpLayerTopDataGeneralGoAckObs.proto_procInc]
  have hagreed : inc'.agreed = inc.agreed := by rw [hinc']; rfl
  have h_owed_conn_replies : TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] →
      RowReadyOrDeferred c' := by
    intro hne
    cases hin : rxInWin c arv.segment
    · exact Or.inl (TcpLayerTopDataGeneralGo.goStep_slice_recv_tail_untaken hRows hslot hmatch0 env
        hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd
        hce_back hbytes hdata none (fun _ _ hs => nomatch hs) hin).1
    apply hready
    apply hDue.owed_conn_replies at_ c inc hactive
    rwa [hproto, hagreed, TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws, howed hin] at hne
  -- our SYN acknowledged, or SND.UNA = ISS with the processed row's probe unanswered
  have hissCase : TcpLayerTopDataGeneralGoTakesText.TextIss c ∨ (c.send.una = c.send.iss ∧
      c.send.iss.val < c.send.max.val ∧
      (HasFourTuple c'.state → c'.send.una = c'.send.iss → c'.probe_answered = conn.Answered.No)) := by
    by_cases hui : c.send.una = c.send.iss
    · -- no zero-window probe was seen at SND.UNA = ISS (`RowReads.syn_unseen`), so the ACK
      -- answers none (`arrive_ack_with_probe_answer_spec`)
      refine Or.inr ⟨hui, hiss_max, fun _ _ => ?_⟩
      have hntw : c.state ≠ .TimeWait := by
        rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
      have hunseen : c.retrans.probe_seen = false := hreads.syn_unseen hntw hft hui
      have hno : c.probe_answered = conn.Answered.No := hmatch0.syn_probe_unanswered hft hui
      have hwf := hRows.slot_wf at_ c hslot
      have wle := (hwf.connected hft).next_le_edge
      have wedge := (hwf.connected hft).edge_lt_limit
      have wroom := (hwf.connected hft).window_storage
      have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
        rw [UScalarTy.Usize_numBits_eq]
        have := env.flight_le
        rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
      obtain ⟨hans2, -, -⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_probe_answer_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len env.state env.cold env.send_buf env.sacked
          env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
          env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
          (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
          env.cong env.rtt_valid env.rtt_bounded hflight hgo
      obtain ⟨-, -, -, t_pa, -, -⟩ :=
        est_tail_alive_fields (bufLaw laws) (runsLaw laws) env hmatch0 hwf.recv_ring
          hwf.early_runs wroom wle (Nat.lt_of_lt_of_le wedge (Nat.sub_le _ _)) hseg hrst hsyn
          hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
      rw [t_pa]
      rcases hans2 with h0 | ⟨-, h0⟩
      · rw [h0, hno]
      · rw [hunseen] at h0; cases h0
    · refine Or.inl (TcpLayerTopDataGeneralGoTakesText.TextIss.of_lt ?_)
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hui (UScalar.eq_of_val_eq e)
      have := env.iss_le_una
      omega
  have hfields1 := TcpLayerTopDataGeneralGoHost.go_slice_match_fields (hkiss := hissCase)
    (inc' := procInc inc [Entry.received x m])
    (l' := l ++ [procEv (slotRecordId at_ c) inc.pair x m]) hRows hdec hsg hslot hest hkf1 hgo hrun
    hmatch0 env harv hdisc0 hce hrst hsyn hack hrfin hgeometry
    history
    hfin hverd hnoadv hce_back m none (fun _ _ hs => nomatch hs)
    hx
    rfl rfl
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) rest es hesQ
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (es.map Ev.entry) := by
    rw [hinc']; exact procInc_cons_split inc _ es
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++ rest := by
    rw [hl']; simp
  have hmatch_fields : ∀ f : Fld, f ≠ .ts_sync → f ≠ .ack_timer_unacked → f ≠ .snd_sync →
      f.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    intro f hts hack_timer hsnd
    by_cases ho : f = .no_pending_obl
    · subst f; exact hnp'
    by_cases hopen : f = .cong_sync ∨ f = .ecn_sync ∨ f = .owed_sync ∨ f = .alive_sync ∨
        f = .ack_allowance_sync ∨ f = .retrans_sync ∨ f = .karn_sync ∨
        f = .retrans_timer_ge_lastSend
    · rcases hopen with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (apply hfields u hu_none <;> intro hcontra <;> cases hcontra)
    by_cases hls : f = .listen_sync
    · subst f; intro state; rw [t_st] at state; rcases hest with e | e | e <;> rw [e] at state <;> cases state
    by_cases hlc : f = .syn_recv_listen_carried
    · subst f; intro state; rw [t_st] at state; rcases hest with e | e | e <;> rw [e] at state <;> cases state
    simp only [not_or] at hopen
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopen
    by_cases hcubic : f = .cubic_sync
    · subst f
      apply hfields u hu_none <;> intro impossible <;> cases impossible
    by_cases hsc : f = .stream_closed
    · subst f
      apply hfields u hu_none <;> intro impossible <;> cases impossible
    rw [hsplit, hl1]
    exact react_frame f h6 (fun o hor => hkept o (reads_kept f h1 h2 h7 h6 hls hlc ho hcubic hsc o hor))
      (hfields1 f hts hack_timer hsnd ho h1 h2 h3 h4 h5 h6 h7 h8 hcubic hsc)
  have h_gen_mono : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l') →
      g.val ≤ c'.generation.val := by
    intro g hg
    rw [t_gen]
    rw [hl1, toHostLog_append, toHostLog_append, TcpLayerTopRecoverable.names_append,
      TcpLayerTopRecoverable.names_append, List.mem_append, List.mem_append] at hg
    have hown : tcpNameId { row := at_, generation := g } = slotRecordId at_ c →
        g.val ≤ c.generation.val := by
      intro heq
      have hg' := congrArg fictionet_interface_streams.tcp.TcpName.generation (tcpNameId_inj heq)
      simp only at hg'
      rw [hg']
    rcases hg with (hg | hg) | hg
    · exact hRows.gen_mono at_ c g hslot hg
    · exact hown (by simpa [procEv, toHostLog, names] using hg)
    · have hrestLog : toHostLog rest =
          es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e) :=
        toHostLog_urgentRest (slotRecordId at_ c) x.t u rs
      rw [hrestLog] at hg
      exact hown (TcpLayerTopDataGeneralGoAdvRow.names_react _ _ _ hg)
  have h_pre_sync_clean : (c'.state = .Closed →
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧
        c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize) := by
    rw [t_st]
    exact ⟨(fun hh => by rcases hest with e | e | e <;> rw [e] at hh <;> cases hh),
      (fun hh => by rcases hest with e | e | e <;> rw [e] at hh <;> cases hh),
      (fun hh => by rcases hest with e | e | e <;> rw [e] at hh <;> cases hh)⟩
  have h_receive_shift_sync : HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0) := by
    intro _
    have h0 := hRows.receive_shift_sync at_ c hslot hft
    rw [t_st, t_agr]; exact h0
  have hncl0 : c.state ≠ .Closed := by rcases hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
  have hreset0 := hRows.live_no_reset at_ c hslot hncl0
  have h_live_no_reset : c'.state ≠ .Closed → c'.reset = conn.Reset.None :=
    fun _ => t_reset.trans hreset0
  have h_pending_reset_tracked : c'.reset ≠ conn.Reset.None → c'.owes = true :=
    fun hne => absurd (t_reset.trans hreset0) hne
  have h_retrans_limits_wf : c'.retrans.r2_syn_ms = 180000#u64 := by
    rw [t_r2s]; exact hRows.retrans_limits_wf at_ c hslot
  have h_ts_offset_sync : HasFourTuple c'.state →
      let net0 := match c'.ends.network with
        | .V4 l0 r0 => TcpProtoSpec.Network.ipv4 l0.bv r0.bv
        | .V6 l0 r0 => TcpProtoSpec.Network.ipv6 l0.bv r0.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net0 (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296 := by
    intro _
    rw [t_tso, t_ends]; exact hRows.ts_offset_sync at_ c hslot hft
  have h_live_no_close_report : c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None :=
    fun _ => by rw [t_rep.1]; exact hRows.live_no_close_report at_ c hslot hncl0
  have h_rx_shift_eq : tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val := by
    rw [t_slen]; exact hRows.rx_shift_eq at_ c hslot
  obtain ⟨-, -, h_slot_wf⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_slot_wf (config := config) (key := key) hRows hslot
      hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd
      hce_back hbytes hdata none (fun _ _ hs => nomatch hs) l' inc'
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have oldRtoFloor := (timerWf.connected hft).rto_min
  have oldRtoCap := (timerWf.connected hft).rto_max
  have recvRoom := (timerWf.connected hft).window_storage
  have rtoRange : 1000 ≤ c'.rtt.rto.val ∧ c'.rtt.rto.val ≤ 60000 := by
    rw [t_rtt]; exact ⟨oldRtoFloor, oldRtoCap⟩
  obtain ⟨persist, persistWake, -, -, state, nowEq, configEq⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_persist_wake (bufLaw laws) (runsLaw laws) env hmatch0
      timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun
      hest hkf1 hrfin hgeometry hfin hverd hbytes s.clock (hNB.persist_at_una at_ c inc hactive)
  have persistFloor : c'.timers.persist ≠ seq.FAR →
      ∃ t, t ≤ c'.now.val ∧ min (t + 1) seq.FAR.val ≤ c'.timers.persist.val := by
    intro finite
    have kept := persist.resolve_right finite
    have oldFinite : c.timers.persist ≠ seq.FAR := fun far => finite (kept.trans far)
    obtain ⟨t, before, floor⟩ := hNB.persist_floor at_ c inc hactive oldFinite
    exact ⟨t, by rw [nowEq]; exact before, by rw [kept]; exact floor⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sendSpace⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_slot_rest hRows hslot hmatch0 env hseg hrst hsyn hack
      hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
  have keepHold : c.ecn.timer_hold = true → c'.ecn.timer_hold = true := by
    subst hx
    obtain ⟨-, -, -, -, -, -, -, -, -, -, retained, -⟩ :=
      TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row
        (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
          (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len) ++
          (keptPeerFin c').toList) none)
        (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
        timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin
        hgeometry hfin hverd hbytes hnoadv
    exact retained
  have hok : ProcRowOk mem laws config key s' l' at_ c' inc' :=
    same_ack_procRowOk_react (s' := s') hR hRows hNB hDue hslot hcs_nm hmatch0 env hrecv0 hdec hsg
      rfl hrep0 hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry
      history
      hfin hverd hnoadv hce_back none
      (fun _ _ hs => nomatch hs) m hx hesQ hinc' hl' hmatch_fields
      (fun hui => by
        -- SND.UNA = ISS: `go_snd_sync_open` with SND.UNA and IRS kept
        have hntw : c.state ≠ .TimeWait := by
          rcases hest with e | e | e <;> rw [e] <;> intro h0 <;> cases h0
        obtain ⟨c5, c6, -, hkeep, -, hpost, tin, tout⟩ :=
          TcpLayerTopDataGeneralGo.goStep_slice_recv_tail hRows hslot hmatch0 env hrecv0 hseg
            hdisc0 hce hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry history hfin hverd hce_back
            hbytes hdata none (fun _ _ hs => nomatch hs)
        obtain ⟨-, -, -, -, -, -, urgentPost, -⟩ := hpost
        have hirs : c'.recv.irs = c.recv.irs := by
          rw [TcpLayerTopDataGeneralGo.tail_any_frame tin tout]
          exact urgentPost.2.1.trans (congrArg (fun r => r.irs) hkeep.1)
        obtain ⟨view, -⟩ := TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit
          (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
          (by omega) hseg hrst hsyn hack hgo hrun hest hkf1 hrfin hgeometry hfin hverd hbytes
        simp only [TcpLayerTopDataGeneralGoHost.ackView, Prod.mk.injEq] at view
        obtain ⟨net0, -, -, het0⟩ :=
          (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hmem
        have hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val :=
          TcpLayerTopSndShift.snd_shift_now hR (by rw [hcs_nm]; simp) hmatch0 hft hnss
            (TcpLayerTopDataGeneralEnvTraceSyn.ourSyns_ne_nil_of_synchronized het0.2.2.2.2.1
              hmatch0.not_ended hphase)
            (TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hphase) hreads.shift_off
        dsimp only [Fld.holds]
        exact TcpLayerTopCloseArriveClosingGoFields.go_snd_sync_open (bufLaw laws) (runsLaw laws) env
          hmatch0 hft hntw (Or.inr ⟨t_una, hirs⟩) hshift hseg hsyn hack (by rw [hx]; rfl)
          (by rw [hx]; rfl) hgo view.2.1) h_gen_mono h_cold_mask_sound
      h_live_no_reset h_live_no_close_report h_rx_shift_eq h_retrans_limits_wf h_ts_offset_sync
      h_receive_shift_sync h_pre_sync_clean rtoRange
      ⟨persistFloor, persistWake, (fun tw => by
        rw [state] at tw
        rcases (TcpLayerTopDataGeneralGoTakesText.ack_go_move (bufLaw laws) (runsLaw laws) env
          hest hgo).takesText hest with e | e | e <;> rw [e] at tw <;> cases tw),
        (by rw [configEq]; exact hNB.rtt_min_floor at_ c hslot)⟩
      sendSpace h_slot_wf h_owed_conn_replies hclk hnow'
        (hrel.clock_inv.row_ecn_hold_clock at_ c hslot) keepHold hready
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by rw [he]; omega))))
      (fun hq => Or.inl (Or.inl (t_fin (by rw [hq]; intro hh; cases hh))))
      (fun hq _ _ _ => Or.inl (t_fin (by rw [hq]; intro hh; cases hh)))
      (fun _ _ hlen he => Or.inl (Or.inl (t_len (by
        have e : c'.send.una.val = c'.send.max.val := by rw [he]
        omega))))
      h_pending_reset_tracked (fun h0 => False.elim (h0 hnp'))
  have rtoEq : rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log) =
      rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log) := by
    have hsplit2 : entries inc.log ++ Entry.received x m :: es =
        (entries inc.log ++ [Entry.received x m]) ++ es := by simp
    rw [hinc', TcpLayerTopDataGeneralGoLog.procInc_entries]
    show rtoAfter _ inc.agreed _ = _
    rw [hsplit2]
    cases hE : established inc.agreed inc.proto
    · -- SND.UNA = ISS: the log stays unestablished
      have hun1 : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = false := by
        rw [TcpLayerTopDataRfc.proj_append]; exact hestSame.trans hE
      rw [(TcpLayerTopDataGeneralGoSameAckReact.rto_append_quiet_unest _ _ _ _ hun1 hesQ).1,
        TcpLayerTopHandshakePreEstRxTrace.rtoAfter_snoc_rx_not_est _ _ _ _ _ (hestSame.trans hE)]
    · have hestp : established inc.agreed (proj (entries inc.log ++ [Entry.received x m])) = true := by
        rw [TcpLayerTopDataRfc.proj_append]; exact hestSame.trans hE
      rw [(TcpLayerTopDataGeneralGoSameAckReact.rto_append_quiet _ _ _ _ hestp hesQ).1,
        TcpLayerTopDataProcBurstObs.rtoAfter_snoc_unchanged_est _ _ _ _ hE trivial]
  have hrtt : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate →
      RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
        (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
    rw [t_rtt, rtoEq]; exact id
  exact ⟨u, hu_none, himp hok (fun _ => hrtt (contained (by rcases hest with e | e | e <;> rw [e] <;> trivial))), hrtt⟩

/-- **Discharged quiet same-ACK `ProcOut` + `ContainsEstimate` producer** for any
`net : Network` from `RowRecords`: discharges `alive_sync`, `ecn_off_quiet`,
`ecn_may_mark`, `old_ack_deadlines`, `w_rtt_contained`, `karn_sync`, `ack_allowance_sync`,
`owed_sync` (when `sg.text = 0`), and `retrans_timer_ge_lastSend`. -/
theorem est_same_ack_quiet_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hurg : arv.segment.header.flags.urg = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hquietc : ¬ (sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window))
    (hrecKept : c2.congestion.recovery = c.congestion.recovery)
    (hsentKept : c2.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- Remaining quiet same-ACK sub-obligations:
    (hstep : ∀ q (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c) q none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        (quietReaction c c' c.now.val (decide (eceCut c sg))))
    (hlatch :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      quietReaction c c' c.now.val (decide (eceCut c sg)) ≠ [] →
        fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
        c.congestion.recovery = .Fast)
    (hretrans :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
        (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)))
    (hrtimer_armed : core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c) ≠ seq.FAR →
      c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := quietReaction c c' c.now.val (decide (eceCut c sg))
    let inc' := procInc inc (Entry.received x m :: rs)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now)
      at_ c c' init inc x m (rs.map (reactCall (slotRecordId at_ c))) inc' none ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  intro x rs inc'
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, t_agr, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, sameSettings, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun h _ => hce_back h) hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    rs.map (reactCall (slotRecordId at_ c))
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer hrtimer_armed
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rw [hest]; intro h0; cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) (rs.map (reactCall (slotRecordId at_ c))) rs
    (fun e he => Or.inl (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) :=
    procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (reactCall (slotRecordId at_ c)) := by simp [l']
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have haor : Fld.ack_owed_read.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_owed_read (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> decide))
      (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice (u := none) (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes oldSynAcked rfl (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ ⟨a, b, g, _⟩ => hquietc ⟨a, b, g⟩) hrecKept (Or.inl hsentKept)
      (decide (eceCut c sg)) hlatch
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoReact.same_ack_karn_quiet (optUrg := none) (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ _ ⟨a, b, g, _⟩ => hquietc ⟨a, b, g⟩) ⟨sameUna, sameMax⟩ (by rw [t_agr])
      (fun e he => quietReact_reaction (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  have hestL1 : established inc.agreed (inc.proto ++ [.received x]) = true := t_est
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_quiet (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) oldSynAcked rfl rfl rfl hestL1
      hrb.ecn_off_quiet (fun _ first => hquietc ⟨first.1, first.2.1, first.2.2.1⟩)
      hrb.ecn_may_mark hrecKept (hrec.2.1.cwnd_le_largest hft).1
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl
      (fun e he => quietReact_react (quietReaction_quiet c c' _ _ e he))
  have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes rfl rfl rfl
      (fun e he => quietReact_react (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)) e he))
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun t y h => False.elim
      (TcpLayerTopDataGeneralGoSameAckCong.quietReaction_no_loss c c' _ _ t y h))
    (hsettle := fun _ cleared act => by
      have hka := TcpLayerTopDataGeneralGoReact.same_ack_karn_active_quiet (bufLaw laws)
        (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun _ _ h => hquietc ⟨h.1, h.2.1, h.2.2.1⟩)
      rw [hka, act] at cleared
      cases cleared) (contained := hrec.1.rto_est_sync)
    (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce (fun h _ => hce_back h)
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
    (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
    hrun hrb.old_deadlines (quietReaction_quiet c c' c.now.val (decide (eceCut c sg)))
    (quietReaction_time c c' c.now.val (decide (eceCut c sg))) hstep (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]) hclk hnow'
    (fun u hu => by
      obtain rfl := hu hurg
      have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
          l' (slotRecordId at_ c') c' inc' := by
          obtain ⟨epochView, _, _, _, _, _, _⟩ :=
            TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
              timerWf.early_runs recvRoom recvLe (by omega)
              hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
          simp only [ackView, Prod.mk.injEq] at epochView
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_quiet (u := none)
            env hmatch0 (Or.inl hest) oldSynAcked hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo epochView.2.2.2.2.1
            epochView.2.2.2.2.2.1 sameSettings sameIss sameUna t_est
      have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws)
          l' (slotRecordId at_ c') c' inc' := by
        obtain ⟨scView, _, _, _, _, _, _⟩ :=
          TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring
            timerWf.early_runs recvRoom recvLe (by omega)
            hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
        simp only [ackView, Prod.mk.injEq] at scView
        obtain ⟨-, -, -, -, -, -, hcutE, -⟩ := TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_row
          (x := x) (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
          recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest)
          (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
          hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak)
        have hestL : established inc.agreed inc.proto = true := by
          unfold established
          rw [env.peer_syn, (hmatch0.snd_sync hft
            (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1, decide_eq_true oldSynAcked]
          rfl
        show StreamClosed (network inc.pair) inc.agreed (entries (procInc inc _).log)
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
        exact TcpLayerTopStreamClosedRxCut.sc_same_ack_quiet (t1 := x.t) env hmatch0 hft
          (by rw [hest]; intro h0; cases h0) (by rw [hest]; intro h0; cases h0) hestL oldSynAcked
          (hrec.2.1.cwnd_le_largest hft).1 hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
          scView.2.2.2.2.1 hrecKept (fun _ ht _ hl hg => hquietc ⟨ht, hl, hg⟩)
          (fun hc => (hcutE hc).2.1) none
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  obtain rfl := hu hurg
  exact ⟨hout, hcont hrb.w_rtt_contained⟩

/-- **Discharged third-duplicate-ACK `ProcOut` + `ContainsEstimate` producer** for any
`net : Network` from `RowRecords`: unconditionally discharges `ReactionStep`
(`go_slice_third_duplicate_step`), `newreno`, `limited_sync`, `smss_le_smssCap`,
`alive_sync`, `ecn_off_quiet`, `old_ack_deadlines`, `w_rtt_contained`, `karn_sync`,
`ack_allowance_sync`, `owed_sync`, and `retrans_timer_ge_lastSend`, leaving only
`hbudget`, `hretrans`, and `hrtimer_armed`. -/
theorem est_same_ack_third_procOut {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {h : List LayerEv} {now : U64}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hDue : DueInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hnow : c.now.val = (tcpHostForm config.receive_bytes key).clock l now)
    (hrecv : Received net (tcpOcts bytes.val) (.accept arv.segment))
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded))
    (hsg : arrive.seg_of decoded (Slice.len bytes) = ok sg)
    (harv : arv.segment = takeSeg hdec)
    (hdisc : (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false)
    (hce : ce = true → arv.ce = true)
    (hce_back : arv.ce = true → c.agreed.ecn = .On → ce = true)
    (hnet : network inc.pair = some net)
    (hloc : m.localAddress = inc.pair.localSocket.address)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hret : arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood)
    (hrr_none : arv.returnRoute = none)
    (hingress : Lookup.discardsIngress arv = false)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true) (hfin0 : arv.segment.header.flags.fin = false)
    (hurg : arv.segment.header.flags.urg = false)
    (hest : c.state = .Established) (hrfin : c.recv.fin = false)
    (hnoKept : ¬ TcpLayerArrive.KeptFin c) (hverd : rxVerd c arv.segment = .accept)
    (hak : arv.segment.header.ack = UInt32.ofNat c.send.una.val)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c'))
    (hthird : sg.text = 0#usize ∧ c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window)
    (hclk : s.clock.val ≤ s'.clock.val) (hnow' : c.now.val ≤ s'.clock.val)
    -- Remaining third-duplicate-ACK sub-obligations:
    (hbudget :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      c'.send_cold.ep_seg_budget.val ≤
        max (outstandingSegments inc.agreed (entries inc.log ++ [Entry.received x m]) / 2) 1)
    (hretrans :
      let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
        (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
      let rs := lossSuffix c c' c.now.val (ecnOn c)
      Fld.retrans_sync.holds (bufLaw laws) (runsLaw laws)
        (l ++ procEv (slotRecordId at_ c) inc.pair x m :: rs.map (reactCall (slotRecordId at_ c)))
        (slotRecordId at_ c') c' (procInc inc (Entry.received x m :: rs)))
    (hrtimer_armed : c.timers.retransmit = seq.FAR → c.send.una.val < c.send.max.val →
      ∀ t0 r0, lastSend tcpEndpointConfig.rto inc.agreed (entries inc.log)
          (UInt32.ofNat c.send.una.val) = some (t0, r0) →
        (t0 : Rat) + r0 ≤
          ((core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c)).val : Rat)) :
    let x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none
    let rs := lossSuffix c c' c.now.val (ecnOn c)
    let inc' := procInc inc (Entry.received x m :: rs)
    ProcOut mem laws config key s' cs l
      ((tcpHostForm config.receive_bytes key).clock l now)
      at_ c c' init inc x m (rs.map (reactCall (slotRecordId at_ c))) inc' none ∧
    RttSpec.Precision.ContainsEstimate (RttProofs.tcp c'.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc'.agreed (entries inc'.log)).estimate := by
  have hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment :=
    TcpLayerTopDataGeneralGoTakesText.FinUntaken.of_false hfin0
  have hkiss : TcpLayerTopDataGeneralGoTakesText.TextIss c := fun hn => absurd hest hn
  intro x rs inc'
  obtain ⟨hrecv0, hrep0⟩ := takeSeg_spec hdec
  rw [← harv] at hrecv0 hrep0
  obtain ⟨hseg, hbytes, hdata, -⟩ := segRel_of_take hdec hsg hrecv0 hrep0
  have hdisc0 : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (TcpSegmentRfc.netOf netR).localGroup)) = false := by
    rw [hsyn] at hdisc ⊢; simpa using hdisc
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameIss,
      sameUna, sameMax, -, -, -, -, -, -, -, t_est'⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_tail_owes (config := config) (key := key)
      hRows hslot hmatch0 env hrecv0 hseg hdisc0 hce hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept)
      hfin (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) (fun h _ => hce_back h) hbytes hdata none (fun _ _ hs => nomatch hs)
  have t_est := t_est' hkiss
  rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept,
    Option.toList, List.append_nil] at t_est
  have hft : HasFourTuple c.state := by rw [hest]; trivial
  have hrb := open_go_records_bundle (now := now) (bts := tcpOcts bytes.val) (arv := arv)
    (m := m) (sg := sg) hrel hR hRows hslot (Or.inl (by simp [IsOpenDataState, hest])) hcs_nm hmatch0 hrec
    hnet hsyn
  have timerWf := hRows.slot_wf at_ c hslot
  have recvLe := (timerWf.connected hft).next_le_edge
  have recvLimit := (timerWf.connected hft).edge_lt_limit
  have recvRoom := (timerWf.connected hft).window_storage
  have oldSynAcked : c.send.iss.val < c.send.una.val := by
    have states := (hRows.syn_una_iss_sync at_ c hslot hft).2
    by_contra notPast
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by have := env.iss_le_una; omega)
    rcases states same with h0 | h0 | h0 | h0 <;> rw [hest] at h0 <;> cases h0
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true oldSynAcked]; rfl
  obtain ⟨_, -, -, _, hdup_eq, hfast_iff, -⟩ := hmatch0.cong_sync hft hestL
  have ⟨_, _, _, _, hnf0, hdup2, _⟩ := hthird
  have hno_ep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
    cases hep : (lossEpisode inc.agreed (entries inc.log)).1 with
    | none => rfl
    | some p =>
      exfalso
      exact hnf0 (hfast_iff.mpr (Or.inr (by simp [hep])))
  have hdup2v : c.congestion.duplicate_acks.val = 2 := by rw [hdup2]
  have hdup_lt3 : dupAcks inc.agreed (entries inc.log) < 3 := by
    have hd := hdup_eq (by omega)
    omega
  have hnewreno := hrb.newreno (Nat.lt_trans oldSynAcked hthird.2.1)
  have hlimited := hrb.limited hestL hno_ep hdup_lt3
  have hsmssCap : ∀ q0, c.congestion.mss.val ≤
      smssCap (tcpLocalConfigOf config.receive_bytes key) net inc.agreed
        (entries inc.log ++
          [Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q0 none) m]) := by
    intro q0
    simpa [headEs, optEntry] using hrb.smss_cap hestL hrr_none (ce && ecnOn c) none none none q0
  obtain ⟨view, -, -, -, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoHost.go_slice_ack_view_with_retransmit (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  simp only [ackView, Prod.mk.injEq] at view
  have hc2 : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' c.now.val (ecnOn c) := by
    unfold lossSuffix; rw [view.2.2.2.2.1]
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  have htime : ∀ y ∈ entries inc.log, y.time ≤ c.now.val := by
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ c.now.val := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      rw [hnow]; omega
    exact TcpLayerTopRecoverable.entries_time_le_of_hostReads hR htimeH hmatch0.in_names inc hmem
  have hstep : ∀ q0 (optUrg : Option Nat),
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++
          Entry.received (openRx c c.now.val (tcpOcts bytes.val) arv .process
            (ce && ecnOn c) q0 none) m ::
          optEntry optUrg (fun n => Entry.report c.now.val (.urgent n)))
        rs := by
    intro q0 optUrg
    show ReactionStep _ _ _ _ _ _ (lossSuffix c c' c.now.val (ecnOn c))
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.go_slice_third_duplicate_step config.receive_bytes key
      net (bufLaw laws) (runsLaw laws) env hmatch0 (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) oldSynAcked hrfin
      timerWf.early_runs hgo hseg rfl (Or.inl hverd) hack hsyn hfin0 hak hthird.1 hthird.2.1
      hthird.2.2 htime (ecnOn c) optUrg hnewreno hlimited (hsmssCap q0)
  have timer := TcpLayerTopDataGeneralGoSameAck.same_ack_retransmit
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes sameUna
  have hunack := TcpLayerTopDataGeneralGoSameAck.go_slice_unack
    (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
    (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes
  let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m ::
    rs.map (reactCall (slotRecordId at_ c))
  have hrtimer1 : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_retrans_timer_ge_lastSend hmatch0 hft
      (TcpLayerTopDataGeneralGoLog.procInc_entries inc _) rfl sameUna sameMax timer (fun _ => hrtimer_armed)
      (synRtoReinit_false_of_established _ (show established inc.agreed inc.proto = true by
        unfold established
        rw [env.peer_syn, (hmatch0.snd_sync hft (Nat.lt_of_lt_of_le oldSynAcked env.una_le_max)).2.2.2.1,
          decide_eq_true oldSynAcked]
        rfl))
  have hallow1 : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws)
      (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) (slotRecordId at_ c') c'
      (procInc inc [Entry.received x m]) :=
    TcpLayerTopDataGeneralGoSameAck.same_ack_ack_allowance_sync (x := x) hmatch0 hft
      (by rw [hest]; intro h0; cases h0)
      (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]) rfl rfl hunack
  have hest1 : established (procInc inc [Entry.received x m]).agreed
      (procInc inc [Entry.received x m]).proto = true := by
    show established inc.agreed _ = true
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc,
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil]
    exact t_est
  have hkept := react_kept (slotRecordId at_ c') (l ++ [procEv (slotRecordId at_ c) inc.pair x m])
    (procInc inc [Entry.received x m]) (rs.map (reactCall (slotRecordId at_ c))) rs
    (fun e he => Or.inl (lossSuffix_quiet c c' c.now.val (ecnOn c) e he))
  have hsplit : inc' = TcpLayerTopFrame.Inc.appendOwn (procInc inc [Entry.received x m]) (rs.map Ev.entry) :=
    procInc_cons_split inc _ _
  have hl1 : l' = (l ++ [procEv (slotRecordId at_ c) inc.pair x m]) ++
      rs.map (reactCall (slotRecordId at_ c)) := by simp [l']
  have hrtimer : Fld.retrans_timer_ge_lastSend.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .retrans_timer_ge_lastSend (by decide)
      (fun o ho => hkept o (by simp only [Fld.logReads, List.mem_singleton] at ho; subst ho; decide))
      hrtimer1
  have hallow : Fld.ack_allowance_sync.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_allowance_sync (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl <;> decide))
      hallow1
  have haor : Fld.ack_owed_read.holds (bufLaw laws) (runsLaw laws) l'
      (slotRecordId at_ c') c' inc' := by
    rw [hsplit, hl1]
    exact react_frame .ack_owed_read (by decide)
      (fun o ho => hkept o (by
        simp only [Fld.logReads, List.mem_cons, List.mem_nil_iff, or_false] at ho
        rcases ho with rfl | rfl | rfl <;> decide))
      (TcpLayerTopFrame.ackOwedRead_of_received (p := inc.proto) (x := x) (by rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]))
  have hcong : Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckCong.same_ack_cong_sync_slice_third (u := none) (bufLaw laws) (runsLaw laws)
      env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack
      hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin0 (Or.inl hverd) hbytes oldSynAcked rfl hak hthird (ecnOn c)
      hbudget
  have hkarn : Fld.karn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
    show Fld.karn_sync.holds _ _ _ _ _ (procInc inc (Entry.received x m :: lossSuffix c c' c.now.val (ecnOn c)))
    rw [← hc2]
    exact TcpLayerTopDataGeneralGoReact.same_ack_karn_third (optUrg := none) (reduced := ecnOn c)
      (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe
      (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin0 (Or.inl hverd) hbytes hak oldSynAcked
      hthird.1 hthird.2.1 hthird.2.2
  have hecn : Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_ecn_sync_loss (hsfin := fun at' h => by rw [hRows.est_fin_none at_ c hslot hest] at h; cases h) (u := none) (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes hak oldSynAcked rfl rfl rfl t_est
      hrb.ecn_off_quiet (Or.inl ⟨hthird.1, hthird.2.1, hthird.2.2, oldSynAcked,
        (by rw [TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
          (by rw [← hseg.flags]; exact hfin0)]; rfl)⟩)
  have howed : Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    TcpLayerTopDataGeneralGoSameAckFields.same_ack_owed_sync_slice (bufLaw laws) (runsLaw laws) env
      hmatch0 timerWf.recv_ring timerWf.early_runs recvRoom recvLe (by omega) hseg hrst hsyn hack hgo
      hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) rfl rfl rfl (fun e he => quietReact_react (lossSuffix_quiet c c' _ _ e he))
  have halive : Fld.alive_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' :=
    est_proc_alive_sync (l' := l') (x := x) (m := m) (es := rs) hR hRows hslot hcs_nm hmatch0
      hrec.2.1 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin (Or.inl hverd) hbytes rfl rfl rfl
      (fun e he => quietReact_react (lossSuffix_quiet c c' c.now.val (ecnOn c) e he))
  obtain ⟨u, hu, hout, hcont⟩ := est_same_ack_procOut_react (s' := s') (hreads := hrec.2.1)
    (hloss := fun _ _ h => by
      rw [sameUna]
      exact TcpLayerTopDataGeneralGoReact.lossSuffix_loss_una c c' _ _ h)
    (hsettle := fun _ _ _ => ⟨Entry.lossDetected c.now.val (UInt32.ofNat c.send.una.val),
      by show Entry.lossDetected _ _ ∈ TcpLayerTopDataGeneralGoReact.lossSuffix c c' c.now.val (ecnOn c)
         simp [TcpLayerTopDataGeneralGoReact.lossSuffix], Or.inr ⟨_, _, rfl⟩⟩) (contained := hrec.1.rto_est_sync)
    (x := openRx c c.now.val (tcpOcts bytes.val) arv .process (ce && ecnOn c)
      (boardSeqs (boardOf ((runsLaw laws).view c'.early.rows) c'.early.len)) none)
    hrel hR hRows hNB hDue hslot hcs_nm hmatch0 env hnow hrecv hdec hsg harv hdisc hce (fun h _ => hce_back h)
    hnet hloc hdst hsrc hret hingress hrst hsyn hack hfin (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept)
    (TcpLayerTopDataGeneralGo.noKeptHistory (tcpLocalConfigOf config.receive_bytes key) hnoKept) (Or.inl hverd) (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo
    hrun hrb.old_deadlines (lossSuffix_quiet c c' c.now.val (ecnOn c))
    (fun e he => ((TcpLayerTopDataGeneralGoReact.lossSuffix_reaction c c' c.now.val (ecnOn c)) e he).2)
    hstep (by rw [TcpLayerTopDataGeneralGoHost.slot_keeps_no_fin hRows hslot hmatch0 env hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin hfin0 (Or.inl hverd) hbytes hnoKept, Option.toList, List.append_nil]) hclk hnow'
    (fun u hu => by
      obtain rfl := hu hurg
      have hcubic : Fld.cubic_sync.holds (bufLaw laws) (runsLaw laws)
          l' (slotRecordId at_ c') c' inc' := by
          have fast := (TcpLayerTopDataGeneralGoSameAckCong.same_ack_third_budget (x := x)
            (bufLaw laws) (runsLaw laws) env hmatch0 timerWf.recv_ring timerWf.early_runs
            recvRoom recvLe (by omega) hseg hrst hsyn hack hgo hrun (Or.inl hest) (TcpLayerTopDataGeneralGoTakesText.TextAckKept.of_established hest) hrfin (Or.inl hnoKept) hfin0
            (Or.inl hverd) hbytes hak oldSynAcked hthird).1
          exact TcpLayerTopDataGeneralGoSameAckFields.same_ack_cubic_sync_loss (x := x)
            env hmatch0 (Or.inl hest) oldSynAcked hseg (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.2.1 fast
      have hsc : Fld.stream_closed.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c' inc' := by
        show StreamClosed (network inc.pair) inc.agreed
          (entries (procInc inc (Entry.received x m :: rs)).log)
        rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
        have hne : c.state ≠ .TimeWait := by rw [hest]; intro h; cases h
        by_cases hcut : eceCut c sg
        · exact TcpLayerTopStreamClosedRxCut.sc_same_ack_cut env hmatch0 hft hne hestL hseg
            (TcpLayerTopDataGeneralGo.not_lt32_of_eq hak) hgo view.2.2.2.2.1 hcut none
        · exact TcpLayerTopStreamClosedRx.sc_rx_lossSuffix hmatch0 hft hne rfl none
            (TcpLayerTopStreamClosedRx.rxClosed_noCut hmatch0 hft hestL rfl rfl rfl hseg oldSynAcked
              hcut rfl _)
      exact open_fields (hsc := hsc) haor hcong hecn howed halive hallow hretrans hkarn hrtimer hcubic (by
        intro _ hu _ _ _ _
        exfalso
        have h1 := congrArg UScalar.val hu
        have h2 := congrArg UScalar.val sameUna
        have h3 := congrArg UScalar.val sameIss
        omega))
  obtain rfl := hu hurg
  exact ⟨hout, hcont hrb.w_rtt_contained⟩

end EstablishedProcOut

/-! ## Section 5: Quiet arrival producers -/

/-- Strengthened `DataQuietGoStep` furnished on the `TcpTopInvPlus` take path:
additionally carries `RowRecords (runsLaw laws) c inc`, `arv.segment = takeSeg hdec`,
`arv.ce = true → c.agreed.ecn = .On → ce = true`, and `arv.returnRoute = none`. -/
def DataQuietGoPlusStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    (hdec : fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded)) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    arv.segment = takeSeg hdec →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (ce = true → arv.ce = true) →
    (arv.ce = true → c.agreed.ecn = .On → ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    arv.returnRoute = none →
    rxVerd c arv.segment ≠ .rejectSendAck →
    rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    -- the SACK blocks the run hands the ACK check: the decoded options' blocks, or none when
    -- SACK is off or the segment carries none (`TcpLayerTopCloseArriveClosingGo.runSack_arg`)
    ((sack = decoded.options.sack ∧ sack_len = decoded.options.sack_len) ∨
      (sack_len = 0#u8 ∧ (c.agreed.sack = conn.Sack.Off ∨ decoded.options.sack_len = 0#u8))) →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg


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
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hsr.flags]; exact hack))

/-- **Unified quiet `Tcp.take_general` step over `TcpTopInvPlus`**:
automatically extracts `RowRecords` on the bumped row `row0`, discharges RFC 5961
`challenge` via `TcpLayerTopChallengeWire.challengeCount_of_rowReads`, discharges
`CrossingOffers` via `RowMatchesInc.crossing_offers`, and supplies `sackUsed_ce_back`
and `arv.segment = takeSeg hdec` to `DataQuietGoPlusStep`. -/
theorem dataQuiet_open_step_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now effective : U64) (b : Bl)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hb : b = .Upward (.Transport proto dg))
    (ha : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hn : network_of src dst = ok (some net))
    (hd : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (unicast : DestinationUnicast b)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (relPlus : TcpTopInvPlus mem laws config key base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (hclk : (tcpHostForm config.receive_bytes key).clock
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]))
      effective = (tcpHostForm config.receive_bytes key).clock l now)
    (target : TargetsRow mem base b at_ row false)
    (openRow : IsOpenDataState row.state)
    (notDue : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val))
    (goPlus : DataQuietGoPlusStep) :
    let r := tcpHostForm config.receive_bytes key
    let t := r.clock l now
    let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
    ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
      TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
      r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  let r := tcpHostForm config.receive_bytes key
  let t : Nat := r.clock l now
  let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
  let L0 : List (CallsEv Msg) := l ++ prelude
  have rel : TcpTopRel mem laws config key base L0 h := relPlus.toRel
  let now1 : U64 := arrivalClock base effective
  have hnow1_eff : now1 = effNow base effective := arrivalClock_eq_effNow base effective
  have quiet : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := by
    rw [hnow1_eff]; exact notDue
  have hnow1_eq : now1.val = max (callTime effective) base.clock.val := arrivalClock_val base effective
  have hnow1_t : now1.val = t := by
    rw [hnow1_eq, rel.clock_inv.clock_eq]
    exact hclk
  obtain ⟨_, dg', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec,
    hsy', hign, hfind, hslot, hfin_eq⟩ := target
  have hdg_eq : dg' = dg := by
    have heq := hb'.symm.trans hb
    cases heq
    rfl
  rw [hdg_eq] at ha' hd' hsy'
  have hsrcdst := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
  rw [hsrcdst.1, hsrcdst.2] at hn'
  have hnet_eq : net' = net := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
  have hbytes_eq : bytes' = bytes := Result.ok_injective (hd'.symm.trans hd)
  have hsy_eq : sy' = sy := Result.ok_injective (hsy'.symm.trans hsy)
  rw [hnet_eq, hbytes_eq] at hdec
  rw [hsy_eq, hnet_eq] at hign
  rw [hnet_eq] at hfind
  have hce_dg : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit ha hn
  have hce_eq : ce = dgCeBit dg := Result.ok_injective (hce.symm.trans hce_dg)
  subst hce_eq
  obtain ⟨_, _, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, _, _, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [hseg_fl]
    exact fin_bit_u8_false_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false :=
    flags_fin_false_of_u8 sg.flags hfin_u8
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  -- Step `base` clock to `now1` (`s1`) preserving `(cs, hR, hRows, hNb, hDue, hRec)`
  obtain ⟨cs, hR0, hRows0, hNbBase, hDue0, hRec0⟩ := relPlus.witness_records
  have hclk0 : (tcpHostForm config.receive_bytes key).clock L0 effective = t := hclk
  obtain ⟨relC0, atC0, onC0, hRC0, hRowsC0, hNbC0, hDueC0⟩ :=
    TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core_with effective []
      (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs])
      rel hR0 hRows0 hNbBase hDue0
  let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
  have hs1_eq : s1 = TcpLayerStepClock.stepped base effective := by
    rw [TcpLayerStepClock.stepped_eq, ← hnow1_eff]
  let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
  have rel1 : TcpTopRel mem laws config key s1 L h := by
    rw [hs1_eq]
    simpa only [L, List.append_nil, hclk0] using relC0
  have hR1 : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig
      (toHostLog L) cs := by
    simpa only [L, hclk0] using hRC0
  have hRows1 : RowsInv mem laws config key s1 cs L := by
    rw [hs1_eq]; simpa only [L, hclk0] using hRowsC0
  have hNb1 : NotBeforeInv mem laws s1 cs L := by
    rw [hs1_eq]; simpa only [L, hclk0] using hNbC0
  have hDue1 : DueInv mem laws s1 cs L := by
    rw [hs1_eq]; simpa only [L, hclk0] using hDueC0
  have hRec1 : RecordsInv laws s1 cs := hRec0
  have atC : r.At t [.clockTick t] := by
    dsimp only [r]; simpa only [hclk0] using atC0
  have onC : OnTime r L0 [.clockTick t] t t := by
    dsimp only [r]; simpa only [hclk0] using onC0
  have hL : r.clock L now1 = t := by
    have hlat_le : r.latest L0 ≤ t := by
      rw [← rel.clock_inv.clock_eq, ← hnow1_t, hnow1_eq]
      exact Nat.le_max_right _ _
    have latestClock : r.latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at hlat_le rfl
    change max (Machines.callTime now1) (r.latest L) = t
    have := TcpLayerStepClock.callTime_le now1
    rw [latestClock]; omega
  -- Bump slot `at_` row clock to `now1` (`s1b`, `row0`) preserving `cs` and `RecordsInv`
  have hle : row.now.val ≤ now1.val := by
    have h0 := rel.clock_inv.row_now_le at_ row hslot
    omega
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 at_ row := hslot
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨_, back, erow, emut⟩ := laws.rows.1 s1.rows at_
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows at_ row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b at_ row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) at_ = _
        rw [eread]; simp⟩
  obtain ⟨rel1b, hRows, hNb, hDue⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel1 hR1 hRows1 hNb1 hDue1
      ⟨n1, hcount1, hi1, hread1⟩ hup id id rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
      (fun hsi => TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle (le_refl _)) hup.clock id id)
  have hR := hR1
  have hRec1b : RecordsInv laws s1b cs :=
    recordsInv_of_now_bump hRec1 ⟨n1, hcount1, hi1, hread1⟩ hle ecount hup.other hup.at_row
  have hslot1b : SlotSome mem s1b at_ row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf at_ row0 hslot1b).connected h4t0).matched
  have hrec0 : RowRecords (runsLaw laws) row0 inc := (hRec1b at_ row0 hslot1b).last inc hlast
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId at_ row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId at_ row0) with
    | nil => rw [h0] at hlast; simp at hlast
    | cons a rest =>
      rw [h0] at hlast
      have hne : (a :: rest) ≠ [] := List.cons_ne_nil _ _
      rw [List.getLast?_eq_some_getLast hne] at hlast
      obtain rfl := Option.some.inj hlast
      exact ⟨(a :: rest).dropLast, (List.dropLast_append_getLast hne).symm⟩
  have hst6 := open_data_state6 (st := row0.state) openRow
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto :=
    hmatch.crossing_offers h4t0
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem base net decoded.fields.source_port
    decoded.fields.destination_port at_ row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;>
      first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [ha] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hn] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = false := by
    change segSpec.header.flags.fin = false
    rw [hfl]; exact hfin_flag_sg
  obtain ⟨hdis_f, hsyn_lg⟩ := syn_ignored_false_facts hsy hign_seg hfl
  have hdisc : (discardsSyn arv ||
      (arv.segment.header.flags.syn && (netSwap (TcpSegmentRfc.netOf net)).localGroup)) = false := by
    change (discardsSyn arv || (segSpec.header.flags.syn && _)) = false
    rw [hdis_f, hsyn_lg]; rfl
  have hnc : ∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false :=
    fun x _ => crossingSynAck_false_of_synchronized inc.agreed inc.proto x env.phase
  have hnd : Lookup.discardsIngress arv = false := by
    change (_ || discardsSyn (dgArrival dg net segSpec)) = false
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb ha hn, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
  have hce_back' : arv.ce = true → row0.agreed.ecn = .On →
      (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true :=
    fun hc hecn => sackUsed_ce_back row decoded sg (dgCeBit dg) hc hecn
  have hcnt_bound := TcpLayerTopChallengeWire.challengeCount_of_rowReads
    config.receive_bytes key hrec0.2.1 h4t0
  have htick : TcpLayerTopDataGeneralRowWith.rowTick
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 now1 = ok row0 := by
    have hng : ¬ (now1 > row0.now) := Nat.lt_irrefl _
    have hwake0 : ¬ (row0.timers.wake ≤ now1 ∧ row0.timers.wake < seq.FAR) := quiet
    simp only [TcpLayerTopDataGeneralRowWith.rowTick, hng, ↓reduceIte,
      Bool.and_eq_true, decide_eq_true_eq, hwake0]
  obtain ⟨ends, hends, -, -, -⟩ := TcpLayerTopHandshakeRowSpecs.ends_of_spec net
    decoded.fields.source_port decoded.fields.destination_port
  have hrow := TcpLayerTopDataGeneralRowWith.arrive_row_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 row0 base.key decoded sg bytes net decoded.fields.source_port
    decoded.fields.destination_port (dgCeBit dg) now1 ends htick
    (open_data_open_with_state openRow) hends
  have hwf1b := slotWf_of_rowsInv hRows hslot1b
  have hsound1b := hRows.cold_mask_sound _ _ hslot1b
  have hsyn_est := TcpLayerTopDataGeneralPredictedStep.syn_acked_of_rows hRows hslot1b
  obtain ⟨final, hopen_with, hrun⟩ :=
    arrive_open_with_open_data_reduce_and_total row decoded sg bytes ends (dgCeBit dg) now1
      openRow hwf1b hsound1b env hsyn_est (by omega) (by omega)
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 base.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (.None, final) := by
    rw [hrow]; exact hopen_with
  have hclk_step : Tcp.step_clock mem base effective = ok (now1, { base with clock := now1 }) := by
    rw [TcpLayerStepClock.step_clock_ite]
    dsimp only [now1, arrivalClock]
    split <;> rfl
  have hfind1 : Tcp.find_for mem { base with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some at_) :=
    TcpLayerTopDataTake.find_for_congr mem base { base with clock := now1 } net _ _
      rfl (fun _ => rfl) _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNbBase.time_wait_only at_ row hslot (open_data_state_ne openRow).2.1).2]
    exact fun h0 => Bool.false_ne_true h0.2
  have hadvice : (row.retrans.negative_advice_owed || base.advice_owed) = base.advice_owed := by
    cases he : base.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he at_ row hslot]; rfl
    | true => exact Bool.or_true _
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = r.clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset _ hrecvR hseq hrst =>
    have hrst' : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = true := by rw [← hfl]; exact hrst
    obtain ⟨-, hres⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_rst
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg bytes _ _ _ _ final hrun hrst'
    have hns : row0.incarnation.state ≠ conn.State.SynReceived := (open_data_state_ne openRow).2.2.2.1
    obtain ⟨pos, hpos, c', hres', hat, -, -⟩ := TcpLayerTopCloseArriveSyncSpec.arrive_reset_sync_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 sg.seq hns env.next_lim env.wnd_le
    rw [hres] at hres'
    obtain rfl := Result.ok_injective hres'
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hseq' : sg.seq.val = row0.recv.next.val % 4294967296 := by
      have e : segSpec.header.seq = rxRcvNxt row0 := hseq
      rw [hsr.seq, rxRcvNxt, TcpLayerArrive.ofNat32_eq, Nat.mod_eq_of_lt hsq] at e
      exact e
    have hpos_v : pos.val = row0.recv.next.val := by
      have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
      obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
        (TcpLayerAcceptable.lift_seq_spec row0.recv.next sg.seq (by have := env.next_lim; omega))
      rw [hpos] at hp
      obtain rfl := TcpLayerArrive.ok_inj hp
      rw [hpv]
      exact (TcpLayerAcceptable.at_next _ _ env.next_lo hsq).mpr hseq'
    obtain ⟨cm, hc', hdef0, hsound⟩ := hat (UScalar.eq_of_val_eq hpos_v)
    subst hc'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked_closed mem laws
      base net bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot
      openRow hclk_step hle quiet htw harr rfl
    let xR : Rx := openRx row0 now1.val (tcpOcts bytes.val) arv .reset false rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf at_ row0 hslot1b
    have hnr : row0.reset = conn.Reset.None :=
      hRows.live_no_reset at_ row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb_read
      ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm)
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv at_ row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.challenge_le rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.recv_ring) (TcpLayerTopCloseHelpers.ringWf_clear hwf.send_ring)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId at_ row0) t .aborted
    refine ⟨at_, afterR, [.clockTick t] ++ [ev1, ev2], htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using hR1)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, L0, prelude, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled _ hact hrecvN hrowN hece hreply hthrottle =>
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base net
      bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv act ceHon rs.queued throttled
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On → rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (owing row0 ak ow ch ece cm).agreed.stamps = conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat (owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat (owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs = (owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (owing row0 ak ow ch ece cm).now.val -
              (owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (owing row0 ak ow ch ece cm).recv.next.val ∧
          (owing row0 ak ow ch ece cm).recv.edge.val -
            (owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := tsState_snoc_open_stay inc.agreed inc.proto row0
        (owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, openRxWithThrottle, openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep_owed : ((owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)) = base.reports_owed := by
      show (row.reports.pending || (row.reports.pending || base.reports_owed)) = base.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : base.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro at_ row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := (owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl) (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, openRxWithThrottle, openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm)
      rfl rfl rfl rfl rfl hrep_owed hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId at_ row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨at_, afterN, [.clockTick t] ++ [evN], htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using hR1)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, L0, prelude, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, -⟩ := hstep
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b hsound1b hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    obtain ⟨_, back', erow', emut'⟩ := laws.rows.1 s1b.rows at_
    rw [hup.at_row] at erow'
    obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows at_ row0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hrep' : s'.reports_owed =
        (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || base.reports_owed)) =
        (base.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases base.reports_owed <;> rfl
    have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
    have hclk' : s'.clock.val = r.clock L now1 := by
      rw [hL]; exact hnow1_t
    have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1b.rows := ecount'
    have hother' : ∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) at_ = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := goPlus (m := m) rel1b hR hRows hNb hDue
      hslot1b openRow hcs_eq hmatch hrec0 env hnow0 hrecv hdec hseg rfl rfl hrep hdisc hce'
      hce_back' hnet_pair hloc_a.symm hloc_port hrem_port rfl hverd.1 hverd.2 hflags.1
      hflags.2.1 hflags.2.2 hfin_arv hnd hact hgo hrun
      (runSack_arg_of_take _ _ hdec hseg hflags.2.2) hclk' rfl rfl rfl rfl rfl hrep' hadv'
      rfl rfl hcnt' hother' hat'
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp).input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out (hss := Or.inl (TcpLayerTopCloseArrivePeerFin.open_data_state_ne openRow).2.2.2.2) rel1b hR
      hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb_read hout
      (by change now1.val = max (Machines.callTime now1) now1.val; exact (TcpLayerStepClock.max_callTime_self now1).symm) rfl rfl rfl rfl rfl hrep'
      hadv' rfl rfl hcnt' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base
      net bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot
      openRow hclk_step hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
    let after : Tcp M Bf Rn Rw Ow := { base with
      clock := now1
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have hobs' : TcpObsEq mem after s' := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [hcount, hcnt', ecount]
      · intro j
        by_cases hj : j = at_
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj, hup.other j hj]
    let es : List (CallsEv Msg) := procEv (slotRecordId at_ row0) inc.pair
      (openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m :: rest
    have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS
    refine ⟨at_, after, [.clockTick t] ++ es, htake, ?_, ?_, ?_⟩
    · exact (by simpa only [L, L0, prelude, List.append_assoc] using relA)
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at atS
        exact atS event inStep at' time
    · intro recover
      rw [hL] at onS
      simpa only [L, L0, prelude, List.append_assoc] using onS (onC recover)

section Producers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- Phase 2 `DataArrive` obligation over `TcpTopInvPlus` (parallel to `CloseInputs` in
`tcp_meets_rfc_plus_of_close_plus`). -/
def DataArrivePlus (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (config : memory.Config) (key : Std.Array U8 32#usize) : Prop :=
  ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl),
    TcpTopInvPlus mem laws config key s l h →
    IsPhase2Arrival mem s b →
    ArriveObl mem laws config key s l h now b

/-- Residual inputs for `DataQuietGoInputs` over plain `TcpTopRel`:
`open_go_ack_lift`, `open_go_rtt_bundle` (`sampOf`, `rttOf`, timestamp witness,
`ReceiveRttWitness`, `w_rtt_native`), and `open_go_settled_of_not_finWait1` are
already discharged and supplied to the caller. -/
def DataQuietGoInputsResidual : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {ack : U64} {tv : U32},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    SegRel sg arv.segment →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (ce = true → arv.ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    rxVerd c arv.segment ≠ .rejectSendAck →
    rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    seq.lift_seq c.send.una sg.ack = ok ack →
    c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
    conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
    s'.clock.val = (tcpHostForm config.receive_bytes key).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
      mem.fictionet_corelayerRowsSelf_RowsConnInst.row s.rows j) →
    mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows at_ = ok (some c') →
    let samp := sampOf c sg.stamps ack tv
    let optRtt := rttOf c sg.stamps ack tv
    ∃ (q : List UInt32) (optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (c.state = .FinWait1 → c.send.una = c.send.iss →
        crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true) ∧
      (∀ n, optUrg = some n →
        phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
        (peerFinSeq inc.agreed inc.proto).isNone = true ∧
        ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
          (receivedStream (entries inc.log)).length < uOff ∧
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true ∧
          n = uOff - (receivedStream (entries inc.log)).length) ∧
      (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
        (peerFinSeq inc.agreed inc.proto).isNone = true →
        ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
          (receivedStream (entries inc.log)).length < uOff →
          (match rcvUpOffset inc.agreed inc.proto with
           | none => true
           | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
               decide (v < uOff)) = true →
          ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
      AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
        x m optRtt optUrg optCong emitCwndRed ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c c' n) ∧
      ProcRowOk mem laws config key s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)

/-- Drop-in adapter discharging `DataQuietGoInputs` from `DataQuietGoInputsResidual` via
`open_go_ack_lift`, `open_rtt_inputs`, and `open_go_settled_of_not_finWait1`. -/
theorem dataQuietGoInputs_of_inputsResidual (res : DataQuietGoInputsResidual) :
    DataQuietGoInputs := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk howed hstart
    hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, _, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  obtain ⟨q, optUrg, optCong, emitCwndRed, rs, hrq, hsettled_fw1, hurg_ok, hurg_new, hreact,
    hrs, hstep, hrow_rest⟩ :=
    res hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hseg
      hdisc hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hlift
      hlo hhi htv hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  refine ⟨q, sampOf c sg.stamps ack tv, rttOf c sg.stamps ack tv, optUrg, optCong, emitCwndRed, rs,
    fun ack' tv' hl ht => by
      obtain rfl : ack' = ack := TcpLayerArrive.ok_inj (hl.symm.trans hlift)
      obtain rfl : tv' = tv := TcpLayerArrive.ok_inj (ht.symm.trans htv)
      rfl,
    hrq, fun sample hs => hsamp bts (arv.ce && ecnOn c) q sample hs, ?_,
    hurg_ok, hurg_new, hreact, hrs, hstep, hrow_rest⟩
  intro hu
  by_cases hfw1 : c.state = .FinWait1
  · exact hsettled_fw1 hfw1 hu
  · exact open_go_settled_of_not_finWait1 hRows hslot hst hfw1 hu

/-- `dataQuietOther_live` with `unaIssCrossingOffers` discharged unconditionally via
`TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live` and `DataQuietGoInputs`
reduced to `DataQuietGoInputsResidual`. -/
theorem dataQuietOther_of_inputsResidual
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (res : DataQuietGoInputsResidual) :
    ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
        src dst net bytes sy (ce : Bool) base effective at_ row,
        let r := tcpHostForm config.receive_bytes key
        let t := r.clock l now
        let prelude : List (CallsEv Msg) := if ce then [] else [.clockTick t]
        b = .Upward (.Transport proto dg) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst) →
        network_of src dst = ok (some net) →
        fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes →
        DestinationUnicast b →
        syns_of dg = ok sy → ce_of net dg = ok ce →
        (if ce then base = s ∧ effective = now
         else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
           effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) →
        TcpTopRel mem laws config key base (l ++ prelude) h →
        r.clock (l ++ prelude) effective = t →
        TargetsRow mem base b at_ row false →
        (row.state = .FinWait1 ∨ row.state = .FinWait2 ∨ row.state = .CloseWait) →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t :=
  dataQuietOther_live challengeCountOk (dataQuietGoInputs_of_inputsResidual res)
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))

/-- **Drop-in `DataArrive` producer over `TcpTopRel`**: discharges `unaIssCrossingOffers`
unconditionally via `unaIssCrossingOffers_live` and reduces `DataQuietGoInputs` to
`DataQuietGoInputsResidual`. -/
theorem dataArrive_of_due_and_inputsResidual
    (dataDue : ∀ {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
      (now : U64) (b : Bl), TcpTopRel mem laws config key s l h →
      ∀ at_ row, TargetsRow mem s b at_ row false → IsOpenDataState row.state →
      (row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val) →
      ArriveObl mem laws config key s l h now b)
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (res : DataQuietGoInputsResidual) :
    DataArrive mem laws config key :=
  dataArrive_of_due_and_go dataDue challengeCountOk
    (dataQuietGoInputs_of_inputsResidual res)
    (TcpLayerTopCloseArriveUnaIssOffers.unaIssCrossingOffers_live (mem := mem) (laws := laws))

end Producers

#print axioms sackUsed_ce_back
#print axioms ce_and_ecnOn_eq
#print axioms rowRecovery_of_now_bump
#print axioms rowPathCong_of_now_bump
#print axioms rowSackCong_of_now_bump
#print axioms savedEst_of_now_bump
#print axioms rowRecords_of_now_bump
#print axioms lastRecords_of_now_bump
#print axioms recordsInv_of_now_bump
#print axioms recordsInv_of_obsEq
#print axioms tcpTopInvPlus_of_obsEq
#print axioms tcpTopInvPlus_clock_step
#print axioms open_go_ack_lift
#print axioms open_go_rtt_bundle
#print axioms open_go_records_bundle
#print axioms open_go_settled_of_not_finWait1
#print axioms est_adv_karn_covered
#print axioms est_adv_rto_hold
#print axioms adoptedZero_of_snd_sync
#print axioms est_tail_alive_fields
#print axioms est_proc_alive_sync
#print axioms est_adv_reno_reaction_ok
#print axioms est_adv_saved_loss_flight
#print axioms est_adv_cong_sync_any
#print axioms est_adv_procOut
#print axioms est_same_ack_procOut_react
#print axioms est_same_ack_quiet_procOut
#print axioms est_same_ack_third_procOut
#print axioms dataQuiet_open_step_plus
#print axioms dataQuietGoInputs_of_inputsResidual
#print axioms dataQuietOther_of_inputsResidual
#print axioms dataArrive_of_due_and_inputsResidual

end TcpLayerTopDataArriveQuietInputs
