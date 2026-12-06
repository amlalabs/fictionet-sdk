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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Fin.Take.ArriveTextFinBoard
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Env.Trace.Syn
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckCongSyncQuiet
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.Slice.Out.CrossingAckCompatibleOfRow
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec
import TcpLayer.Effect.Seq.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (CrossingAckCompatible)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataArriveQuietInputs (open_go_ack_lift)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open)
open TcpLayerTopCloseArrivePeerFin (PeerFinGoStep open_data_state_ne open_data_state6
  open_data_has_four_tuple open_data_sync_state open_data_open_with_state open_data_ack_go_fields
  open_data_ack_always_go take_general_open_ticked take_general_open_ticked_closed arrivalClock_val
  fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinTake (finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords RecordsInv TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinInputs

section Universal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # Discharged Go inputs and `RowsInvPlus` producers for open-data peer-`<FIN>` arrivals

`TcpLayerTopCloseArrivePeerFin` reduces incoming `<FIN>` (`FIN = true`) arrivals on
open-data rows (`Established`, `FinWait1`, `FinWait2`, `CloseWait`) to
`PeerFinGoInputs` / `PeerFinGoStep`, `challenge`, and `CrossingOffers`.

This module imports `TcpLayerTopDataArriveQuietInputs` (reusing its shared `RowRecords` /
`TcpTopInvPlus` clock-bump frames, `open_go_ack_lift`, `open_go_rtt_bundle`,
`open_go_records_bundle`, `est_adv_saved_loss_flight`, and `sackUsed_ce_back` without
duplication) and discharges the peer-`<FIN>` specific obligations:

1. **Universal open-data `<FIN>` `.Go` readbacks** (across all four `IsOpenDataState` states):
   - `peerFin_go_acks_new`: `acksNew inc.agreed inc.proto x = decide (c.send.una.val < ack.val)`.
   - `peerFin_isDuplicateAck_false` & `peerFin_dupAcks_update`: incoming `<FIN>`
     segments are never duplicate ACKs (RFC 5681 §2).
   - `peerFin_una_ne_iss_of_not_finWait1`, `peerFin_crossingAckCompatible`,
     `peerFin_crossingAckCompatible_of_not_finWait1`: discharges `CrossingAckCompatible`
     unconditionally whenever `c.state ≠ .FinWait1` or `c.send.iss.val < c.send.una.val`,
     reducing the sole simultaneous-open `FinWait1` (`SND.UNA = ISS`) case to
     `c.agreed.scaling = .Off → c.agreed.send_shift.val = 0`.
   - `peerFin_go_host_fields_of_procRowOk`: discharges all 7 host fields of `c'`
     (`generation`, `ends`, `state ≠ .Closed`, `state ≠ .Listen`, `now`,
     `cold_mask &&& COLD_DEFERRED`, `negative_advice_owed`) via `peerFin_go_row_fields`.
   - `receiveQueueOk_nil`, `rxUrgentOffset_none_of_no_urg`, `peerFin_no_urg_clauses`,
     and `peerFin_reports_clause_of_eq`: empty `ReceiveQueueOk` and all four urgent/report
     conjuncts whenever `URG = false` or `(peerFinSeq inc.agreed inc.proto).isSome = true`.
2. **Concrete native `<FIN>` transitions, row/DueInv clauses, `snd_sync`, state sync,
   and `Established` advancing/same-ACK congestion & Reno reaction discharges**:
   - `arrive_text_closeWait_fin`, `peerFin_closeWait_dup_step`,
     `peerFin_closeWait_dup_snd_sync`, `peerFin_closeWait_dup_row_clauses`: full
     `CloseWait` duplicate `<FIN>` (`c.recv.fin = true`) step, `Fld.snd_sync`,
     `receiveState_finDone_snoc_received`, `c'.owes = true` (when `rxVerd = .accept`),
     and structural/row/`DueInv` clauses of `ProcRowOk`.
   - `peerFin_bare_snd_sync`: `Fld.snd_sync` of an in-order `<FIN>`; the step, the receive log
     and the state moves of an in-order `<FIN>` (text or none) are in
     `TcpLayerTopCloseArrivePeerFinInOrder` and `TcpLayerTopCloseArrivePeerFinInOrderState`.
   - (the full advancing-ACK `Fld.cong_sync`, `peerFin_est_bare_adv_cong_sync_any`, is in
     `TcpLayerTopCloseArrivePeerFinResidual`, next to the SACK entry's budget it reads).
   - `peerFin_est_bare_same_ack_cong_sync`: **full same-ACK `Fld.cong_sync`** on
     `Established` or `FinWait2` bare in-order `<FIN>` (`ack = c.send.una`, recovery state kept),
     using `same_ack_quiet_cong`, `same_ack_round_cold`, `same_ack_cong_sync_quiet`,
     and `peerFin_isDuplicateAck_false` (zero duplicate-ACK guard needed because
     `FIN = true` is never a duplicate ACK in Rust or RFC 5681).
3. **Factored `PeerFinGoInputsResidual` & the `TcpTopInvPlus` producers**:
   - `PeerFinGoInputsResidual`, `PeerFinGoPlusStep`, `peerFinGoPlusStep_of_inputsResidual`:
     the Go step over `RowRecords`, factoring `Established` bare in-order advancing-ACK
     (`est_bare_adv`) and same-ACK (`est_bare_same_ack`) slices with their discharged
     `Fld.cong_sync`, `Fld.snd_sync`, `StateSyncAt`, and structural/row/`DueInv` witnesses;
     the FIN-WAIT-1 row with SND.UNA = ISS reads its send shift from `RowReads.shift_off`.
   - `peerFin_arrival_quiet_plus`, `peerFin_arrival_plus`: `TcpTopInvPlus` producers
     carrying `RowRecords` and discharging both `challenge` (via `TcpLayerTopChallengeWire`)
     and `CrossingOffers` (via `RowMatchesInc.crossing_offers`).
-/

/-! ## Section 1: Universal open-data `<FIN>` `.Go` readbacks -/

/-- On any open-data `.Go` peer-`<FIN>` arrival, `acksNew` agrees with `c.send.una.val < ack.val`. -/
theorem peerFin_go_acks_new {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    {ack : U64}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hiss : (sndState inc.agreed inc.proto).iss.isSome = true)
    (hseg : SegRel sg arv.segment)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) :
    acksNew inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp) =
      decide (c.send.una.val < ack.val) := by
  obtain ⟨ack', hlift', hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  exact peer_fin_acks_new env hiss rfl hack hseg.ack hlift ⟨hlo, hhi⟩

/-- Incoming `<FIN>` segments are never duplicate ACKs (RFC 5681 §2). -/
theorem peerFin_isDuplicateAck_false (a : Agreed) (p : List Event) (x : Rx)
    (hfin : x.seg.header.flags.fin = true) :
    isDuplicateAck a p x = false :=
  TcpLayerTopCloseArriveOpenFinRfc.isDuplicateAck_fin_false a p x hfin

/-- Outside `FinWait1` (`Established`, `FinWait2`, `CloseWait`), `SND.UNA ≠ ISS`. -/
theorem peerFin_una_ne_iss_of_not_finWait1 {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state) (hnfw1 : c.state ≠ .FinWait1) :
    c.send.una ≠ c.send.iss := by
  intro hu
  have hft := open_data_has_four_tuple hst
  rcases (hRows.syn_una_iss_sync at_ c hslot hft).2 hu with h0 | h0 | h0 | h0
  · exact (open_data_state_ne hst).2.2.2.2 h0
  · exact (open_data_state_ne hst).2.2.2.1 h0
  · exact hnfw1 h0
  · rw [h0] at hst; exact hst

/-- **A row past our SYN has an established log after a receive** (SND.UNA ≠ ISS, so
ISS < SND.UNA): the old log is established (its `snd_sync` reads the latch from SND.UNA,
`established`), and a receive without SYN keeps the peer's SYN and the latch. -/
theorem peerFin_est_after_of_una_ne {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hft : HasFourTuple c.state) (hsyn : x.seg.header.flags.syn = false)
    (hne : c.send.una ≠ c.send.iss) :
    established inc.agreed (inc.proto ++ [.received x]) = true := by
  have hiu : c.send.iss.val < c.send.una.val := by
    have hle := env.iss_le_una
    have hne' : c.send.una.val ≠ c.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
    omega
  have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hest : established inc.agreed inc.proto = true := by
    unfold established
    rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  have hps := (TcpLayerTopDataProcSnd.nonSyn_observers_snoc_rx inc.agreed inc.proto x hsyn).1
  unfold established at hest ⊢
  rw [hps]
  simp only [Bool.and_eq_true] at hest ⊢
  exact ⟨hest.1, TcpProtoSpec.SendStream.sndState_synAcked_append _ _ _ hest.2⟩

/-- SND.UNA past ISS on an open-data row other than FIN-WAIT-1
(`peerFin_una_ne_iss_of_not_finWait1`, `OpenEnv.iss_le_una`). -/
theorem peerFin_iss_lt_una_of_not_finWait1 {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : IsOpenDataState c.state) (hnfw1 : c.state ≠ .FinWait1) :
    c.send.iss.val < c.send.una.val := by
  have hne := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hst hnfw1
  have := env.iss_le_una
  have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
  omega

/-- Unconditional `CrossingAckCompatible` whenever `c.send.iss.val < c.send.una.val`
(automatic on `Established`, `FinWait2`, and `CloseWait`), and on `FinWait1` with
`SND.UNA = ISS` given `c.agreed.scaling = .Off → c.agreed.send_shift.val = 0`. -/
theorem peerFin_crossingAckCompatible {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
    {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hsendShiftOff : c.state = .FinWait1 → c.send.una = c.send.iss →
      c.agreed.scaling = .Off → c.agreed.send_shift.val = 0) :
    CrossingAckCompatible inc.agreed inc.proto x := by
  have hft := open_data_has_four_tuple hst
  have hnss := (open_data_state_ne hst).2.2.2.2
  intro hcross hunset _
  by_cases hu : c.send.una = c.send.iss
  · have hfw1 : c.state = .FinWait1 := by
      by_contra hnfw1
      exact peerFin_una_ne_iss_of_not_finWait1 hRows hslot hst hnfw1 hu
    exact TcpLayerTopDataGeneralGoAdvReact.crossing_settlement_options hRows hslot hft hnss hmatch0 offers
      (hsendShiftOff hfw1 hu) hcross hunset
  · have hiu : c.send.iss.val < c.send.una.val := by
      have hle := env.iss_le_una
      have hne : c.send.una.val ≠ c.send.iss.val := fun e => hu (UScalar.eq_of_val_eq e)
      omega
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hest : established inc.agreed inc.proto = true := by
      unfold established
      rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
    have hset := (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hest hcross
    rw [hset] at hunset
    cases hunset

/-- Unconditional `CrossingAckCompatible` whenever `c.state ≠ .FinWait1`
(`Established`, `FinWait2`, `CloseWait`). -/
theorem peerFin_crossingAckCompatible_of_not_finWait1 {s : Tcp M Bf Rn Rw Ow}
    {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize} {c : conn.Conn Bf Rn}
    {inc : Inc Msg} {rs0 : ReceiveState} {x : Rx}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hst : IsOpenDataState c.state) (hnfw1 : c.state ≠ .FinWait1)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto) :
    CrossingAckCompatible inc.agreed inc.proto x :=
  peerFin_crossingAckCompatible hRows hslot hst hmatch0 env offers
    (fun hfw1 => absurd hfw1 hnfw1)

/-- `ReceiveQueueOk` holds unconditionally whenever the queued position list is empty (`q = []`). -/
theorem receiveQueueOk_nil (a : Agreed) (p : List Event) (r : Rx) (hq : r.d.queued = []) :
    ReceiveQueueOk a p r := by
  unfold ReceiveQueueOk
  rw [hq]
  cases receiveArrival a p (receiveState a p) r with
  | none => rfl
  | some _ => intro _ hy; cases hy

/-- When `URG = false`, `rxUrgentOffset` is always `none`. -/
theorem rxUrgentOffset_none_of_no_urg (a : Agreed) (p : List Event) (x : Rx)
    (hnurg : x.seg.header.flags.urg = false) :
    rxUrgentOffset a p x = none := by
  unfold rxUrgentOffset rxUrgent
  simp [hnurg]

/-- Equal `reports` fields immediately discharge the `optUrg = none` reports clause of
`PeerFinGoInputs`. -/
theorem peerFin_reports_clause_of_eq {c c' : conn.Conn Bf Rn}
    (hrep : c'.reports = c.reports) :
    ((none : Option Nat) = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) := by
  intro _
  unfold rowPendingReports
  rw [hrep]
  exact ⟨rfl, rfl⟩

end Universal

section ConcreteFin

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-! ## Section 2: Concrete native `<FIN>` transitions, row clauses, & congestion/Reno discharges -/

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

/-- `arrive_text` on a `CloseWait` row with `c.recv.fin = true` and a `<FIN>` segment
(RFC 9293 §3.10.7.4, seventh & eighth checks): text and URG are ignored, `arrive_fin`
only sets `ack_owed := true`, and the row stays in `CloseWait` with `recv`, `reports`,
`recv_buffer`, and `early` unchanged. -/
theorem arrive_text_closeWait_fin (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hst : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hfin : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (bounded : c.recv.next.val < seq.LIMIT.val) :
    arrive.Conn.arrive_text iR iM eR eM c seg bytes =
      ok { c with incarnation.ack_owed := true } := by
  have stateRead : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, false) := by
    rw [hst]
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨position, lifted, positionValue⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.recv.next seg.seq (by rw [limit] at bounded; omega))
  have positionBound : position.val ≤ c.recv.next.val + 2 ^ 31 := by
    rw [positionValue]
    unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  have synBound : (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8)).val ≤ 1 := by
    cases ((seg.flags &&& arrive.SYN) != 0#u8) <;> decide
  obtain ⟨textPosition, added, _⟩ := add_ok position
    (core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8))
    (by rw [u64_max_eq]; rw [limit] at bounded; omega)
  obtain ⟨c', hrun, hdup, -⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec iR iM eR eM c bounded
  have hntw : c.incarnation.state ≠ .TimeWait := by
    change c.state ≠ .TimeWait
    rw [hst]; intro h; cases h
  have hc' : c' = { c with incarnation.ack_owed := true } := (hdup hrfin).2 hntw
  subst hc'
  have hnr : ¬ (({ c with incarnation.ack_owed := true } : conn.Conn B E).recv.next >= seq.LIMIT) := by
    intro h
    have : seq.LIMIT.val ≤ c.recv.next.val := h
    omega
  unfold arrive.Conn.arrive_text
  refine (congrArg (fun result => Std.bind result _)
    (?_ : _ = ok (c.state, false))).trans ?_
  · exact stateRead
  have unchanged : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := by
    cases c; rfl
  simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerTopCloseArriveSpec.arrive_has_spec, lift,
    added, Bool.and_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, unchanged,
    Bool.and_true, hfin, hrfin, Bool.true_or, hrun, hnr]

/-- Exact field equality bundle linking the processed row `c'` back to `c2` (the ACK-check row)
across the receive tail of a `CloseWait` duplicate `<FIN>` or bare in-order `<FIN>`. -/
structure FinTailKeep (c2 c' : conn.Conn B E) : Prop where
  send : c'.send = c2.send
  congestion : c'.congestion = c2.congestion
  send_cold : c'.send_cold = c2.send_cold
  agreed : c'.agreed = c2.agreed
  ends : c'.ends = c2.ends
  has_rx_ack_window : c'.has_rx_ack_window = c2.has_rx_ack_window
  last_rx_ack_window : c'.last_rx_ack_window = c2.last_rx_ack_window
  rtt : c'.rtt = c2.rtt
  rtt_config : c'.rtt_config = c2.rtt_config
  cc : c'.cc = c2.cc
  retrans : c'.retrans = c2.retrans
  karn : c'.karn = c2.karn
  reset : c'.reset = c2.reset
  settings : c'.settings = c2.settings
  sacked : c'.sacked = c2.sacked
  send_buffer : c'.send_buffer = c2.send_buffer
  reopen : c'.reopen = c2.reopen
  isn : c'.incarnation.isn = c2.incarnation.isn
  resend : c'.incarnation.resend = c2.incarnation.resend

/-- `FinTailKeep` composes along consecutive stages of the receive tail. -/
theorem FinTailKeep.trans {c1 c2 c3 : conn.Conn B E} (h12 : FinTailKeep c1 c2)
    (h23 : FinTailKeep c2 c3) : FinTailKeep c1 c3 :=
  ⟨h23.send.trans h12.send, h23.congestion.trans h12.congestion,
    h23.send_cold.trans h12.send_cold, h23.agreed.trans h12.agreed, h23.ends.trans h12.ends,
    h23.has_rx_ack_window.trans h12.has_rx_ack_window,
    h23.last_rx_ack_window.trans h12.last_rx_ack_window, h23.rtt.trans h12.rtt,
    h23.rtt_config.trans h12.rtt_config, h23.cc.trans h12.cc, h23.retrans.trans h12.retrans,
    h23.karn.trans h12.karn, h23.reset.trans h12.reset, h23.settings.trans h12.settings,
    h23.sacked.trans h12.sacked, h23.send_buffer.trans h12.send_buffer,
    h23.reopen.trans h12.reopen, h23.isn.trans h12.isn, h23.resend.trans h12.resend⟩

variable {M Bf Rn Rw Ow : Type}

/-- **The ECN state a `CloseWait` duplicate `<FIN>` leaves through the zero-window allowance**
(`rxVerd = .outsideWindow`): the segment is not acceptable, so the tail takes the `<CWR>` step and
no CE step (RFC 3168 section 6.1.5: a CE mark on an out-of-window segment is not honored), and the
row's ECN state is `tailEcnCe c2 sg false`. -/
theorem peerFin_closeWait_dup_outside_ecn
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hout : rxVerd c arv.segment = .outsideWindow)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c')) :
    c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg false := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans hfin'
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  have ackStage :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hst2 := ackStage.state_after
  have hrecv2 := ackStage.recv_kept
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  -- The segment is not acceptable (`acceptable` reads `rxInWin`).
  have hA : isAcc = false := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
      exact this
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq _ _ _ _ c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
      hWv hacc]
    exact rxInWin_of_outside hout
  -- No timestamp step and no CE step: `c4 = c3` and `c5` takes the `<CWR>` step only.
  have hc4 : c4 = c3 := hc4b (fun h => by rw [hA] at h; cases h)
  have hc5 := hc5b (fun h => by rw [hA] at h; cases h)
  -- `heard` keeps the agreement and the ECN state.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec _ _ _ _ c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3agr : c3.agreed = c2.agreed := by rw [hc3eq]
  have h3ecn : c3.ecn = c2.ecn := by rw [hc3eq]
  have htail3 : TcpLayerTopDataGeneralGo.tailEcn c3 sg = TcpLayerTopDataGeneralGo.tailEcn c2 sg := by
    unfold TcpLayerTopDataGeneralGo.tailEcn; rw [h3agr, h3ecn]
  -- The duplicate `<FIN>` text step only owes an ACK, and the tail keeps the ECN state.
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b
    hc5a hc5b
  have hcw5 : c5.state = .CloseWait := by rw [hc5shape]; exact hcw2
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have htext := arrive_text_closeWait_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 sg bytes hcw5 (by rw [hrecv5]; exact hrfin) hfin_u8 (by rw [hrecv5]; exact env.next_lim)
  rw [htext] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6
  have hncl6 : ({ c5 with incarnation.ack_owed := true } : conn.Conn Bf Rn).state ≠ .Closed := by
    change c5.state ≠ .Closed; rw [hcw5]; intro h; cases h
  obtain ⟨_, hc'shape, -⟩ := htail hncl6
  have hecn5 : c'.ecn = c5.ecn := by rw [hc'shape]
  have hce0 : TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg false =
      TcpLayerTopDataGeneralGo.tailEcn c2 sg := by
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  rw [hecn5, hc5, hce0]
  change TcpLayerTopDataGeneralGo.tailEcn c4 sg = _
  rw [hc4, htail3]

/-- Unconditional `Fld.snd_sync` on `CloseWait` duplicate `<FIN>` via `go_snd_sync_open`. -/
theorem peerFin_closeWait_dup_snd_sync
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hcw : c.state = .CloseWait)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hsend : c'.send = c2.send) :
    Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc [.received x m]) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hne : c.send.una ≠ c.send.iss :=
    peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hcw]; intro h; cases h)
  have hsa : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne (UScalar.eq_of_val_eq e)
    omega
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR
    (Or.inr (Or.inr (Or.inr (Or.inl hcw)))) (by rw [hcs_nm]; simp) hmatch0 hsa env.una_le_max
  exact go_snd_sync_open (bufLaw laws) (runsLaw laws) env hmatch0 hft
    (by rw [hcw]; intro h; cases h) (Or.inl hsa) hshift hseg hsyn hack hxa hact hgo hsend

/-- Unconditional `Fld.snd_sync` on a bare in-order `<FIN>` whenever `c.send.iss.val < c.send.una.val`
(automatic on `Established` and `FinWait2`) via `go_snd_sync_open`. -/
theorem peerFin_bare_snd_sync
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {arv : Arrival} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {x : Rx} {m : RecvMore}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hsa : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hxa : x.arrival = arv) (hact : x.d.action = .process)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hsend : c'.send = c2.send) :
    Fld.snd_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
      (procInc inc [.received x m]) := by
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hst6 := open_data_state6 hopen
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot hR hst6
    (by rw [hcs_nm]; simp) hmatch0 hsa env.una_le_max
  exact go_snd_sync_open (bufLaw laws) (runsLaw laws) env hmatch0 hft
    (open_data_state_ne hopen).2.1 (Or.inl hsa) hshift hseg hsyn hack hxa hact hgo hsend

/-- **What the ACK check keeps on an ACK that does not advance** (`SEG.ACK ≤ SND.UNA`, any open
state; `arrive_ack_with_sync_total_detail_spec`): SND.UNA, SND.MAX, the agreed options and the
ends, and it records the segment's window as the last one seen. -/
theorem peerFin_nonAdv_ack_row
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {c c2 : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    {a : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok a)
    (hle : a.val ≤ c.send.una.val) :
    c2.send.una = c.send.una ∧ c2.send.max = c.send.max ∧ c2.ends = c.ends ∧
      c2.agreed = c.agreed ∧ c2.has_rx_ack_window = true ∧ c2.last_rx_ack_window = sg.window := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  obtain ⟨ack0, hlift0, hlo0, -⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift0
  have hlo : c.send.una.val - c.send.max_window.val ≤ a.val := by
    rw [TcpLayerArrive.ok_inj hlift0]; exact hlo0
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have inRangeFacts := inside ⟨hlo, Nat.le_trans hle env.una_le_max⟩
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  rw [ite_eq_right (Nat.not_lt.mpr hle)] at una2
  exact ⟨una2, max2, ends2, agr2, has2, last2⟩

/-- **Full non-advancing `Fld.cong_sync` on a peer `<FIN>` in any open state** whose ACK check
keeps the recovery state (`SEG.ACK ≤ SND.UNA`: the same ACK or an old one), for the record's new
log with `quietReaction` after the receive. The receive tail keeps what the ACK check left
(`FinTailKeep c2 c'`). Because `FIN = true` guarantees both
`((sg.flags &&& arrive.FIN) != 0) = true` in Rust and `isDuplicateAck = false` in RFC 5681
(`peerFin_isDuplicateAck_false`), NO duplicate-ACK guard is needed, and no congestion record
answers a fast retransmit: `same_ack_quiet_cong`, `same_ack_round_cold`, and
`same_ack_cong_sync_quiet` discharge `Fld.cong_sync`. A round count the SACK ingest reset is
read against the agreed SACK option (`agreed_sack_sync`). -/
theorem peerFin_est_bare_same_ack_cong_sync
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8}
    {ceHon : Bool}
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hiu : c.send.iss.val < c.send.una.val)
    (hseg : SegRel sg arv.segment)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (htk : FinTailKeep c2 c')
    {a : U64} (hlift : seq.lift_seq c.send.una sg.ack = ok a)
    (hle : a.val ≤ c.send.una.val)
    (hkept : c2.congestion.recovery = c.congestion.recovery)
    (reduced : Bool) (ur : List (Entry Msg))
    (hur : ur = [] ∨ ∃ tu n, ur = [Entry.report tu (.urgent n)]) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (ur ++ quietReaction c c' x.t reduced))) := by
  intro x
  have hft : HasFourTuple c.state := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> trivial
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    have h1 := TcpLayerArrive.has_fin sg.flags
    rw [TcpLayerTopCloseArriveSpec.arrive_has_spec] at h1
    exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfin)
  obtain ⟨_, _, _, _, _, _, _, _, readRound⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle
  -- A round count the SACK ingest reset is read against the agreed SACK option.
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnss : c.state ≠ .SynSent := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  have hntw : c.state ≠ .TimeWait := by
    rcases env.state with h | h | h | h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hpeerOn, hourOn⟩ := hmatch0.agreed_sack_sync hft hnss hntw
  have hsynsNe : ourSyns inc.proto ≠ [] := by
    intro hnil
    have hnone := TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil inc.agreed inc.proto hnil
    rw [hnone] at hiss_some; cases hiss_some
  have hagreedOn : c.agreed.sack = conn.Sack.On → sackAgreed inc.proto = true := by
    intro on
    unfold sackAgreed
    simp only [Bool.and_eq_true]
    exact ⟨hourOn on hsynsNe, hpeerOn.mp on⟩
  have roundSent : c'.send_cold.ep_seg_sent = c.send_cold.ep_seg_sent ∨
      (c'.send_cold.ep_seg_sent = 0#u64 ∧
        (sackAgreed inc.proto = true ∨ c.send.una = c.send.max)) := by
    rw [htk.send_cold]
    rcases readRound.1 hfin_u8 hkept with same | ⟨reset, sack⟩
    · exact Or.inl same
    · exact Or.inr ⟨reset, Or.inl (hagreedOn sack)⟩
  have hnodup_cond : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
      c.last_rx_ack_window = sg.window) := by
    intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
  have hnodup_short : ¬ (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val) := by
    intro h; rw [hfin_u8] at h; exact Bool.noConfusion h.2.1
  obtain ⟨una2, max2, ends2, agr2, has2, last2⟩ :=
    peerFin_nonAdv_ack_row (mem := mem) (laws := laws) env hgo hlift hle
  obtain ⟨cg, hframe, -, -, hnodup, -⟩ :=
    same_ack_quiet_cong (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle hkept
  have fmss := hframe.mss_kept
  have frec := hframe.recover_kept
  have frecov := hframe.recovery_kept
  have fdup := hframe.duplicate_acks_kept
  have fcw := hframe.cwnd_le
  have fss := hframe.ssthresh_le
  obtain ⟨cg', -, hround', -, hq2⟩ :=
    same_ack_round_cold (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      env.cold (Nat.le_trans env.iss_lo env.iss_le_una) (Nat.le_of_lt env.max_lim)
      env.state hgo hlift hle hkept
  obtain ⟨heq_c2, hcw_le⟩ := hnodup (fun _ _ => hnodup_cond)
  obtain ⟨hre_eq, hkeep_c2⟩ := hq2 (fun duplicate => hnodup_short duplicate.2)
  have hnew : acksNew inc.agreed inc.proto x = false := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_false (Nat.not_lt.mpr hle)
  have hdup_f : isDuplicateAck inc.agreed inc.proto x = false :=
    peerFin_isDuplicateAck_false inc.agreed inc.proto x hfin
  -- A `<FIN>` is no duplicate ACK, so no congestion record answers a fast retransmit.
  have hlatch : quietReaction c c' x.t reduced ≠ [] →
      fastRetransmitRecord inc.agreed (entries inc.log ++ [Entry.received x m]) = true →
      c.congestion.recovery = .Fast := by
    intro _ hf
    rw [fastRetransmitRecord_snoc_received] at hf
    have hd := peerFin_isDuplicateAck_false inc.agreed (proj (entries inc.log)) x hfin
    simp [entersFastRecovery, hd] at hf
  obtain ⟨k1, k2, k3, k4, k5⟩ := ColdKeep.trans hkeep_c2 (ColdKeep.of_eq htk.send_cold)
  refine same_ack_cong_sync_quiet (ur := ur) (rq := quietReaction c c' x.t reduced) hmatch0 hft hestL
    rfl hack hnew
    (by rw [htk.send, una2]) (by rw [htk.send, max2]) (by rw [htk.agreed, agr2])
    (by rw [htk.ends, ends2]) (by rw [htk.congestion, heq_c2]; exact fmss)
    (by rw [htk.congestion, heq_c2]; exact frec)
    (by rw [htk.congestion, heq_c2]; exact frecov)
    (by rw [hdup_f, htk.congestion, heq_c2]; exact congrArg UScalar.val fdup)
    (by rw [htk.congestion, hre_eq]; exact hround')
    ⟨k1, k2, k3, k4, k5⟩ roundSent
    (by rw [htk.has_rx_ack_window, has2]) ?_ hur ?_ hlatch ?_ hntw
  · rw [htk.last_rx_ack_window, last2]
    change sg.window.val = arv.segment.header.window.toNat
    rw [hseg.window, UInt16.toNat_ofNat']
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
  · intro _
    rw [htk.congestion]
    refine ⟨Nat.le_trans hcw_le fcw, ?_⟩
    rw [heq_c2]; exact fss

end ConcreteFin

/-! ## Section 3: Minimal factored `PeerFinGoInputsResidual` & the `PeerFinGoPlusStep` producer -/

/-- A peer `<FIN>` the run leaves untaken (cases (B), (C) and the zero-window FIN on a row keeping
no FIN; on a row keeping one, a FIN with no text at RCV.NXT, ignored at or past the kept FIN or
cutting the held runs below it): the processed row has not taken a FIN, and the row keeps none
before the arrival or the segment has no text at RCV.NXT. -/
def PeerFinUntakenCase {B E : Type} (c c' : conn.Conn B E) (_sg : arrive.Seg) (arv : Arrival) :
    Prop :=
  c'.recv.fin = false ∧
    (¬ TcpLayerArrive.KeptFin c ∨ TcpLayerTopDataGeneralGoTakesText.NoTextAtNext c arv.segment)

variable {M Bf Rn Rw Ow : Type}

/-- A peer FIN past the FIN the row keeps (`KeptFin`), on accepted text from at or before RCV.NXT
that joins the held runs (outside `TailGeometry`), case (4)(iii): the run cuts the text at the kept
FIN, takes it and ignores the segment's (RFC 9293 section 3.10.7.4). Routed through the kept-join
`other_go` steps (`KeptFinOk`) on ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2. -/
def PeerFinKeptJoinCase {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpStorageLaws mem) (c _c2 : conn.Conn Bf Rn) (sg : arrive.Seg) (arv : Arrival) : Prop :=
  TcpLayerArrive.KeptFin c ∧
    c.recv_cold.early_fin.val < TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val + sg.text.val ∧
    rxVerd c arv.segment = .accept ∧
    ¬ TcpLayerTopDataGeneralGo.TailGeometry (bufLaw laws) (runsLaw laws) c sg ∧
    (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)

#print axioms peerFin_go_acks_new
#print axioms peerFin_isDuplicateAck_false
#print axioms peerFin_una_ne_iss_of_not_finWait1
#print axioms peerFin_crossingAckCompatible
#print axioms peerFin_crossingAckCompatible_of_not_finWait1
#print axioms receiveQueueOk_nil
#print axioms rxUrgentOffset_none_of_no_urg
#print axioms peerFin_reports_clause_of_eq
#print axioms arrive_text_closeWait_fin
#print axioms peerFin_closeWait_dup_snd_sync
#print axioms peerFin_bare_snd_sync
#print axioms peerFin_est_bare_same_ack_cong_sync
end TcpLayerTopCloseArrivePeerFinInputs
