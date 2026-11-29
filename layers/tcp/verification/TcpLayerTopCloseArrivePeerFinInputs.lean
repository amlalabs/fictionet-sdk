import TcpLayerTopDataArriveQuietInputs
import TcpLayerTopCloseArrivePeerFin
import TcpLayerTopCloseArrivePeerFinDue
import TcpLayerTopCloseArrivePeerFinGoRow
import TcpLayerTopCloseArriveClosingGoTailAny
import TcpLayerTopCloseArriveClosingGoFields
import TcpLayerTopCloseArriveFinLog
import TcpLayerTopCloseArriveFinStep
import TcpLayerTopCloseArriveFinTake
import TcpLayerTopCloseArriveOpenFinRfc
import TcpLayerTopDataCloseDueCompose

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
   - `peerFin_bare_in_order_step`, `peerFin_bare_snd_sync`,
     `peerFin_est_bare_state_sync`, `peerFin_finWait2_bare_state_sync`,
     `peerFin_est_bare_row_clauses`: full bare in-order `<FIN>` (`sg.text = 0`,
     `URG = false`, `c.recv.fin = false`, `¬ KeptFin c`, `rxVerd = .accept`,
     `SEG.SEQ = RCV.NXT`, `RCV.NXT < RCV.EDGE`) step with exact `c2`-field equalities,
     `c'.ack_owed = true`, `c'.owes = true`, `FinTaken`, `RcvFinAt`, `needsAck = true`,
     `StateSyncAt` (`Established → CloseWait`, `FinWait2 → TimeWait` with `TwEntered` /
     `TwExactAt`), `Fld.snd_sync`, and structural/row/`DueInv` clauses of `ProcRowOk`.
   - `peerFin_est_bare_adv_cong_sync_any`: **full advancing-ACK `Fld.cong_sync`** on
     `Established` bare in-order `<FIN>` covering all four advancing-ACK paths
     (outside recovery without ECE, outside recovery with ECN+ECE, partial/full ACK in
     fast recovery, and SACK recovery entry `advEntered` with `entryReaction`), using
     `est_adv_saved_loss_flight` and `peerFin_bare_snd_sync`.
   - `peerFin_est_bare_same_ack_cong_sync`: **full same-ACK `Fld.cong_sync`** on
     `Established` or `FinWait2` bare in-order `<FIN>` (`ack = c.send.una`, recovery state kept),
     using `same_ack_quiet_cong`, `same_ack_round_cold`, `same_ack_cong_sync_quiet`,
     and `peerFin_isDuplicateAck_false` (zero duplicate-ACK guard needed because
     `FIN = true` is never a duplicate ACK in Rust or RFC 5681).
   - `peerFin_est_bare_adv_reno_reaction_ok`: advancing-ACK Reno `AdvReactionOk` on
     `Established` bare in-order `<FIN>`.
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

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralDefs
  (TcpObsEq tcpTopRel_of_obsEq)
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet segRel_of_take connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact
  (AdvReactionOk CrossingAckCompatible burstEs advRest)
open TcpLayerTopDataGeneralGoAdvCong
  (OpenAck open_ack_step adv_open_congestion headEs headEs_quiet3)
open TcpLayerTopDataGeneralGoAdvCongCc
  (LossKeep adv_open_congestion_cc adv_ece_congestion adv_cong_sync_open_cc
   adv_cong_sync_quiet adv_prev_loss_proc cc_ack_of
   PartialAck FullAck adv_fast_congestion adv_cong_sync_partial adv_cong_sync_full
   adv_prev_loss_partial adv_prev_loss_full
   advEntered entryReaction adv_entry_row adv_cong_sync_entry
   adv_prev_loss_finish adv_prev_loss)
open TcpLayerTopDataGeneralGoSameAckCong
  (ColdKeep quietReaction same_ack_quiet_cong same_ack_round_cold same_ack_cong_sync_quiet)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf open_rtt_inputs)
open TcpLayerTopDataGeneralGoReactInputs (adv_reaction_ok_open_all adv_reaction_rest_open)
open TcpLayerTopDataArriveQuietInputs
  (recordsInv_of_now_bump tcpTopInvPlus_of_obsEq tcpTopInvPlus_clock_step
   open_go_ack_lift open_go_records_bundle est_adv_saved_loss_flight)
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed DecodedArrival)
open TcpLayerTopCloseArriveClosingGo (below_of_dgArrival takeSeg_facts runSack runSackLen)
open TcpLayerTopCloseArriveClosingGoFields (go_snd_sync_open gen_mono_proc)
open TcpLayerTopCloseArrivePeerFin
  (PeerFinGoStep PeerFinGoInputs peerFinGoStep_of_inputs
   open_data_state_ne open_data_state6 open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_ack_go_fields open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val
   fin_bit_u8_of_nat flags_fin_of_u8 peer_fin_returns peer_fin_acks_new
   peerFin_arrival_quiet peerFin_arrival)
open TcpLayerTopCloseArrivePeerFinGoRow (peerFin_go_row_fields)
open TcpLayerTopCloseArriveClosingGoTailAny (pre_text_shape_any)
open TcpLayerTopDataGeneralGo (aogw_go_tail_shape)
open TcpLayerTopCloseArriveFinLog (FinInOrder bare_fin_in_order)
open TcpLayerTopCloseArriveFinStep
  (StateSyncAt RcvFinAt TwExactAt TwEntered FinTaken
   established_fin finWait2_fin)
open TcpLayerTopCloseArriveFinTake (arrive_text_bare_fin finTail_fin)
open TcpLayerTopHandshakeSynRecvEndNextDefs (slotWf_of_rowsInv)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopRowsInvPlus
  (RowRecords RecordsInv TcpTopInvPlus)

set_option autoImplicit false

namespace TcpLayerTopCloseArrivePeerFinInputs

/-! ## Section 1: Universal open-data `<FIN>` `.Go` readbacks -/

section Universal

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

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

/-- `dupAcks` across an incoming `<FIN>` resets to `0` on advancing ACK and stays
unchanged otherwise. -/
theorem peerFin_dupAcks_update {M' : Type} (a : Agreed) (tr : List (Entry M'))
    (x : Rx) (m : RecvMore) (hfin : x.seg.header.flags.fin = true) :
    dupAcks a (tr ++ [.received x m]) =
      if acksNew a (proj tr) x then 0 else dupAcks a tr :=
  TcpLayerTopCloseArriveOpenFinRfc.dupAcks_snoc_received_fin a tr x m hfin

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
    exact TcpLayerTopCloseArriveClosingGoStep.crossing_settlement_options hRows hslot hft hnss hmatch0 offers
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

/-- All 7 host fields of `PeerFinGoInputs` follow directly from `peerFin_go_row_fields`
once `c'.recv.next.val < seq.LIMIT.val` (in particular, from `ProcRowOk` + `HasFourTuple c'.state`). -/
theorem peerFin_go_host_fields_of_procRowOk {s' : Tcp M Bf Rn Rw Ow} {l' : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : IsOpenDataState c.state)
    (hr : (TcpProtoSpec.Flags.ofNat sg.flags.val).rst = false)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hsyn : (TcpProtoSpec.Flags.ofNat sg.flags.val).syn = false)
    (hya : (TcpProtoSpec.Flags.ofNat sg.flags.val).ack = true)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hok : ProcRowOk mem laws config key s' l' at_ c' inc')
    (hfour' : HasFourTuple c'.state) :
    c'.generation = c.generation ∧ c'.ends = c.ends ∧
    c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hne', -, -, hedge', -⟩ :=
    hok.slot_wf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hfour'
  exact peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env hst hr hm hpass hsyn hya hgo hrun
    (by omega)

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

/-- Whenever `URG = false` or `(peerFinSeq inc.agreed inc.proto).isSome = true`, `optUrg = none`
discharges all three urgent-offset/urgent-set conjuncts of `PeerFinGoInputs`. -/
theorem peerFin_no_urg_clauses {c c' : conn.Conn Bf Rn} {inc : Inc Msg} {x : Rx}
    (hno : x.seg.header.flags.urg = false ∨ (peerFinSeq inc.agreed inc.proto).isSome = true) :
    (∀ n, (none : Option Nat) = some n →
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
        ∃ n, (none : Option Nat) = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) ∧
    (∀ n, (none : Option Nat) = some n → UrgentSet c c' n) := by
  refine ⟨fun _ h => (by cases h), fun _ hnone uOff hu _ _ => ?_, fun _ h => (by cases h)⟩
  exfalso
  rcases hno with hnurg | hsome
  · rw [rxUrgentOffset_none_of_no_urg inc.agreed inc.proto x hnurg] at hu
    cases hu
  · cases hp : peerFinSeq inc.agreed inc.proto with
    | none => rw [hp] at hsome; cases hsome
    | some _ => rw [hp] at hnone; cases hnone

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

/-! ## Section 2: Concrete native `<FIN>` transitions, row clauses, & congestion/Reno discharges -/

section ConcreteFin

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

private theorem u64_max_eq : UScalar.max UScalarTy.U64 = 2 ^ 64 - 1 := by
  rw [UScalar.max_def]; simp [UScalarTy.numBits]

private theorem add_ok {ty : UScalarTy} (x y : UScalar ty) (h : x.val + y.val ≤ UScalar.max ty) :
    ∃ z : UScalar ty, x + y = ok z ∧ z.val = x.val + y.val :=
  TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := x) (y := y) h)

/-- Helper: when `rxVerd c seg = .accept`, `arrive.acceptable` returns `true`. -/
private theorem isAcc_true_of_accept {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    {sg : arrive.Seg} {seg : Segment} {L W : U64} {isAcc : Bool}
    (env : OpenEnv lwB lwE c a p rs) (hseg : SegRel sg seg) (hverd : rxVerd c seg = .accept)
    (hL : arrive.segment_length sg = ok L)
    (hW : conn.Conn.receive_window iR iM eR eM c = ok W)
    (hacc : arrive.acceptable c.recv.next W sg.seq L = ok isAcc) :
    isAcc = true := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
    exact this
  have hin : rxInWin c seg = true := rxInWin_of_accept hverd
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rw [TcpLayerTopDataGeneralRxBridge.acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL
    hWv hacc]
  exact hin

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
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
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

/-- **Duplicate `<FIN>` on a `CloseWait` row (`c.recv.fin = true`) past the ACK check**:
discharges `c'.state = .CloseWait`, `c'.recv = c.recv`, `c'.reports = c.reports`,
`c'.recv_buffer = c.recv_buffer`, `c'.early = c.early`, `FinTailKeep c2 c'`,
all 7 host fields of `PeerFinGoInputs`, `ReceiveQueueOk` with `q = []`, `CrossingAckCompatible`,
`receiveState_finDone_snoc_received`, `optUrg = none` reports clause, and
`c'.ack_owed = true ∧ c'.owes = true` (accepted or through the zero-window allowance). -/
theorem peerFin_closeWait_dup_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32) :
    let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) [] samp
    c'.state = .CloseWait ∧ c'.recv = c.recv ∧ c'.reports = c.reports ∧
    c'.recv_buffer = c.recv_buffer ∧ c'.early = c.early ∧ FinTailKeep c2 c' ∧
    c'.generation = c.generation ∧ c'.ends = c.ends ∧
    c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
    ReceiveQueueOk inc.agreed inc.proto x ∧
    CrossingAckCompatible inc.agreed inc.proto x ∧
    (∀ rs', receiveState inc.agreed (inc.proto ++ [.received x]) = some rs' →
      rs'.next = rs0.next ∧ rs'.fin = rs0.fin ∧ rs'.finDone = true ∧
      peerFinSeq inc.agreed (inc.proto ++ [.received x]) = peerFinSeq inc.agreed inc.proto) ∧
    ((none : Option Nat) = none →
      c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
    (c'.ack_owed = true ∧ c'.owes = true) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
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
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, hrep2⟩ :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  have hstorage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sackLen hgo
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, _, _, _, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  obtain ⟨hc5shape, -⟩ := pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a hc5b
  have hcw5 : c5.state = .CloseWait := by rw [hc5shape]; exact hcw2
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hrep5 : c5.reports = c.reports := by rw [hc5shape]; exact hrep2
  have hbuf5 : c5.recv_buffer = c.recv_buffer := by rw [hc5shape]; exact hstorage.1
  have hearly5 : c5.early = c.early := by rw [hc5shape]; exact hstorage.2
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
  obtain ⟨_, hc'shape, hc'owed, -⟩ := htail hncl6
  have hcw' : c'.state = .CloseWait := by rw [hc'shape]; exact hcw5
  have hrecv' : c'.recv = c.recv := by rw [hc'shape]; exact hrecv5
  have hrep' : c'.reports = c.reports := by rw [hc'shape]; exact hrep5
  have hbuf' : c'.recv_buffer = c.recv_buffer := by rw [hc'shape]; exact hbuf5
  have hearly' : c'.early = c.early := by rw [hc'shape]; exact hearly5
  have htk2 : FinTailKeep c2 c' := by
    rw [hc'shape]; rw [hc5shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
    peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env hopen hr' hm hpass hsyn' hack' hgo hrun
      (by rw [hrecv']; exact env.next_lim)
  -- The duplicate FIN owes an ACK (`arrive_text_closeWait_fin`), accepted or let through by the
  -- zero-window allowance alike, so the tail raises `owes`.
  have howes : c'.ack_owed = true ∧ c'.owes = true := hc'owed rfl
  obtain ⟨rs1, hrs1, _, hfd1, _⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hfd0 : rs0.finDone = true := hfd1.trans hrfin
  intro x
  refine ⟨hcw', hrecv', hrep', hbuf', hearly', htk2, hgen, hends, hncl', hnl', hnow', hdef',
    hadv', receiveQueueOk_nil _ _ _ rfl,
    peerFin_crossingAckCompatible_of_not_finWait1 hRows hslot hopen
      (by rw [hcw]; intro h; cases h) hmatch0 env offers,
    fun rs' hrs' => ?_, peerFin_reports_clause_of_eq hrep', howes⟩
  obtain ⟨rs2, hrs2, hn2, hf2, hd2⟩ :=
    TcpLayerTopCloseArriveRfc.receiveState_finDone_snoc_received inc.agreed inc.proto x env.rcv hfd0
  rw [hrs2] at hrs'
  obtain rfl := Option.some.inj hrs'
  refine ⟨hn2, hf2, hd2, ?_⟩
  unfold peerFinSeq
  rw [hrs2, env.rcv]
  simp [hd2, hfd0, hf2]

/-- **The ECN state a `CloseWait` duplicate `<FIN>` leaves through the zero-window allowance**
(`rxVerd = .outsideWindow`): the segment is not acceptable, so the tail takes the `<CWR>` step and
no CE step (RFC 3168 section 6.1.5: a CE mark on an out-of-window segment is not honored), and the
row's ECN state is `tailEcnCe c2 sg false`. -/
theorem peerFin_closeWait_dup_outside_ecn {M Bf Rn Rw Ow : Type}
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
  obtain ⟨_, hst2, hrecv2, _, _, _, _, _, _⟩ :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hcw2 : c2.state = .CloseWait := by rw [hcw] at hst2; exact hst2
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail_shape _ _ _ _ c sg bytes sack sackLen ce _ c' c2 hrun hr' hm hpass hsyn' hack' hgo
  -- The segment is not acceptable (`acceptable` reads `rxInWin`).
  have hA : isAcc = false := by
    have hB2 : c.recv.next.val < 2 ^ 62 := by
      have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at this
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
theorem peerFin_closeWait_dup_snd_sync {M Bf Rn Rw Ow : Type}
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

/-- Discharged structural, row, and `DueInv` readiness clauses of `ProcRowOk` for a
`CloseWait` duplicate `<FIN>` (`c.state = .CloseWait`, `c.recv.fin = true`, `rxVerd = .accept`). -/
theorem peerFin_closeWait_dup_row_clauses {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (offers : TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto)
    (hcw : c.state = .CloseWait) (hrfin : c.recv.fin = true)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (_hverd : rxVerd c arv.segment = .accept)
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
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧
    (c'.state ≠ .Closed → c'.reset = conn.Reset.None) ∧
    (c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None) ∧
    (c'.state = .Established → c'.send.fin = .None) ∧
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨ c'.state = .Closing)) ∧
    (HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l0 r0 => TcpProtoSpec.Network.ipv4 l0.bv r0.bv
        | .V6 l0 r0 => TcpProtoSpec.Network.ipv6 l0.bv r0.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296) ∧
    (HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0)) ∧
    ((c'.state = .Closed → c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧ c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize)) ∧
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    (c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (c'.reopen.from_tw = false) ∧
    (TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] → RowReadyOrDeferred c') ∧
    (c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c') ∧
    (∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
      0 < c'.send_buffer.len.val →
      (c'.send.una = c'.send.next →
        RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
          seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
      (c'.send.una.val < c'.send.next.val →
        RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)) ∧
    (c'.send.fin = conn.Fin.Queued →
      RowReadyOrDeferred c' ∨ c'.send.una.val < c'.send.max.val ∨
      c'.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
    (c'.send.fin = conn.Fin.Queued → c'.send.una = c'.send.max → c'.send_buffer.len = 0#usize →
      RowReadyOrDeferred c') ∧
    (HasFourTuple c'.state → c'.state ≠ .SynSent → 0 < c'.send_buffer.len.val →
      c'.send.una = c'.send.max →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
    (c'.reset ≠ conn.Reset.None → c'.owes = true) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hcw]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hncl : c.state ≠ .Closed := (open_data_state_ne hopen).1
  obtain ⟨hcw', -, hrep', hbuf', -, htk, -, hends', -, -, -, -, -, -, -, -, -, hacc_owes⟩ :=
    peerFin_closeWait_dup_step (bts := bts) hRows hslot hmatch0 env offers hcw hrfin hseg hrst hsyn
      hack hfin hm hpass hgo hrun none
  obtain ⟨hack', howes'⟩ := hacc_owes
  have hready : RowReadyOrDeferred c' := Or.inl howes'
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, hcfg2, -, -, -, -, hiss2, huna2, -, -, -, -, -, -, hagr2,
    -, -, -, -, -, -, -, -, -, -, -, -, hreset2, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hr2s2, -, -, -, -, -, -, htso2, -, -, -, -, -⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  have hfin_not_sent : ∀ at', c.send.fin ≠ .Sent at' := by
    intro at' hsent
    have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
    obtain ⟨-, -, -, -, -, hpf, -⟩ := hmatch0.rcv_sync hft hnss
    have hpf' : (peerFinSeq inc.agreed inc.proto).isSome = true := hpf.trans hrfin
    have hof' : (ourFinSeq inc.proto).isSome = true := by
      rw [(hmatch0.fin_sent_iff hft).1 at' hsent]; rfl
    have hss := hmatch0.state_sync hft
    rw [hcw] at hss
    cases ha : activeClose inc.agreed inc.proto with
    | false =>
      have hla : lastAck inc.agreed inc.proto = true := by
        unfold lastAck; simp [ha, hof', hpf']
      rw [hla] at hss; cases hss.2.2.1
    | true =>
      have hcl : closing inc.agreed inc.proto = true := by
        unfold closing; simp [ha, hpf', hss.2.2.2]
      rw [hcl] at hss; cases hss.2.1
  have hc2r : c2 = r := by
    have hfa : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false) = false := by
      cases hsf : c.send.fin with
      | None => rfl
      | Queued => rfl
      | Sent at' => exact absurd hsf (hfin_not_sent at')
    exact (r_after.1 hfa).2
  have hfrom_tw : c'.reopen.from_tw = false := by
    rw [htk.reopen, hc2r]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hf : c.reopen.from_tw with
      | false => rfl
      | true =>
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, ⟨inc0, hlast0, hm0, -⟩⟩ :=
          (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have hsr := (hRows.reopen_saved_sync at_ c inc0 ⟨hslot, hncl, hlast0, hm0⟩ hf).1
        rw [hcw] at hsr; cases hsr
  have hne_iss : c.send.una ≠ c.send.iss :=
    peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hcw]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  refine ⟨hcw', hack', howes',
    fun _ => by rw [htk.reset, hreset2]; exact hRows.live_no_reset at_ c hslot hncl,
    fun _ => by rw [hrep']; exact hRows.live_no_close_report at_ c hslot hncl,
    (fun h => by rw [hcw'] at h; cases h),
    by rw [hbuf']; exact hRows.rx_shift_eq at_ c hslot,
    by rw [htk.retrans, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot,
    fun _ => ⟨(fun h => by rw [hcw'] at h; rcases h with h | h <;> cases h), fun h => by
      exfalso
      have hval := congrArg UScalar.val h
      rw [htk.send, huna2, hiss2] at hval
      split at hval <;> omega⟩,
    fun _ => by
      have old := hRows.ts_offset_sync at_ c hslot hft
      have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by rw [htk.send_cold]; exact htso2
      simp only [ets, hends']
      exact old,
    fun _ => by
      have old := hRows.receive_shift_sync at_ c hslot hft
      rw [htk.agreed, hagr2, hcw']
      rw [hcw] at old
      cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old),
    ⟨(fun h => by rw [hcw'] at h; cases h), (fun h => by rw [hcw'] at h; cases h),
      (fun h => by rw [hcw'] at h; cases h)⟩,
    by rw [htk.rtt_config, hcfg2]; exact hNB.rtt_min_floor at_ c hslot,
    (fun h => by rw [hcw'] at h; cases h),
    hfrom_tw,
    fun _ => hready,
    (fun h => by rw [hcw'] at h; cases h),
    fun _ _ _ => ⟨fun _ => Or.inl hready, fun _ => Or.inl hready⟩,
    fun _ => Or.inl hready,
    fun _ _ _ => hready,
    fun _ _ _ _ => Or.inl hready,
    fun _ => howes'⟩

/-- **Bare in-order `<FIN>` on `Established`, `FinWait1`, or `FinWait2` past the ACK check**:
(`sg.text = 0`, `URG = false`, `c.recv.fin = false`, `¬ KeptFin c`, `rxVerd = .accept`,
`SEG.SEQ` lifts to `RCV.NXT`, `RCV.NXT < RCV.EDGE`).

Discharges `FinTailKeep c2 c'`, `c'.ack_owed = true`, `c'.owes = true`, `FinTaken c5 c6`,
`c'.state = c6.state`, `c'.recv.next.val = c.recv.next.val + 1`, `c'.recv.fin = true`,
`c'.early.len = 0#usize`, `c'.reports = c.reports`, all 7 host fields, `ReceiveQueueOk`
with `q = []`, `FinInOrder`, `RcvFinAt`, `needsAck = true`, and the `optUrg = none` reports
clause. -/
theorem peerFin_bare_in_order_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hst : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    ∃ c5 c6 : conn.Conn Bf Rn,
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.send = c2.send ∧ c5.now = c.now ∧
      c5.reports = c.reports ∧
      arrive.Conn.arrive_fin mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c5 = ok c6 ∧
      c' = { c6 with owes := c'.owes } ∧
      FinTaken c5 c6 ∧ FinTailKeep c2 c' ∧
      c'.state = c6.state ∧ c'.ack_owed = true ∧ c'.owes = true ∧
      c'.recv.next.val = c.recv.next.val + 1 ∧ c'.recv.fin = true ∧
      c'.early.len = 0#usize ∧ c'.reports = c.reports ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      ReceiveQueueOk inc.agreed inc.proto x ∧
      FinInOrder inc.agreed inc.proto x rs0 0 ∧
      RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' ∧
      needsAck inc.agreed inc.proto x = true ∧
      ((none : Option Nat) = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      c'.recv_buffer = c2.recv_buffer := by
  have hopen : IsOpenDataState c.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hfin' : (Flags.ofNat sg.flags.val).fin = true := by rw [← hfl]; exact hfin
  have hurg' : (Flags.ofNat sg.flags.val).urg = false := by rw [← hfl]; exact hurg
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  obtain ⟨_, hst2, hrecv2, _, _, _, _, hnow2, hrep2⟩ :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hst2_open : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rcases hst with h0 | h0 | h0
    · rw [h0] at hst2; exact Or.inl hst2
    · cases hfinS : c.send.fin with
      | Sent at' =>
        simp only [h0, hfinS] at hst2
        by_cases hcond : (if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val
        · simp only [hcond, decide_true, ↓reduceIte] at hst2
          exact Or.inr (Or.inr hst2)
        · simp only [hcond, decide_false, Bool.false_eq_true, ↓reduceIte] at hst2
          exact Or.inr (Or.inl hst2)
      | None | Queued =>
        simp only [h0, hfinS] at hst2
        exact Or.inr (Or.inl hst2)
    · rw [h0] at hst2; exact Or.inr (Or.inr hst2)
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    TcpLayerTopDataGeneralGo.aogw_go_tail _ _ _ _ c sg bytes sack sackLen ce _ c' c2
      hrun hr' hm hpass hsyn' hack' hgo
  have hA : isAcc = true := isAcc_true_of_accept env hseg hverd hL hW hacc
  obtain ⟨hc5shape, -⟩ :=
    pre_text_shape_any (by rw [hrecv2]; exact env.next_lim) hc3 hc4a hc4b hc5a
      (fun h => hc5b (fun hc => h hA hc))
  have hst5 : c5.state = c2.state := by rw [hc5shape]
  have hrecv5 : c5.recv = c.recv := by rw [hc5shape]; exact hrecv2
  have hsend5 : c5.send = c2.send := by rw [hc5shape]
  have hnow5 : c5.now = c.now := by rw [hc5shape]; exact hnow2
  have hrep5 : c5.reports = c.reports := by rw [hc5shape]; exact hrep2
  have hst5_open : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [hst5]; exact hst2_open
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, _, -, -, hedge_lim, -⟩ :=
    (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
  have hlim1 : c5.recv.next.val + 1 < seq.LIMIT.val := by
    rw [hrecv5]
    have hlt : c.recv.next.val < c.recv.edge.val := hroom
    omega
  have hbare := arrive_text_bare_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 c5 sg bytes hst5_open hfin' hsyn'
    (TcpLayerTopCloseArriveFinTake.urgStep_no_urg _ _ _ _ c5 sg hurg') rfl htext0
    (by rw [hrecv5]; exact hpos)
  obtain ⟨c6', hfinRun, htailFin⟩ := finTail_fin
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
    c5 (by rw [hrecv5]; exact hroom) (by rw [hrecv5]; exact hfresh) hlim1
  rw [hbare, htailFin] at hc6
  obtain rfl := TcpLayerArrive.ok_inj hc6.symm
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by change c5.recv.next.val < seq.LIMIT.val; rw [hrecv5]; exact env.next_lim)
  rw [hfinRun] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨next1, hnv, _, -, -, hestF, hfw1F, hfw2F, -⟩ :=
    hfreshSpec (by change c5.recv.fin = false; rw [hrecv5]; exact hfresh)
  have h6info : FinTaken c5 c6 ∧ FinTailKeep c5 c6 ∧ c6.state ≠ .Closed ∧
      c6.early.len = 0#usize ∧ c6.reports = c5.reports ∧ c6.recv_buffer = c5.recv_buffer := by
    rcases hst5_open with h5 | h5 | h5
    · obtain ⟨hoff, hon⟩ := hestF h5
      cases hid : c5.idle with
      | Off =>
        have e := hoff hid
        exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
          by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | On =>
        obtain ⟨_, _, e, -⟩ := hon hid
        exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
          by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
          (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
    · obtain ⟨huns, hsent⟩ := hfw1F h5
      cases hf : c5.incarnation.send.fin with
      | None =>
        obtain ⟨hoff, hon⟩ := huns (Or.inl hf)
        cases hid : c5.idle with
        | Off =>
          have e := hoff hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := hon hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | Queued =>
        obtain ⟨hoff, hon⟩ := huns (Or.inr hf)
        cases hid : c5.idle with
        | Off =>
          have e := hoff hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
        | On =>
          obtain ⟨_, _, e, -⟩ := hon hid
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
      | Sent at0 =>
        obtain ⟨hacked, hpend⟩ := hsent at0 hf
        by_cases hgt : c5.send.una.val > at0.val
        · obtain ⟨_, e, -⟩ := hacked hgt
          exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
            by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
        · obtain ⟨hoff, hon⟩ := hpend hgt
          cases hid : c5.idle with
          | Off =>
            have e := hoff hid
            exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
              by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
          | On =>
            obtain ⟨_, _, e, -⟩ := hon hid
            exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
              by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
              (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
    · obtain ⟨_, e, -⟩ := hfw2F h5
      exact ⟨⟨by rw [e]; exact hnv, by rw [e], by rw [e], by rw [e], by rw [e]⟩,
        by rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
        (by rw [e]; intro h; cases h), (by rw [e]), (by rw [e]), (by rw [e])⟩
  obtain ⟨htk, hkeep56, hncl6, hearly6, hrep6, hbuf56⟩ := h6info
  obtain ⟨_, _, htail_ncl⟩ := htail hA
  obtain ⟨u, _, hc'eq⟩ := htail_ncl hncl6
  have hc'shape : c' = { c6 with owes := c'.owes } := by rw [hc'eq]
  have hack_owed' : c'.ack_owed = true := by rw [hc'eq]; exact htk.ack_owed
  have howes' : c'.owes = true := by
    rw [hc'eq]
    simp [TcpLayerTopDataGeneralGo.tailOwes, htk.ack_owed]
  have hst' : c'.state = c6.state := by rw [hc'eq]
  have hkeep25 : FinTailKeep c2 c5 := by
    rw [hc5shape]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hkeep2' : FinTailKeep c2 c' := by
    rw [hc'eq]
    exact ⟨hkeep56.send.trans hkeep25.send, hkeep56.congestion.trans hkeep25.congestion,
      hkeep56.send_cold.trans hkeep25.send_cold, hkeep56.agreed.trans hkeep25.agreed,
      hkeep56.ends.trans hkeep25.ends, hkeep56.has_rx_ack_window.trans hkeep25.has_rx_ack_window,
      hkeep56.last_rx_ack_window.trans hkeep25.last_rx_ack_window,
      hkeep56.rtt.trans hkeep25.rtt, hkeep56.rtt_config.trans hkeep25.rtt_config,
      hkeep56.cc.trans hkeep25.cc, hkeep56.retrans.trans hkeep25.retrans,
      hkeep56.karn.trans hkeep25.karn, hkeep56.reset.trans hkeep25.reset,
      hkeep56.settings.trans hkeep25.settings, hkeep56.sacked.trans hkeep25.sacked,
      hkeep56.send_buffer.trans hkeep25.send_buffer, hkeep56.reopen.trans hkeep25.reopen⟩
  have hnext' : c'.recv.next.val = c.recv.next.val + 1 := by
    rw [hc'eq]; change c6.recv.next.val = _; rw [htk.next, hrecv5]
  have hfin_done' : c'.recv.fin = true := by rw [hc'eq]; exact htk.fin
  have hearly' : c'.early.len = 0#usize := by rw [hc'eq]; exact hearly6
  have hrep' : c'.reports = c.reports := by rw [hc'eq]; exact hrep6.trans hrep5
  obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
    peerFin_go_row_fields (bufLaw laws) (runsLaw laws) env hopen hr' hm hpass hsyn' hack' hgo hrun
      (by rw [hnext', ← hrecv5]; exact hlim1)
  obtain ⟨rs1, hrs1, hrn1, hfd1, hrfin1, -⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hfn0 : rs0.fin = none := by
    rw [hrfin1 hfresh]
    exact (keptPeerFin_none_iff c).2 (fun ⟨_, lo, hi⟩ => hnoKept ⟨lo, hi⟩)
  have hdata_nil : arv.segment.data = [] := by
    have hlen : arv.segment.data.length = 0 := by rw [hseg.text.symm, htext0]; rfl
    exact List.eq_nil_of_length_eq_zero hlen
  have hseq_eq : arv.segment.header.seq = rs0.next := by
    have hlim : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
    obtain ⟨p, hp, hpv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.recv.next sg.seq (by have := env.next_lim; omega))
    rw [hpos] at hp
    obtain rfl := TcpLayerArrive.ok_inj hp
    have hsq : sg.seq.val < 4294967296 := by have := sg.seq.hBounds; simpa using this
    have hmod := (TcpLayerAcceptable.at_next c.recv.next.val sg.seq.val env.next_lo hsq).mp hpv.symm
    rw [hrn1, hseg.seq]
    apply UInt32.toNat_inj.mp
    rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32, Nat.mod_eq_of_lt hsq, hmod]
  let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
  have htaken : x.taken = true := by
    change (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp).taken = true
    unfold Rx.taken
    simp [openRx, hverd]
  have hwpos : 0 < x.d.rcvWnd := by
    change 0 < rxRcvWnd c
    unfold rxRcvWnd
    have hlt : c.recv.next.val < c.recv.edge.val := hroom
    omega
  have hfin_io : FinInOrder inc.agreed inc.proto x rs0 0 :=
    bare_fin_in_order env.rcv hfn0 (hfd1.trans hfresh) htaken hfin hsyn hdata_nil
      hready env.peer_syn hseq_eq hrn1.symm hwpos
  obtain ⟨rs', hrs', hrn', -, hdone', -⟩ := TcpLayerTopCloseArriveFinLog.receiveState_fin hfin_io
  have hpf' := (TcpLayerTopCloseArriveFinLog.peerFinSeq_fin hfin_io).2
  have hrcv_at : RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' := by
    refine ⟨rs', hrs', ?_, by rw [hdone', hfin_done'], by rw [hpf', hfin_done']; rfl⟩
    rw [hrn', hnext', hrn1]
    apply UInt32.toNat_inj.mp
    rw [UInt32.toNat_add, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
    simp only [Nat.reducePow]
    omega
  exact ⟨c5, c6, hst5, hrecv5, hsend5, hnow5, hrep5, hfinRun, hc'shape, htk, hkeep2',
    hst', hack_owed', howes', hnext', hfin_done', hearly', hrep', hgen, hends, hncl', hnl',
    hnow', hdef', hadv', receiveQueueOk_nil _ _ _ rfl, hfin_io, hrcv_at,
    TcpLayerTopCloseArriveFinLog.needsAck_fin hfin_io, peerFin_reports_clause_of_eq hrep',
    by rw [hc'eq]; exact hbuf56.trans (by rw [hc5shape])⟩

/-- Unconditional `Fld.snd_sync` on a bare in-order `<FIN>` whenever `c.send.iss.val < c.send.una.val`
(automatic on `Established` and `FinWait2`) via `go_snd_sync_open`. -/
theorem peerFin_bare_snd_sync {M Bf Rn Rw Ow : Type}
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

/-- Helper: on `Established` bare in-order `<FIN>`, `c'.state = .CloseWait`, `c'.ack_owed = true`,
`c'.owes = true`, and `FinTailKeep c2 c'` hold without needing `TcpTopRel` or `HostReads`. -/
private theorem est_bare_closeWait {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : c.state = .Established)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧ FinTailKeep c2 c' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  obtain ⟨_, hst2, -, -, -, -, -, -, -⟩ :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hest2 : c2.state = .Established := by rw [hest] at hst2; exact hst2
  obtain ⟨c5, c6, hst5, hrecv5, -, -, -, hfinRun, -, -, hkeep2', hst', hack', howes', -⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom hseg hrst
      hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  obtain ⟨c6'', hrun'', -, hfreshSpec⟩ := TcpLayerTopCloseArriveSpec.arrive_fin_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    c5 (by change c5.recv.next.val < seq.LIMIT.val; rw [hrecv5]; exact env.next_lim)
  rw [hfinRun] at hrun''
  obtain rfl := TcpLayerArrive.ok_inj hrun''
  obtain ⟨_, _, _, -, -, hestF, -⟩ :=
    hfreshSpec (by change c5.recv.fin = false; rw [hrecv5]; exact hfresh)
  obtain ⟨hoff, hon⟩ := hestF (hst5.trans hest2)
  have hst6 : c6.state = .CloseWait := by
    cases hid : c5.idle with
    | Off => rw [hoff hid]
    | On => obtain ⟨_, _, e, -⟩ := hon hid; rw [e]
  exact ⟨hst'.trans hst6, hack', howes', hkeep2'⟩

/-- **`Established → CloseWait` state/receive/timer discharge** on a bare in-order `<FIN>`,
directly from `peerFin_bare_in_order_step`, `TcpLayerTopRecoverable.established_no_close_requested`,
and `TcpLayerTopCloseArriveFinStep.established_fin`. -/
theorem peerFin_est_bare_state_sync {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {h : List LayerEv}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : c.state = .Established)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧ FinTailKeep c2 c' ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' ∧
    needsAck inc.agreed inc.proto x = true := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  obtain ⟨_, hst2, -, -, -, -, -, -, -⟩ :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hest2 : c2.state = .Established := by rw [hest] at hst2; exact hst2
  obtain ⟨c5, c6, hst5, hrecv5, -, -, -, hfinRun, -, -, hkeep2', hst', hack', howes', -, -, -, -,
      -, -, -, -, -, -, -, -, hfin_io, hrcv_at, hneed, -⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom hseg hrst
      hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hfin_none : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
  have hof : ourFinSeq inc.proto = none := (hmatch0.fin_sent_iff hft).2 (Or.inl hfin_none)
  have hact_row : ActiveRowInc mem laws s cs l at_ c inc :=
    ⟨hslot, (open_data_state_ne hopen).1, by rw [hcs_nm]; simp, hmatch0⟩
  have hncr : ∀ t, Event.closeRequested t ∉ inc.proto :=
    TcpLayerTopRecoverable.established_no_close_requested hRows hR hact_row hest hrel
  obtain ⟨rs1, hrs1, hrn1, -⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hnext5 : UInt32.ofNat c5.recv.next.val = rs0.next + UInt32.ofNat 0 := by
    rw [hrecv5, hrn1]; simp
  obtain ⟨-, hst6, -, -, -, -, -, hsync6, -, -⟩ :=
    established_fin (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      c5 c6 inc.agreed inc.proto _ rs0 0 hfinRun (hst5.trans hest2)
      (by rw [hrecv5]; exact hfresh) (by rw [hrecv5]; exact env.next_lim)
      hfin_io hnext5 hof hncr
  exact ⟨hst'.trans hst6, hack', howes', hkeep2', by rw [hst']; exact hsync6, hrcv_at, hneed⟩

/-- **`FinWait2 → TimeWait` state/receive/2 MSL timer discharge** on a bare in-order `<FIN>`,
directly from `peerFin_bare_in_order_step` and `TcpLayerTopCloseArriveFinStep.finWait2_fin`. -/
theorem peerFin_finWait2_bare_state_sync {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hfw2 : c.state = .FinWait2)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    c'.state = .TimeWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧ FinTailKeep c2 c' ∧
    TwEntered c c' ∧
    StateSyncAt inc.agreed (inc.proto ++ [.received x]) c'.state ∧
    RcvFinAt inc.agreed (inc.proto ++ [.received x]) c' ∧
    needsAck inc.agreed inc.proto x = true ∧
    TwExactAt inc.agreed (inc.proto ++ [.received x]) c' := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hfw2]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hopen).2.2.2.2
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  have hwf := slotWf_of_rowsInv hRows hslot
  obtain ⟨_, hst2, -, -, -, -, -, -, -⟩ :=
    open_data_ack_go_fields hopen hwf (hRows.cold_mask_sound _ _ hslot) hlift ⟨hlo, hhi⟩ hgo
  have hfw2_2 : c2.state = .FinWait2 := by rw [hfw2] at hst2; exact hst2
  obtain ⟨c5, c6, hst5, hrecv5, -, hnow5, -, hfinRun, hc'shape, -, hkeep2', hst', hack', howes',
      -, -, -, -, -, -, -, -, -, -, -, -, hfin_io, hrcv_at, hneed, -⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inr (Or.inr hfw2)) hfresh hnoKept hroom
      hseg hrst hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hofa0 : ourFinAcked inc.agreed inc.proto = true := by
    have hss := (hmatch0.state_sync hft).2.2.2
    rw [hfw2] at hss
    exact hss
  have hof : ∃ fs, ourFinSeq inc.proto = some fs := by
    unfold ourFinAcked at hofa0
    cases h0 : ourFinSeq inc.proto with
    | none => rw [h0] at hofa0; cases hofa0
    | some fs => exact ⟨fs, rfl⟩
  obtain ⟨fs, hof_eq⟩ := hof
  have hofa1 : ourFinAcked inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true := by
    have hsent_fin : ∃ at' : U64, c.send.fin = .Sent at' := by
      cases hsf : c.send.fin with
      | None =>
        have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inl hsf)
        rw [hof_eq] at h0; cases h0
      | Queued =>
        have h0 := (hmatch0.fin_sent_iff hft).2 (Or.inr hsf)
        rw [hof_eq] at h0; cases h0
      | Sent at' => exact ⟨at', rfl⟩
    obtain ⟨at', hsent⟩ := hsent_fin
    have hfs_eq : fs = UInt32.ofNat at'.val := by
      have h0 := (hmatch0.fin_sent_iff hft).1 at' hsent
      rw [hof_eq] at h0; exact Option.some.inj h0
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfin_wf,
        -, -, -⟩ := (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
    have hmax_buf := hRows.send_max_le_buf at_ c hslot hft
    have hne_iss := peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hfw2]; intro h; cases h)
    have hiu : c.send.iss.val < c.send.una.val := by
      have := env.iss_le_una
      have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
      omega
    have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    have hinc_mem : inc ∈ cs (slotRecordId at_ c) := by rw [hcs_nm]; simp
    obtain ⟨_, -, -, het0⟩ :=
      (hR.1 (slotRecordId at_ c) hmatch0.in_names).2.2.2.2.2.2.2.2 inc hinc_mem
    have hwr_le := TcpLayerTopCloseArriveCommon.written_le_sentNew_of_endpoint het0 hof_eq
    have hwr_eq := hmatch0.written_eq hft
    have htext_le : textStart c + c.send_buffer.len.val ≤ max c.send.max.val (textStart c) := by omega
    have hat_lt_una : at'.val < c.send.una.val := by
      by_contra hge
      have hle_at : c.send.una.val ≤ at'.val := by omega
      have hat_eq : at'.val = textStart c + c.send_buffer.len.val := (hfin_wf at' hsent).1 hle_at
      have hdiff_lt : at'.val - c.send.una.val < 2 ^ 31 := by
        have := env.flight_le
        unfold textStart at htext_le hat_eq
        omega
      have hlt_false : lt32 (UInt32.ofNat at'.val) (UInt32.ofNat c.send.una.val) = false := by
        simp only [TcpLayerArrive.lt32_nat, TcpLayerArrive.ofNat32, decide_eq_false_iff_not]
        omega
      unfold ourFinAcked at hofa0
      rw [hof_eq, hfs_eq, env.snd_una] at hofa0
      dsimp only at hofa0
      rw [hlt_false] at hofa0
      cases hofa0
    have hlen0 : c.send_buffer.len.val = 0 := (hfin_wf at' hsent).2 hat_lt_una
    have hmax_le_una : c.send.max.val ≤ c.send.una.val := by
      rw [hsent] at hmax_buf
      have hnotle : ¬ c.send.una.val ≤ at'.val := by omega
      simp only [hnotle, ↓reduceIte, hlen0, textStart, Nat.add_zero] at hmax_buf
      omega
    have hum_eq : c.send.una.val = c.send.max.val := by have := env.una_le_max; omega
    have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
    have huna_eq := (TcpLayerTopCloseArriveFinAckRfc.una_snoc_process inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp) rfl hack hiss_some).1
    have hcond_f : (lt32 (sndState inc.agreed inc.proto).una arv.segment.header.ack &&
        le32 arv.segment.header.ack (sndState inc.agreed inc.proto).nxt) = false := by
      rw [env.snd_una, env.snd_nxt, hum_eq]
      cases h1 : lt32 (UInt32.ofNat c.send.max.val) arv.segment.header.ack with
      | false => rfl
      | true =>
        cases h2 : le32 arv.segment.header.ack (UInt32.ofNat c.send.max.val) with
        | false => rfl
        | true =>
          have h1t : (UInt32.ofNat c.send.max.val).toNat < 4294967296 :=
            (UInt32.ofNat c.send.max.val).toNat_lt
          have h2t : arv.segment.header.ack.toNat < 4294967296 := arv.segment.header.ack.toNat_lt
          simp only [TcpLayerArrive.lt32_nat, decide_eq_true_eq] at h1
          simp only [TcpLayerArrive.le32_nat, decide_eq_true_eq] at h2
          omega
    have huna_same :
        (sndState inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)])).una =
        (sndState inc.agreed inc.proto).una := by
      rw [huna_eq]
      have hx_ack : (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp).seg.header.ack =
          arv.segment.header.ack := rfl
      rw [hx_ack, hcond_f]
      rfl
    unfold ourFinAcked at hofa0 ⊢
    rw [TcpLayerTopCloseArriveRfc.ourFinSeq_snoc_received, huna_same]
    exact hofa0
  obtain ⟨rs1, hrs1, hrn1, -⟩ := hmatch0.rcv_sync hft hnss
  rw [env.rcv] at hrs1
  obtain rfl := Option.some.inj hrs1
  have hnext5 : UInt32.ofNat c5.recv.next.val = rs0.next + UInt32.ofNat 0 := by
    rw [hrecv5, hrn1]; simp
  obtain ⟨-, htw6, hsync6, -, -, -, htwex6⟩ :=
    finWait2_fin (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
      (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
      (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst)
      c5 c6 inc.agreed inc.proto _ rs0 0 hfinRun (hst5.trans hfw2_2)
      (by rw [hrecv5]; exact hfresh) (by rw [hrecv5]; exact env.next_lim)
      hfin_io hnext5 hof_eq hofa1 (by show c.now.val = c5.now.val; exact congrArg UScalar.val hnow5.symm)
  have htw' : TwEntered c c' := by
    rw [hc'shape]
    exact ⟨htw6.state, htw6.retransmit, htw6.ack, htw6.persist, htw6.idle,
      by rw [← hnow5]; exact htw6.time_wait, htw6.wake, htw6.keep_alive, htw6.user_timeout,
      by rw [← hnow5]; exact htw6.far⟩
  have htwex' : TwExactAt inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) c' := by
    rw [hc'shape]; exact htwex6
  exact ⟨hst'.trans htw6.state, hack', howes', hkeep2', htw', by rw [hst']; exact hsync6,
    hrcv_at, hneed, htwex'⟩

/-- Discharged structural, row, and `DueInv` readiness clauses of `ProcRowOk` for an
`Established` bare in-order `<FIN>` (`c.state = .Established`, `c'.state = .CloseWait`). -/
theorem peerFin_est_bare_row_clauses {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {inc inc' : Inc Msg} {rs0 : ReceiveState}
    {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    (hRows : RowsInv mem laws config key s cs l) (hNB : NotBeforeInv mem laws s cs l)
    (hslot : SlotSome mem s at_ c)
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : c.state = .Established)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c'))
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true) :
    c'.state = .CloseWait ∧ c'.ack_owed = true ∧ c'.owes = true ∧
    (c'.state ≠ .Closed → c'.reset = conn.Reset.None) ∧
    (c'.state ≠ .Closed → c'.reports.close = conn.CloseReport.None) ∧
    (c'.state = .Established → c'.send.fin = .None) ∧
    tcpShiftFor ((bufLaw laws).view c'.recv_buffer.storage).length =
      tcpShiftFor config.receive_bytes.val ∧
    c'.retrans.r2_syn_ms = 180000#u64 ∧
    (HasFourTuple c'.state →
      ((c'.state = .SynSent ∨ c'.state = .SynReceived) → c'.send.una = c'.send.iss) ∧
      (c'.send.una = c'.send.iss →
        c'.state = .SynSent ∨ c'.state = .SynReceived ∨ c'.state = .FinWait1 ∨ c'.state = .Closing)) ∧
    (HasFourTuple c'.state →
      let net := match c'.ends.network with
        | .V4 l0 r0 => TcpProtoSpec.Network.ipv4 l0.bv r0.bv
        | .V6 l0 r0 => TcpProtoSpec.Network.ipv6 l0.bv r0.bv
      c'.send_cold.ts_offset.val =
        (tcpTsOffset key net (UInt16.ofNat c'.ends.local_port.val)
          (UInt16.ofNat c'.ends.remote_port.val)) % 4294967296) ∧
    (HasFourTuple c'.state →
      c'.agreed.receive_shift.val =
        (match c'.state, c'.agreed.scaling with
         | .SynSent, _ => tcpShiftFor config.receive_bytes.val
         | _, .On => tcpShiftFor config.receive_bytes.val
         | _, .Off => 0)) ∧
    ((c'.state = .Closed → c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .Listen →
        c'.send.fin = conn.Fin.None ∧ c'.recv.fin = false ∧
        c'.recv_buffer.len = 0#usize ∧ c'.recv.edge.val - c'.recv.next.val ≤ 1073741824) ∧
      (c'.state = .SynSent →
        c'.recv.fin = false ∧ c'.recv_buffer.len = 0#usize ∧
        c'.send.max.val ≤ c'.send.iss.val + 1 ∧
        c'.agreed.receive_shift.val = tcpShiftFor config.receive_bytes.val ∧
        c'.early.len = 0#usize)) ∧
    (1000 ≤ c'.rtt_config.minimum.val ∧
      c'.rtt_config =
        { granularity := 1#u64, initial_rto := 1000#u64,
          minimum := 1000#u64, maximum := some 60000#u64 }) ∧
    (c'.state = .TimeWait →
      c'.timers.time_wait.val =
        min (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs) seq.FAR.val ∧
      c'.incarnation.tw_at_far =
        decide (TcpProtoSpec.twAnchor inc'.agreed inc'.proto + 2 * TcpProtoSpec.mslMs = seq.FAR.val)) ∧
    (c'.reopen.from_tw = false) ∧
    (TcpProtoSpec.owedReplies inc'.agreed inc'.proto ≠ [] → RowReadyOrDeferred c') ∧
    (c'.state = .SynSent → c'.send.next = c'.send.iss → RowReadyOrDeferred c') ∧
    (∀ b, TcpProtoSpec.peerAckWindow inc'.agreed inc'.proto = some (b, 0) →
      0 < c'.send_buffer.len.val →
      (c'.send.una = c'.send.next →
        RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
          seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
      (c'.send.una.val < c'.send.next.val →
        RowReadyOrDeferred c' ∨ c'.timers.retransmit ≠ seq.FAR ∨
          seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val)) ∧
    (c'.send.fin = conn.Fin.Queued →
      RowReadyOrDeferred c' ∨ c'.send.una.val < c'.send.max.val ∨
      c'.timers.persist ≠ seq.FAR ∨ seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
    (c'.send.fin = conn.Fin.Queued → c'.send.una = c'.send.max → c'.send_buffer.len = 0#usize →
      RowReadyOrDeferred c') ∧
    (HasFourTuple c'.state → c'.state ≠ .SynSent → 0 < c'.send_buffer.len.val →
      c'.send.una = c'.send.max →
      RowReadyOrDeferred c' ∨ c'.timers.persist ≠ seq.FAR ∨
        seq.FAR.val ≤ s'.clock.val + max 1000 c'.rtt.rto.val) ∧
    (c'.reset ≠ conn.Reset.None → c'.owes = true) := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hncl : c.state ≠ .Closed := (open_data_state_ne hopen).1
  obtain ⟨hcw', hack', howes', htk⟩ :=
    est_bare_closeWait hRows hslot hmatch0 env hest hfresh hnoKept hroom hseg hrst hsyn
      hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hrep', -, hends', -, -, -, -, -, -,
      -, -, -, -, hbuf_k⟩ :=
    peerFin_bare_in_order_step hRows hslot hmatch0 env (Or.inl hest) hfresh hnoKept hroom hseg hrst
      hsyn hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hreadyR : RowReadyOrDeferred c' := Or.inl howes'
  have hstorage := TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sackLen hgo
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', hlift, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (hout (by omega)).1
  obtain ⟨-, -, -, -, hcfg2, -, -, -, -, hiss2, huna2, -, -, -, -, -, -, hagr2,
    -, -, -, -, -, -, -, -, -, -, -, -, hreset2, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, hr2s2, -, -, -, -, -, -, htso2, -, -, -, -, -⟩ := hin2 hrange
  obtain ⟨step3, c3, r, hrun3, -, -, -, -, -, -, -, -, -, -, r_same, -, -, -, r_adv, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_stage_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen ack hlift hrange env.state env.cold
      env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hrun3
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  have hc2r : c2 = r := by
    have hfn : c.send.fin = .None := hRows.est_fin_none at_ c hslot hest
    exact (r_after.1 (by rw [hfn])).2
  have hfrom_tw : c'.reopen.from_tw = false := by
    rw [htk.reopen, hc2r]
    by_cases hadv : c.send.una.val < ack.val
    · exact (r_adv hadv).2.2.1
    · rw [(r_same hadv).2.1]
      cases hf : c.reopen.from_tw with
      | false => rfl
      | true =>
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
          -, -, ⟨inc0, hlast0, hm0, -⟩⟩ :=
          (hRows.slot_wf at_ c hslot).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 hft
        have hsr := (hRows.reopen_saved_sync at_ c inc0 ⟨hslot, hncl, hlast0, hm0⟩ hf).1
        rw [hest] at hsr; cases hsr
  have hne_iss : c.send.una ≠ c.send.iss :=
    peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  refine ⟨hcw', hack', howes',
    fun _ => by rw [htk.reset, hreset2]; exact hRows.live_no_reset at_ c hslot hncl,
    fun _ => by rw [hrep']; exact hRows.live_no_close_report at_ c hslot hncl,
    (fun h => by rw [hcw'] at h; cases h),
    by rw [hbuf_k, hstorage.1]; exact hRows.rx_shift_eq at_ c hslot,
    by rw [htk.retrans, hr2s2]; exact hRows.retrans_limits_wf at_ c hslot,
    fun _ => ⟨(fun h => by rw [hcw'] at h; rcases h with h | h <;> cases h), fun h => by
      exfalso
      have hval := congrArg UScalar.val h
      rw [htk.send, huna2, hiss2] at hval
      split at hval <;> omega⟩,
    fun _ => by
      have old := hRows.ts_offset_sync at_ c hslot hft
      have ets : c'.send_cold.ts_offset = c.send_cold.ts_offset := by rw [htk.send_cold]; exact htso2
      simp only [ets, hends']
      exact old,
    fun _ => by
      have old := hRows.receive_shift_sync at_ c hslot hft
      rw [htk.agreed, hagr2, hcw']
      rw [hest] at old
      cases hs : c.agreed.scaling <;> (simp only [hs] at old ⊢; exact old),
    ⟨(fun h => by rw [hcw'] at h; cases h), (fun h => by rw [hcw'] at h; cases h),
      (fun h => by rw [hcw'] at h; cases h)⟩,
    by rw [htk.rtt_config, hcfg2]; exact hNB.rtt_min_floor at_ c hslot,
    (fun h => by rw [hcw'] at h; cases h),
    hfrom_tw,
    fun _ => hreadyR,
    (fun h => by rw [hcw'] at h; cases h),
    fun _ _ _ => ⟨fun _ => Or.inl hreadyR, fun _ => Or.inl hreadyR⟩,
    fun _ => Or.inl hreadyR,
    fun _ _ _ => hreadyR,
    fun _ _ _ _ => Or.inl hreadyR,
    fun _ => howes'⟩

/-- **Full advancing-ACK `Fld.cong_sync` on `Established` bare in-order `<FIN>`**
(`c.state = .Established`, `c'.state = .CloseWait`, `c.send.una.val < ack.val`):
discharges `Fld.cong_sync` across ALL four advancing-ACK congestion paths —
ordinary outside recovery without ECE (`adv_open_congestion_cc` + `adv_cong_sync_open_cc`),
outside recovery with ECN+ECE (`adv_ece_congestion` + `adv_cong_sync_quiet`),
partial/full ACK in fast recovery (`adv_fast_congestion` + `adv_cong_sync_partial` /
`adv_cong_sync_full`), and SACK recovery entry `advEntered` (`adv_entry_row` +
`adv_cong_sync_entry` with `entryReaction`) — discharging `hsaved` unconditionally
from `est_adv_saved_loss_flight` and `huna'` from `peerFin_bare_snd_sync`. -/
theorem peerFin_est_bare_adv_cong_sync_any {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l l' : List (CallsEv Msg)}
    {at_ : Usize} {c c2 c' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs0 : ReceiveState} {bts : Bytes} {arv : Arrival} {m : RecvMore}
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sackLen : U8} {ce : Bool}
    {ack : U64} {t : Nat} {optRtt : Option Nat} {reduced : Bool}
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : c.state = .Established)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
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
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (samp : Option UInt32)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp)]) = true)
    (hbudget : advEntered c c2 ack →
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
      c'.send_cold.ep_seg_budget.val ≤
        max (outstandingSegments inc.agreed
          (entries inc.log ++ Entry.received x m :: headEs t optRtt none) / 2) 1) :
    let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
    (¬ advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs t optRtt none ++
          [Entry.congestion t ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
            c'.congestion.mss.val⟩])))) ∧
    (advEntered c c2 ack →
      Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' (slotRecordId at_ c') c'
        (procInc inc (Entry.received x m :: (headEs t optRtt none ++
          entryReaction c' t reduced)))) := by
  intro x
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  have hne_iss : c.send.una ≠ c.send.iss :=
    peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hestL : established inc.agreed inc.proto = true := by
    have hss := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
    unfold established; rw [env.peer_syn, hss.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hcw', -, -, htk⟩ :=
    est_bare_closeWait hRows hslot hmatch0 env hest hfresh hnoKept hroom hseg hrst hsyn
      hack hfin hurg htext0 hpos hverd hm hpass hgo hrun samp hready
  have hft' : HasFourTuple c'.state := by rw [hcw']; trivial
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sackLen env.state env.cold env.send_buf env.sacked
      env.iss_lo (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  obtain rfl := TcpLayerArrive.ok_inj liftAck
  have hrange : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val := by
    by_contra hn; cases (outside (by omega)).1
  obtain ⟨-, -, -, -, -, -, -, -, -, iss2, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside hrange
  have una2' : c2.send.una = ack := by rw [una2]; simp [hadv]
  have hua : c'.send.una = ack := by rw [htk.send, una2']
  have hmx : c'.send.max = c.send.max := by rw [htk.send, max2]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [htk.send, iss2, max2]; exact Nat.lt_of_lt_of_le hiu env.una_le_max
  have hsnd1 := peerFin_bare_snd_sync (l' := l') (m := m) (x := x) hR hcs_nm hmatch0 env
    (Or.inl hest) hiu hseg hsyn hack rfl rfl hgo htk.send hft' hc'im
  have huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una = UInt32.ofNat ack.val := by
    have h1 := hsnd1.2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hua] at h1
    exact h1
  have huna'' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val := by rw [hua]; exact huna'
  have hnew : acksNew inc.agreed inc.proto x = true := by
    unfold acksNew
    rw [env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := env.flight_le
    constructor <;> omega
  have hwin : c'.has_rx_ack_window = true := by rw [htk.has_rx_ack_window, has2]
  have hlastw : c'.last_rx_ack_window.val = x.seg.header.window.toNat := by
    rw [htk.last_rx_ack_window, last2]
    change sg.window.val = arv.segment.header.window.toNat
    rw [hseg.window, UInt16.toNat_ofNat']
    have hb : sg.window.val < 65536 := sg.window.hBounds
    exact (Nat.mod_eq_of_lt hb).symm
  have hsaved : c.congestion.recovery = .Fast → c.send_cold.loss_flight.val ≤ 1073741821 :=
    est_adv_saved_loss_flight hR hcs_nm hmatch0 hft hestL
  have hfl_lt : c.send.max.val - c.send.una.val < 2147483648 := by have := env.flight_le; omega
  have hLv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  constructor
  · intro hno_ent
    by_cases hF : c.congestion.recovery = .Fast
    · have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
        intro hF2
        by_contra hgt
        exact hno_ent ⟨hF2, fun h => by omega⟩
      have hsum : ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
        have := env.max_lim; have := hsaved hF
        have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
        omega
      obtain ⟨part, full, round⟩ := adv_fast_congestion
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
        (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) hiu hgo hlift hadv
        hrange.2 hF env.cold hsum hquiet
      by_cases hp : ack.val ≤ c.congestion.recover.val
      · have pa := PartialAck.view_right (part hp) htk.congestion htk.send_cold
        have k := pa.2.2.2.2.2.2.1
        refine adv_cong_sync_partial hmatch0 hft hestL rfl hack hnew hF pa
          (by rw [htk.send_cold]; exact round hp) (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hmx (by rw [htk.agreed, agr2])
          (by rw [htk.ends, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_partial hmatch0 hft hestL hF hnew (by rw [hua]; exact hadv)
          (by rw [hua]; exact hp) huna'' hfl_lt k.2.2.2.2.1 k.2.2.2.2.2
      · have hgt : c.congestion.recover.val < ack.val := by omega
        have fa : FullAck c c' c'.send.una := by
          rw [hua]; exact FullAck.view_right (full hgt) htk.congestion htk.send_cold
        refine adv_cong_sync_full hmatch0 hft hestL rfl hack hnew hF fa (by rw [hua]; exact hgt)
          huna'' (by rw [hua]; exact hrange.2) hmx (by rw [htk.agreed, agr2])
          (by rw [htk.ends, ends2]) ?_ hwin hlastw hfl_lt
        exact adv_prev_loss_full hmatch0 hft hestL hF (hsaved hF) hnew env.snd_nxt fa
          (by rw [hua]; exact hgt) (by rw [hua]; exact hrange.2) huna'' env.flight_le
    · have hquiet : c2.congestion.recovery ≠ .Fast := fun hF2 => hno_ent ⟨hF2, fun h => hF h.1⟩
      by_cases hece_on : c.agreed.ecn = .On ∧ x.seg.header.flags.ece = true
      · obtain ⟨ce_cg, frame, round, hc2, hk2⟩ := adv_ece_congestion
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
          (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF hece_on.1 (by rw [← hseg.flags]; exact hece_on.2)
          hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htk.send_cold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        have hcg' : c'.congestion = { ce_cg with duplicate_acks := 0#u64, recovery := .None } :=
          htk.congestion.trans hc2
        have hprevL := adv_prev_loss_proc (l := l) (nm := slotRecordId at_ c) (m := m) (t := t)
          (optRtt := optRtt) (optUrg := none)
          (cv := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
          hmatch0 hft hestL hF hnew env.snd_nxt (by rw [hua]; exact hadv)
          (by rw [hua]; exact hrange.2) (by rw [hua]; exact huna') hfl_lt hk'
        exact adv_cong_sync_quiet hmatch0 hft hestL rfl hack hnew hF
          (by rw [hcg']; exact frame.1) (by rw [hcg']) (by rw [hcg']; exact frame.2.1)
          (by rw [htk.congestion]; exact hquiet) (by rw [hcg']; exact frame.2.2.2.2.2.1)
          (Or.inr (by rw [hcg']; exact frame.2.2.2.2.1)) (by rw [hcg']; exact round)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htk.agreed, agr2]) (by rw [htk.ends, ends2]) hprevL hwin hlastw hfl_lt
          (by rw [hest]; intro h; cases h)
      · have hnoece : c.agreed.ecn = .Off ∨ x.seg.header.flags.ece = false := by
          cases he : c.agreed.ecn with
          | Off => exact Or.inl rfl
          | On =>
            cases hf : x.seg.header.flags.ece with
            | false => exact Or.inr rfl
            | true => exact absurd ⟨he, hf⟩ hece_on
        obtain ⟨bytes', cg, hcg, hc2, hk2, -, _⟩ := adv_open_congestion_cc
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong.1
          (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) env.next_lim
          env.send_shift hgo hlift hadv hrange.2 hF
          (hnoece.imp id (fun h => by rw [← hseg.flags]; exact h)) env.cold hquiet
        have hk' : LossKeep c c' c'.send.una c.send.max := by
          have k := LossKeep.cold_right hk2 (ColdKeep.of_eq htk.send_cold)
          rwa [show ack = c'.send.una by rw [hua]] at k
        exact adv_cong_sync_open_cc hmatch0 hft hestL rfl hack hnew hF env.snd_nxt
          (by rw [htk.congestion, hc2]; exact cc_ack_of hcg) (by rw [htk.congestion]; exact hquiet)
          (by rw [hua]; exact hadv) (by rw [hua]; exact huna') (by rw [hua]; exact hrange.2)
          hmx (by rw [htk.agreed, agr2]) (by rw [htk.ends, ends2]) hk' hwin hlastw hfl_lt
          (by rw [hest]; intro h; cases h)
  · intro hent
    have hsum : c.congestion.recovery = .Fast →
        ack.val + max c.send_cold.loss_flight.val 1 < 2 ^ 64 := by
      intro hF
      have := env.max_lim; have := hsaved hF
      have : max c.send_cold.loss_flight.val 1 ≤ 1073741821 := by omega
      omega
    obtain ⟨r0, r1, r2, r3, r4, r5, r6, r7, r8, rFast, rOpen⟩ := adv_entry_row
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) env.sacked hlim env.cong
      (by rw [hest]; intro h; cases h) (by rw [hest]; intro h; cases h) hiu env.next_lim env.send_shift
      hgo hlift hadv hrange.2 env.cold hsum hent
    have hneu : ∀ e ∈ (headEs t optRtt none : List (Entry Msg)), TcpLayerTopDataGeneralGoAdvCong.Neutral e :=
      fun e he => (headEs_quiet3 t optRtt none e he).1.neutral
    have hents : entries (procInc inc (Entry.received x m :: headEs t optRtt none)).log =
        (entries inc.log ++ [Entry.received x m]) ++ headEs t optRtt none := by
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries]; simp
    obtain ⟨-, -, -, -, -, o6, o7, o8, -, -, -, o12⟩ := hmatch0.cong_sync hft hestL
    have hprevL : rowPreviousLoss c'
        (procInc inc (Entry.received x m :: headEs t optRtt none)) := by
      by_cases hF : c.congestion.recovery = .Fast
      · have hepS : (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
          rcases o6.mp hF with h | h
          · exact o7 h
          · exact h
        obtain ⟨ep, hep⟩ := Option.isSome_iff_exists.mp hepS
        obtain ⟨e1, e2, e3, -⟩ := o8 ep hep
        obtain ⟨p1, p2⟩ := rFast hF
        exact adv_prev_loss_finish (m := m) hep e1 e2 (hsaved hF) e3 (by rw [hua]; omega) hnew
          env.snd_nxt (by rw [hua]; exact hrange.2) huna'' env.flight_le
          (by rw [htk.send_cold, hua]; exact p1) (by rw [htk.send_cold, hua]; exact p2) hneu hents rfl
      · have hep : (lossEpisode inc.agreed (entries inc.log)).1 = none := by
          cases h : (lossEpisode inc.agreed (entries inc.log)).1
          · rfl
          · exact absurd (o6.mpr (Or.inr (by rw [h]; rfl))) hF
        obtain ⟨p1, p2⟩ := rOpen hF
        exact adv_prev_loss (m := m) o12.1 hep hnew env.snd_nxt (by rw [hua]; exact hadv)
          (by rw [hua]; exact hrange.2) huna'' hfl_lt
          (by rw [htk.send_cold]; exact p1) (by rw [htk.send_cold, hua]; exact p2) hneu hents rfl
    exact adv_cong_sync_entry env hmatch0 hft hestL hiu rfl hack hnew (by rw [hua]; exact hadv)
      huna'' (by rw [hua]; exact r5) (by rw [hua]; exact r6) hmx (by rw [htk.agreed, agr2])
      (by rw [htk.ends, ends2]) (by rw [htk.congestion]; exact r1)
      (by rw [htk.congestion]; exact r2) (by rw [htk.congestion]; exact r0)
      (by rw [htk.congestion]; exact r4) (by rw [htk.congestion]; exact r3)
      (by rw [htk.send_cold, hua]; exact r7) (by rw [htk.send_cold]; exact r8)
      hprevL hwin hlastw (hbudget hent)

/-- **What the ACK check keeps on an ACK that does not advance** (`SEG.ACK ≤ SND.UNA`, any open
state; `arrive_ack_with_sync_total_detail_spec`): SND.UNA, SND.MAX, the agreed options and the
ends, and it records the segment's window as the last one seen. -/
theorem peerFin_nonAdv_ack_row {M Bf Rn Rw Ow : Type}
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
  obtain ⟨-, -, -, -, -, -, -, -, -, -, una2, max2, -, -, -, -, ends2, agr2,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, has2, last2, -⟩ := inside ⟨hlo, Nat.le_trans hle env.una_le_max⟩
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
theorem peerFin_est_bare_same_ack_cong_sync {M Bf Rn Rw Ow : Type}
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
    (reduced : Bool) :
    let x := openRx c c.now.val bts arv .process ceHon [] none
    Fld.cong_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: quietReaction c c' x.t reduced)) := by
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
  obtain ⟨fmss, frec, frecov, fdup, fcw, fss, -⟩ := hframe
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
  refine same_ack_cong_sync_quiet (ur := []) (rq := quietReaction c c' x.t reduced) hmatch0 hft hestL
    rfl hack hnew
    (by rw [htk.send, una2]) (by rw [htk.send, max2]) (by rw [htk.agreed, agr2])
    (by rw [htk.ends, ends2]) (by rw [htk.congestion, heq_c2]; exact fmss)
    (by rw [htk.congestion, heq_c2]; exact frec)
    (by rw [htk.congestion, heq_c2]; exact frecov)
    (by rw [hdup_f, htk.congestion, heq_c2]; exact congrArg UScalar.val fdup)
    (by rw [htk.congestion, hre_eq]; exact hround')
    ⟨k1, k2, k3, k4, k5⟩ roundSent
    (by rw [htk.has_rx_ack_window, has2]) ?_ (Or.inl rfl) ?_ hlatch ?_ hntw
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

/-- **Reno advancing-ACK `AdvReactionOk` on `Established` bare in-order `<FIN>`**
(outside fast recovery, `ecn = .Off`, `prev_loss_end = 0`, `c2.congestion.recovery ≠ .Fast`):
discharged from `RowRecords` (`open_go_records_bundle`), `open_rtt_inputs`, `adv_open_congestion`,
and `adv_reaction_ok_open_all`, leaving only `honce` (`RttSamplingPossible`). -/
theorem peerFin_est_bare_adv_reno_reaction_ok {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg}
    {bytes : Slice U8} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sackLen : U8} {ce : Bool} {ack : U64} {tv : U32}
    (hrel : TcpTopRel mem laws config key s l h)
    (hR : HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs)
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s at_ c)
    (hcs_nm : cs (slotRecordId at_ c) = init ++ [inc])
    (hmatch0 : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
    (hrec : RowRecords (runsLaw laws) c inc)
    (env : OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
    (hest : c.state = .Established)
    (hfresh : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hroom : c.recv.next < c.recv.edge)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false)
    (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hfin : arv.segment.header.flags.fin = true)
    (hurg : arv.segment.header.flags.urg = false)
    (htext0 : sg.text = 0#usize)
    (hpos : seq.lift_seq c.recv.next sg.seq = ok c.recv.next)
    (hverd : rxVerd c arv.segment = .accept)
    (hm : TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false)
    (hpass : TcpLayerTopDataGeneralOpenBranch.ChecksPass
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c sg)
    (hnet : network inc.pair = some net)
    (hdst : arv.segment.header.dstPort = inc.pair.localSocket.port)
    (hsrc : arv.segment.header.srcPort = inc.pair.remoteSocket.port)
    (hrr : arv.returnRoute = none)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sackLen = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce =
        ok (arrive.Reply.None, c'))
    (hlift : seq.lift_seq c.send.una sg.ack = ok ack) (hadv : c.send.una.val < ack.val)
    (htv : conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv)
    (hready : established inc.agreed
      (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
        (sampOf c sg.stamps ack tv))]) = true)
    (hreno : c.settings.algorithm = .Reno)
    (hnf : c.congestion.recovery ≠ .Fast)
    (hecn : c.agreed.ecn = .Off)
    (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hquiet : c2.congestion.recovery ≠ .Fast)
    (honce : ∀ i s0 n,
      let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv)
      i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s0 n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s0.seg = true →
      sentOnce inc.agreed (entries inc.log) i s0 →
      (∃ y, occupies s0.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i
        (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, rttOf c sg.stamps ack tv = some r) :
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
      m (rttOf c sg.stamps ack tv) none
      (some ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val, c'.congestion.mss.val⟩)
      false := by
  have hopen : IsOpenDataState c.state := by simp [IsOpenDataState, hest]
  have hft : HasFourTuple c.state := open_data_has_four_tuple hopen
  have hne_iss : c.send.una ≠ c.send.iss :=
    peerFin_una_ne_iss_of_not_finWait1 hRows hslot hopen (by rw [hest]; intro h; cases h)
  have hiu : c.send.iss.val < c.send.una.val := by
    have := env.iss_le_una
    have hnev : c.send.una.val ≠ c.send.iss.val := fun e => hne_iss (UScalar.eq_of_val_eq e)
    omega
  have hss0 := hmatch0.snd_sync hft (Nat.lt_of_lt_of_le hiu env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established; rw [env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨ack', hlift', _, hack_le⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  rw [hlift] at hlift'
  obtain rfl := TcpLayerArrive.ok_inj hlift'
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt env.una_le_max env.max_lim
  obtain ⟨_, cg, hcg, hc2cong, -, -⟩ := adv_open_congestion
    (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (runsLaw laws) env.sacked hlim env.cong.1 hest hiu hgo hlift hadv hack_le hreno hnf hecn hprev
    hquiet
  obtain ⟨-, -, -, htk⟩ :=
    est_bare_closeWait hRows hslot hmatch0 env hest hfresh hnoKept hroom hseg hrst hsyn
      hack hfin hurg htext0 hpos hverd hm hpass hgo hrun (sampOf c sg.stamps ack tv) hready
  have hopen_ack : OpenAck c.congestion c'.congestion c.send.una.val c.send.max.val := by
    rw [htk.congestion, hc2cong]; exact open_ack_step hcg
  have hcub : cubicOn (entries inc.log) = false := by
    rw [hmatch0.settings_sync.2.1, hreno]
  have hiss_some : (sndState inc.agreed inc.proto).iss.isSome = true := by rw [hss0.1]; rfl
  have hnew : acksNew inc.agreed inc.proto
      (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv)) = true := by
    rw [peerFin_go_acks_new (mem := mem) (laws := laws) env hiss_some hseg hack hgo hlift]
    exact decide_eq_true hadv
  obtain ⟨_, hrtt⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hrb := open_go_records_bundle (now := c.now) (bts := bts) (arv := arv) (m := m) (sg := sg)
    hrel hR hRows hslot (Or.inl hopen) hcs_nm hmatch0 hrec hnet hsyn
  exact TcpLayerTopDataGeneralGoAdvCong.adv_reaction_ok_open
    (tcpLocalConfigOf config.receive_bytes key) net hmatch0 hft hestL hnf hnew hcub hopen_ack
    (hrb.smss_cap hestL hrr (arv.ce && ecnOn c) (sampOf c sg.stamps ack tv)
      (rttOf c sg.stamps ack tv) none [])
    hss0.2.1 hss0.2.2.1 env.una_le_max (by have := env.flight_le; omega)
    (adv_reaction_rest_open hmatch0 hft hestL
      (by rw [hest]; intro h0; cases h0) hcub hopen_ack hss0.2.1 hss0.2.2.1 env.una_le_max
      (by have := env.flight_le; omega)
      (fun r hr => hrtt bts (arv.ce && ecnOn c) [] r hr) honce)

end ConcreteFin

/-! ## Section 3: Minimal factored `PeerFinGoInputsResidual` & the `PeerFinGoPlusStep` producer -/

/-- **Factored residual for `PeerFinGoInputs` over `TcpTopRel`**:
universally discharges across all four open-data states:
- `open_go_ack_lift` (lifted `ack` and window bounds);
- `open_rtt_inputs` (`sampOf`, `rttOf`, and the RTTM timestamp witness);
- `peerFin_crossingAckCompatible` (unconditional outside `FinWait1`, and on `FinWait1`
  with `ISS < UNA`; on `FinWait1 ∧ SND.UNA = ISS` the send shift is read from the row
  reads, `RowReads.shift_off`);
- `peerFin_go_host_fields_of_procRowOk` (all 7 host fields of `c'`);
- `peerFin_closeWait_dup_step`, `peerFin_closeWait_dup_snd_sync`,
  `peerFin_closeWait_dup_row_clauses` (`CloseWait` duplicate `<FIN>` with `c.recv.fin = true`);
- `peerFin_bare_in_order_step`, `peerFin_bare_snd_sync`, `peerFin_est_bare_state_sync`,
  `peerFin_finWait2_bare_state_sync`, `peerFin_est_bare_row_clauses`,
  `peerFin_est_bare_adv_cong_sync_any`, and `peerFin_est_bare_same_ack_cong_sync`
  (bare in-order `<FIN>` on `Established` advancing-ACK, `Established` same-ACK,
  and `FinWait1`/`FinWait2`). -/
structure PeerFinGoInputsResidual : Prop where
  /-- Duplicate `<FIN>` on `CloseWait` with `c.recv.fin = true`: `q = []`, `optUrg = none`,
  `ReceiveQueueOk`, `CrossingAckCompatible`, all 4 urgent/report conjuncts, all 7 host fields,
  `c'.state = .CloseWait`, `FinTailKeep c2 c'`, `Fld.snd_sync`, and (when `rxVerd = .accept`)
  `c'.owes = true` + all `peerFin_closeWait_dup_row_clauses` are already discharged. The CE mark
  is honored only on an in-window segment (`rxInWin`, RFC 3168 section 6.1.5). -/
  closeWait_dup :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      c.state = .CloseWait → c.recv.fin = true →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          samp
        let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc'
  /-- Bare in-order `<FIN>` on `Established` with advancing ACK (`c.send.una.val < ack.val`):
  `q = []`, `optUrg = none`, `ReceiveQueueOk`, `CrossingAckCompatible`, all 4 urgent/report
  conjuncts, all 7 host fields, `c'.state = .CloseWait`, `c'.ack_owed = true`, `c'.owes = true`,
  `FinTailKeep c2 c'`, `StateSyncAt`, `RcvFinAt`, `needsAck = true`, `Fld.snd_sync`, all
  `peerFin_est_bare_row_clauses`, and full `Fld.cong_sync` (`peerFin_est_bare_adv_cong_sync_any`
  covering both `¬ advEntered` and `advEntered`) are already discharged. -/
  est_bare_adv :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      c.state = .Established → c.recv.fin = false → ¬ TcpLayerArrive.KeptFin c →
      c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
        let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc'
  /-- Bare in-order `<FIN>` on `Established` with same-ACK (`ack = c.send.una`):
  `q = []`, `optUrg = none`, `samp = none`, `optRtt = none`, `ReceiveQueueOk`,
  `CrossingAckCompatible`, all 4 urgent/report conjuncts, all 7 host fields,
  `c'.state = .CloseWait`, `c'.ack_owed = true`, `c'.owes = true`, `FinTailKeep c2 c'`,
  `StateSyncAt`, `RcvFinAt`, `needsAck = true`, `Fld.snd_sync`, all `peerFin_est_bare_row_clauses`,
  and `Fld.cong_sync` (`peerFin_est_bare_same_ack_cong_sync`) are already discharged. -/
  est_bare_same_ack :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      c.state = .Established → c.recv.fin = false → ¬ TcpLayerArrive.KeptFin c →
      c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok c.send.una →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none)]) = true →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] none
        let es : List (Entry Msg) := burstEs x.t none none optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t none none optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m none none optCong emitCwndRed ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val none none optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc'
  /-- Bare in-order `<FIN>` on `FinWait1` or `FinWait2` (or `Established` with old ACK
  `ack < c.send.una`): `q = []`, `optUrg = none`, `ReceiveQueueOk`, `CrossingAckCompatible`,
  all 4 urgent/report conjuncts, all 7 host fields, `FinTaken`, `FinTailKeep c2 c'`, `c'.owes = true`,
  `FinInOrder`, `RcvFinAt`, `needsAck = true`, and `FinWait2 → TimeWait` (`TwEntered`, `TwExactAt`,
  `StateSyncAt`) are already discharged. -/
  bare_in_order_fw :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) →
      (c.state = .Established → ack.val < c.send.una.val) →
      c.recv.fin = false → ¬ TcpLayerArrive.KeptFin c → c.recv.next < c.recv.edge →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment = .accept →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      arv.segment.header.flags.urg = false →
      sg.text = 0#usize → seq.lift_seq c.recv.next sg.seq = ok c.recv.next →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      established inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
          (sampOf c sg.stamps ack tv))]) = true →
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
      ∃ (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
        let x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] samp
        let es : List (Entry Msg) := burstEs x.t optRtt none optCong emitCwndRed ++ rs
        let rest : List (CallsEv Msg) :=
          advRest (slotRecordId at_ c) x.t optRtt none optCong emitCwndRed rs
        let inc' := procInc inc (Entry.received x m :: es)
        let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
        AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
          x m optRtt none optCong emitCwndRed ∧
        (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
        ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
          (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt none optCong emitCwndRed)
          rs ∧
        ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc'
  /-- Remaining peer-`<FIN>` `.Go` sub-cases (FIN carrying payload text, `URG = true`,
  out-of-order FIN, zero-window FIN, `KeptFin c`, simultaneous-open `FinWait1` where
  `established` stays false, or `CloseWait` with `c.recv.fin = false`), with `ack`, `tv`,
  `sampOf`, `rttOf`, `CrossingAckCompatible`, and all 7 host fields already discharged. -/
  other_fin :
    ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
      {config : memory.Config} {key : Std.Array U8 32#usize}
      {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
      {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
      {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
      {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
      {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
      {ack : U64} {tv : U32},
      TcpTopRel mem laws config key s l h →
      HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
      RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
      SlotSome mem s at_ c →
      IsOpenDataState c.state →
      cs (slotRecordId at_ c) = init ++ [inc] →
      RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
      RowRecords (runsLaw laws) c inc →
      OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
      c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
      Received net bts (.accept arv.segment) →
      fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
      arrive.seg_of decoded (Slice.len bytes) = ok sg →
      bts = tcpOcts bytes.val →
      TcpSegmentRfc.Rep decoded.options arv.segment.options →
      SegRel sg arv.segment →
      (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
      (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
      network inc.pair = some net →
      m.localAddress = inc.pair.localSocket.address →
      arv.segment.header.dstPort = inc.pair.localSocket.port →
      arv.segment.header.srcPort = inc.pair.remoteSocket.port →
      (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
      rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
      arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
      arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
      (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
        TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
      Lookup.discardsIngress arv = false →
      (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx c c.now.val bts arv .process ceHon q samp)) →
      arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
        (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
        (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
      seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val - c.send.max_window.val ≤ ack.val → ack.val ≤ c.send.max.val →
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      ¬ (c.state = .CloseWait ∧ c.recv.fin = true) →
      ¬ ((c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
          c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ c.recv.next < c.recv.edge ∧
          rxVerd c arv.segment = .accept ∧ arv.segment.header.flags.urg = false ∧
          sg.text = 0#usize ∧ seq.lift_seq c.recv.next sg.seq = ok c.recv.next ∧
          established inc.agreed
            (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
              (sampOf c sg.stamps ack tv))]) = true) →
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
        (optUrg = none →
          c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
        (∀ n, optUrg = some n → UrgentSet c c' n) ∧
        HasFourTuple c'.state ∧
        ProcRowOk mem laws config key s' l' at_ c' inc' ∧ TcpLayerTopRowRecovery.RtoEst c' inc'

/-- `PeerFinGoStep` strengthened with `RowRecords (runsLaw laws) c inc`. -/
def PeerFinGoPlusStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded},
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    RowsInv mem laws config key s cs l → NotBeforeInv mem laws s cs l → DueInv mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    RowRecords (runsLaw laws) c inc →
    OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    TcpLayerTopDataGeneralEnvTrace.CrossingOffers c inc.agreed inc.proto →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (∀ x : Rx, x.arrival = arv → crossingSynAck inc.proto x = false) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    rxVerd c arv.segment ≠ .rejectSendAck → rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = true →
    (TcpLayerTopDataGeneralOpenBranch.missingStamp c sg = false ∧
      TcpLayerTopDataGeneralOpenBranch.ChecksPass mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg) →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce) = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes
      (runSack c decoded sg arv.ce) (runSackLen c decoded sg arv.ce)
      (if sackUsed c decoded sg arv.ce then arv.ce else false) = ok (arrive.Reply.None, c') →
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

/-- **`PeerFinGoPlusStep` from `PeerFinGoInputsResidual`**: the FIN-WAIT-1 row of a
simultaneous open whose SYN is not yet acknowledged reads its send shift from the row
reads (`RowReads.shift_off`). -/
theorem peerFinGoPlusStep_of_inputsResidual (res : PeerFinGoInputsResidual) :
    PeerFinGoPlusStep := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hdisc
    hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hchecks hingress hact hgo hrun hclk
    howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨ack, hlift, hlo, hhi⟩ := open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, _, _, _⟩ := segRel_of_take hdec hsg (by rw [← hbts]; exact hrecv) hrep
  obtain ⟨hsamp, _⟩ := open_rtt_inputs (config := config) (key := key)
    hRows hslot hmatch0 env hseg hrst hsyn hack hnet hdst hsrc hgo hlift htv
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have finish (ce : Bool) (hce : ce = true → arv.ce = true)
      (hce_back : arv.ce = true → rxVerd c arv.segment = .accept → c.agreed.ecn = .On → ce = true)
      (q : List UInt32) (samp : Option UInt32) (optRtt optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)) :
    let x := openRx c c.now.val bts arv .process (ce && ecnOn c) q samp
    let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
    let rest : List (CallsEv Msg) :=
      advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
    let inc' := procInc inc (Entry.received x m :: es)
    let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
    ReceiveQueueOk inc.agreed inc.proto x →
    (∀ sample, samp = some sample →
      tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
      ∃ v ∈ arv.segment.tsValues, rxTsVal c arv.segment = some v.1 ∧
        sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
          arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) →
    CrossingAckCompatible inc.agreed inc.proto x →
    (∀ n, optUrg = some n →
      phase inc.agreed (inc.proto ++ [.received x]) = .synchronized ∧
      (peerFinSeq inc.agreed inc.proto).isNone = true ∧
      ∃ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff ∧
        (receivedStream (entries inc.log)).length < uOff ∧
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true ∧
        n = uOff - (receivedStream (entries inc.log)).length) →
    (phase inc.agreed (inc.proto ++ [.received x]) = .synchronized →
      (peerFinSeq inc.agreed inc.proto).isNone = true →
      ∀ uOff, rxUrgentOffset inc.agreed inc.proto x = some uOff →
        (receivedStream (entries inc.log)).length < uOff →
        (match rcvUpOffset inc.agreed inc.proto with
         | none => true
         | some v => decide (v ≤ (receivedStream (entries inc.log)).length) ||
             decide (v < uOff)) = true →
        ∃ n, optUrg = some n ∧ n = uOff - (receivedStream (entries inc.log)).length) →
    AdvReactionOk (tcpLocalConfigOf config.receive_bytes key) net inc.agreed (entries inc.log)
      x m optRtt optUrg optCong emitCwndRed →
    (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) →
    ReactionStep config.receive_bytes key net inc.agreed inc.start.isReopened
      (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
      rs →
    c'.generation = c.generation → c'.ends = c.ends →
    c'.state ≠ .Closed → c'.state ≠ .Listen → c'.now = c.now →
    (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
      (c.cold_mask.val &&& conn.COLD_DEFERRED.val) →
    c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed →
    (optUrg = none → c'.reports.pending = c.reports.pending ∧
      rowPendingReports c' = rowPendingReports c) →
    (∀ n, optUrg = some n → UrgentSet c c' n) →
    ProcRowOk mem laws config key s' l' at_ c' inc' → TcpLayerTopRowRecovery.RtoEst c' inc' →
    ∃ ceHon q samp rest inc' urg,
      ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg := by
    intro x es rest inc' l' hrq hsamp hcompat hurg_ok hurg_new hreact hrs hstep
      gen ends hnc' hnl' clk defbit adv hnone hsome hok hest
    have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now)
      hrel hR hRows hslot (open_data_state_ne hst).1 hcs_nm hmatch0
    have hft : HasFourTuple c.state := open_data_has_four_tuple hst
    have hmem : inc ∈ cs (slotRecordId at_ c) := by
      rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
    have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
      TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
        hrecv rfl hdisc hv2 hrst hsyn hack ce hce hce_back
        (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) q samp (hact _ _ _) hrq hsamp
    have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
      intro hla_true
      have h0 := (hmatch0.state_sync hft).2.2.1
      cases hstEq : c.state with
      | Established | FinWait1 | FinWait2 | CloseWait =>
        rw [hstEq] at h0; rw [hla_true] at h0; cases h0
      | _ => simp [IsOpenDataState, hstEq] at hst
    have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
      intro ev hev te hte
      have h1 := hrel.clock_inv.host_time_le ev hev te hte
      have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes key).clock l now := by
        rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
      show te ≤ c.now.val
      rw [hnow]; omega
    have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig
        inc.agreed (entries inc.log) x := by
      constructor <;> intro impossible <;> cases impossible
    have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
      ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
    obtain ⟨hreads, -⟩ := TcpLayerTopDataGeneralGoAdvReact.go_slice_reads_open_compatible config.receive_bytes key net
      (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hcompat hla
      hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
      (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
      (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
      hdispatch hreact hrs hstep
    exact ⟨ce && ecnOn c, q, samp, _, _, optUrg,
      TcpLayerTopDataGeneralGoAdvReact.procOut_of_adv (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
        (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
        hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok hest⟩
  by_cases hcw : c.state = .CloseWait ∧ c.recv.fin = true
  · obtain ⟨hcw_st, hrfin⟩ := hcw
    obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest⟩ :=
      res.closeWait_dup hrel hR hRows hNB hDue hslot hcw_st hrfin hcs_nm hmatch0 hrec env offers hnow
        hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack
        hfin hchecks hingress hact hgo hrun hlift hlo hhi htv hclk howed hstart hlen hkey hturn
        hrepo hadvo hdm hda hcnt hother hat
    obtain ⟨_, _, _, _, _, _, hgen, hends, hncl', hnl', hnow', hdef', hadv', hrq, hcompat, -,
        hrep_none, -⟩ :=
      peerFin_closeWait_dup_step hRows hslot hmatch0 env offers hcw_st hrfin hseg hrst hsyn hack
        hfin hchecks.1 hchecks.2 hgo hrun (sampOf c sg.stamps ack tv)
    have hft := open_data_has_four_tuple hst
    have hnss := (open_data_state_ne hst).2.2.2.2
    obtain ⟨_, _, _, _, _, hpf, -⟩ := hmatch0.rcv_sync hft hnss
    obtain ⟨hurg_ok, hurg_new, hurg_set⟩ :=
      peerFin_no_urg_clauses (c := c) (c' := c')
        (x := openRx c c.now.val bts arv .process (arv.ce && rxInWin c arv.segment && ecnOn c) []
          (sampOf c sg.stamps ack tv))
        (Or.inr (hpf.trans hrfin))
    exact finish (arv.ce && rxInWin c arv.segment)
      (fun h0 => by simp only [Bool.and_eq_true] at h0; exact h0.1)
      (fun h0 hacc _ => by simp [h0, rxInWin_of_accept hacc])
      [] (sampOf c sg.stamps ack tv) (rttOf c sg.stamps ack tv) none optCong emitCwndRed rs
      hrq (fun sample hs => hsamp bts (arv.ce && rxInWin c arv.segment && ecnOn c) [] sample hs)
      hcompat
      hurg_ok hurg_new hreact hrs hstep hgen hends hncl' hnl' hnow' hdef' hadv'
      hrep_none hurg_set hok hest
  · by_cases hbare : (c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) ∧
        c.recv.fin = false ∧ ¬ TcpLayerArrive.KeptFin c ∧ c.recv.next < c.recv.edge ∧
        rxVerd c arv.segment = .accept ∧ arv.segment.header.flags.urg = false ∧
        sg.text = 0#usize ∧ seq.lift_seq c.recv.next sg.seq = ok c.recv.next ∧
        established inc.agreed
          (inc.proto ++ [.received (openRx c c.now.val bts arv .process (arv.ce && ecnOn c) []
            (sampOf c sg.stamps ack tv))]) = true
    · obtain ⟨hst3, hfresh, hnoKept, hroom, hverd, hurg, htext0, hpos, hready⟩ := hbare
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hgen, hends, hncl', hnl',
          hnow', hdef', hadv', hrq, -, -, -, hrep_none, -⟩ :=
        peerFin_bare_in_order_step hRows hslot hmatch0 env hst3 hfresh hnoKept hroom hseg hrst
          hsyn hack hfin hurg htext0 hpos hverd hchecks.1 hchecks.2 hgo hrun
          (sampOf c sg.stamps ack tv) hready
      have hcompat := peerFin_crossingAckCompatible
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
        hRows hslot hst hmatch0 env offers
        (fun hfw1 hu =>
          TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hfw1 hu)
      obtain ⟨hurg_ok, hurg_new, hurg_set⟩ :=
        peerFin_no_urg_clauses (c := c) (c' := c') (inc := inc)
          (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) [] (sampOf c sg.stamps ack tv))
          (Or.inl hurg)
      by_cases hest_adv : c.state = .Established ∧ c.send.una.val < ack.val
      · obtain ⟨hest_st, hadv_ack⟩ := hest_adv
        obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest⟩ :=
          res.est_bare_adv hrel hR hRows hNB hDue hslot hest_st hfresh hnoKept hroom hcs_nm hmatch0 hrec
            env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hverd
            hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift hadv_ack hhi
            htv hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
        exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) [] (sampOf c sg.stamps ack tv)
          (rttOf c sg.stamps ack tv) none optCong emitCwndRed rs
          hrq (fun sample hs => hsamp bts (arv.ce && ecnOn c) [] sample hs) hcompat
          hurg_ok hurg_new hreact hrs hstep hgen hends hncl' hnl' hnow' hdef' hadv'
          hrep_none hurg_set hok hest
      · by_cases hest_same : c.state = .Established ∧ ack = c.send.una
        · obtain ⟨hest_st, hsame_ack⟩ := hest_same
          subst hsame_ack
          have hsamp_none : sampOf c sg.stamps c.send.una tv = none := by simp [sampOf]
          have hrtt_none : rttOf c sg.stamps c.send.una tv = none := by simp [rttOf]
          rw [hsamp_none] at hready hrq hcompat hurg_ok hurg_new
          obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest⟩ :=
            res.est_bare_same_ack hrel hR hRows hNB hDue hslot hest_st hfresh hnoKept hroom hcs_nm
              hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc
              hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun hlift
              hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
          exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) [] none none none optCong
            emitCwndRed rs hrq
            (fun sample hs => by cases hs) hcompat hurg_ok hurg_new hreact hrs hstep
            hgen hends hncl' hnl' hnow' hdef' hadv' hrep_none hurg_set hok hest
        · have hold_est : c.state = .Established → ack.val < c.send.una.val := by
            intro hest_st
            have hna : ¬ c.send.una.val < ack.val := fun hlt => hest_adv ⟨hest_st, hlt⟩
            have hne : ack.val ≠ c.send.una.val :=
              fun heq => hest_same ⟨hest_st, UScalar.eq_of_val_eq heq⟩
            omega
          obtain ⟨optCong, emitCwndRed, rs, hreact, hrs, hstep, hok, hest⟩ :=
            res.bare_in_order_fw hrel hR hRows hNB hDue hslot hst3 hold_est hfresh hnoKept hroom
              hcs_nm hmatch0 hrec env offers hnow hrecv hdec hsg hbts hrep hseg hdisc hnc hnet hloc hdst
              hsrc hret hverd hrst hsyn hack hfin hurg htext0 hpos hchecks hingress hact hgo hrun
              hlift hlo hhi htv hready hclk howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt
              hother hat
          exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) [] (sampOf c sg.stamps ack tv)
            (rttOf c sg.stamps ack tv) none optCong emitCwndRed rs
            hrq (fun sample hs => hsamp bts (arv.ce && ecnOn c) [] sample hs) hcompat
            hurg_ok hurg_new hreact hrs hstep hgen hends hncl' hnl' hnow' hdef' hadv'
            hrep_none hurg_set hok hest
    · obtain ⟨q, optUrg, optCong, emitCwndRed, rs, hrq, hurg_ok, hurg_new, hreact, hrs, hstep,
          hrep_none, hurg_set, hfour', hok, hest⟩ :=
        res.other_fin hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 hrec env offers hnow hrecv hdec
          hsg hbts hrep hseg hdisc hnc hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin
          hchecks hingress hact hgo hrun hlift hlo hhi htv hcw hbare hclk howed hstart hlen hkey
          hturn hrepo hadvo hdm hda hcnt hother hat
      have hcompat := peerFin_crossingAckCompatible
        (x := openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q (sampOf c sg.stamps ack tv))
        hRows hslot hst hmatch0 env offers
        (fun hfw1 hu =>
          TcpLayerTopRowReads.finWait1_una_iss_send_shift_off_of_reads hrec.2.1 hfw1 hu)
      obtain ⟨hgen, hends, hncl', hnl', hnow', hdef', hadv'⟩ :=
        peerFin_go_host_fields_of_procRowOk env hst hr' hchecks.1 hchecks.2 hsyn' hack' hgo hrun
          hok hfour'
      exact finish arv.ce (fun h0 => h0) (fun h0 _ _ => h0) q (sampOf c sg.stamps ack tv)
        (rttOf c sg.stamps ack tv) optUrg optCong emitCwndRed rs
        hrq (fun sample hs => hsamp bts (arv.ce && ecnOn c) q sample hs) hcompat
        hurg_ok hurg_new hreact hrs hstep hgen hends hncl' hnl' hnow' hdef' hadv'
        hrep_none hurg_set hok hest

/-! ## Section 4: `TcpTopInvPlus` (`RowRecords`) peer-`<FIN>` quiet/full arrival producers -/

/-- **Quiet peer-`<FIN>` arrival over `TcpTopInvPlus`**:
automatically extracts `RowRecords` on the bumped row `row0` (via `TcpLayerTopDataArriveQuietInputs`'s
`tcpTopInvPlus_clock_step`, `tcpTopInvPlus_of_obsEq`, and `recordsInv_of_now_bump`), discharges
RFC 5961 `challenge` via `TcpLayerTopChallengeWire.challengeCount_of_rowReads`, discharges
`CrossingOffers` via `RowMatchesInc.crossing_offers`, and routes the `.Go` branch through
`PeerFinGoPlusStep` (zero `challengeCountOk`, zero `unaIssCrossingOffers`). -/
theorem peerFin_arrival_quiet_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR))
    (goPlus : PeerFinGoPlusStep) :
    ArriveObl mem laws config key s l h now b := by
  have rel := relPlus.toRel
  have hphase3 : IsPhase3Arrival mem s b :=
    ⟨i, row, true, selected.target, .inr ⟨openRow, rfl⟩⟩
  refine TcpLayerTopCloseArrivalRoute.arrive_close_transport now b rel hphase3 fun unicast => ?_
  let now1 : U64 := arrivalClock s now
  let t : Nat := (tcpHostForm config.receive_bytes key).clock l now
  have hnow1_eq : now1.val = max now.val s.clock.val := arrivalClock_val s now
  have hclk_le : s.clock.val ≤ now1.val := by omega
  have hnow1_t : now1.val = t := by
    show now1.val = (tcpHostForm config.receive_bytes key).clock l now
    unfold Machines.Rfc.clock; rw [← rel.clock_inv.clock_eq]; omega
  obtain ⟨proto, dg, src, dst, net, bytes, decoded, sy, hb_eq, haddr, hnet, hbytes, hdec, hsy,
    hign, hfind, hslot, hfin_eq⟩ := selected.target
  obtain ⟨_, _, -, -, hNb0, -, -⟩ := selected.active
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, -, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have harrival : DecodedArrival b dg src dst net bytes decoded sg :=
    ⟨⟨proto, hb_eq⟩, haddr, hnet, hbytes, hdec, hseg⟩
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
    rw [hseg_fl]
    exact fin_bit_u8_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = true :=
    flags_fin_of_u8 sg.flags hfin_u8
  have hce : ce_of net dg = ok (dgCeBit dg) := ce_of_eq_dgCeBit haddr hnet
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  have hp3 : IsClosingState row.state ∨ (IsOpenDataState row.state ∧ true = true) :=
    Or.inr ⟨openRow, rfl⟩
  obtain ⟨rows', hsame, htwc⟩ := take_with_ce_phase3_to_general_received mem laws s net bytes sy
    (dgCeBit dg) now hdec hfind hslot hfin_eq hp3
  let s1 : Tcp M Bf Rn Rw Ow := { s with clock := now1, rows := rows' }
  let L : List (CallsEv Msg) := l ++ [.clockTick t]
  obtain ⟨relPlusClk, atC, onC⟩ := tcpTopInvPlus_clock_step now relPlus
  have hobs : TcpObsEq mem s1 (if now > s.clock then { s with clock := now } else s) := by
    have hrows : (if now > s.clock then { s with clock := now } else s).rows = s.rows := by
      split <;> rfl
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [s1, now1, arrivalClock]
      by_cases hgt : now > s.clock <;> simp only [hgt, ↓reduceIte]
    · rw [hrows]; exact hsame.1
    · intro j; rw [hrows]; exact hsame.2 j
  have relPlus1 : TcpTopInvPlus mem laws config key s1 L h :=
    tcpTopInvPlus_of_obsEq hobs relPlusClk
  have rel1 := relPlus1.toRel
  have hL : (tcpHostForm config.receive_bytes key).clock L now1 = t := by
    have latestClock : (tcpHostForm config.receive_bytes key).latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at
        (TcpLayerTopDataKept.latest_le_clock (receiveBytes := config.receive_bytes) (key := key) l now) rfl
    unfold Machines.Rfc.clock
    rw [latestClock]
    omega
  have hle : row.now.val ≤ now1.val :=
    Nat.le_trans (rel.clock_inv.row_now_le i row hslot) hclk_le
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 i row := by
    obtain ⟨n, hcount, hi, hread⟩ := hslot
    exact ⟨n, hsame.1.trans hcount, hi, (hsame.2 i).trans hread⟩
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows i
  rw [hread1] at erow
  obtain rfl := TcpLayerArrive.ok_inj erow
  obtain ⟨ecount, eread⟩ := laws.rows.2.1 s1.rows i row back emut row0
  let s1b : Tcp M Bf Rn Rw Ow := { s1 with rows := back (some row0) }
  have hup : TcpLayerTopTimersTickFrame.SlotUpdate mem s1 s1b i row0 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ecount,
      fun j hj => by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) j = _
        rw [eread]; simp only [hj, ↓reduceIte],
      by
        change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back (some row0)) i = _
        rw [eread]; simp⟩
  obtain ⟨cs, hR, hRows1, hNb1, hDue1, hRec1⟩ := relPlus1.witness_records
  obtain ⟨rel1b, hRows, hNb, hDue⟩ :=
    TcpLayerTopTimersTickFrame.rel_of_slot_update_with_records rel1 hR hRows1 hNb1 hDue1
      ⟨n1, hcount1, hi1, hread1⟩ hup id id rfl rfl rfl rfl rfl rfl rfl rfl
      (fun _ hm => TcpLayerTopTimersTickRfc.rmi_now_bump hm hle)
      (fun hsi => TcpLayerTopTimersTickFrame.slotInv_host
        (TcpLayerTopTimersTickNow.slotInv_now_bump hsi hle (le_refl _)) hup.clock id id)
  have hRec1b : RecordsInv laws s1b cs :=
    recordsInv_of_now_bump hRec1 ⟨n1, hcount1, hi1, hread1⟩ hle ecount hup.other hup.at_row
  have hslot1b : SlotSome mem s1b i row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    inc, hlast, hmatch, _⟩ := (hRows.slot_wf i row0 hslot1b).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 h4t0
  have hrec0 : RowRecords (runsLaw laws) row0 inc := (hRec1b i row0 hslot1b).last inc hlast
  obtain ⟨init, hcs_eq⟩ : ∃ init, cs (slotRecordId i row0) = init ++ [inc] := by
    cases h0 : cs (slotRecordId i row0) with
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
  obtain ⟨hdp_eq, hsp_eq, hnet_m⟩ := find_for_conn_ends mem s net decoded.fields.source_port
    decoded.fields.destination_port i row hfind hslot h4t
  have hnet_m_sym : NetMatches net row.ends.network := by
    cases h1 : net <;> cases h2 : row.ends.network <;> rw [h1, h2] at hnet_m <;>
      unfold NetMatches at hnet_m ⊢ <;> first | exact False.elim hnet_m | exact ⟨hnet_m.2.symm, hnet_m.1.symm⟩
  obtain ⟨_, _, _, haddr0, hnet0, _, _, hfam⟩ := dg_addresses_ok dg
  rw [haddr] at haddr0; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective haddr0)
  rw [hnet] at hnet0; obtain rfl := Option.some.inj (Result.ok_injective hnet0)
  obtain ⟨hrem_a, hloc_a, hnet_pair⟩ := pair_addrs_and_network_of_match hfam hnet_m_sym
  have hpair_eq : endsToPair row.ends = inc.pair := hmatch.pair_eq h4t0
  rw [hpair_eq] at hrem_a hloc_a hnet_pair
  obtain ⟨hrecv, hrep, hsr, hsrcp, hdstp⟩ := takeSeg_facts hdec hseg
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
  let arv : Arrival := dgArrival dg net segSpec
  let m : RecvMore := { localAddress := toAddr dst, ipOptions := [] }
  have hloc_port : arv.segment.header.dstPort = inc.pair.localSocket.port := by
    rw [← hpair_eq]; change segSpec.header.dstPort = _; rw [hdstp]; unfold endsToPair; rw [hdp_eq]
  have hrem_port : arv.segment.header.srcPort = inc.pair.remoteSocket.port := by
    rw [← hpair_eq]; change segSpec.header.srcPort = _; rw [hsrcp]; unfold endsToPair; rw [hsp_eq]
  have hfl : segSpec.header.flags = TcpProtoSpec.Flags.ofNat sg.flags.val := hsr.flags
  have hfin_arv : arv.segment.header.flags.fin = true := by
    change segSpec.header.flags.fin = true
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
    exact Bool.or_eq_false_iff.mpr ⟨unicast _ _ _ _ _ hb_eq haddr hnet, hdis_f⟩
  have hce' : (if sackUsed row decoded sg (dgCeBit dg) = true then dgCeBit dg else false) = true →
      arv.ce = true := by
    intro hc
    change dgCeBit dg = true
    split at hc
    · exact hc
    · exact absurd hc Bool.false_ne_true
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
    row0 row0 s.key decoded sg bytes net decoded.fields.source_port decoded.fields.destination_port
    (dgCeBit dg) now1 ends htick (open_data_open_with_state openRow) hends
  have hroute := TcpLayerTopCloseArriveSyncSpec.arrive_open_with_reduce_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends (dgCeBit dg) now1
    (TcpLayerTopCloseArriveSpec.reopenTwScope_false_of_state row0 sg
      (open_data_state_ne openRow).2.1)
    (Or.inr hfin_u8)
    (open_data_state_ne openRow).2.2.2.1
  dsimp only at hroute
  have hclk1 : Tcp.step_clock mem s1 now1 = ok (now1, { s1 with clock := now1 }) := by
    unfold Tcp.step_clock
    have hng : ¬ (now1 > s1.clock) := Nat.lt_irrefl _
    simp only [hng, ↓reduceIte]
    rfl
  have hfind1 : Tcp.find_for mem { s1 with clock := now1 } net decoded.fields.source_port
      decoded.fields.destination_port = ok (some i) :=
    TcpLayerTopDataTake.find_for_congr mem s { s1 with clock := now1 } net _ _ hsame.1 hsame.2 _ hfind
  have htw : ¬ (now1 = seq.FAR ∧ row.tw_at_far = true) := by
    rw [(hNb0.time_wait_only i row hslot (open_data_state_ne openRow).2.1).2]
    exact fun h => Bool.false_ne_true h.2
  have hadvice : (row.retrans.negative_advice_owed || s.advice_owed) = s.advice_owed := by
    cases he : s.advice_owed with
    | false => rw [rel.host_queue.advice_owed_sound he i row hslot]; rfl
    | true => exact Bool.or_true _
  have harrive_of : ∀ (after : Tcp M Bf Rn Rw Ow),
      Tcp.take_general mem s1 net bytes sy (dgCeBit dg) now1 = ok (.Row i, after) →
      (tcpTakes mem).arrive s now b = ok (.Done, after) := by
    intro after htake
    rw [hb_eq]
    exact takes_arrive_of_take_with_ce mem s after now proto dg haddr hnet hbytes hsy hce
      (htwc.trans htake) (unicast _ _ _ _ _ hb_eq haddr hnet)
  obtain ⟨reply, final, hrun⟩ := peer_fin_returns now b rel selected openRow dg src dst net bytes decoded sg harrival
  have harr : arrive_row_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 s.key decoded sg bytes net
      decoded.fields.source_port decoded.fields.destination_port (dgCeBit dg) now1 =
        ok (reply, final) := by
    rw [hrow, hroute]; exact hrun
  have outcome := TcpLayerTopDataGeneralClassifyRun.classify_general_with config.receive_bytes key
    (netSwap (TcpSegmentRfc.netOf net)) (bufLaw laws) (runsLaw laws) env now1.val (tcpOcts bytes.val)
    arv hsr rfl hrecv hdisc hce' hrun
  have hnow0 : row0.now.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
    rw [hL]; exact hnow1_t
  cases outcome with
  | reset hnone hrecvR hseq hrst =>
    subst hnone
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
      s1 net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr rfl
    let xR : Rx := openRx row0 now1.val (tcpOcts bytes.val) arv .reset false rs.queued none
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 hcnt_bound
      (fun ht => absurd ht Bool.false_ne_true)
    have hwf := hRows.slot_wf i row0 hslot1b
    have hnr : row0.reset = conn.Reset.None := hRows.live_no_reset i row0 hslot1b (open_data_state_ne openRow).1
    let afterR : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := true || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRst.arrive_reset_step_rel (x := xR) (m := m) (s' := afterR)
      (now := now1) (b := b) (rep := .aborted) (crep := .Aborted)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch rfl hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvR)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl rfl hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl (by show TcpLayerTopCloseSpec.resetOwes row0.reset = false; rw [hnr]; rfl) rfl
      (fun hadv => rel1b.host_queue.advice_owed_sound hadv i row0 hslot1b)
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      hwf.2.2.2.2.2.2.2.2.2.1 rfl (Or.inl ⟨rfl, rfl⟩)
      (by unfold resetReport; rw [env.phase]; rfl) rfl rfl rfl
      (TcpLayerTopCloseHelpers.ringWf_clear hwf.1) (TcpLayerTopCloseHelpers.ringWf_clear hwf.2.1)
      rfl rfl rfl rfl rfl rfl hdef0 hsound (le_refl _)
    obtain ⟨hR1, hAt, hOT⟩ := H
    rw [hL] at hR1 hAt hOT
    let ev1 : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xR m)⟩)
    let ev2 : CallsEv Msg :=
      .queueReport (slotRecordId i row0) t .aborted
    refine ⟨.Done, afterR, harrive_of afterR htake, trivial, Or.inl ⟨[.clockTick t] ++ [ev1, ev2], ?_, ?_,
      ?_, (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterR (l ++ ([.clockTick t] ++ [ev1, ev2])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · exact hAt event inStep at' time
    · intro recover
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | nonProc act ceHon throttled hnone hact hrecvN hrowN hece hreply hthrottle =>
    subst hnone
    have hne : act ≠ .process := by rcases hact with rfl | rfl <;> decide
    obtain ⟨ak, ow, ch, ece, cm, rfl⟩ : ∃ ak ow ch ece cm,
        final = owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1 net
      bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩ openRow hclk1
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
      act ceHon rs.queued none throttled
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xN.input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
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
    have hrep : ((owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s.reports_owed)) = s.reports_owed := by
      show (row.reports.pending || (row.reports.pending || s.reports_owed)) = s.reports_owed
      cases hp : row.reports.pending with
      | false => rfl
      | true =>
        cases hro : s.reports_owed with
        | true => rfl
        | false =>
          have := rel.host_queue.reports_owed_sound hro i row hslot
          rw [hp] at this; cases this
    let afterN : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := (owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, openRxWithThrottle, openRx]))
      ⟨hnd, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
        ⟨i, row0, hslot1b, h4t0, hpair_eq⟩⟩
      hchallenge
      (fun net' hnet' => by rw [hnet_pair] at hnet'; obtain rfl := Option.some.inj hnet'; exact hrecvN)
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self])
      rfl rfl rfl rfl rfl hrep hadvice rfl rfl (hcount.trans ecount.symm)
      (fun j hj => (hotherF j hj).trans (hup.other j hj).symm) hrowF
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      rfl rfl
      hrowN.challenge_le (Nat.le_refl _) (Nat.le_refl _) hrowN.deferred hrowN.cold hrowN.owes_mono
      hrowN.ack_mono (fun h0 => Or.inl (hreply h0).1) (fun h0 => (hreply h0).2) hts' hece'
    obtain ⟨hR1, hAt, hOT⟩ := H
    let evN : CallsEv Msg :=
      .host (.conn (slotRecordId i row0) ⟨some inc.pair, none, .entry (.received xN m)⟩)
    refine ⟨.Done, afterN, harrive_of afterN htake, trivial, Or.inl ⟨[.clockTick t] ++ [evN], ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using hR1 :
        TcpTopRel mem laws config key afterN (l ++ ([.clockTick t] ++ [evN])) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at hAt
        exact hAt event inStep at' time
    · intro recover
      rw [hL] at hOT
      simpa only [L, List.append_assoc] using hOT (onC recover)
  | ackStage hverd hflags hact hstep _ hchecks =>
    obtain ⟨ack, step, c2, hgo, hlift, hlo, hhi, -, hgo_reply⟩ := hstep
    have hwf1b := slotWf_of_rowsInv hRows hslot1b
    have hstepGo : step = .Go :=
      open_data_ack_always_go (c := row0) openRow hwf1b (hRows.cold_mask_sound _ _ hslot1b)
        hlift ⟨hlo, hhi⟩ hgo
    subst hstepGo
    have hnone := hgo_reply rfl
    subst hnone
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows i
    rw [hup.at_row] at erow'
    obtain rfl := TcpLayerArrive.ok_inj erow'
    obtain ⟨ecount', eread'⟩ := laws.rows.2.1 s1b.rows i row0 back' emut' final
    let s' : Tcp M Bf Rn Rw Ow := { s1b with
      rows := back' (some final)
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hrep' : s'.reports_owed =
        (s1b.reports_owed || row0.reports.pending || final.reports.pending) := by
      change (final.reports.pending || (row.reports.pending || s.reports_owed)) =
        (s.reports_owed || row.reports.pending || final.reports.pending)
      cases final.reports.pending <;> cases row.reports.pending <;> cases s.reports_owed <;> rfl
    have hadv' : s'.advice_owed = s1b.advice_owed := hadvice
    have hclk' : s'.clock.val = (tcpHostForm config.receive_bytes key).clock L now1 := by
      rw [hL]; exact hnow1_t
    have hcnt' : mem.fictionet_corelayerRowsSelf_RowsConnInst.count s'.rows =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.count s1b.rows := ecount'
    have hother' : ∀ j, j ≠ i → mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows j =
        mem.fictionet_corelayerRowsSelf_RowsConnInst.row s1b.rows j := by
      intro j hj
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) j = _
      rw [eread']; simp only [hj, ↓reduceIte]
    have hat' : mem.fictionet_corelayerRowsSelf_RowsConnInst.row s'.rows i = ok (some final) := by
      change mem.fictionet_corelayerRowsSelf_RowsConnInst.row (back' (some final)) i = _
      rw [eread']; simp
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := goPlus (m := m) rel1b hR hRows hNb hDue hslot1b
      openRow hcs_eq hmatch hrec0 env hco hnow0 hrecv hdec hseg rfl hrep hdisc hnc hnet_pair hloc_a.symm
      hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hchecks hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    have hb : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp).input m)) := by
      rw [hb_eq]
      exact below_of_dgArrival h proto dg haddr hnet hbytes rfl rfl hrem_a.symm hloc_a.symm
    obtain ⟨relS, atS, onS⟩ := TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out rel1b hR
      hRows hNb hDue hslot1b h4t0 hcs_eq hmatch hb hout
      (by change now1.val = max now1.val now1.val; rw [Nat.max_self]) rfl rfl rfl rfl rfl hrep'
      hadv' rfl rfl hcnt' hother' hat'
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws s1
      net bytes sy (dgCeBit dg) now1 now1 hdec hseg hign_seg hfind1 ⟨n1, hcount1, hi1, hread1⟩
      openRow hclk1 hle quiet htw harr ⟨hout.not_closed, hout.not_listen⟩
    let after : Tcp M Bf Rn Rw Ow := { s1 with
      clock := now1
      rows := rows_final
      reports_owed := final.reports.pending || (row.reports.pending || s1.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || s1.advice_owed }
    have hobs' : TcpObsEq mem after s' := by
      refine ⟨rfl, ?_, ?_⟩
      · rw [hcount, hcnt', ecount]
      · intro j
        by_cases hj : j = i
        · subst hj; rw [hrowF, hat']
        · rw [hotherF j hj, hother' j hj, hup.other j hj]
    let es : List (CallsEv Msg) := procEv (slotRecordId i row0) inc.pair
      (openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q samp) m :: rest
    have relA : TcpTopRel mem laws config key after (L ++ es) (h ++ [.below b]) :=
      tcpTopRel_of_obsEq hobs' relS
    refine ⟨.Done, after, harrive_of after htake, trivial, Or.inl ⟨[.clockTick t] ++ es, ?_, ?_, ?_,
      (fun h => by cases h), (fun _ h => by cases h)⟩⟩
    · exact (by simpa only [L, List.append_assoc] using relA :
        TcpTopRel mem laws config key after (l ++ ([.clockTick t] ++ es)) (h ++ [.below b]))
    · intro event member at' time
      rcases List.mem_append.mp member with inClock | inStep
      · exact atC event inClock at' time
      · rw [hL] at atS
        exact atS event inStep at' time
    · intro recover
      rw [hL] at onS
      simpa only [L, List.append_assoc] using onS (onC recover)

/-- **Top-level peer-`<FIN>` arrival over `TcpTopInvPlus`**: combines
`peerFin_arrival_quiet_plus` on the quiet branch with `onDue` on the due branch
(zero `challengeCountOk`, zero `unaIssCrossingOffers`). -/
theorem peerFin_arrival_plus {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (b : Bl) (relPlus : TcpTopInvPlus mem laws config key s l h)
    {i : Usize} {row : conn.Conn Bf Rn}
    (selected : TcpLayerTopCloseArrivalRoute.SelectedCloseArrival mem laws config key s l b i row true)
    (openRow : IsOpenDataState row.state)
    (goPlus : PeerFinGoPlusStep)
    (onDue : row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR →
      ArriveObl mem laws config key s l h now b) :
    ArriveObl mem laws config key s l h now b := by
  by_cases quiet : ¬ (row.timers.wake ≤ arrivalClock s now ∧ row.timers.wake < seq.FAR)
  · exact peerFin_arrival_quiet_plus now b relPlus selected openRow quiet goPlus
  · exact onDue (Classical.not_not.mp quiet)


#print axioms peerFin_go_acks_new
#print axioms peerFin_isDuplicateAck_false
#print axioms peerFin_dupAcks_update
#print axioms peerFin_una_ne_iss_of_not_finWait1
#print axioms peerFin_crossingAckCompatible
#print axioms peerFin_crossingAckCompatible_of_not_finWait1
#print axioms peerFin_go_host_fields_of_procRowOk
#print axioms receiveQueueOk_nil
#print axioms rxUrgentOffset_none_of_no_urg
#print axioms peerFin_no_urg_clauses
#print axioms peerFin_reports_clause_of_eq
#print axioms arrive_text_closeWait_fin
#print axioms peerFin_closeWait_dup_step
#print axioms peerFin_closeWait_dup_snd_sync
#print axioms peerFin_closeWait_dup_row_clauses
#print axioms peerFin_bare_in_order_step
#print axioms peerFin_bare_snd_sync
#print axioms peerFin_est_bare_state_sync
#print axioms peerFin_finWait2_bare_state_sync
#print axioms peerFin_est_bare_row_clauses
#print axioms peerFin_est_bare_adv_cong_sync_any
#print axioms peerFin_est_bare_same_ack_cong_sync
#print axioms peerFin_est_bare_adv_reno_reaction_ok
#print axioms peerFinGoPlusStep_of_inputsResidual
#print axioms peerFin_arrival_quiet_plus
#print axioms peerFin_arrival_plus


end TcpLayerTopCloseArrivePeerFinInputs
