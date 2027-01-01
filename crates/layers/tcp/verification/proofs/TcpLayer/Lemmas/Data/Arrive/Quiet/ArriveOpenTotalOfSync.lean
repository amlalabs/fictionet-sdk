import TcpLayer.Effect.Arrive.OpenTimerStep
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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Closing.LastAck.DecodeReceivedSegFacts
import TcpLayer.Lemmas.Close.Arrive.PeerFin.PeerFinGoStep
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Close.Arrive.Total
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaInnerTimerFrame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Core.ArriveNoteUrgentSpec
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Defs
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.OpenRttInputs
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.Take.ConnectionPortsOkSnocRx
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.Predicted.Fall
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Proc.Row
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Kept.OnTimeSnocHostRefused
import TcpLayer.Lemmas.Data.Ring.RingCopyIntoFreeSpec
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.Take.Predicted.Row.PredictedAckTail
import TcpLayer.Lemmas.Data.Take.Predicted.Row.TakeWindowReports
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Handshake.Host.Specs.CallOpenActiveRefusedListen
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Lemmas.Recoverable.Extend
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Data.General.Rx.PacedChallenge

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts runSack runSackLen CloseRun)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked arrivalClock_val)
open TcpLayerTopCloseArriveTotal (SyncState arrive_open_general_with_sync_total_spec)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopHandshakeSynRecvEndNextDefs (SlotWf slotWf_of_rowsInv)
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

/-! # Phase 2: quiet non-`<FIN>` arrivals on open data rows (`TcpLayerTopDataArriveQuiet`)

Discharges `dataQuietEst` (`Established`) and `dataQuietOther` (`FinWait1`,
`FinWait2`, `CloseWait`) — and assembles the arrivals of phase 2 from
`dataDue` — for Phase 2 transport arrivals (`FIN = false`) whose row timer is
not due at the effective arrival clock (`effNow base effective` / `effNow s now`):

1. **`arrive_open_total_of_sync` & `arrive_open_with_open_data_reduce_and_total`:**
   Proves totality of `arrive.Conn.arrive_open` across both header-predicted
   branches (`PredData` and `PredAck` on `Established`) and the general fallback,
   then unifies `arrive.Conn.arrive_open_with` (`sackUsed = true` and
   `sackUsed = false`) on any `IsOpenDataState` row into a single total
   `arrive_open_general_with` (`CloseRun`) execution via
   `TcpLayerTopDataGeneralPredictedStep.arrive_open_general_of_env` and
   `syn_acked_of_rows`.
2. **`DataQuietGoStep`, `DataQuietGoInputs`, & `dataQuietGoStep_of_inputs`:**
   Row-level `.Go` interface and producer for `IsOpenDataState` with `FIN = false`
   through `go_slice_reads_open` and `procOut_of_adv`, discharging historic ACK
   deadlines (`old_ack_deadlines`) and `crossingSynAck = false`
   (`crossingSynAck_false_of_synchronized`) internally.
3. **`dataQuiet_open_step`, `dataQuietEst_live`, `dataQuietOther_live`, &
   `dataArrive_of_due_and_go`:**
   Executes `TcpEffect.takeGeneral` across `<RST>` (`arrive_reset_step_rel`),
   non-process drops/challenges (`arrive_nonProcess_step_rel`), and `.Go`
   (`open_data_ack_always_go` + `arrive_process_step_rel_of_out`), eliminating
   `unaIssCrossingOffers` on `Established`, `FinWait2`, and `CloseWait` via
   `RowsInv.syn_una_iss_sync`.
-/

/-! ## Section 1: Small bitmask, clock, and monadic helpers -/

private theorem exists_bind_ok {α β : Type} {m : Result α}
    {k : α → Result (arrive.Reply × β)} {a : α}
    (hm : m = ok a) (hk : ∃ x, k a = ok (.None, x)) :
    ∃ x, (do let v ← m; k v) = ok (.None, x) := by
  rw [hm, bind_ok]
  exact hk

private theorem exists_ite {α : Type} {p : Prop} [Decidable p]
    {t e : Result (arrive.Reply × α)}
    (ht : p → ∃ x, t = ok (.None, x)) (he : ¬ p → ∃ x, e = ok (.None, x)) :
    ∃ x, (if p then t else e) = ok (.None, x) := by
  by_cases hp : p
  · rw [ite_eq_left hp]; exact ht hp
  · rw [ite_eq_right hp]; exact he hp

private theorem seq_wire_ok (x : U64) : ∃ w : U32, seq.wire x = ok w :=
  ⟨_, TcpEffect.wire_eq x⟩

/-- Convert `((f.val &&& arrive.FIN.val) != 0) = false` to the `U8` bitmask test. -/
theorem fin_bit_u8_false_of_nat (f : U8) (h : ((f.val &&& arrive.FIN.val) != 0) = false) :
    ((f &&& arrive.FIN) != 0#u8) = false := by
  simp only [bne_eq_false_iff_eq] at h ⊢
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and]
  exact h

/-- Convert the `U8` FIN bitmask `false` test to `TcpProtoSpec.Flags.ofNat`. -/
theorem flags_fin_false_of_u8 (f : U8) (h : ((f &&& arrive.FIN) != 0#u8) = false) :
    (TcpProtoSpec.Flags.ofNat f.val).fin = false := by
  have h1 := TcpLayerArrive.has_fin f
  rw [TcpLayerHas.has_eq, h] at h1
  exact (Result.ok_injective h1).symm

variable {M Bf Rn Rw Ow : Type}

/-- `arrivalClock` and `effNow` compute the same `U64` timestamp. -/
theorem arrivalClock_eq_effNow (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    arrivalClock s now = effNow s now := by
  apply UScalar.eq_of_val_eq
  rw [arrivalClock_val, effNow_val]

/-- `effNow base effective = effNow s now` along both branches of the Phase 2 route. -/
theorem effNow_route_eq (mem : memory.Memory M Bf Rn Rw Ow)
    (s base : Tcp M Bf Rn Rw Ow) (now effective : U64) (ce : Bool)
    (hroute : if ce then base = s ∧ effective = now
      else TcpObsEq mem base (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) ∧
        effective = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock)) :
    effNow base effective = effNow s now := by
  cases ce with
  | true =>
    simp only [↓reduceIte] at hroute
    rw [hroute.1, hroute.2]
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hroute
    have hclk : base.clock = if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock := by
      have h0 := congrArg (·.clock) hroute.1.1
      by_cases hgt : TcpLayerStepClock.clockAt now > s.clock <;> simp [hgt] at h0 ⊢ <;> exact h0
    apply UScalar.eq_of_val_eq
    rw [effNow_val, effNow_val, hclk, hroute.2]
    by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
    · have hlt : s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
      have := TcpLayerStepClock.clockAt_val now
      have := TcpLayerStepClock.callTime_clockAt now
      simp only [hgt, ↓reduceIte]
      omega
    · have hnlt : ¬ s.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
      have := TcpLayerStepClock.clockAt_val now
      have := TcpLayerStepClock.callTime_le s.clock
      simp only [hgt, ↓reduceIte]
      omega

/-- On `Established`, `FinWait2`, and `CloseWait`, `RowsInv.syn_una_iss_sync`
forces `SND.UNA ≠ ISS`. -/
theorem una_ne_iss_of_not_finWait1
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hslot : SlotSome mem s i row)
    (hopen : IsOpenDataState row.state) (hnfw1 : row.state ≠ .FinWait1) :
    row.send.una ≠ row.send.iss := by
  intro heq
  have hft := open_data_has_four_tuple hopen
  have h := (hRows.syn_una_iss_sync i row hslot hft).2 heq
  cases hst : row.state <;> simp [IsOpenDataState, hst] at hopen hnfw1 h

/-! ## Section 2: `arrive.Conn.arrive_open` & `arrive_open_with` totality + general reduction -/

/-- Complete totality of `arrive.Conn.arrive_open` on any synchronized row
(covering `PredData`, `PredAck`, and the `arrive_open_general` fallback). -/
theorem arrive_open_total_of_sync {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (state : SyncState c.state) (wf : SlotWf deviceMtu laws config last l nm c)
    (sound : ColdMaskSound c)
    (fit : seg.at.val + seg.text.val ≤ bytes.length) (text : seg.text.val ≤ 65535) :
    ∃ next, arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c seg bytes = ok (.None, next) := by
  let iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst
  let iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst
  let eR := mem.coreconvertAsRefSelf_RunsSliceRunInst
  let eM := mem.coreconvertAsMutSelf_RunsSliceRunInst
  have hgen : ∃ next, arrive.Conn.arrive_open_general iR iM eR eM c seg bytes = ok (.None, next) := by
    rw [TcpEffect.arrive_open_general_eq]
    exact arrive_open_general_with_sync_total_spec c seg bytes _ _ _ state wf sound fit text
  have slots := wf
  unfold SlotWf at slots
  have sackBoard := slots.sack_board
  have connected := slots.connected
  obtain ⟨issFloor, issUna, unaNext, nextMax, maxLimit, _, _, _, shift, _, irsFloor, irsNext,
    _, _, _, edgeLimit, rttValid, rttBounded, _, _, _, _, _, _, _, congWf, _⟩ :=
      connected state.connected
  have unaMax : c.send.una.val ≤ c.send.max.val := unaNext.trans nextMax
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have recvLimit : c.recv.next.val < seq.LIMIT.val := by omega
  have unaLimit : c.send.una.val < seq.LIMIT.val := by omega
  have hpow : 4294967296 ≤ 2 ^ UScalarTy.Usize.numBits := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  unfold arrive.Conn.arrive_open
  have hst_m : (match c.incarnation.state with
      | .Closed => ok (conn.State.Closed, false)
      | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false)
      | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true)
      | .FinWait1 => ok (conn.State.FinWait1, false)
      | .FinWait2 => ok (conn.State.FinWait2, false)
      | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false)
      | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false) : Result (conn.State × Bool)) =
      ok (c.incarnation.state, decide (c.incarnation.state = .Established)) := by
    cases c.incarnation.state <;> rfl
  refine exists_bind_ok hst_m ?_
  dsimp only [uncurry]
  simp only [lift, bind_ok]
  obtain ⟨i7, hi7⟩ := seq_wire_ok c.incarnation.recv.next
  refine exists_bind_ok hi7 ?_
  have hfin_m : (match c.incarnation.send.fin with
      | .None => ok (conn.Fin.None, true)
      | .Queued => ok (conn.Fin.Queued, false)
      | .Sent _ => ok (c.incarnation.send.fin, false) : Result (conn.Fin × Bool)) =
      ok (c.incarnation.send.fin,
        match c.incarnation.send.fin with | .None => true | _ => false) := by
    cases c.incarnation.send.fin <;> rfl
  refine exists_bind_ok hfin_m ?_
  dsimp only [uncurry]
  have hidle_m : (match c.incarnation.idle with
      | .Off => ok (conn.Idle.Off, true)
      | .On => ok (conn.Idle.On, false) : Result (conn.Idle × Bool)) =
      ok (c.incarnation.idle,
        match c.incarnation.idle with | .Off => true | .On => false) := by
    cases c.incarnation.idle <;> rfl
  refine exists_bind_ok hidle_m ?_
  dsimp only [uncurry]
  have hstamps_m : (match c.incarnation.agreed.stamps with
      | .Off => ok (conn.Stamps.Off, false)
      | .On => ok (conn.Stamps.On, true) : Result (conn.Stamps × Bool)) =
      ok (c.incarnation.agreed.stamps,
        match c.incarnation.agreed.stamps with | .On => true | .Off => false) := by
    cases c.incarnation.agreed.stamps <;> rfl
  refine exists_bind_ok hstamps_m ?_
  dsimp only [uncurry]
  rw [TcpLayerTopDataGeneralPredictedFall.head_eta c]
  refine exists_bind_ok (TcpLayerArrive.paws_rejects_fields_eq iR iM eR eM c seg.flags seg.stamps) ?_
  refine exists_ite (fun hpred => ?_) (fun _ => hgen)
  have hc_fin : c.send.fin = .None := by
    cases hf : c.incarnation.send.fin with
    | None => rfl
    | Queued => simp [hf] at hpred
    | Sent _ => simp [hf] at hpred
  have established : c.state = .Established := by
    by_contra other
    simp [show c.incarnation.state ≠ .Established from other] at hpred
  have recvRing := slots.recv_wf
  have sendRing := slots.send_wf
  refine exists_ite (fun _ => ?_) (fun _ => ?_)
  · -- Predicted data branch (`seg.text > 0#usize`)
    obtain ⟨i9, hi9⟩ := seq_wire_ok c.incarnation.send.una
    refine exists_bind_ok hi9 ?_
    obtain ⟨i10, hi10, -⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c
    refine exists_bind_ok hi10 ?_
    obtain ⟨i11, hi11, -⟩ := TcpLayerTopDataUser.conn_room_spec eR eM c recvRing.sized
    refine exists_bind_ok hi11 ?_
    refine exists_ite (fun _ => ?_) (fun _ => hgen)
    obtain ⟨offered, hoff, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift shift
    refine exists_bind_ok hoff ?_
    refine exists_bind_ok (TcpLayerTopDataTakePredictedRow.ite_ok _ _) ?_
    set mw := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
    let c_uw : conn.Conn B E :=
      { c with
        incarnation.has_rx_ack_window := true
        incarnation.last_rx_ack_window := seg.window
        incarnation.send := { c.incarnation.send with max_window := mw }
        recovery_exit := none }
    obtain ⟨self1, hself1, hself1_eq, -⟩ :=
      TcpLayerTopDataArriveCore.arrive_update_window_spec iR iM eR eM c_uw
        c.incarnation.recv.next c.incarnation.send.una seg.window shift
    refine exists_bind_ok hself1 ?_
    refine exists_bind_ok (TcpLayerTopDataTakePredictedRow.ts_block self1 seg.stamps).1 ?_
    dsimp only [uncurry]
    refine exists_bind_ok (TcpLayerTopDataTakePredictedRow.ts_block self1 seg.stamps).2 ?_
    dsimp only [uncurry]
    have hblen : bytes.length ≤ UScalar.max .Usize := by
      have hb := bytes.len.hBounds
      rw [UScalar.max_def]
      simp only [Slice.len_val, Slice.length] at hb ⊢
      omega
    obtain ⟨i15, hi15, hi15v⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := seg.at) (y := seg.text) (by omega))
    refine exists_bind_ok hi15 ?_
    obtain ⟨s3, hs3, -, hs3_len0⟩ := TcpLayerAcceptable.ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := seg.at, «end» := i15 } bytes
        (by change seg.at.val ≤ i15.val; omega)
        (by change i15.val ≤ bytes.length; omega))
    refine exists_bind_ok hs3 ?_
    have hself1_buf : self1.recv_buffer = c.recv_buffer := by rw [hself1_eq]
    obtain ⟨taken, r1, hwr, -, -, htkv, -⟩ :=
      TcpLayerTopDataRing.ring_write_spec (bufLaw laws) self1.recv_buffer s3
        (by rw [hself1_buf]; exact recvRing)
    refine exists_bind_ok hwr ?_
    dsimp only [uncurry]
    have hs3_len : s3.length = seg.text.val := by
      change s3.length = i15.val - seg.at.val at hs3_len0
      omega
    have htk_le : taken.val ≤ 65535 := by omega
    have hcast_tk : (UScalar.cast .U64 taken).val = taken.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by dsimp only [UScalarTy.numBits]; omega)
    have hself1_recv : self1.incarnation.recv = c.incarnation.recv := by rw [hself1_eq]
    have hrecv_lim : c.incarnation.recv.next.val < 4611686018427387904 := by
      show c.recv.next.val < _
      omega
    obtain ⟨i17, hi17, -⟩ := TcpLayerAcceptable.ok_of_spec
      (UScalar.add_spec (x := self1.incarnation.recv.next) (y := UScalar.cast .U64 taken) (by
        rw [hself1_recv, hcast_tk, UScalar.max_def]
        dsimp only [UScalarTy.numBits]
        omega))
    refine exists_bind_ok hi17 ?_
    let self1_ts : conn.Conn B E :=
      { self1 with
        changed := true
        recv_buffer := r1
        incarnation.ts_recent := (TcpLayerTopDataGeneralPredictedSpec.tsAfter self1 seg.stamps).ts_recent
        incarnation.recv := { self1.incarnation.recv with next := i17 }
        incarnation.recv_cold := (TcpLayerTopDataGeneralPredictedSpec.tsAfter self1 seg.stamps).recv_cold }
    obtain ⟨self2, hself2, hself2_eq, -⟩ :=
      TcpLayerTopDataArriveCore.arrive_text_taken_spec iR iM eR eM self1_ts
    refine exists_bind_ok hself2 ?_
    have hself2_ns : self2.incarnation.state ≠ .SynReceived := by
      rw [hself2_eq]
      show self1.incarnation.state ≠ .SynReceived
      rw [hself1_eq]
      show c.incarnation.state ≠ .SynReceived
      exact state.not_syn
    refine exists_ite (fun _ => ?_) (fun _ => ?_)
    · obtain ⟨_, hres, -⟩ :=
        TcpLayerTopCloseArriveSyncSpec.reset_sync_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
          self2 hself2_ns rfl
      exact exists_bind_ok hres ⟨_, rfl⟩
    · obtain ⟨i18, hi18, -⟩ :=
        TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
          self2
      refine exists_bind_ok hi18 ?_
      cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
        simp only [bind_ok, uncurry_apply_pair] <;>
        exact exists_ite (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)
  · -- Predicted pure-ACK branch (`¬ seg.text > 0#usize`)
    have unaLimit_inc : c.incarnation.send.una.val < seq.LIMIT.val := unaLimit
    obtain ⟨ack, hack, -⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec c.incarnation.send.una seg.ack (by omega))
    refine exists_bind_ok hack ?_
    refine exists_ite (fun hack_range => ?_) (fun _ => hgen)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hack_range
    have hltv : c.send.una.val < ack.val := hack_range.1
    have hlev : ack.val ≤ c.send.max.val := hack_range.2
    obtain ⟨offered, hoff, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift shift
    refine exists_bind_ok hoff ?_
    refine exists_bind_ok (TcpLayerTopDataTakePredictedRow.ite_ok _ _) ?_
    set mw := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
    let c_au : conn.Conn B E :=
      { c with
        incarnation.has_rx_ack_window := true
        incarnation.last_rx_ack_window := seg.window
        incarnation.send := { c.incarnation.send with max_window := mw } }
    obtain ⟨self1, hself1_inner, _⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec iR iM eR eM
        (bufLaw laws) (runsLaw laws) { c_au with recovery_exit := none } ack seg.stamps false
        sound sendRing slots.flight.bounds sackBoard issFloor
        (Nat.lt_of_le_of_lt (issUna.trans unaMax) maxLimit)
        issUna hltv hlev (Nat.le_of_lt maxLimit)
        congWf rttValid rttBounded
        (by
          change min ack.val (match c.send.fin with
            | .None | .Queued => seq.FAR.val | .Sent position => position.val) -
              max c.send.una.val (c.send.iss.val + 1) < 2 ^ UScalarTy.Usize.numBits
          rw [hc_fin]
          have cap : min ack.val seq.FAR.val ≤ c.send.max.val := (Nat.min_le_left _ _).trans hlev
          have base := Nat.le_max_left c.send.una.val (c.send.iss.val + 1)
          omega)
    have hself1 : arrive.Conn.advance_una iR iM eR eM c_au ack seg.stamps = ok self1 := by
      rw [TcpLayerTopDataGeneralPredictedSpec.advance_una_eq]
      exact hself1_inner
    obtain ⟨-, -, -, hself1_st, -, -, -⟩ :=
      TcpLayerTopDataGeneralPredictedRxw.advance_una_keeps iR iM eR eM c_au self1 ack seg.stamps hself1
    refine exists_bind_ok hself1 ?_
    obtain ⟨c1_w, hc1_w, -⟩ :=
      TcpLayerTopDataArriveCore.arrive_record_window_spec iR iM eR eM
        self1 self1.incarnation.recv.next ack offered
    have htw_cases :=
      TcpLayerTopCloseArriveAckSpec.take_window_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        self1 c1_w self1.incarnation.recv.next c.incarnation.send.una ack offered
        (Nat.le_of_lt hltv) hc1_w
    obtain ⟨self2, hself2⟩ : ∃ self2,
        arrive.Conn.take_window iR iM eR eM self1 self1.incarnation.recv.next
          c.incarnation.send.una ack offered = ok self2 := by
      by_cases hwl : c1_w.incarnation.send.wl1 = self1.incarnation.recv.next ∧
          c1_w.incarnation.send.wl2 = ack
      · exact ⟨_, htw_cases.1 hwl⟩
      · obtain ⟨w, -, hwnz, hwz⟩ := htw_cases.2 hwl
        by_cases hw0 : w.val = 0
        · obtain ⟨d, hzwp, -⟩ :=
            TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
              { c1_w with incarnation.send := { c1_w.incarnation.send with window := w } }
          exact ⟨_, hwz hw0 _ hzwp⟩
        · exact ⟨_, hwnz hw0⟩
    obtain ⟨hself2_st0, -⟩ :=
      TcpLayerTopDataGeneralPredictedWindow.take_window_frame iR iM eR eM
        self1 self2 self1.incarnation.recv.next c.incarnation.send.una ack offered hself2
    refine exists_bind_ok hself2 ?_
    refine exists_bind_ok (TcpLayerTopDataTakePredictedRow.ts_block self2 seg.stamps).1 ?_
    dsimp only [uncurry]
    refine exists_bind_ok (TcpLayerTopDataTakePredictedRow.ts_block self2 seg.stamps).2 ?_
    dsimp only [uncurry]
    let self2_ts : conn.Conn B E :=
      { self2 with
        incarnation.ts_recent := (TcpLayerTopDataGeneralPredictedSpec.tsAfter self2 seg.stamps).ts_recent
        incarnation.recv_cold := (TcpLayerTopDataGeneralPredictedSpec.tsAfter self2 seg.stamps).recv_cold }
    have hself2_ns : self2_ts.incarnation.state ≠ .SynReceived := by
      show self2.state ≠ .SynReceived
      rw [hself2_st0, hself1_st]
      exact state.not_syn
    refine exists_ite (fun _ => ?_) (fun _ => ?_)
    · obtain ⟨_, hres, -⟩ :=
        TcpLayerTopCloseArriveSyncSpec.reset_sync_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
          self2_ts hself2_ns rfl
      exact exists_bind_ok hres ⟨_, rfl⟩
    · obtain ⟨i12, hi12, -⟩ :=
        TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM) self2_ts
      refine exists_bind_ok hi12 ?_
      cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
        simp only [bind_ok, uncurry_apply_pair] <;>
        exact exists_ite (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)

/-! ## Section 3: Processed-row `.Go` interface (`DataQuietGoStep` & `DataQuietGoInputs`) -/

/-- Row-level `.Go` step on an `IsOpenDataState` row for a non-`<FIN>` segment
(`arv.segment.header.flags.fin = false`). -/
def DataQuietGoStep (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (ce = true → arv.ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    ∃ ceHon q samp rest inc' urg,
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key cookieKey deviceMtu s' cs l
        ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

section GoProducer

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest go_slice_reads_open procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- Factored Phase 2 `.Go` inputs for `DataQuietGoStep` (`FIN = false`),
supporting out-of-order receive queues `q` and urgent reports `optUrg` across
all four open data states (`old_ack_deadlines` and `crossingSynAck = false`
are already discharged internally). -/
def DataQuietGoInputs (cookieKey : Option TcpCookieKey) (deviceMtu : Aeneas.Std.U32) : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs0 : ReceiveState}
    {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
    {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool},
    TcpTopRel mem laws config key cookieKey deviceMtu s l h →
    HostReads (tcpNamedConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey) →
    RowsInv mem laws config key cookieKey deviceMtu s cs l → NotBeforeInv deviceMtu mem laws s cs l → DueInv deviceMtu mem laws s cs l →
    SlotSome mem s at_ c →
    IsOpenDataState c.state →
    cs (slotRecordId at_ c) = init ++ [inc] →
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc →
    TcpLayerTopDataGeneralClassify.OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    Received net bts (.accept arv.segment) →
    fictionet_proto_tcp.segment.decode_received netR bytes = ok (.Ok decoded) →
    arrive.seg_of decoded (Slice.len bytes) = ok sg →
    bts = tcpOcts bytes.val →
    TcpSegmentRfc.Rep decoded.options arv.segment.options →
    (discardsSyn arv || (arv.segment.header.flags.syn && net.localGroup)) = false →
    (ce = true → arv.ce = true) →
    network inc.pair = some net →
    m.localAddress = inc.pair.localSocket.address →
    arv.segment.header.dstPort = inc.pair.localSocket.port →
    arv.segment.header.srcPort = inc.pair.remoteSocket.port →
    (arv.returnRoute.isSome → m.ipOptions.any ipOptionUnderstood) →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .rejectSendAck →
    TcpLayerTopDataGeneralRx.rxVerd c arv.segment ≠ .dropMissingTs →
    arv.segment.header.flags.rst = false → arv.segment.header.flags.syn = false →
    arv.segment.header.flags.ack = true → arv.segment.header.flags.fin = false →
    Lookup.discardsIngress arv = false →
    (∀ ceHon q samp, ActionOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
    s'.clock.val = (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now →
    s'.owed = s.owed → s'.owed_start = s.owed_start → s'.owed_len = s.owed_len →
    s'.key = s.key → s'.turn = s.turn →
    s'.reports_owed = (s.reports_owed || c.reports.pending || c'.reports.pending) →
    s'.advice_owed = s.advice_owed →
    s'.deferred_mask = s.deferred_mask → s'.deferred_at = s.deferred_at →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows →
    (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j =
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows j) →
    mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some (TcpEffect.waitedRow c')) →
    ∃ (q : List UInt32) (samp : Option UInt32) (optRtt optUrg : Option Nat)
      (optCong : Option CongestionVars) (emitCwndRed : Bool) (rs : List (Entry Msg)),
      let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
      let es : List (Entry Msg) := burstEs x.t optRtt optUrg optCong emitCwndRed ++ rs
      let rest : List (CallsEv Msg) :=
        advRest (slotRecordId at_ c) x.t optRtt optUrg optCong emitCwndRed rs
      let inc' := procInc inc (Entry.received x m :: es)
      let l' := l ++ procEv (slotRecordId at_ c) inc.pair x m :: rest
      (∀ ack tv, seq.lift_seq c.send.una sg.ack = ok ack →
        conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
        optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf (runsLaw laws) c sg.stamps ack tv) ∧
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key).tsValue net
            arv.segment.header.dstPort arv.segment.header.srcPort c.now.val - v.2) ∧
      (c.send.una = c.send.iss →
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
      AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log)
        x m optRtt optUrg optCong emitCwndRed (inc.own.any Ev.isRebuilt) ∧
      (∀ e ∈ rs, Reaction e ∧ e.time = c.now.val) ∧
      ReactionStep deviceMtu (config.receive_bytes (slotRecordId at_ c)) key net inc.agreed inc.start.isReopened
        (entries inc.log ++ Entry.received x m :: burstEs c.now.val optRtt optUrg optCong emitCwndRed)
        rs ∧
      c'.generation = c.generation ∧ c'.ends = c.ends ∧
      c'.state ≠ .Closed ∧ c'.state ≠ .Listen ∧ c'.now = c.now ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      c'.retrans.negative_advice_owed = c.retrans.negative_advice_owed ∧
      (optUrg = none →
        c'.reports.pending = c.reports.pending ∧ rowPendingReports c' = rowPendingReports c) ∧
      (∀ n, optUrg = some n → UrgentSet c.reports c'.reports n) ∧
      TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws (config.places (slotRecordId at_ c)) (TcpLayerTopStart.placesOf laws c) key cookieKey deviceMtu s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)

/-- Build `DataQuietGoStep` from `DataQuietGoInputs` via `old_ack_deadlines`,
`go_slice_reads_open`, and `procOut_of_adv`. -/
theorem dataQuietGoStep_of_inputs (inputs : (DataQuietGoInputs cookieKey deviceMtu)) : (DataQuietGoStep cookieKey deviceMtu) := by
  intro M Bf Rn Rw Ow mem laws config key s s' cs l h now at_ c c2 c' init inc rs0 net bts arv m sg
    bytes netR decoded sack sack_len ce
    hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc hce
    hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk howed hstart hlen
    hkey hturn hrepo hadvo hdm hda hcnt hother hat
  obtain ⟨q, samp, optRtt, optUrg, optCong, emitCwndRed, rs, hlink, hrq, hsamp, hsettled,
    hurg_ok, hurg_new, hreact, hrs, hstep, gen, ends, hnc', hnl', clk, defbit, adv, hnone, hsome, hok, est, hloss⟩ :=
    inputs hrel hR hRows hNB hDue hslot hst hcs_nm hmatch0 env hnow hrecv hdec hsg hbts hrep hdisc
      hce hnet hloc hdst hsrc hret hv1 hv2 hrst hsyn hack hfin hingress hact hgo hrun hclk
      howed hstart hlen hkey hturn hrepo hadvo hdm hda hcnt hother hat
  have hft : HasFourTuple c.state := open_data_has_four_tuple hst
  have hcl : c.state ≠ .Closed := (open_data_state_ne hst).1
  have hnss : c.state ≠ .SynSent := (open_data_state_ne hst).2.2.2.2
  have hfresh := TcpLayerTopDataGeneralGoAckInputs.old_ack_deadlines (now := now)
    hrel hR hRows hslot hcl hcs_nm hmatch0
  have hmem : inc ∈ cs (slotRecordId at_ c) := by
    rw [hcs_nm]; exact List.mem_append_right _ (List.mem_singleton_self _)
  let x := TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process (arv.ce && ecnOn c) q samp
  have hrecvx : RecvOk net (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go (config.receive_bytes (slotRecordId at_ c)) key net env c.now.val bts arv
      hrecv rfl hdisc hv2 hrst hsyn hack arv.ce (fun h0 => h0) (fun h0 _ _ => h0)
      (fun h0 => (hmatch0.ecn_sync hft).2.2.1 h0 env.peer_syn) q samp (hact _ _ _) hrq hsamp
  have hla : lastAck inc.agreed inc.proto = true → ourFinAcked inc.agreed inc.proto = false := by
    intro hla_true
    have h0 := (hmatch0.state_sync hft).2.2.1
    cases hstEq : c.state with
    | Established | FinWait1 | FinWait2 | CloseWait =>
      rw [hstEq] at h0; rw [hla_true] at h0; cases h0
    | _ => simp [IsOpenDataState, hstEq] at hst
  have hset : crossingSyns inc.proto = true → crossingOptionsSettled inc.proto = true := by
    rcases Nat.lt_or_ge c.send.iss.val c.send.una.val with hiu | hge
    · have hsynA : (sndState inc.agreed inc.proto).synAcked = true := by
        have hss := hmatch0.snd_sync hft (by have := env.una_le_max; omega)
        rw [hss.2.2.2.1]; exact decide_eq_true hiu
      have hestL : established inc.agreed inc.proto = true := by
        unfold established; rw [env.peer_syn, hsynA]; rfl
      exact (hmatch0.agreed_sync hft hnss).2.2.2.2.2 hestL
    · exact hsettled (UScalar.eq_of_val_eq (by have := env.iss_le_una; omega))
  have htimeH : ∀ ev ∈ toHostLog l, ∀ te, ev.time = some te → te ≤ x.t := by
    intro ev hev te hte
    have h1 := hrel.clock_inv.host_time_le ev hev te hte
    have h2 : s.clock.val ≤ (tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now := by
      rw [hrel.clock_inv.clock_eq]; exact TcpLayerTopDataKept.latest_le_clock l now
    show te ≤ c.now.val
    rw [hnow]; omega
  have hchallenge : ChallengeArrivalOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) tcpEndpointConfig
      inc.agreed (entries inc.log) x :=
    TcpLayerPacedLog.challenge_process env.invalid_ack_sync env.clock_far rfl _ _
  have hdispatch : Lookup.Dispatch (held cs (toHostLog l)) inc.pair arv (.tcb inc.pair) :=
    ⟨hingress, rfl, (TcpLayerTopHandshakeArriveDispatch.mem_held_tcbs_iff hR hRows inc.pair).mpr
      ⟨at_, c, hslot, hft, hmatch0.pair_eq hft⟩⟩
  obtain ⟨hreads, -⟩ := go_slice_reads_open config.receive_bytes key cookieKey deviceMtu net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hRows.handOffs_complete hcs_nm env hmatch0 hset hla
    hnet hrecvx rfl hsyn hchallenge hurg_ok hurg_new
    (connectionPortsOk_snoc_rx hR hmatch0.in_names hmem ⟨hdst, hsrc⟩) htimeH
    (hloc.trans (TcpLayerTopRecoverable.network_localAddress hnet).symm) hret ⟨hdst, hsrc, hloc⟩
    hdispatch hreact hrs hstep
  obtain ⟨ack, hlift, -, -⟩ :=
    TcpLayerTopDataArriveQuietInputs.open_go_ack_lift (mem := mem) (laws := laws) env hgo
  obtain ⟨tv, htv, -⟩ := TcpLayerTopCloseSpec.tx_tsval_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c
  obtain ⟨hseg, _, _, _⟩ := TcpLayerTopDataGeneralGo.segRel_of_take hdec hsg
    (by rw [← hbts]; exact hrecv) hrep
  have hsg_rst : (Flags.ofNat sg.flags.val).rst = false := by rw [← hseg.flags]; exact hrst
  have hsg_syn : (Flags.ofNat sg.flags.val).syn = false := by rw [← hseg.flags]; exact hsyn
  have hsg_ack : (Flags.ofNat sg.flags.val).ack = true := by rw [← hseg.flags]; exact hack
  have hpass :=
    TcpLayerTopDataArriveQuietResidual.open_go_checksPass (config := config.places (slotRecordId at_ c))
      (key := key) env c.now.val (arv.ce && ecnOn c) q samp hseg hv1 hv2 hrst hsyn hack (hact _ _ _)
  obtain ⟨-, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
    env hst hsg_rst hpass hsg_syn hsg_ack hgo hrun hnc'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (s_una ack hlift) (hlink ack tv hlift htv)
  exact ⟨arv.ce && ecnOn c, q, samp, _, _, optUrg,
    procOut_of_adv (taken := by rfl) (step := TcpEffect.arrive_open_general_with_timer hrun env.syn_una (hRows.slot_wf at_ c hslot).sack_board) (hloss := hloss) (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov)) (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl (.of_no_syn hsyn) hfresh hrs
      hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok est⟩

end GoProducer

#print axioms fin_bit_u8_false_of_nat
#print axioms flags_fin_false_of_u8
#print axioms arrivalClock_eq_effNow
#print axioms effNow_route_eq
#print axioms una_ne_iss_of_not_finWait1
#print axioms arrive_open_total_of_sync
#print axioms dataQuietGoStep_of_inputs
end TcpLayerTopDataArriveQuiet
