import TcpLayer.Lemmas.OpenGo.Settle
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Top.Phases
import TcpLayer.Lemmas.Close.Arrive.PeerFin
import TcpLayer.Lemmas.Data.General.Predicted.Step
import TcpLayer.Lemmas.Data.Take.Fast.Row
import TcpLayer.Lemmas.Data.PhaseSelect
import TcpLayer.Lemmas.Data.General.Go.Ack.Inputs
/-! # Phase 2: quiet non-`<FIN>` arrivals on open data rows (`TcpLayerTopDataArriveQuiet`)

Discharges `dataQuietEst` (`Established`) and `dataQuietOther` (`FinWait1`,
`FinWait2`, `CloseWait`) — and assembles `TcpLayerTopPhases.DataArrive` from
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
   Executes `Tcp.take_general` across `<RST>` (`arrive_reset_step_rel`),
   non-process drops/challenges (`arrive_nonProcess_step_rel`), and `.Go`
   (`open_data_ack_always_go` + `arrive_process_step_rel_of_out`), eliminating
   `unaIssCrossingOffers` on `Established`, `FinWait2`, and `CloseWait` via
   `RowsInv.syn_una_iss_sync`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopPhases
open TcpLayerTopCloseArriveCommon TcpLayerTopCloseArriveUntaken
open TcpLayerTopCloseArriveClosingLastAck (arrivalClock sackUsed)
open TcpLayerTopCloseArriveClosingGo
  (below_of_dgArrival takeSeg_facts runSack runSackLen CloseRun)
open TcpLayerTopCloseArrivePeerFin
  (open_data_state_ne open_data_has_four_tuple open_data_sync_state
   open_data_open_with_state open_data_rowPhase open_data_ack_always_go
   take_general_open_ticked take_general_open_ticked_closed arrivalClock_val)
open TcpLayerTopCloseArriveTotal (SyncState arrive_open_general_with_sync_total_spec)
open TcpLayerTopDataGeneralProcEvs (procEv)
open TcpLayerTopDataGeneralDefs
open TcpLayerTopHandshakeSynRecvEndNextDefs (SlotWf slotWf_of_rowsInv)
open TcpLayerStepClock (effNow effNow_val)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveQuiet

private local instance : DecidableEq conn.State := fun a b => by
  cases a <;> cases b <;> first | exact isTrue rfl | exact isFalse (fun h => by cases h)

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

private theorem seq_wire_ok (x : U64) : ∃ w : U32, seq.wire x = ok w := by
  unfold seq.wire
  simp [lift]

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
  rw [TcpLayerTopCloseArriveSpec.arrive_has_spec, h] at h1
  exact (Result.ok_injective h1).symm

/-- `arrivalClock` and `effNow` compute the same `U64` timestamp. -/
theorem arrivalClock_eq_effNow {M Bf Rn Rw Ow : Type} (s : Tcp M Bf Rn Rw Ow) (now : U64) :
    arrivalClock s now = effNow s now := by
  apply UScalar.eq_of_val_eq
  rw [arrivalClock_val, effNow_val]

/-- `effNow base effective = effNow s now` along both branches of the Phase 2 route. -/
theorem effNow_route_eq {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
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

/-- Open data states matching `openEnv_of_slot`'s 6-state disjunction. -/
private theorem open_data_state6 {st : conn.State} (h : IsOpenDataState st) :
    st = .Established ∨ st = .FinWait1 ∨ st = .FinWait2 ∨
      st = .CloseWait ∨ st = .Closing ∨ st = .LastAck := by
  cases st with
  | Established => exact Or.inl rfl
  | FinWait1 => exact Or.inr (Or.inl rfl)
  | FinWait2 => exact Or.inr (Or.inr (Or.inl rfl))
  | CloseWait => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | _ => simp [IsOpenDataState] at h

/-- On `Established`, `FinWait2`, and `CloseWait`, `RowsInv.syn_una_iss_sync`
forces `SND.UNA ≠ ISS`. -/
theorem una_ne_iss_of_not_finWait1 {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {i : Usize} {row : conn.Conn Bf Rn}
    (hRows : RowsInv mem laws config key s cs l) (hslot : SlotSome mem s i row)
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
    {config : memory.Config} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (state : SyncState c.state) (wf : SlotWf laws config last l nm c)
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
    unfold arrive.Conn.arrive_open_general
    exact arrive_open_general_with_sync_total_spec c seg bytes _ _ _ state wf sound fit text
  have slots := wf
  unfold SlotWf at slots
  have recvRing := slots.recv_ring
  have sendRing := slots.send_ring
  have sackBoard := slots.sack_board
  have connected := slots.connected
  obtain ⟨issFloor, issUna, unaNext, nextMax, maxLimit, _, _, _, shift, _, irsFloor, irsNext,
    _, _, _, edgeLimit, rttValid, rttBounded, _, _, _, _, _, _, _, congWf, _⟩ :=
      connected state.connected
  have unaMax : c.send.una.val ≤ c.send.max.val := unaNext.trans nextMax
  have hlimv : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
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
  refine exists_ite (fun _ => ?_) (fun _ => ?_)
  · -- Predicted data branch (`seg.text > 0#usize`)
    obtain ⟨i9, hi9⟩ := seq_wire_ok c.incarnation.send.una
    refine exists_bind_ok hi9 ?_
    obtain ⟨i10, hi10, -⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c
    refine exists_bind_ok hi10 ?_
    obtain ⟨i11, hi11, -⟩ := TcpLayerTopDataUser.conn_room_spec eR eM (bufLaw laws) c recvRing
    refine exists_bind_ok hi11 ?_
    refine exists_ite (fun _ => ?_) (fun _ => hgen)
    obtain ⟨offered, hoff, -⟩ :=
      TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift shift
    refine exists_bind_ok hoff ?_
    refine exists_bind_ok (TcpLayerTopDataTakeFastRow.ite_ok _ _) ?_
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
    refine exists_bind_ok (TcpLayerTopDataTakeFastRow.ts_block self1 seg.stamps).1 ?_
    dsimp only [uncurry]
    refine exists_bind_ok (TcpLayerTopDataTakeFastRow.ts_block self1 seg.stamps).2 ?_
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
          self2 hself2_ns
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
    refine exists_bind_ok (TcpLayerTopDataTakeFastRow.ite_ok _ _) ?_
    set mw := if offered > c.incarnation.send.max_window then offered else c.incarnation.send.max_window
    let c_au : conn.Conn B E :=
      { c with
        incarnation.has_rx_ack_window := true
        incarnation.last_rx_ack_window := seg.window
        incarnation.send := { c.incarnation.send with max_window := mw } }
    obtain ⟨self1, hself1_inner, _⟩ :=
      TcpLayerTopCloseArriveUnaSpec.advance_una_inner_total_spec iR iM eR eM
        (bufLaw laws) (runsLaw laws) { c_au with recovery_exit := none } ack seg.stamps false
        sound sendRing sackBoard issFloor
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
      TcpLayerTopDataArriveCore.arrive_update_window_scaled_spec iR iM eR eM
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
      · exact ⟨c1_w, htw_cases.1 hwl⟩
      · obtain ⟨w, -, hwnz, hwz⟩ := htw_cases.2 hwl
        by_cases hw0 : w.val = 0
        · obtain ⟨d, hzwp, -⟩ :=
            TcpLayerTopCloseArriveSyncSpec.zwp_acked_frame_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
              { c1_w with incarnation.send := { c1_w.incarnation.send with window := w } }
          exact ⟨d, (hwz hw0).trans hzwp⟩
        · exact ⟨_, hwnz hw0⟩
    obtain ⟨hself2_st0, -⟩ :=
      TcpLayerTopDataGeneralPredictedWindow.take_window_frame iR iM eR eM
        self1 self2 self1.incarnation.recv.next c.incarnation.send.una ack offered hself2
    refine exists_bind_ok hself2 ?_
    refine exists_bind_ok (TcpLayerTopDataTakeFastRow.ts_block self2 seg.stamps).1 ?_
    dsimp only [uncurry]
    refine exists_bind_ok (TcpLayerTopDataTakeFastRow.ts_block self2 seg.stamps).2 ?_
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
          self2_ts hself2_ns
      exact exists_bind_ok hres ⟨_, rfl⟩
    · obtain ⟨i12, hi12, -⟩ :=
        TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM) self2_ts
      refine exists_bind_ok hi12 ?_
      cases self2.incarnation.resend <;> cases self2.incarnation.keep_alive_owed <;>
        simp only [bind_ok, uncurry_apply_pair] <;>
        exact exists_ite (fun _ => ⟨_, rfl⟩) (fun _ => ⟨_, rfl⟩)

/-- On any `IsOpenDataState` row with `OpenEnv` and `Established → SND.UNA ≠ ISS`,
`arrive_open_with` at `now1` returns `ok (.None, final)` AND agrees with the
unified `CloseRun` (`arrive_open_general_with`) execution. -/
theorem arrive_open_with_open_data_reduce_and_total {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {last : Option (Inc Msg)} {l : List (CallsEv Msg)} {nm : Nat}
    {a : Agreed} {p : List Event} {rs : ReceiveState}
    (row : conn.Conn B E) (decoded : fictionet_proto_tcp.segment.Decoded)
    (sg : arrive.Seg) (bytes : Slice U8) (ends : conn.Ends) (ce : Bool) (now1 : U64)
    (openRow : IsOpenDataState row.state)
    (wf : SlotWf laws config last l nm { row with now := now1 })
    (sound : ColdMaskSound { row with now := now1 })
    (env : TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws)
      { row with now := now1 } a p rs)
    (hsyn : ({ row with now := now1 } : conn.Conn B E).state = .Established →
      ({ row with now := now1 } : conn.Conn B E).send.una ≠
        ({ row with now := now1 } : conn.Conn B E).send.iss)
    (fit : sg.at.val + sg.text.val ≤ bytes.length) (text : sg.text.val ≤ 65535) :
    ∃ final : conn.Conn B E,
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        { row with now := now1 } decoded sg bytes ends ce now1 = ok (.None, final) ∧
      CloseRun mem row decoded sg bytes ce now1 .None final := by
  let row0 : conn.Conn B E := { row with now := now1 }
  have htw : row0.incarnation.state ≠ .TimeWait := (open_data_state_ne openRow).2.1
  have hns : row0.incarnation.state ≠ .SynReceived := (open_data_state_ne openRow).2.2.2.1
  have hsync : SyncState row0.state := open_data_sync_state openRow
  have hspec := TcpLayerTopDataGeneralRowWith.arrive_open_with_open_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    row0 decoded sg bytes ends ce now1 htw (Or.inl hns)
  change arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row0 decoded sg bytes ends ce now1 =
    if sackUsed row decoded sg ce = true then
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 sg bytes
        decoded.options.sack decoded.options.sack_len ce
    else
      arrive.Conn.arrive_open mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row0 sg bytes at hspec
  cases hsu : sackUsed row decoded sg ce with
  | true =>
    obtain ⟨final, hrun⟩ :=
      arrive_open_general_with_sync_total_spec row0 sg bytes
        decoded.options.sack decoded.options.sack_len ce hsync wf sound fit text
    refine ⟨final, ?_, ?_⟩
    · rw [hspec, hsu]
      simp only [↓reduceIte]
      exact hrun
    · unfold CloseRun runSack runSackLen
      simp only [hsu, ↓reduceIte]
      exact hrun
  | false =>
    obtain ⟨final, hopen⟩ :=
      arrive_open_total_of_sync row0 sg bytes hsync wf sound fit text
    have hgen := TcpLayerTopDataGeneralPredictedStep.arrive_open_general_of_env
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 final .None sg bytes env hsyn text hopen
    refine ⟨final, ?_, ?_⟩
    · rw [hspec, hsu]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact hopen
    · unfold CloseRun runSack runSackLen
      simp only [hsu, Bool.false_eq_true, ↓reduceIte]
      exact hgen

/-! ## Section 3: Processed-row `.Go` interface (`DataQuietGoStep` & `DataQuietGoInputs`) -/

/-- Row-level `.Go` step on an `IsOpenDataState` row for a non-`<FIN>` segment
(`arv.segment.header.flags.fin = false`). -/
def DataQuietGoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
    {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
    {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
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
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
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
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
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
      TcpLayerTopDataGeneralGo.ProcOut mem laws config key s' cs l
        ((tcpHostForm config.receive_bytes key).clock l now) at_ c c' init inc
        (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg

section GoProducer

open TcpLayerTopDataGeneralGo (ProcOut UrgentSet connectionPortsOk_snoc_rx)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest go_slice_reads_open procOut_of_adv)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)

/-- Factored Phase 2 `.Go` inputs for `DataQuietGoStep` (`FIN = false`),
supporting out-of-order receive queues `q` and urgent reports `optUrg` across
all four open data states (`old_ack_deadlines` and `crossingSynAck = false`
are already discharged internally). -/
def DataQuietGoInputs : Prop :=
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
    TcpLayerTopDataGeneralClassify.OpenEnv (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0 →
    c.now.val = (tcpHostForm config.receive_bytes key).clock l now →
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
    (∀ ceHon q samp, ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
      (TcpLayerTopDataGeneralRx.openRx c c.now.val bts arv .process ceHon q samp)) →
    arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
        ok (arrive.Reply.None, c') →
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
        optRtt = TcpLayerTopDataGeneralGoRttInputs.rttOf c sg.stamps ack tv) ∧
      ReceiveQueueOk inc.agreed inc.proto x ∧
      (∀ sample, samp = some sample →
        tsOkNow inc.agreed inc.proto = true ∧ acksNew inc.agreed inc.proto x = true ∧
        ∃ v ∈ arv.segment.tsValues, TcpLayerTopDataGeneralRx.rxTsVal c arv.segment = some v.1 ∧
          sample = (tcpLocalConfigOf config.receive_bytes key).tsValue net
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
      TcpLayerTopDataGeneralProcRow.ProcRowOk mem laws config key s' l' at_ c' inc' ∧
      TcpLayerTopRowRecovery.RtoEst c' inc' ∧
      (∀ t y, Entry.lossDetected t y ∈ rs → y = UInt32.ofNat c'.send.una.val)

/-- Build `DataQuietGoStep` from `DataQuietGoInputs` via `old_ack_deadlines`,
`go_slice_reads_open`, and `procOut_of_adv`. -/
theorem dataQuietGoStep_of_inputs (inputs : DataQuietGoInputs) : DataQuietGoStep := by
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
  have hrecvx : RecvOk net (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto x :=
    TcpLayerTopDataGeneralGoTextRecv.recvOk_go config.receive_bytes key net env c.now.val bts arv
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
  obtain ⟨hreads, -⟩ := go_slice_reads_open config.receive_bytes key net
    (bufLaw laws) (runsLaw laws) (optUrg := optUrg) (rs := rs) hR hcs_nm env hmatch0 hset hla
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
  obtain ⟨hm_false, hpass⟩ :=
    TcpLayerTopDataArriveQuietResidual.open_go_missingStamp_and_checksPass (config := config)
      (key := key) env c.now.val (arv.ce && ecnOn c) q samp hseg hv1 hv2 hrst hsyn hack (hact _ _ _)
  obtain ⟨s_agr, s_una⟩ := TcpLayerTopOpenGoSettle.open_go_una_agreed (bufLaw laws) (runsLaw laws)
    env hst hsg_rst hm_false hpass hsg_syn hsg_ack hgo hrun hnc'
  have hsettle := TcpLayerTopDataGeneralGoRttInputs.settle_of_rttOf hmatch0 hft
    (TcpLayerTopDataGeneralGoRttInputs.entries_time_le_now hrel hR hmatch0 hcs_nm hnow)
    (by rw [s_agr]) (s_una ack hlift) (hlink ack tv hlift htv)
  exact ⟨arv.ce && ecnOn c, q, samp, _, _, optUrg,
    procOut_of_adv (hloss := hloss) (hsettle := fun off cl act a cov => Or.inl (hsettle off cl act a cov)) (x := x) (m := m) (optRtt := optRtt) (optUrg := optUrg) (optCong := optCong)
      (emitCwndRed := emitCwndRed) (rs := rs) hrel hR hRows hcs_nm hmatch0 hnow rfl hsyn hfresh hrs
      hreads gen ends hnc' hnl' clk defbit adv hnone hsome hok est⟩

end GoProducer

/-! ## Section 4: Unified quiet `Tcp.take_general` step & `dataQuietEst` / `dataQuietOther` -/

/-- Unified quiet `Tcp.take_general` step for any `IsOpenDataState` row
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`) with `FIN = false`. -/
theorem dataQuiet_open_step {M Bf Rn Rw Ow : Type}
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s base : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (now effective : U64) (b : Bl)
    (proto : U8) (dg : fictionet_interface_datagrams.Datagram (Slice U8))
    (src dst : fictionet_core.addresses.Address)
    (net : fictionet_proto_tcp.segment.Network) (bytes : Slice U8) (sy : Syns) (ce : Bool)
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (_rel0 : TcpTopRel mem laws config key s l h)
    (hb : b = .Upward (.Transport proto dg))
    (ha : fictionet_interface_datagrams.DatagramSharedASliceU8.addresses dg = ok (src, dst))
    (hn : network_of src dst = ok (some net))
    (hd : fictionet_interface_datagrams.DatagramSharedASliceU8.datagram dg = ok bytes)
    (unicast : DestinationUnicast b)
    (hsy : syns_of dg = ok sy)
    (hce : ce_of net dg = ok ce)
    (rel : TcpTopRel mem laws config key base
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)])) h)
    (hclk : (tcpHostForm config.receive_bytes key).clock
      (l ++ (if ce then [] else [.clockTick ((tcpHostForm config.receive_bytes key).clock l now)]))
      effective = (tcpHostForm config.receive_bytes key).clock l now)
    (target : TargetsRow mem base b at_ row false)
    (openRow : IsOpenDataState row.state)
    (notDue : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val))
    (go : DataQuietGoStep)
    (offers : row.send.una = row.send.iss → ∀ (L : List (CallsEv Msg)) nm (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock base effective } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock base effective } inc.agreed inc.proto)
    (challenge : ∀ (L : List (CallsEv Msg)) nm (row' : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row' inc →
      row'.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row'.incarnation.challenge.window_ms.val) :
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
  let now1 : U64 := arrivalClock base effective
  have hnow1_eff : now1 = effNow base effective := arrivalClock_eq_effNow base effective
  have quiet : ¬ (row.timers.wake ≤ now1 ∧ row.timers.wake < seq.FAR) := by
    rw [hnow1_eff]; exact notDue
  have hnow1_eq : now1.val = max (callTime effective) base.clock.val := arrivalClock_val base effective
  have hnow1_t : now1.val = t := by
    rw [hnow1_eq, rel.clock_inv.clock_eq]
    exact hclk
  -- Unpack `TargetsRow` and align with `(proto, dg, src, dst, net, bytes, sy, ce)`
  obtain ⟨proto', dg', src', dst', net', bytes', decoded, sy', hb', ha', hn', hd', hdec,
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
  obtain ⟨_, hlen_max, _, h4do, _⟩ := decode_received_ok_hdr_facts hdec
  obtain ⟨sg, hseg, -, -, hseg_fl, -, -, hseg_fit, hseg_text, -⟩ := seg_of_spec decoded bytes h4do
  have hign_seg : syn_ignored sg.flags sy net = ok false := by rw [hseg_fl]; exact hign
  have hfin_u8 : ((sg.flags &&& arrive.FIN) != 0#u8) = false := by
    rw [hseg_fl]
    exact fin_bit_u8_false_of_nat decoded.fields.flags hfin_eq.symm
  have hfin_flag_sg : (TcpProtoSpec.Flags.ofNat sg.flags.val).fin = false :=
    flags_fin_false_of_u8 sg.flags hfin_u8
  have h4t : HasFourTuple row.state := open_data_has_four_tuple openRow
  -- Step `base` clock to `now1` (`s1`) with `[.clockTick t]`
  obtain ⟨relC0, atC0, onC0⟩ := TcpLayerTopDataArrivePrep.tcpTopRel_clock_step_core effective []
    (by simp [tookBelow]) (by simp [tookAbove]) (by simp [ups]) (by simp [downs]) rel
  let s1 : Tcp M Bf Rn Rw Ow := { base with clock := now1 }
  have hs1_eq : s1 = TcpLayerStepClock.stepped base effective := by
    rw [TcpLayerStepClock.stepped_eq, ← hnow1_eff]
  let L : List (CallsEv Msg) := L0 ++ [.clockTick t]
  have rel1 : TcpTopRel mem laws config key s1 L h := by
    rw [hs1_eq]
    simpa only [L, L0, List.append_nil, hclk] using relC0
  have atC : r.At t [.clockTick t] := by
    simpa only [List.append_nil, hclk] using atC0
  have onC : OnTime r L0 [.clockTick t] t t := by
    simpa only [List.append_nil, hclk] using onC0
  have hL : r.clock L now1 = t := by
    have hlat_le : r.latest L0 ≤ t := by
      rw [← rel.clock_inv.clock_eq, ← hnow1_t, hnow1_eq]
      exact Nat.le_max_right _ _
    have latestClock : r.latest L = t :=
      TcpLayerTopDataKept.latest_snoc_at hlat_le rfl
    change max (Machines.callTime now1) (r.latest L) = t
    have := TcpLayerStepClock.callTime_le now1
    rw [latestClock]; omega
  -- Bump slot `at_` row clock to `now1` (`s1b`, `row0`)
  have hle : row.now.val ≤ now1.val := by
    have h0 := rel.clock_inv.row_now_le at_ row hslot
    omega
  let row0 : conn.Conn Bf Rn := { row with now := now1 }
  have hslot1 : SlotSome mem s1 at_ row := hslot
  obtain ⟨n1, hcount1, hi1, hread1⟩ := hslot1
  obtain ⟨o, back, erow, emut⟩ := laws.rows.1 s1.rows at_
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
  have rel1b : TcpTopRel mem laws config key s1b L h :=
    TcpLayerTopHandshakeSynRecvFrontNow.rel_row_now_bump rel1 ⟨n1, hcount1, hi1, hread1⟩ hup rfl rfl
      hle (le_refl _)
  have hslot1b : SlotSome mem s1b at_ row0 :=
    ⟨n1, ecount.trans hcount1, hi1, hup.at_row⟩
  -- Witness & `OpenEnv` on `s1b`
  obtain ⟨cs, hR, hRows, hNb, hDue⟩ := rel1b.witness
  obtain ⟨csBase, -, -, hNbBase, -⟩ := rel.witness
  have h4t0 : HasFourTuple row0.state := h4t
  obtain ⟨inc, hlast, hmatch, _⟩ := ((hRows.slot_wf at_ row0 hslot1b).connected h4t0).matched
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
  have hco : TcpLayerTopDataGeneralEnvTrace.CrossingOffers row0 inc.agreed inc.proto := by
    by_cases hu : row.send.una = row.send.iss
    · exact offers hu L _ inc hmatch
    · obtain ⟨_, hiss_una, hun, hnm, _⟩ :=
        (hRows.slot_wf at_ row0 hslot1b).connected h4t0
      have hiss_lt_una : row0.send.iss.val < row0.send.una.val := by
        rcases Nat.lt_or_eq_of_le hiss_una with hlt | heq
        · exact hlt
        · exact absurd (UScalar.eq_of_val_eq heq.symm) hu
      have hph : phase inc.agreed inc.proto = .synchronized := by
        rw [hmatch.phase_eq]; exact open_data_rowPhase (c := row0) openRow
      have hpeer := TcpLayerTopDataGeneralEnv.peerSyn_of_sync _ _ hph
      have hsynack := (hmatch.snd_sync h4t0 (by omega)).2.2.2.1
      have hest : established inc.agreed inc.proto = true := by
        unfold established; rw [hpeer, hsynack]; simp [hiss_lt_una]
      intro hne; rw [hest] at hne; cases hne
  obtain ⟨rs, env⟩ := TcpLayerTopDataGeneralEnv.openEnv_of_slot hRows hslot1b hst6 hmatch
    (TcpLayerTopDataGeneralEnvTrace.envTrace_of_slot_of_crossingOffers hRows hR hslot1b hst6
      hlast hmatch hco)
  -- Addresses, ports, and `Arrival`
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
  let segSpec : Segment := TcpLayerTopDataGeneralGoHost.takeSeg hdec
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
  -- Native run of `arrive_row_with` -> `arrive_open_with` -> `CloseRun`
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
  -- `Tcp.take_general` clock & lookup setup on `base`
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
  -- Classify the general run across `reset`, `nonProc`, and `ackStage`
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
      have e : segSpec.header.seq = TcpLayerTopDataGeneralRx.rxRcvNxt row0 := hseq
      rw [hsr.seq, TcpLayerTopDataGeneralRx.rxRcvNxt, TcpLayerArrive.ofNat32_eq,
        Nat.mod_eq_of_lt hsq] at e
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
    let xR : Rx := TcpLayerTopDataGeneralRx.openRx row0 now1.val (tcpOcts bytes.val) arv .reset false
      rs.queued none
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address (xR.input m)) := by
      rw [hb]
      exact below_of_dgArrival h proto dg ha hn hd rfl rfl hrem_a.symm hloc_a.symm
    have hchallenge := TcpLayerTopHandshakeSynRecvArmOtherRx.challengeArrivalOk_openRx
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row0 (tcpOcts bytes.val) arv .reset false rs.queued false
      (tcpLocalConfigOf config.receive_bytes key) tcpEndpointConfig inc.agreed (entries inc.log)
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 (challenge L _ row0 inc hmatch)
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
      (fun hr => absurd hr (by simp [xR, arv, dgArrival, TcpLayerTopDataGeneralRx.openRx]))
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
        final = TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm := ⟨_, _, _, _, _, hrowN.eq⟩
    obtain ⟨rows_final, htake, hcount, hrowF, hotherF⟩ := take_general_open_ticked mem laws base net
      bytes sy (dgCeBit dg) effective now1 hdec hseg hign_seg hfind1 hslot openRow hclk_step
      hle quiet htw harr ⟨(open_data_state_ne openRow).1, (open_data_state_ne openRow).2.2.1⟩
    let xN : Rx := TcpLayerTopDataGeneralRx.openRxWithThrottle row0 now1.val (tcpOcts bytes.val) arv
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
      hmatch.settings_reads.2.1 hmatch.settings_reads.2.2 (challenge L _ row0 inc hmatch)
      (fun ht => (hthrottle ht).2.2)
    have hon_of : row.agreed.stamps = conn.Stamps.On →
        TcpLayerTopDataGeneralRx.rxTsOn row0 = true := by
      intro hst
      show (match row.agreed.stamps with | .On => true | .Off => false) = true
      rw [hst]
    have hnss : row0.state ≠ .SynSent := (open_data_state_ne openRow).2.2.2.2
    have hts' : (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).agreed.stamps =
        conn.Stamps.On →
        ∀ tc, tsState inc.agreed (inc.proto ++ [.received xN]) = some tc →
          tc.st.tsRecent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ts_recent.val ∧
          tc.st.lastAckSent = UInt32.ofNat
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ∧
          tc.lastRecordMs =
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val ∧
          (tc.st.tsRecentValid = false →
            TcpProtoSpec.tsIdleLimitMs <
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).now.val -
              (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv_cold.ts_recent_at.val) ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.next.val ∧
          (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).recv.edge.val -
            (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).last_ack_sent.val ≤ 1073741824 := by
      intro hst tc htc
      have hT := TcpLayerTopDataGeneralRx.tsState_snoc_open_stay inc.agreed inc.proto row0
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm) _
        env.peer_syn env.paws env.ts_now env.ts_some env.ts_sync rfl hne rfl rfl rfl (Nat.le_refl _)
        (hon_of hst) tc htc
      have hts := hmatch.ts_sync h4t0 hst
      obtain ⟨tc0, htc0⟩ := Option.isSome_iff_exists.mp (hts.1 hnss)
      have h6 := hts.2.2.2.2.2.2 tc0 htc0
      exact ⟨hT.1, hT.2.1, hT.2.2.1, hT.2.2.2, h6.2.2.2.2.1, h6.2.2.2.2.2⟩
    have hece' : eceOn (inc.proto ++ [.received xN]) = true ↔
        (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).ecn.ece_owed = true := by
      show eceOn (inc.proto ++ [.received _]) = true ↔ ece = true
      rw [TcpLayerTopCloseArriveOpenFinRfc.eceOn_snoc_received_open]
      simp only [xN, TcpLayerTopDataGeneralRx.openRxWithThrottle, TcpLayerTopDataGeneralRx.openRx]
      have hece2 : ece = (row.ecn.ece_owed || ceHon) := hece
      have hbeq : (act == .process) = false := by simpa using hne
      cases ceHon with
      | true => simp [hece2]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hbeq, Bool.and_false]
        rw [hece2, Bool.or_false]
        exact (hmatch.ecn_sync h4t0).2.2.2.1
    have hrep_owed : ((TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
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
      reports_owed := (TcpLayerTopDataGeneralClassify.owing row0 ak ow ch ece cm).reports.pending ||
        (row.reports.pending || base.reports_owed)
      advice_owed := row.retrans.negative_advice_owed || base.advice_owed }
    have H := TcpLayerTopDataArriveRfcCore.arrive_nonProcess_step_rel (hlast_ka := rfl) (x := xN) (m := m)
      (s' := afterN) (now := now1) (b := b)
      rel1b hR hRows hNb hDue hslot1b h4t0 (open_data_state_ne openRow).2.1
      (by rw [env.phase]; intro h0; cases h0) hcs_eq hmatch hact.symm (hnc xN rfl)
      (fun rs' hrs' => by rw [env.rcv] at hrs'; obtain rfl := Option.some.inj hrs'; rfl)
      hnow0 hb_read ⟨hloc_port, hrem_port, hloc_a.symm⟩
      (fun hr => absurd hr (by simp [xN, arv, dgArrival, TcpLayerTopDataGeneralRx.openRxWithThrottle,
        TcpLayerTopDataGeneralRx.openRx]))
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
    obtain ⟨o', back', erow', emut'⟩ := laws.rows.1 s1b.rows at_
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
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go (m := m) rel1b hR hRows hNb hDue hslot1b
      openRow hcs_eq hmatch env hnow0 hrecv hdec hseg rfl hrep hdisc hce' hnet_pair hloc_a.symm
      hloc_port hrem_port (fun hr => absurd hr (by simp [arv, dgArrival]))
      hverd.1 hverd.2 hflags.1 hflags.2.1 hflags.2.2 hfin_arv hnd hact
      hgo hrun hclk' rfl rfl rfl rfl rfl hrep' hadv' rfl rfl hcnt' hother' hat'
    have hb_read : tcpReading.below (downs h) (.record b) =
        .host (.segment inc.pair.remoteSocket.address inc.pair.localSocket.address
          ((TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process
            ceHon q samp).input m)) := by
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
      (TcpLayerTopDataGeneralRx.openRx row0 row0.now.val (tcpOcts bytes.val) arv .process ceHon q
        samp) m :: rest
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

/-! ## Section 5: Direct producers for `dataQuietEst`, `dataQuietOther`, & `DataArrive` -/

section Producers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **Direct discharge of `dataQuietEst`** (`row.state = .Established`, `FIN = false`,
not due at `effNow base effective`, unicast destination): requires only
`challengeCountOk` and `DataQuietGoInputs` (zero `unaIssCrossingOffers`, zero
`closeCrossingSynAck`). -/
theorem dataQuietEst_live
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : DataQuietGoInputs) :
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
        TargetsRow mem base b at_ row false → row.state = .Established →
        ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧ row.timers.wake.val < seq.FAR.val) →
        ∃ i after es, Tcp.take_general mem base net bytes sy ce effective = ok (.Row i, after) ∧
          TcpTopRel mem laws config key after ((l ++ prelude) ++ es) (h ++ [.below b]) ∧
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro s l h now b rel0 proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce _ rel hclk htarg hest hnotDue
  have hopen : IsOpenDataState row.state := by simp [IsOpenDataState, hest]
  obtain ⟨_, -, hRowsB, -, -⟩ := rel.witness
  have htarg0 := htarg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := htarg0
  have hne := una_ne_iss_of_not_finWait1 hRowsB hslot hopen (by rw [hest]; decide)
  exact dataQuiet_open_step now effective b proto dg src dst net bytes sy ce at_ row
    rel0 hb ha hn hd huni hsy hce rel hclk htarg hopen hnotDue
    (dataQuietGoStep_of_inputs dataQuietGoInputs)
    (fun hu => absurd hu hne)
    challengeCountOk

/-- **Direct discharge of `dataQuietOther`** (`row.state ∈ {.FinWait1, .FinWait2, .CloseWait}`,
`FIN = false`, not due at `effNow base effective`, unicast destination):
`FinWait2` and `CloseWait` discharge `CrossingOffers` unconditionally; only
`FinWait1` with `SND.UNA = ISS` invokes `unaIssCrossingOffers` (rewritten along
`effNow base effective = effNow s now`). -/
theorem dataQuietOther_live
    (challengeCountOk : ∀ (L : List (CallsEv Msg)) (nm : Nat) (row : conn.Conn Bf Rn) (inc : Inc Msg),
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm row inc →
      row.incarnation.challenge.count.val ≤ TcpLayerTopDataRfcRx.challengeCountSince
        (tcpLocalConfigOf config.receive_bytes key) inc.agreed (entries inc.log)
        row.incarnation.challenge.window_ms.val)
    (dataQuietGoInputs : DataQuietGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto) :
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
          r.At t es ∧ OnTime r (l ++ prelude) es t t := by
  intro s l h now b rel0 proto dg src dst net bytes sy ce base effective at_ row _ _ _
    hb ha hn hd huni hsy hce hroute rel hclk htarg hst hnotDue
  have hopen : IsOpenDataState row.state := by
    rcases hst with h0 | h0 | h0 <;> simp [IsOpenDataState, h0]
  have hclk_eq : arrivalClock base effective = arrivalClock s now := by
    rw [arrivalClock_eq_effNow, arrivalClock_eq_effNow]
    exact effNow_route_eq mem s base now effective ce hroute
  obtain ⟨_, -, hRowsB, -, -⟩ := rel.witness
  have htarg0 := htarg
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hslot, _⟩ := htarg0
  refine dataQuiet_open_step now effective b proto dg src dst net bytes sy ce at_ row
    rel0 hb ha hn hd huni hsy hce rel hclk htarg hopen hnotDue
    (dataQuietGoStep_of_inputs dataQuietGoInputs) ?_ challengeCountOk
  intro hu L nm inc hm
  rcases hst with hfw1 | hfw2 | hcw
  · rw [hclk_eq] at hm ⊢
    exact unaIssCrossingOffers (s := s) now row L nm inc (.inr hfw1) hu hm
  · exact absurd hu (una_ne_iss_of_not_finWait1 hRowsB hslot hopen (by rw [hfw2]; decide))
  · exact absurd hu (una_ne_iss_of_not_finWait1 hRowsB hslot hopen (by rw [hcw]; decide))

/-- **End-to-end `TcpLayerTopPhases.DataArrive` producer**: combines `dataDue`
(at `effNow s now`) with `arrive_selected_of_general_step_unicast`,
`dataQuietEst_live`, and `dataQuietOther_live` (threading `DestinationUnicast b`
and `effNow base effective = effNow s now` internally). -/
theorem dataArrive_of_due_and_go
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
    (dataQuietGoInputs : DataQuietGoInputs)
    (unaIssCrossingOffers : ∀ {s : Tcp M Bf Rn Rw Ow} (now : U64) (row : conn.Conn Bf Rn)
      (L : List (CallsEv Msg)) (nm : Nat) (inc : Inc Msg),
      (row.state = .Closing ∨ row.state = .FinWait1) →
      row.send.una = row.send.iss →
      RowMatchesInc (bufLaw laws) (runsLaw laws) L nm
        { row with now := arrivalClock s now } inc →
      TcpLayerTopDataGeneralEnvTrace.CrossingOffers
        { row with now := arrivalClock s now } inc.agreed inc.proto) :
    DataArrive mem laws config key := by
  intro s l h now b rel phase
  obtain ⟨at_, row, htarg, hopen⟩ := phase
  by_cases hdue : row.timers.wake.val ≤ (effNow s now).val ∧ row.timers.wake.val < seq.FAR.val
  · exact dataDue now b rel at_ row htarg hopen hdue
  · refine TcpLayerTopDataPhaseSelect.arrive_selected_of_general_step_unicast rel htarg ?_
    intro proto dg src dst net bytes sy ce base effective _ _ _ hb ha hn hd unicast
      hsy hce hroute hrel hclk htarg'
    have huni : DestinationUnicast b := by
      intro p' dg' s' d' n' hb' ha' hn'
      have hdg : dg' = dg := by
        have heq := hb'.symm.trans hb
        cases heq
        rfl
      subst hdg
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective (ha'.symm.trans ha))
      obtain rfl := Option.some.inj (Result.ok_injective (hn'.symm.trans hn))
      exact unicast
    have hnotDueB : ¬ (row.timers.wake.val ≤ (effNow base effective).val ∧
        row.timers.wake.val < seq.FAR.val) := by
      rw [effNow_route_eq mem s base now effective ce hroute]
      exact hdue
    cases hst : row.state with
    | Established =>
      exact dataQuietEst_live challengeCountOk dataQuietGoInputs now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' hst hnotDueB
    | FinWait1 =>
      exact dataQuietOther_live challengeCountOk dataQuietGoInputs unaIssCrossingOffers now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' (.inl hst) hnotDueB
    | FinWait2 =>
      exact dataQuietOther_live challengeCountOk dataQuietGoInputs unaIssCrossingOffers now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' (.inr (.inl hst)) hnotDueB
    | CloseWait =>
      exact dataQuietOther_live challengeCountOk dataQuietGoInputs unaIssCrossingOffers now b rel
        proto dg src dst net bytes sy ce base effective at_ row
        hb ha hn hd huni hsy hce hroute hrel hclk htarg' (.inr (.inr hst)) hnotDueB
    | Closed | Listen | SynSent | SynReceived | Closing | LastAck | TimeWait =>
      simp [IsOpenDataState, hst] at hopen

end Producers

#print axioms fin_bit_u8_false_of_nat
#print axioms flags_fin_false_of_u8
#print axioms arrivalClock_eq_effNow
#print axioms effNow_route_eq
#print axioms una_ne_iss_of_not_finWait1
#print axioms arrive_open_total_of_sync
#print axioms arrive_open_with_open_data_reduce_and_total
#print axioms dataQuietGoStep_of_inputs
#print axioms dataQuiet_open_step
#print axioms dataQuietEst_live
#print axioms dataQuietOther_live
#print axioms dataArrive_of_due_and_go

end TcpLayerTopDataArriveQuiet
