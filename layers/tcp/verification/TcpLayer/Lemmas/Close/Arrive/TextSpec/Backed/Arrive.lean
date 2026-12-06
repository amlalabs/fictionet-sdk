import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveFinSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Frame
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Effect.Arrive.Has

/-! # TcpLayerTopCloseArriveTextSpec: arrive_text reaching a backed FIN -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec TcpLayerTopCloseArriveAckSpec
open TcpLayerTopCloseArriveUnaSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)
open TcpLayerTopDataRunsMem (inBoard)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveTextSpec

section ConnText
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
export TcpLayerTier1 (hold_fin_cases)

/-- The native text-arrival path can consume a previously queued FIN without
a FIN bit on the segment that fills the gap. -/
theorem arrive_text_reaches_backed_fin_with_bytes (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position textPos : U64) (lo : Nat)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next seg.seq = ok position)
    (textPosRun : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPos.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - textPos.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
      BackedFinReceiveBytes lwB lwE c beforeFin seg bytes textPos ∧
      final.recv_buffer = beforeFin.recv_buffer ∧ final.early.len = 0#usize ∧
      final.recv.edge = c.recv.edge ∧ final.recv.irs = c.recv.irs ∧
      (c.state = .Established → final.state = .CloseWait ∧ final.ack_owed = true ∧
        final.send = c.send ∧ final.congestion = c.congestion) ∧
      (∃ u : conn.Conn B E,
        (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
          arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok u ∧
        u = { c with
          incarnation.cold_mask := u.cold_mask,
          incarnation.recv := { c.recv with urgent := u.recv.urgent },
          reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
        ((seg.flags &&& arrive.URG) = 0#u8 → u = c) ∧
        beforeFin = { u with
          incarnation.ack_owed := true
          incarnation.cold_mask := beforeFin.cold_mask
          incarnation.recv := { u.recv with next := beforeFin.recv.next },
          recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
        (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length) ∧
      ∃ (ao : Bool) (tm : conn.Timers),
        final = { afterFin with
          changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
          incarnation.recv := { afterFin.recv with
            unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
        tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
        tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
        (tm.wake.val = min tm.retransmit.val
          (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
         tm = afterFin.timers) := by
  have stateSelf : { c with incarnation.state := c.state } = c := by cases c; rfl
  have stateRun : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases state with h | h | h <;> rw [h]
  have urgent : ∃ s : conn.Conn B E,
      (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s ∧
      s.recv.next = c.recv.next ∧ s.recv.edge = c.recv.edge ∧ s.recv_buffer = c.recv_buffer ∧
      s.recv.fin = c.recv.fin ∧ s.early = c.early ∧
      s.recv_cold.early_fin = c.recv_cold.early_fin ∧
      s.state = c.state ∧ s.send = c.send ∧ s.now = c.now ∧ s.recv.irs = c.recv.irs ∧
      s.congestion = c.congestion ∧ ((seg.flags &&& arrive.URG) = 0#u8 → s = c) ∧
      s = { c with
        incarnation.cold_mask := s.cold_mask,
        incarnation.recv := { c.recv with urgent := s.recv.urgent },
        reports := s.reports, incarnation.recv_cold := s.recv_cold } := by
    by_cases flag : ((seg.flags &&& arrive.URG) != 0#u8) = true
    · have bounded : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
        have h1 := ringWf.2.1
        have h2 := ringWf.1
        have max : Usize.max < 2 ^ 64 := by
          rw [Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
        omega
      obtain ⟨cm, up, reports, cold, run, _, _, _, _, _, _, _, _, _, _⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next
          (Nat.lt_of_le_of_lt kept.1 (Nat.lt_trans kept.2 edge))
          bounded mask
      let updated : conn.Conn B E :=
        { c with incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up },
                 reports := reports, incarnation.recv_cold := cold }
      refine ⟨updated, by simp only [flag, ↓reduceIte, run, updated],
        rfl, rfl, rfl, rfl, rfl, TcpLayerArrive.note_urgent_early_fin iR iM eR eM c _ seg _ run,
        rfl, rfl, rfl, rfl, rfl, fun noUrg => ?_, rfl⟩
      have unset : ((seg.flags &&& arrive.URG) != 0#u8) = false := by rw [noUrg]; decide
      rw [unset] at flag
      cases flag
    · exact ⟨c, by simp only [flag, Bool.false_eq_true, ↓reduceIte], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, fun _ => rfl, by cases c; rfl⟩
  obtain ⟨s, urgentRun, sNext, sEdge, sRing, sFin, sEarly, sMarker, sState, sSend, sNow, sIrs,
    sCong, sSame, sShape⟩ := urgent
  have keptS : TcpLayerArrive.KeptFin s := by
    change s.recv.next.val ≤ s.recv_cold.early_fin.val ∧ s.recv_cold.early_fin.val < s.recv.edge.val
    rw [sNext, sEdge, sMarker]
    exact kept
  obtain ⟨window, windowRun, windowVal⟩ := receive_window_total iR iM eR eM s
  change window.val = s.recv.edge.val - s.recv.next.val at windowVal
  have openWindow : window > 0#u64 := by
    change 0 < window.val
    rw [windowVal]
    exact Nat.sub_pos_of_lt (Nat.lt_of_le_of_lt keptS.1 keptS.2)
  obtain ⟨whole, beforeFin, afterFin, final, taken, finish, beforeNext, beforeState,
      beforeSend, beforeNow, consumed, next, storage, finalBuffer, finalRuns, beforeFresh,
      beforeEdge, beforeIrs, finalEdge, finalIrs, finalState, finalAck, beforeCong, finalSend,
      finalCong, beforeShape, beforeRows, finalShape⟩ :=
    take_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE s seg bytes textPos lo
      (by rw [sRing]; exact ringWf) (by rw [sEarly, sNext, sEdge, sRing]; exact runs)
      keptS (by rw [sEdge]; exact edge.le) (sFin.trans fresh)
      (by rw [sNext]; exact inOrder) (by rw [sNext]; exact newText) noNewFin fit
      (by rw [sEarly, sMarker, sNext, sEdge, sRing]; exact backed)
  rw [sMarker] at beforeNext next
  have nonempty : seg.text > 0#usize := by change 0 < seg.text.val; omega
  have noReset : ¬ final.recv.next ≥ seq.LIMIT := by
    change ¬ seq.LIMIT.val ≤ final.recv.next.val
    have below : c.recv_cold.early_fin.val < c.recv.edge.val := kept.2
    omega
  have storage' : BackedFinReceiveBytes lwB lwE c beforeFin seg bytes textPos := by
    simpa only [BackedFinReceiveBytes, sRing, sNext, sEdge, sEarly, sMarker] using storage
  have actualState : beforeFin.state = .Established ∨ beforeFin.state = .FinWait1 ∨
      beforeFin.state = .FinWait2 := by rw [beforeState, sState]; exact state
  have beforeBound : beforeFin.recv.next.val < seq.LIMIT.val := by
    rw [beforeNext]
    exact Nat.lt_trans kept.2 edge
  obtain ⟨ringAfterFin, runsAfterFin, edgeAfterFin, irsAfterFin⟩ :=
    arrive_fin_open_receive_frame actualState beforeFresh beforeBound finish
  have closes : c.state = .Established → final.state = .CloseWait ∧ final.ack_owed = true ∧
      final.send = c.send ∧ final.congestion = c.congestion := by
    intro established
    refine ⟨?_, finalAck (sState.trans established), ?_, ?_⟩
    all_goals
      have beforeEstablished := (beforeState.trans sState).trans established
      obtain ⟨actual, run, _, completed⟩ := arrive_fin_spec iR iM eR eM beforeFin beforeBound
      rw [finish] at run
      obtain rfl := TcpLayerArrive.ok_inj run
      obtain ⟨_, _, _, _, _, response, _⟩ := completed beforeFresh
      obtain ⟨off, on⟩ := response beforeEstablished
    · rw [finalState]
      cases idle : beforeFin.idle with
      | Off => rw [off idle]
      | On =>
        obtain ⟨_, _, same, _⟩ := on idle
        rw [same]
    · rw [finalSend]
      cases idle : beforeFin.idle with
      | Off => rw [off idle]; exact beforeSend.trans sSend
      | On =>
        obtain ⟨_, _, same, _⟩ := on idle
        rw [same]; exact beforeSend.trans sSend
    · rw [finalCong]
      cases idle : beforeFin.idle with
      | Off => rw [off idle]; exact beforeCong.trans sCong
      | On =>
        obtain ⟨_, _, same, _⟩ := on idle
        rw [same]; exact beforeCong.trans sCong
  refine ⟨beforeFin, afterFin, final, ?_, finish, beforeNext, beforeState.trans sState,
    beforeSend.trans sSend, beforeNow.trans sNow, consumed, next, storage',
    finalBuffer.trans ringAfterFin, by rw [finalRuns, runsAfterFin],
    finalEdge.trans (edgeAfterFin.trans (beforeEdge.trans sEdge)),
    finalIrs.trans (irsAfterFin.trans (beforeIrs.trans sIrs)), closes,
    ⟨s, urgentRun, sShape, sSame, beforeShape, beforeRows.trans (by rw [sEarly])⟩,
    finalShape⟩
  have noFlag : ((0#u8) != 0#u8) = false := by decide
  have urgentRun' : (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
      arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s := by
    simpa [fresh] using urgentRun
  unfold arrive.Conn.arrive_text
  refine (congrArg (fun result => Std.bind result _) stateRun).trans ?_
  simp only [bind_ok, uncurry_apply_pair, positionRun, TcpLayerHas.has_eq, lift, textPosRun, stateSelf]
  refine (congrArg (fun result => Std.bind result _) urgentRun').trans ?_
  simp only [bind_ok, nonempty, decide_true, Bool.true_and, ↓reduceIte, windowRun, openWindow,
    taken, uncurry_apply_pair, TcpLayerHas.has_eq, noNewFin, noFlag, Bool.false_and,
    Bool.false_eq_true, noReset]

theorem arrive_text_reaches_backed_fin (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8) (position textPos : U64) (lo : Nat)
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2)
    (mask : ColdMaskSound c) (ringWf : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early lo
      (min c.recv.edge.val (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (kept : TcpLayerArrive.KeptFin c) (edge : c.recv.edge.val < seq.LIMIT.val)
    (fresh : c.recv.fin = false)
    (positionRun : seq.lift_seq c.recv.next seg.seq = ok position)
    (textPosRun : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPos.val < seg.text.val)
    (noNewFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (backed : ∃ run ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      run.2 = c.recv_cold.early_fin.val ∧
      run.1 ≤ c.recv.next.val + min
        (min (min (seg.text.val - (c.recv.next.val - textPos.val)) (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val)) :
    ∃ (beforeFin afterFin final : conn.Conn B E),
      arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final ∧
      arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
      beforeFin.recv.next = c.recv_cold.early_fin ∧
      beforeFin.state = c.state ∧ beforeFin.send = c.send ∧ beforeFin.now = c.now ∧
      final.recv.fin = true ∧ final.recv.next.val = c.recv_cold.early_fin.val + 1 := by
  obtain ⟨beforeFin, afterFin, final, arrived, finished, atFin, beforeState, beforeSend, beforeNow,
    consumed, next, -⟩ := arrive_text_reaches_backed_fin_with_bytes iR iM eR eM lwB lwE c seg bytes
      position textPos lo state mask ringWf runs kept edge fresh positionRun textPosRun inOrder
      newText noNewFin fit backed
  exact ⟨beforeFin, afterFin, final, arrived, finished, atFin, beforeState, beforeSend,
    beforeNow, consumed, next⟩

end ConnText

#print axioms arrive_text_reaches_backed_fin

#print axioms arrive_text_reaches_backed_fin_with_bytes

end TcpLayerTopCloseArriveTextSpec
