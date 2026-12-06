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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.AdvanceUnaColdAckStorage
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.InorderKept
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Has

/-! # TcpLayerTopCloseArriveTextSpec: arrive_text in order keeps a pending FIN -/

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

/-- When in-order text leaves the established receive phase open, the
native arrival retains its earlier FIN marker, with or without URG: the run's
urgent step (`note_urgent` when URG is set, the row itself when not) leaves
`u`, which differs from `c` only in the cold mask, RCV.UP, the reports and the
cold receive state, and the text stage takes the text from `u` up to the
kept FIN. -/
theorem arrive_text_inorder_urgent_keeps_pending_fin
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position textPos : U64}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (sound : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (lifted : seq.lift_seq c.recv.next seg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (hasText : c.recv.next.val - textPos.val < seg.text.val)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final)
    (staysOpen : final.state = c.state ∨ CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg textPos) :
    ∃ u : conn.Conn B E,
      (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok u ∧
      u = { c with
        incarnation.cold_mask := u.cold_mask,
        incarnation.recv := { c.recv with urgent := u.recv.urgent },
        reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
      ((seg.flags &&& arrive.URG) = 0#u8 → u = c) ∧
      u.recv_cold.early_fin = c.recv_cold.early_fin ∧
      (u.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      final.state = c.state ∧ final.recv.fin = false ∧ final.recv_cold = u.recv_cold ∧
      final.recv.urgent = u.recv.urgent ∧ final.reports = u.reports ∧
      TextHostFrame u final ∧ TextTimerFrame u final ∧
      ((∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
        held.2 = c.recv_cold.early_fin.val) →
        final.recv.next.val < c.recv_cold.early_fin.val ∧
        (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len,
          held.2 = c.recv_cold.early_fin.val) ∧
        PendingFinReceiveBytes iR iM eR eM lwB lwE c final seg bytes textPos ∧ final.ack_owed = true ∧
        final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
      ColdMaskSound final := by
  have urgent : ∃ s : conn.Conn B E,
      (if ((seg.flags &&& arrive.URG) != 0#u8) = true then
        arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s ∧
      s = { c with
        incarnation.cold_mask := s.cold_mask,
        incarnation.recv := { c.recv with urgent := s.recv.urgent },
        reports := s.reports, incarnation.recv_cold := s.recv_cold } ∧
      ((seg.flags &&& arrive.URG) = 0#u8 → s = c) ∧
      s.recv_cold.early_fin = c.recv_cold.early_fin ∧
      (s.cold_mask.val &&& conn.COLD_DEFERRED.val) = (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound s := by
    by_cases flag : ((seg.flags &&& arrive.URG) != 0#u8) = true
    · have bounded : c.recv_buffer.len.val < 2 ^ 64 - 1 := by
        have h1 := ring.2.1
        have h2 := ring.1
        have max : Usize.max < 2 ^ 64 := by
          rw [Usize.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.numBits, h]
        omega
      obtain ⟨cm, up, reports, cold, urgentRun, deferred, urgentSound, -⟩ :=
        note_urgent_total_spec iR iM eR eM c seg c.recv.next
          (Nat.lt_of_le_of_lt kept.1 (Nat.lt_trans kept.2 edge))
          bounded sound
      let updated : conn.Conn B E :=
        { c with incarnation.cold_mask := cm, incarnation.recv := { c.recv with urgent := up },
                 reports := reports, incarnation.recv_cold := cold }
      refine ⟨updated, by simp only [flag, ↓reduceIte, urgentRun, updated], rfl, fun noUrg => ?_,
        TcpLayerArrive.note_urgent_early_fin iR iM eR eM c _ seg _ urgentRun, deferred, urgentSound⟩
      have unset : ((seg.flags &&& arrive.URG) != 0#u8) = false := by rw [noUrg]; decide
      rw [unset] at flag
      cases flag
    · exact ⟨c, by simp only [flag, Bool.false_eq_true, ↓reduceIte], by cases c; rfl, fun _ => rfl,
        rfl, rfl, sound⟩
  obtain ⟨s, urgentRun, sShape, sSame, sFin, sDeferred, sSound⟩ := urgent
  have sNext : s.recv.next = c.recv.next := by rw [sShape]
  have sEdge : s.recv.edge = c.recv.edge := by rw [sShape]
  have sIrs : s.recv.irs = c.recv.irs := by rw [sShape]
  have sRecvFin : s.recv.fin = c.recv.fin := by rw [sShape]
  have sRing : s.recv_buffer = c.recv_buffer := by rw [sShape]
  have sEarly : s.early = c.early := by rw [sShape]
  have sState : s.state = c.state := by rw [sShape]
  have sUnack : s.recv.unacknowledged = c.recv.unacknowledged := by rw [sShape]
  have keptS : TcpLayerArrive.KeptFin s := by
    change s.recv.next.val ≤ s.recv_cold.early_fin.val ∧ s.recv_cold.early_fin.val < s.recv.edge.val
    rw [sNext, sEdge, sFin]
    exact kept
  obtain ⟨whole, taken, takeRun, step, _, pending, stops⟩ :=
    take_text_inorder_kept_open_frame iR iM eR eM lwB lwE s seg bytes textPos
      (by rw [sState]; exact state) sSound (by rw [sRing]; exact ring)
      (by rw [sEarly, sNext, sEdge, sRing]; exact runs) keptS (by rw [sEdge]; exact edge.le)
      (by rw [sNext]; exact inOrder) (by rw [sNext]; exact hasText) fit
  have finalMask := step.sound
  have next := step.next
  obtain ⟨window, readWindow, width⟩ := receive_window_total iR iM eR eM s
  change window.val = s.recv.edge.val - s.recv.next.val at width
  have openWindow : window > 0#u64 := by
    change 0 < window.val
    rw [width]
    exact Nat.sub_pos_of_lt (keptS.1.trans_lt keptS.2)
  have nonempty : seg.text > 0#usize := by change 0 < seg.text.val; omega
  have noReset : ¬ taken.recv.next ≥ seq.LIMIT := by
    have e : taken.recv.next.val ≤ s.recv.edge.val := next
    rw [sEdge] at e
    exact Nat.not_le_of_gt (e.trans_lt edge)
  have noBit : ((0#u8) != 0#u8) = false := by decide
  have stateSelf : { c with incarnation.state := c.state } = c := by cases c; rfl
  have stateRun : (match c.state with
      | .Closed => ok (conn.State.Closed, false) | .Listen => ok (conn.State.Listen, false)
      | .SynSent => ok (conn.State.SynSent, false) | .SynReceived => ok (conn.State.SynReceived, false)
      | .Established => ok (conn.State.Established, true) | .FinWait1 => ok (conn.State.FinWait1, true)
      | .FinWait2 => ok (conn.State.FinWait2, true) | .CloseWait => ok (conn.State.CloseWait, false)
      | .Closing => ok (conn.State.Closing, false) | .LastAck => ok (conn.State.LastAck, false)
      | .TimeWait => ok (conn.State.TimeWait, false)) = ok (c.state, true) := by
    rcases state with e | e | e <;> rw [e]
  have urgentRun' : (if (((seg.flags &&& arrive.URG) != 0#u8) && true) && (¬ c.recv.fin) then
      arrive.Conn.note_urgent iR iM eR eM c seg c.recv.next else ok c) = ok s := by
    simpa [fresh] using urgentRun
  have executed : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok taken := by
    unfold arrive.Conn.arrive_text
    refine (congrArg (fun result => Std.bind result _) stateRun).trans ?_
    simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerHas.has_eq, lift, textLifted, stateSelf]
    refine (congrArg (fun result => Std.bind result _) urgentRun').trans ?_
    simp only [bind_ok, nonempty, decide_true, Bool.true_and, ↓reduceIte, readWindow, openWindow,
      takeRun, uncurry_apply_pair, TcpLayerHas.has_eq, noFin, noBit, Bool.false_and,
      Bool.false_eq_true, noReset]
  rw [run] at executed
  obtain rfl := TcpLayerArrive.ok_inj executed
  have capS : CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg textPos →
      CappedTextBeforeFinRun iR iM eR eM lwB lwE s seg textPos := by
    unfold CappedTextBeforeFinRun
    rw [sEarly, sFin, sNext, sEdge, sRing]
    exact id
  have stillOpen : final.state = c.state :=
    staysOpen.elim id (fun capped => (stops (capS capped)).trans sState)
  obtain ⟨heldFin, cold, urgentKept, reports, host, timers, backing⟩ :=
    pending (sRecvFin.trans fresh) (stillOpen.trans sState.symm)
  refine ⟨s, urgentRun, sShape, sSame, sFin, sDeferred, stillOpen, heldFin, cold, urgentKept, reports,
    host, timers, fun held => ?_, finalMask⟩
  obtain ⟨short, kept6, bytesS, owed, unack⟩ := backing noFin (by rw [sEarly, sFin]; exact held)
  rw [sFin] at short kept6
  refine ⟨short, kept6, ?_, owed, by rw [unack, sUnack]⟩
  unfold PendingFinReceiveBytes at bytesS ⊢
  rw [sNext, sEdge, sIrs, sRing, sEarly] at bytesS
  exact bytesS

#print axioms arrive_text_inorder_urgent_keeps_pending_fin

/-- When in-order text leaves the established receive phase open, the
native arrival retains its earlier FIN marker. -/
theorem arrive_text_inorder_keeps_pending_fin
    (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c final : conn.Conn B E} {seg : arrive.Seg} {bytes : Slice U8} {position textPos : U64}
    (state : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2) (sound : ColdMaskSound c)
    (ring : RingWf lwB c.recv_buffer)
    (runs : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val (c.recv.next.val +
        ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (fresh : c.recv.fin = false) (kept : TcpLayerArrive.KeptFin c)
    (edge : c.recv.edge.val < seq.LIMIT.val)
    (lifted : seq.lift_seq c.recv.next seg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((seg.flags &&& arrive.SYN) != 0#u8) = ok textPos)
    (inOrder : textPos.val ≤ c.recv.next.val)
    (hasText : c.recv.next.val - textPos.val < seg.text.val)
    (noFin : (seg.flags &&& arrive.FIN) = 0#u8)
    (noUrg : (seg.flags &&& arrive.URG) = 0#u8)
    (fit : seg.at.val + seg.text.val ≤ bytes.length)
    (run : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok final)
    (staysOpen : final.state = c.state ∨ CappedTextBeforeFinRun iR iM eR eM lwB lwE c seg textPos) :
    final.state = c.state ∧ final.recv.fin = false ∧ final.recv_cold = c.recv_cold ∧
    final.recv.urgent = c.recv.urgent ∧ final.reports = c.reports ∧
    TextHostFrame c final ∧ TextTimerFrame c final ∧
    ((∃ held ∈ TcpLayerSackInv.boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val) →
      final.recv.next.val < c.recv_cold.early_fin.val ∧
      (∃ held ∈ TcpLayerSackInv.boardOf (lwE.view final.early.rows) final.early.len,
        held.2 = c.recv_cold.early_fin.val) ∧
      PendingFinReceiveBytes iR iM eR eM lwB lwE c final seg bytes textPos ∧ final.ack_owed = true ∧
      final.recv.unacknowledged = core.num.U8.saturating_add c.recv.unacknowledged 1#u8) ∧
    ColdMaskSound final := by
  obtain ⟨whole, taken, takeRun, step, _, pending, stops⟩ :=
    take_text_inorder_kept_open_frame iR iM eR eM lwB lwE c seg bytes textPos
      state sound ring runs kept edge.le inOrder hasText fit
  have finalMask := step.sound
  have next := step.next
  obtain ⟨window, readWindow, width⟩ := receive_window_total iR iM eR eM c
  change window.val = c.recv.edge.val - c.recv.next.val at width
  have openWindow : window > 0#u64 := by
    change 0 < window.val
    rw [width]
    exact Nat.sub_pos_of_lt (kept.1.trans_lt kept.2)
  have nonempty : seg.text > 0#usize := by change 0 < seg.text.val; omega
  have noReset : ¬ taken.recv.next ≥ seq.LIMIT := Nat.not_le_of_gt (next.trans_lt edge)
  have noBit : ((0#u8) != 0#u8) = false := by decide
  have executed : arrive.Conn.arrive_text iR iM eR eM c seg bytes = ok taken := by
    unfold arrive.Conn.arrive_text
    have same : ({ c with incarnation.state := c.incarnation.state } : conn.Conn B E) = c := rfl
    rcases state with e | e | e <;>
    · change c.incarnation.state = _ at e
      rw [e] at same
      rw [e]
      simp only [bind_ok, uncurry_apply_pair, lifted, TcpLayerHas.has_eq, lift, textLifted, same,
        noUrg, noFin, noBit, Bool.false_and, Bool.false_eq_true, ↓reduceIte, nonempty, decide_true,
        Bool.true_and, readWindow, openWindow, takeRun, noReset]
  rw [run] at executed
  obtain rfl := TcpLayerArrive.ok_inj executed
  have stillOpen : final.state = c.state :=
    staysOpen.elim id (fun capped => stops capped)
  obtain ⟨heldFin, cold, urgent, reports, host, timers, backing⟩ :=
    pending fresh stillOpen
  exact ⟨stillOpen, heldFin, cold, urgent, reports, host, timers, backing noFin, finalMask⟩

#print axioms arrive_text_inorder_keeps_pending_fin

end ConnText

end TcpLayerTopCloseArriveTextSpec
