import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.ArriveRfc
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveResetSyncSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.General.Predicted.LiftAt
import TcpLayer.Lemmas.Data.General.Predicted.Rxw
import TcpLayer.Lemmas.Data.General.Predicted.Rxw.Keeps
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Data.General.Predicted.Window
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Effect.Alive.FinWait2
import TcpLayer.Effect.Alive.IdleOn
import TcpLayer.Effect.Arrive.AcceptAck
import TcpLayer.Effect.Arrive.AfterAck
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Effect.Arrive.ArriveOpenGeneral
import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith
import TcpLayer.Effect.Arrive.ArriveText
import TcpLayer.Effect.Arrive.PawsRejects

/-! # The general path on a predicted pure ACK outside ESTABLISHED

`Tcp::take_predicted_state_ack` (crates/layers/tcp/src/lib.rs) takes a pure ACK (no
text, control bits exactly ACK among SYN, RST, FIN, URG, ECE and CWR, at
RCV.NXT, PAWS keeping it, SND.UNA < SEG.ACK <= SND.MAX, both windows open,
the idle probe off and no keep-alive outstanding) on a row in SYN-RECEIVED,
FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK, and makes the general path's
steps for it in the general path's order: `ack_of_syn` when it is due, the
window fields and MAX.SND.WND, `advance_una`, `take_window` with the old
SND.UNA, then `after_ack`.

* `arrive_text_at_next`: `arrive_text` on a segment at RCV.NXT with no text
  and none of SYN, FIN or URG, in any state: nothing but the reset past the
  sequence-space limit.
* `after_ack_go_keeps`: `after_ack` on a row with the idle probe off answers
  `Go` with the idle probe still off, the keep-alive mark and the receiving
  side kept and the row not CLOSED, or answers `Drop`.
* `arrive_open_general_ack_state`: on such a row and segment,
  `arrive_open_general` answers `Reply::None` and the row `take_predicted_state_ack`
  writes: on `Go`, TS.Recent as `tsAfter` sets it and `owes` raised when the
  row owes a segment (`owedAfter`); on `Drop`, `owes` raised when an ACK is
  owed.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedAckState

open TcpLayerArrive (ok_inj bind_ok_inv uscalar_lt_iff uscalar_le_iff)
open TcpLayerAcceptable (ok_of_spec acceptable_spec)
open TcpLayerTopDataGeneralPredicted (lift_at lifted_self ne_zero_of_gt)
open TcpLayerTopDataGeneralPredictedSpec TcpLayerTopDataGeneralPredictedRxw

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- The row after the `Go` tail's last step: `owes` raised when the row owes
a segment with `u` octets unsent. -/
def owedAfter (x : conn.Conn B E) (u : U64) : conn.Conn B E :=
  if TcpEffect.moreOwed x u then { x with owes := true } else x

/-- `arrive_text` on a segment at RCV.NXT with no text and none of SYN, FIN
or URG, in any state: nothing but the reset past the sequence-space limit. -/
theorem arrive_text_at_next (x : conn.Conn B E) (seg : arrive.Seg) (bytes : Slice U8)
    (hsyn : arrive.has seg.flags arrive.SYN = ok false)
    (hfin : arrive.has seg.flags arrive.FIN = ok false)
    (hurg : arrive.has seg.flags arrive.URG = ok false)
    (hpos : seq.lift_seq x.recv.next seg.seq = ok x.recv.next)
    (htz : ¬ seg.text > 0#usize) :
    arrive.Conn.arrive_text iR iM eR eM x seg bytes =
      (if x.recv.next >= seq.LIMIT then arrive.Conn.reset iR iM eR eM x else ok x) := by
  have textAt : x.recv.next + core.convert.num.FromU64Bool.from false = ok x.recv.next := by
    rw [from_false, add_zero_ok]
  have empty : seg.text = 0#usize := by scalar_tac
  cases takes : TcpEffect.takesText x.incarnation.state
  · exact TcpEffect.arrive_text_limit_eq iR iM eR eM hpos hsyn textAt
      (.kept hurg (Or.inl rfl)) (.ignored takes) (.kept hfin (Or.inl rfl))
  · exact TcpEffect.arrive_text_limit_eq iR iM eR eM hpos hsyn textAt
      (.kept hurg (Or.inl rfl)) (.atNext takes empty rfl) (.kept hfin (Or.inl rfl))

/-- `after_ack` on a row with the idle probe off and not CLOSED: `Go` with the
idle probe still off, the keep-alive mark and the receiving side kept and the
row not CLOSED, or `Drop`. -/
theorem after_ack_go_keeps (y w : conn.Conn B E) (st : arrive.Step)
    (hid : y.incarnation.idle = .Off) (hlive : y.incarnation.state ≠ .Closed)
    (h : arrive.Conn.after_ack iR iM eR eM y = ok (st, w)) :
    (st = .Go ∧ w.incarnation.idle = .Off ∧
      w.incarnation.last_keep_alive = y.incarnation.last_keep_alive ∧
      w.incarnation.recv = y.incarnation.recv ∧ w.incarnation.state ≠ .Closed) ∨ st = .Drop := by
  cases TcpEffect.after_ack_to_run iR iM eR eM h with
  | unchanged _ => exact Or.inl ⟨rfl, hid, rfl, rfl, hlive⟩
  | fin_wait_1_idle_on _ _ fin_arm idle_ok _ =>
    rw [TcpEffect.arm_fin_wait_2_eq, Result.ok.injEq] at fin_arm
    subst fin_arm
    obtain ⟨timers, marker, shape⟩ := TcpEffect.armedFinWait2_row_shape (TcpEffect.afterAckFinWait2 y)
    have off : (TcpEffect.armedFinWait2 (TcpEffect.afterAckFinWait2 y)).incarnation.idle = .Off := by
      rw [shape]; exact hid
    rw [TcpLayerIdleOn.idle_on_of_off iR iM eR eM off] at idle_ok
    cases ok_inj idle_ok
  | fin_wait_1_idle_off _ _ fin_arm _ =>
    rw [TcpEffect.arm_fin_wait_2_eq, Result.ok.injEq] at fin_arm
    subst fin_arm
    obtain ⟨timers, marker, shape⟩ := TcpEffect.armedFinWait2_row_shape (TcpEffect.afterAckFinWait2 y)
    refine Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩ <;> rw [shape]
    · exact hid
    · exact conn.State.noConfusion
  | closing _ _ enter =>
    obtain ⟨t, run, -⟩ := TcpLayerTopDataArriveAck.conn_enter_time_wait_spec iR iM eR eM y y.now
    rw [run] at enter
    cases ok_inj enter
    exact Or.inl ⟨rfl, hid, rfl, rfl, conn.State.noConfusion⟩
  | last_ack _ _ _ => exact Or.inr rfl

/-- `ack_of_syn`, when it ran, keeps what the rest of the ACK check reads:
the receiving side, the idle probe, the keep-alive mark, the agreed options,
SND.UNA, SND.MAX, the FIN; the send window it writes is the segment's,
scaled, and it moves SYN-RECEIVED to ESTABLISHED or FIN-WAIT-1. -/
theorem opened_keeps (c c1 : conn.Conn B E) (seg : arrive.Seg) (ack wnd : U64)
    (hpos : seq.lift_seq c.incarnation.recv.next seg.seq = ok c.incarnation.recv.next)
    (hwnd : TcpEffect.offeredBy c seg = ok wnd)
    (hopen : TcpEffect.ArriveAckWithOpened iR iM eR eM c seg ack c1) :
    c1.incarnation.recv = c.incarnation.recv ∧ c1.incarnation.idle = c.incarnation.idle ∧
      c1.incarnation.last_keep_alive = c.incarnation.last_keep_alive ∧
      c1.incarnation.agreed = c.incarnation.agreed ∧
      c1.incarnation.send.una = c.incarnation.send.una ∧
      c1.incarnation.send.max = c.incarnation.send.max ∧
      c1.incarnation.send.iss = c.incarnation.send.iss ∧
      c1.incarnation.send.fin = c.incarnation.send.fin ∧
      (c1.incarnation.send.window = wnd ∨ c1 = c) ∧
      (c1.incarnation.state = c.incarnation.state ∨
        (c.incarnation.state = .SynReceived ∧
          (c1.incarnation.state = .Established ∨ c1.incarnation.state = .FinWait1))) := by
  cases hopen with
  | kept notDue =>
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl rfl⟩
  | ackOfSyn due offered_ok run =>
    cases ok_inj (offered_ok.symm.trans hwnd)
    by_cases hsr : c.incarnation.state = .SynReceived
    · obtain ⟨mw, cm, -, -, heq, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_syn_recv_spec iR iM eR eM c seg.seq wnd
          ack _ hsr hpos
      rw [heq] at run
      cases ok_inj run
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr ⟨hsr, ?_⟩⟩
      cases c.incarnation.send.fin <;> simp
    · obtain ⟨mw, cm, -, -, heq, -⟩ :=
        TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_other_spec iR iM eR eM c seg.seq wnd
          ack _ hsr hpos
      rw [heq] at run
      cases ok_inj run
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inl rfl⟩

/-- The checks before the ACK check pass on a predicted pure ACK at RCV.NXT
whose ACK is past SND.UNA: no RST, this end's SYN,ACK has gone, PAWS keeps it,
it is acceptable at RCV.NXT, and it carries ACK and neither SYN nor URG. -/
theorem ack_state_checks (c : conn.Conn B E) (seg : arrive.Seg) (ack : U64)
    (hnext_lo : 4294967296 ≤ c.incarnation.recv.next.val)
    (hnext_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hwnd : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hseq : seq.wire c.incarnation.recv.next = ok seg.seq)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (htz : ¬ seg.text > 0#usize)
    (hlt : c.incarnation.send.una < ack) (hle : ack ≤ c.incarnation.send.max) :
    ∃ L wn, TcpEffect.OpenChecks iR iM eR eM c seg
      ⟨false, L, false, wn, true, c.incarnation.recv.next, false, true, false⟩ := by
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨hsyn, hrst, hfin, hurg, hece, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hpos : seq.lift_seq c.incarnation.recv.next seg.seq = ok c.incarnation.recv.next :=
    lift_at _ _ hnext_lo (by omega) hseq
  have hltv : c.incarnation.send.una.val < ack.val := (uscalar_lt_iff _ _).mp hlt
  have hlev : ack.val ≤ c.incarnation.send.max.val := (uscalar_le_iff _ _).mp hle
  have ht0 : seg.text.val = 0 := by
    have : ¬ (0 < seg.text.val) := fun h0 => htz ((uscalar_lt_iff _ _).mpr (by simpa using h0))
    omega
  obtain ⟨hfin0, hsyn0, -, -⟩ := TcpLayerArrive.predicted_flags_bits seg.flags hflg
  obtain ⟨L, hlen, hLv⟩ := ok_of_spec (TcpLayerArrive.segment_length_spec seg (by omega))
  simp only [hfin0, hsyn0, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hLv
  obtain ⟨wn, hwn, hwnv⟩ := TcpLayerTopDataUser.receive_window_spec iR iM eR eM c
  change wn.val = c.incarnation.recv.edge.val - c.incarnation.recv.next.val at hwnv
  obtain ⟨b, hacc, hbv⟩ := ok_of_spec
    (acceptable_spec c.incarnation.recv.next wn seg.seq L hnext_lo (by omega) (by omega) (by omega))
  have hb : b = true := by
    rw [hbv]
    have hL0 : L.val = 0 := by omega
    simp only [TcpLayerAcceptable.nativeOk, hL0, ↓reduceIte, lifted_self _ _ hnext_lo hseq,
      decide_eq_true_eq]
    exact ⟨Nat.le_refl _, by omega⟩
  subst hb
  have hmax_iss : c.incarnation.send.max ≠ c.incarnation.send.iss := by
    intro e
    have := congrArg UScalar.val e
    omega
  exact ⟨L, wn, hrst, TcpLayerArrive.syn_ack_unsent_false iR iM eR eM c (.inr hmax_iss), hlen,
    (TcpLayerArrive.paws_rejects_eq iR iM eR eM c seg).trans
      ((TcpLayerArrive.paws_rejects_fields_eq iR iM eR eM c seg.flags seg.stamps).symm.trans hpaws),
    hwn, hacc, hpos, hsyn, hackb, hurg⟩

/-- The general path on a predicted pure ACK on a row in SYN-RECEIVED,
FIN-WAIT-1, CLOSE-WAIT, CLOSING or LAST-ACK: `arrive_ack_with` answers
`after_ack`'s step and row, the row `after_ack` reads holds the FIN as it was, and `arrive_open_general` answers
`Reply::None` and the row the predicted steps give (`ack_of_syn` when due,
then `advance_una` after the window fields and MAX.SND.WND, `take_window` with
the old SND.UNA and `after_ack`): on `Go`, TS.Recent as `tsAfter` sets it and
`owes` raised when the row owes a segment; on `Drop`, `owes` raised when an
ACK is owed. -/
theorem arrive_open_general_ack_state (c c1 z y w : conn.Conn B E) (seg : arrive.Seg)
    (bytes : Slice U8) (ack off : U64) (st : arrive.Step)
    -- the open row
    (hnext_lo : 4294967296 ≤ c.incarnation.recv.next.val)
    (hnext_lim : c.incarnation.recv.next.val < seq.LIMIT.val)
    (hwnd : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 1073741824)
    (hiss_una : c.incarnation.send.iss.val ≤ c.incarnation.send.una.val)
    (hshift : c.incarnation.agreed.send_shift.val ≤ 14)
    -- the prediction
    (hst : c.incarnation.state = .SynReceived ∨ c.incarnation.state = .FinWait1 ∨
      c.incarnation.state = .CloseWait ∨ c.incarnation.state = .Closing ∨
      c.incarnation.state = .LastAck)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hseq : seq.wire c.incarnation.recv.next = ok seg.seq)
    (hid : c.incarnation.idle = .Off) (hka : c.incarnation.last_keep_alive = seq.FAR)
    (hsw : c.incarnation.send.window > 0#u64) (hwin : seg.window > 0#u16)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (htz : ¬ seg.text > 0#usize)
    (hlu : seq.lift_seq c.incarnation.send.una seg.ack = ok ack)
    (hlt : c.incarnation.send.una < ack) (hle : ack ≤ c.incarnation.send.max)
    -- the predicted steps
    (hopen : TcpEffect.ArriveAckWithOpened iR iM eR eM c seg ack c1)
    (hoff : core.convert.num.FromU64U16.from seg.window <<< c1.incarnation.agreed.send_shift = ok off)
    (hz : arrive.Conn.advance_una iR iM eR eM
      { c1 with
        incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
        incarnation.send := { c1.incarnation.send with
          max_window := if off > c1.incarnation.send.max_window then off
            else c1.incarnation.send.max_window } }
      ack seg.stamps = ok z)
    (hy : arrive.Conn.take_window iR iM eR eM z z.incarnation.recv.next c1.incarnation.send.una ack off =
      ok y)
    (hw : arrive.Conn.after_ack iR iM eR eM y = ok (st, w)) :
    arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (st, w) ∧
    y.incarnation.send.fin = c.incarnation.send.fin ∧
    (y.incarnation.state = c.incarnation.state ∨ y.incarnation.state = .Established ∨
      y.incarnation.state = .FinWait1) ∧
    ((st = .Go ∧ ∃ u, conn.Conn.unsent iR iM eR eM (tsAfter w seg.stamps) = ok u ∧
      arrive.Conn.arrive_open_general iR iM eR eM c seg bytes =
        ok (.None, owedAfter (tsAfter w seg.stamps) u)) ∨
    (st = .Drop ∧ arrive.Conn.arrive_open_general iR iM eR eM c seg bytes =
      ok (.None, { w with owes := w.incarnation.ack_owed || w.owes }))) := by
  have hlimv : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨hsyn, hrst, hfin, hurg, hece, hcwr, hackb⟩ := pred_has seg.flags hflg
  have hpos : seq.lift_seq c.incarnation.recv.next seg.seq = ok c.incarnation.recv.next :=
    lift_at _ _ hnext_lo (by omega) hseq
  obtain ⟨wnd, hwnd0, hwndv⟩ :=
    TcpLayerTopCloseArriveAckOfSynSpec.window_shift_spec seg.window c.incarnation.agreed.send_shift hshift
  have noSyn : ((seg.flags &&& arrive.SYN) != 0#u8) = false :=
    ok_inj ((TcpLayerHas.has_eq _ _).symm.trans hsyn)
  obtain ⟨h1recv, h1idle, h1ka, h1ag, h1una, h1max, h1iss, h1fin, h1win, h1st⟩ :=
    opened_keeps iR iM eR eM c c1 seg ack wnd hpos
      ((TcpEffect.offeredBy_of_no_syn c seg noSyn).trans hwnd0) hopen
  have hoffw : off = wnd := by
    rw [h1ag] at hoff; exact ok_inj (hoff.symm.trans hwnd0)
  subst hoffw
  have hoff0 : off ≠ 0#u64 := by
    intro h0
    have hv : off.val = 0 := by rw [h0]; rfl
    have hf' : 0 < seg.window.val := by scalar_tac
    have : 0 < seg.window.val * 2 ^ c.incarnation.agreed.send_shift.val :=
      Nat.mul_pos hf' (Nat.two_pow_pos _)
    omega
  have h1w0 : c1.incarnation.send.window ≠ 0#u64 := by
    rcases h1win with e | e
    · rw [e]; exact hoff0
    · rw [e]; exact ne_zero_of_gt _ hsw
  have h1nt : c1.incarnation.state ≠ .TimeWait ∧ c1.incarnation.state ≠ .Closed := by
    rcases h1st with e | ⟨-, e | e⟩
    · rw [e]
      rcases hst with e' | e' | e' | e' | e' <;> rw [e'] <;> exact ⟨nofun, nofun⟩
    · rw [e]; exact ⟨nofun, nofun⟩
    · rw [e]; exact ⟨nofun, nofun⟩
  -- what `advance_una` and `take_window` keep
  obtain ⟨hzw, hzfin, hzid, hzst, hzrecv, hzag, hzmax⟩ :=
    advance_una_keeps iR iM eR eM _ z ack seg.stamps hz
  have hzka := advance_una_keeps_keep_alive iR iM eR eM _ z ack seg.stamps hz
  obtain ⟨hyst, hyid, hyfin, hyag, hyrecv, hymax, hyuna⟩ :=
    TcpLayerTopDataGeneralPredictedWindow.take_window_frame iR iM eR eM _ _ _ _ _ _ hy
  have hyka := TcpLayerTopDataGeneralPredictedWindow.take_window_keep_alive iR iM eR eM _ _ _ _ _ _ hy
  have hzr : z.incarnation.recv = c.incarnation.recv := hzrecv.trans h1recv
  have hzm : z.incarnation.send.max = c.incarnation.send.max := hzmax.trans h1max
  have hzw0 : z.incarnation.send.window ≠ 0#u64 := by
    have e : z.incarnation.send.window = c1.incarnation.send.window := hzw
    rw [e]; exact h1w0
  have hy0 : y.incarnation.send.window = 0#u64 → alive.Conn.zwp_acked iR iM eR eM y = ok y :=
    TcpLayerTopDataGeneralPredictedWindow.take_window_zero iR iM eR eM _ _ _ _ _ _ hy hoff0 hzw0
  have hyid' : y.incarnation.idle = .Off := hyid.trans (hzid.trans (h1idle.trans hid))
  have hylive : y.incarnation.state ≠ .Closed := by
    have e : y.incarnation.state = c1.incarnation.state := hyst.trans hzst
    rw [e]; exact h1nt.2
  -- the window fields are written after `advance_una` on the general path
  have hz' : arrive.Conn.advance_una iR iM eR eM
      (rxw true seg.window { c1 with incarnation.send := { c1.incarnation.send with
        max_window := if off > c1.incarnation.send.max_window then off
          else c1.incarnation.send.max_window } })
      ack seg.stamps = ok z := hz
  have hz0 : arrive.Conn.advance_una iR iM eR eM
      { c1 with incarnation.send := { c1.incarnation.send with
        max_window := if off > c1.incarnation.send.max_window then off
          else c1.incarnation.send.max_window } }
      ack seg.stamps = ok (rxw c1.incarnation.has_rx_ack_window c1.incarnation.last_rx_ack_window z) := by
    have := advance_una_rxw iR iM eR eM _ _ ack seg.stamps c1.incarnation.has_rx_ack_window
      c1.incarnation.last_rx_ack_window hz'
    rw [rxw_rxw] at this
    exact this
  have hzz : z = rxw true seg.window z := by
    have := advance_una_rxw iR iM eR eM _ _ ack seg.stamps true seg.window hz'
    rw [rxw_rxw, hz'] at this
    exact ok_inj this
  have ha : arrive.Conn.advance_una_inner iR iM eR eM (TcpEffect.acceptAckStart c1 off) ack seg.stamps false =
      ok (rxw c1.incarnation.has_rx_ack_window c1.incarnation.last_rx_ack_window z) := by
    have h := hz0; rw [advance_una_eq] at h; exact h
  have hece0 : (seg.flags &&& arrive.ECE) = 0#u8 := by
    rw [TcpLayerHas.has_eq] at hece
    by_contra hne
    have htrue : ((seg.flags &&& arrive.ECE) != 0#u8) = true := bne_iff_ne.mpr hne
    rw [htrue] at hece
    cases ok_inj hece
  have hltv : c.incarnation.send.una.val < ack.val := (uscalar_lt_iff _ _).mp hlt
  have hlev : ack.val ≤ c.incarnation.send.max.val := (uscalar_le_iff _ _).mp hle
  -- the ACK check answers `after_ack`'s step and row
  have hzwp : TcpEffect.AcceptAckZwp iR iM eR eM
      (rxw c1.incarnation.has_rx_ack_window c1.incarnation.last_rx_ack_window z)
      (TcpEffect.resendIntoClosed y) y := by
    rw [TcpLayerTopDataGeneralPredictedWindow.take_window_resend iR iM eR eM hy
      (advance_una_inner_answered iR iM eR eM hz)]
    by_cases hyz : y.incarnation.send.window = 0#u64
    · exact .acked (Or.inr hyz) (hy0 hyz)
    · exact .keep ⟨hzw0, hyz⟩
  have haccept : arrive.Conn.accept_ack iR iM eR eM c1 seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 ack = ok (st, w) := by
    refine (TcpEffect.accept_ack_effect iR iM eR eM c1 seg _ 0#u8 ack (st, w)).mpr ?_
    refine .active ((TcpEffect.offeredBy_of_no_syn _ seg noSyn).trans hoff) h1nt.1 (.skip (Or.inl rfl)) (.plain (Or.inr hece0))
      (.advance ?_ ?_ ha) (.keep (Or.inl rfl)) (.take (position := c.incarnation.recv.next) ?_ ?_ ?_ ?_) hzwp
      (.off (idle_on_off iR iM eR eM y hyid')) hw
    · show c1.incarnation.send.una < ack
      rw [h1una]; exact hlt
    · show ack ≤ c1.incarnation.send.max
      rw [h1max]; exact hle
    · show c1.incarnation.send.una ≤ ack
      rw [h1una]; exact (uscalar_le_iff _ _).mpr (Nat.le_of_lt hltv)
    · show ack ≤ z.incarnation.send.max
      rw [hzm]; exact hle
    · show seq.lift_seq z.incarnation.recv.next seg.seq = ok c.incarnation.recv.next
      rw [hzr]; exact hpos
    · show arrive.Conn.take_window iR iM eR eM
        (rxw true seg.window (rxw c1.incarnation.has_rx_ack_window c1.incarnation.last_rx_ack_window z))
        c.incarnation.recv.next c1.incarnation.send.una ack off = ok y
      rw [rxw_rxw, ← hzz]
      rw [hzr] at hy
      exact hy
  have inside : TcpEffect.AckInside c ack := TcpEffect.AckInside.of_una_le (Nat.le_of_lt hltv) hlev
  have fresh : ¬ (c.incarnation.state = conn.State.SynReceived ∧
      ack.val ≤ c.incarnation.send.una.val) := fun h => by omega
  have hack : arrive.Conn.arrive_ack_with iR iM eR eM c seg
      (Array.repeat 4#usize { left := 0#u32, right := 0#u32 }) 0#u8 = ok (st, w) :=
    TcpEffect.arrive_ack_with_of_run iR iM eR eM (.accept hlu inside fresh hopen haccept)
  refine ⟨hack, hyfin.trans (hzfin.trans h1fin),
    h1st.imp ((hyst.trans hzst).trans ·) fun moved => moved.2.imp ((hyst.trans hzst).trans ·)
      ((hyst.trans hzst).trans ·), ?_⟩
  -- the checks before the ACK
  obtain ⟨L, wn, checks⟩ := ack_state_checks iR iM eR eM c seg ack hnext_lo hnext_lim hwnd hiss_una
    hflg hseq hpaws htz hlt hle
  rw [TcpEffect.arrive_open_general_eq]
  rcases after_ack_go_keeps iR iM eR eM y w st hyid' hylive hw with
    ⟨rfl, hwid, hwka, hwrecv, hwlive⟩ | rfl
  · -- `Go`: the tail
    left
    refine ⟨rfl, ?_⟩
    have hwka' : w.incarnation.last_keep_alive = seq.FAR :=
      hwka.trans (hyka.trans (hzka.trans (h1ka.trans hka)))
    have hwrecv' : w.incarnation.recv = c.incarnation.recv :=
      hwrecv.trans (hyrecv.trans hzr)
    have hxrecv : (tsAfter w seg.stamps).incarnation.recv = c.incarnation.recv := by
      rw [tsAfter_frame]; exact hwrecv'
    have hxst : (tsAfter w seg.stamps).incarnation.state = w.incarnation.state := by
      rw [tsAfter_frame]
    obtain ⟨u, hu, -⟩ := TcpLayerTopCloseArriveSyncSpec.conn_unsent_spec iR iM eR eM (tsAfter w seg.stamps)
    refine ⟨u, hu, ?_⟩
    have hposw : seq.lift_seq w.incarnation.recv.next seg.seq = ok w.incarnation.recv.next := by
      rw [hwrecv']; exact hpos
    have hposx : seq.lift_seq (tsAfter w seg.stamps).incarnation.recv.next seg.seq =
        ok (tsAfter w seg.stamps).incarnation.recv.next := by
      rw [hxrecv]; exact hpos
    have hbelow : ¬ ((tsAfter w seg.stamps).incarnation.recv.next >= seq.LIMIT) := by
      intro hge
      have := (uscalar_le_iff _ _).mp hge
      rw [hxrecv] at this
      omega
    have htext : arrive.Conn.arrive_text iR iM eR eM (tsAfter w seg.stamps) seg bytes =
        ok (tsAfter w seg.stamps) := by
      rw [arrive_text_at_next iR iM eR eM (tsAfter w seg.stamps) seg bytes hsyn hfin hurg hposx htz]
      simp only [hbelow, ↓reduceIte]
    have stamp : TcpEffect.GoStamp iR iM eR eM w seg true (tsAfter w seg.stamps) := by
      cases hs : w.incarnation.agreed.stamps
      · rw [tsAfter_off w seg.stamps hs]
        exact .kept (Or.inr hs)
      · exact .noted rfl hs (note_timestamp_eq iR iM eR eM w seg hs hposw)
    have owes : TcpEffect.GoOwes iR iM eR eM (TcpEffect.answerOutside true L (tsAfter w seg.stamps))
        (owedAfter (tsAfter w seg.stamps) u) := by
      show TcpEffect.GoOwes iR iM eR eM (tsAfter w seg.stamps)
        (if TcpEffect.moreOwed (tsAfter w seg.stamps) u then { tsAfter w seg.stamps with owes := true }
          else tsAfter w seg.stamps)
      exact .live (by rw [hxst]; exact hwlive) hu
    exact (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes _ 0#u8 false .None
      (owedAfter (tsAfter w seg.stamps) u)).mpr
      (.go checks rfl rfl rfl rfl hack
        (.run (TcpLayerHeard.heard_off_far iR iM eR eM w w.now hwid hwka') stamp hcwr
          (.unmarked (Or.inl rfl)) hsyn rfl (by rw [TcpEffect.ecnCleared_no_cwr]; exact htext) owes))
  · -- `Drop`: LAST-ACK closed
    right
    refine ⟨rfl, ?_⟩
    exact (TcpEffect.arrive_open_general_with_effect iR iM eR eM c seg bytes _ 0#u8 false .None
      { w with owes := w.incarnation.ack_owed || w.owes }).mpr
      (.stopped checks rfl rfl rfl rfl hack nofun)

end TcpLayerTopDataGeneralPredictedAckState

#print axioms TcpLayerTopDataGeneralPredictedAckState.arrive_open_general_ack_state
