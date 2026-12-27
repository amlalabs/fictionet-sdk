import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import TcpProtoSpec.SendStream
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Arrive.AckOfSyn
import TcpLayer.Effect.Arrive.ArriveAckWith
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.Frames
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Effect.Conn.RefreshColdMask

/-! # `*_spec` lemmas for `arrive.Conn.ack_of_syn` and the head of `arrive_ack_with`

`ack_of_syn` handles the ACK that acknowledges our SYN (RFC 9293 section
3.10.7.4, SYN-RECEIVED): in SYN-RECEIVED it moves the row to ESTABLISHED, or
to FIN-WAIT-1 when a CLOSE queued a FIN, and in every state it takes the
window from the segment (SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ,
SND.WL2 <- SEG.ACK) and puts ssthresh at its initial value, then refreshes the
cold mask. `arrive_ack_with` calls it
in SYN-RECEIVED, and in any other state while SND.UNA = ISS, for an ACK that
advances SND.UNA; the rest of the fifth check is `accept_ack`.

* `refresh_cold_mask_deferred_spec`: `refresh_cold_mask` reads the old mask
  only through its deferred, initial-window, and limited-transmit bits.
* `refresh_cold_mask_again_spec`: refreshing a refreshed row changes nothing.
* `ack_of_syn_spec`: the row `ack_of_syn` hands to `refresh_cold_mask`.
* `ack_of_syn_other_spec`, `ack_of_syn_syn_recv_spec`: the resulting row.
* `arrive_ack_with_accept_spec`, `arrive_ack_with_syn_recv_accept_spec`: an
  in-range ACK reaches `accept_ack` with the row before or after `ack_of_syn`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopCloseArriveSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false

namespace TcpLayerTopCloseArriveAckOfSynSpec

/-- The scaled window of a segment: the shift succeeds and its value is
SEG.WND * 2 ^ shift when the shift is at most 14 (RFC 7323 section 2.3). -/
theorem window_shift_spec (w : U16) (sh : U8) (hsh : sh.val ≤ 14) :
    ∃ wnd : U64, (core.convert.num.FromU64U16.from w <<< sh) = ok wnd ∧
      wnd.val = w.val * 2 ^ sh.val := by
  have hw_lt : w.val < 65536 := by
    have hb := w.hBounds; simp [UScalarTy.numBits] at hb; omega
  have hcast : (core.convert.num.FromU64U16.from w).val = w.val :=
    core.convert.num.FromU64U16.from_val_eq w
  obtain ⟨wnd, hwnd, hwndv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec (x := core.convert.num.FromU64U16.from w)
      (y := sh) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
  refine ⟨wnd, hwnd, ?_⟩
  rw [hwndv, hcast, Nat.shiftLeft_eq]
  have hpow : 2 ^ sh.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hsh
  have hprod : w.val * 2 ^ sh.val < 2 ^ 64 := by
    have : w.val * 2 ^ sh.val ≤ 65535 * 2 ^ 14 := Nat.mul_le_mul (by omega) hpow
    omega
  exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def, UScalarTy.numBits] using hprod)

section conn
variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- `refresh_cold_mask` keeps the deferred, initial-window, and limited-transmit bits. -/
theorem refresh_cold_mask_kept (x : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok { x with incarnation.cold_mask := m }) :
    (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) = (x.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) := by
  obtain ⟨i, _, run, _, kept⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_eval iR iM eR eM x
  rw [run] at h
  have same := congrArg conn.Conn.cold_mask (TcpLayerArrive.ok_inj h)
  exact (congrArg (· &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) same).symm.trans kept

/-- `refresh_cold_mask` reads the old cold mask only through its
deferred, initial-window, and limited-transmit bits. -/
theorem refresh_cold_mask_deferred_spec (x : conn.Conn B E) (m : U8)
    (hu : (m &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED)) =
      (x.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))) :
    conn.Conn.refresh_cold_mask iR iM eR eM { x with incarnation.cold_mask := m } =
      conn.Conn.refresh_cold_mask iR iM eR eM x := by
  simp only [conn.Conn.refresh_cold_mask_eq]
  simp only [lift, bind_ok, hu]

/-- Refreshing the cold mask of a row whose mask was just refreshed returns
the row unchanged. -/
theorem refresh_cold_mask_again_spec (x : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok { x with incarnation.cold_mask := m }) :
    conn.Conn.refresh_cold_mask iR iM eR eM { x with incarnation.cold_mask := m } =
      ok { x with incarnation.cold_mask := m } := by
  rw [refresh_cold_mask_deferred_spec iR iM eR eM x _ (refresh_cold_mask_kept iR iM eR eM x m h), h]

/-- `TcpEffect.offeredWindow` read from the decoded SYN flag. -/
theorem offeredWindow_flags (shift : U8) (seg : arrive.Seg) :
    TcpEffect.offeredWindow shift seg = if (TcpProtoSpec.Flags.ofNat seg.flags.val).syn then
      seg.window.val else seg.window.val * 2 ^ shift.val := by
  have flag : ((seg.flags &&& arrive.SYN) != 0#u8) = (TcpProtoSpec.Flags.ofNat seg.flags.val).syn :=
    TcpLayerArrive.ok_inj ((TcpLayerHas.has_eq seg.flags arrive.SYN).symm.trans (TcpLayerArrive.has_syn seg.flags))
  unfold TcpEffect.offeredWindow
  rw [flag]

/-- `ack_of_syn` puts ssthresh at its initial value and writes SND.WND, SND.WL1, SND.WL2 and MAX.SND.WND (and, in
SYN-RECEIVED, the state and the changed flag), then refreshes the cold mask. -/
theorem ack_of_syn_spec (c : conn.Conn B E) (q : U32) (wnd ack pos : U64)
    (hpos : seq.lift_seq c.incarnation.recv.next q = ok pos) :
    (c.incarnation.state ≠ .SynReceived →
      arrive.Conn.ack_of_syn iR iM eR eM c q wnd ack =
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c with incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }) ∧
    (c.incarnation.state = .SynReceived →
      arrive.Conn.ack_of_syn iR iM eR eM c q wnd ack =
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true,
            incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }) := by
  refine ⟨fun hns => ?_, fun hsr => ?_⟩
  · obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      { c with incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }
    exact ((TcpEffect.ack_of_syn_effect iR iM eR eM _ _ _ _ _).mpr (.other hns hpos refresh)).trans
      refresh.symm
  · cases hf : c.incarnation.send.fin with
    | None =>
      obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
        { c with
          incarnation.state := .Established, changed := true
          incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }
      exact ((TcpEffect.ack_of_syn_effect iR iM eR eM _ _ _ _ _).mpr
        (.established hsr hf hpos refresh)).trans refresh.symm
    | Queued | Sent _ =>
      obtain ⟨m, refresh⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
        { c with
          incarnation.state := .FinWait1, changed := true
          incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }
      exact ((TcpEffect.ack_of_syn_effect iR iM eR eM _ _ _ _ _).mpr
        (.finWait1 hsr (by rw [hf]; nofun) hpos refresh)).trans refresh.symm

theorem max_if_val (wnd m : U64) :
    (if wnd > m then wnd else m).val = max m.val wnd.val := by
  split
  · rename_i h; have : m.val < wnd.val := h; omega
  · rename_i h; have : ¬ (m.val < wnd.val) := h; omega

/-- `ack_of_syn` outside SYN-RECEIVED: the window from the segment, MAX.SND.WND
raised to it, and a refreshed cold mask that keeps the deferred bit and is
sound. -/
theorem ack_of_syn_other_spec (c : conn.Conn B E) (q : U32) (wnd ack pos : U64)
    (hns : c.incarnation.state ≠ .SynReceived)
    (hpos : seq.lift_seq c.incarnation.recv.next q = ok pos) :
    ∃ (mw : U64) (cm : U8),
      mw = (if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window) ∧
      mw.val = max c.incarnation.send.max_window.val wnd.val ∧
      arrive.Conn.ack_of_syn iR iM eR eM c q wnd ack =
        ok { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
          { c with incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } =
        ok { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } := by
  obtain ⟨hother, -⟩ := ack_of_syn_spec iR iM eR eM c q wnd ack pos hpos
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM
    { c with incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }
  exact ⟨_, cm, rfl, max_if_val wnd c.incarnation.send.max_window, (hother hns).trans hcm, hcm, hdef, hsound⟩

/-- `ack_of_syn` in SYN-RECEIVED: ESTABLISHED, or FIN-WAIT-1 when a FIN is
queued, the window from the segment, MAX.SND.WND raised to it, and a refreshed
cold mask that keeps the deferred bit and is sound. -/
theorem ack_of_syn_syn_recv_spec (c : conn.Conn B E) (q : U32) (wnd ack pos : U64)
    (hsr : c.incarnation.state = .SynReceived)
    (hpos : seq.lift_seq c.incarnation.recv.next q = ok pos) :
    ∃ (mw : U64) (cm : U8),
      mw = (if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window) ∧
      mw.val = max c.incarnation.send.max_window.val wnd.val ∧
      arrive.Conn.ack_of_syn iR iM eR eM c q wnd ack =
        ok { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true,
            incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } =
        ok { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } := by
  obtain ⟨-, hsyn⟩ := ack_of_syn_spec iR iM eR eM c q wnd ack pos hpos
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM
    { c with
      incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
      changed := true,
      incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }
  exact ⟨_, cm, rfl, max_if_val wnd c.incarnation.send.max_window, (hsyn hsr).trans hcm, hcm, hdef, hsound⟩

/-- An in-range ACK outside SYN-RECEIVED reaches `accept_ack`: with the row as
it is, unless SND.UNA = ISS and the ACK advances SND.UNA; then with the row
`ack_of_syn` leaves (the window from the segment, RFC 9293 section 3.10.7.4). -/
theorem arrive_ack_with_accept_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack : U64)
    (hack : seq.lift_seq c.incarnation.send.una seg.ack = ok ack)
    (hin : TcpEffect.AckInside c ack)
    (hns : c.incarnation.state ≠ .SynReceived) :
    (¬ (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val) →
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack) ∧
    (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val →
      ∀ wnd pos : U64, seq.lift_seq c.incarnation.recv.next seg.seq = ok pos →
        arrive.Conn.offered_by iR iM eR eM c seg = ok wnd →
      ∃ cm : U8,
        conn.Conn.refresh_cold_mask iR iM eR eM
            { c with incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack } =
          ok { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack } ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack } ∧
        arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
          arrive.Conn.accept_ack iR iM eR eM
            { c with incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack }
            seg sack sack_len ack) := by
  refine ⟨fun hnt => ?_, fun ht wnd pos hpos hwnd => ?_⟩
  · have notDue : ¬ TcpEffect.AckOfSynDue c ack := fun h => hnt ⟨h.1.resolve_left hns, h.2⟩
    exact TcpEffect.arrive_ack_with_accept_kept iR iM eR eM c seg sack sack_len ack hack hin
      (fun h => hns h.1) notDue
  · obtain ⟨mw, cm, hmw, -, hrun, hcm, hdef, hsound⟩ :=
      ack_of_syn_other_spec iR iM eR eM c seg.seq wnd ack pos hns hpos
    subst hmw
    refine ⟨cm, hcm, hdef, hsound, ?_⟩
    rw [TcpEffect.arrive_ack_with_accept_due iR iM eR eM c seg sack sack_len ack hack hin
      (fun h => hns h.1) ⟨Or.inr ht.1, ht.2⟩, hwnd, bind_ok, hrun, bind_ok]
    rfl

/-- An in-range ACK in SYN-RECEIVED that advances SND.UNA reaches `accept_ack`
with the row `ack_of_syn` leaves: ESTABLISHED or FIN-WAIT-1 and the window from
the segment (RFC 9293 section 3.10.7.4). -/
theorem arrive_ack_with_syn_recv_accept_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack wnd pos : U64)
    (hack : seq.lift_seq c.incarnation.send.una seg.ack = ok ack)
    (hin : TcpEffect.AckInside c ack)
    (hsr : c.incarnation.state = .SynReceived) (hadv : c.incarnation.send.una.val < ack.val)
    (hpos : seq.lift_seq c.incarnation.recv.next seg.seq = ok pos)
    (hwnd : arrive.Conn.offered_by iR iM eR eM c seg = ok wnd) :
    ∃ (mw : U64) (cm : U8),
      mw = (if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window) ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true,
            incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } =
        ok { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } } ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        arrive.Conn.accept_ack iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true, incarnation.cold_mask := cm, incarnation.congestion := TcpEffect.initialThreshold c.incarnation.congestion, incarnation.send := { TcpEffect.ackOfSynSend c.incarnation.send wnd pos ack with max_window := mw } }
          seg sack sack_len ack := by
  obtain ⟨mw, cm, hmw, -, hrun, hcm, hdef, hsound⟩ :=
    ack_of_syn_syn_recv_spec iR iM eR eM c seg.seq wnd ack pos hsr hpos
  refine ⟨mw, cm, hmw, hcm, hdef, hsound, ?_⟩
  rw [TcpEffect.arrive_ack_with_accept_due iR iM eR eM c seg sack sack_len ack hack hin
    (fun h => by have := h.2; omega) ⟨Or.inl hsr, hadv⟩, hwnd, bind_ok, hrun, bind_ok]

end conn

#print axioms TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_again_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_other_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_syn_recv_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_syn_recv_accept_spec

end TcpLayerTopCloseArriveAckOfSynSpec
