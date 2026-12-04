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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval

/-! # `*_spec` lemmas for `arrive.Conn.ack_of_syn` and the head of `arrive_ack_with`

`ack_of_syn` handles the ACK that acknowledges our SYN (RFC 9293 section
3.10.7.4, SYN-RECEIVED): in SYN-RECEIVED it moves the row to ESTABLISHED, or
to FIN-WAIT-1 when a CLOSE queued a FIN, and in every state it takes the
window from the segment (SND.WND <- SEG.WND, SND.WL1 <- SEG.SEQ,
SND.WL2 <- SEG.ACK), then refreshes the cold mask. `arrive_ack_with` calls it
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

/-- The two widenings of a 16-bit window field to 64 bits agree. -/
theorem cast_window_eq (w : U16) :
    UScalar.cast .U64 w = core.convert.num.FromU64U16.from w := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, core.convert.num.FromU64U16.from_val_eq]
  have hb := w.hBounds
  simp only [UScalarTy.numBits] at hb ⊢
  omega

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
  unfold conn.Conn.refresh_cold_mask
  simp only [lift, bind_ok, hu]

/-- Refreshing the cold mask of a row whose mask was just refreshed returns
the row unchanged. -/
theorem refresh_cold_mask_again_spec (x : conn.Conn B E) (m : U8)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM x = ok { x with incarnation.cold_mask := m }) :
    conn.Conn.refresh_cold_mask iR iM eR eM { x with incarnation.cold_mask := m } =
      ok { x with incarnation.cold_mask := m } := by
  rw [refresh_cold_mask_deferred_spec iR iM eR eM x _ (refresh_cold_mask_kept iR iM eR eM x m h), h]

/-- `ack_of_syn` writes SND.WND, SND.WL1, SND.WL2 and MAX.SND.WND (and, in
SYN-RECEIVED, the state and the changed flag), then refreshes the cold mask. -/
theorem ack_of_syn_spec (c : conn.Conn B E) (q : U32) (w : U16) (ack wnd pos : U64)
    (hpos : seq.lift_seq c.incarnation.recv.next q = ok pos)
    (hwnd : (core.convert.num.FromU64U16.from w <<< c.incarnation.agreed.send_shift) = ok wnd) :
    (c.incarnation.state ≠ .SynReceived →
      arrive.Conn.ack_of_syn iR iM eR eM c q w ack =
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c with incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } }) ∧
    (c.incarnation.state = .SynReceived →
      arrive.Conn.ack_of_syn iR iM eR eM c q w ack =
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true,
            incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } }) := by
  rw [← cast_window_eq] at hwnd
  refine ⟨fun hns => ?_, fun hsr => ?_⟩
  · unfold arrive.Conn.ack_of_syn
    by_cases hgt : wnd > c.incarnation.send.max_window <;>
      cases hst : c.incarnation.state <;>
      first
      | exact absurd hst hns
      | simp only [hst, hgt, hpos, hwnd, lift, bind_ok, uncurry_apply_pair, Bool.false_eq_true,
          ↓reduceIte]
  · unfold arrive.Conn.ack_of_syn
    by_cases hgt : wnd > c.incarnation.send.max_window <;>
      cases hf : c.incarnation.send.fin <;>
      simp only [hsr, hf, hgt, hpos, hwnd, lift, bind_ok, uncurry_apply_pair,
        Bool.false_eq_true, ↓reduceIte]

theorem max_if_val (wnd m : U64) :
    (if wnd > m then wnd else m).val = max m.val wnd.val := by
  split
  · rename_i h; have : m.val < wnd.val := h; omega
  · rename_i h; have : ¬ (m.val < wnd.val) := h; omega

/-- `ack_of_syn` outside SYN-RECEIVED: the window from the segment, MAX.SND.WND
raised to it, and a refreshed cold mask that keeps the deferred bit and is
sound. -/
theorem ack_of_syn_other_spec (c : conn.Conn B E) (q : U32) (w : U16) (ack wnd pos : U64)
    (hns : c.incarnation.state ≠ .SynReceived)
    (hpos : seq.lift_seq c.incarnation.recv.next q = ok pos)
    (hwnd : (core.convert.num.FromU64U16.from w <<< c.incarnation.agreed.send_shift) = ok wnd) :
    ∃ (mw : U64) (cm : U8),
      mw = (if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window) ∧
      mw.val = max c.incarnation.send.max_window.val wnd.val ∧
      arrive.Conn.ack_of_syn iR iM eR eM c q w ack =
        ok { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
          { c with incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } =
        ok { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } := by
  obtain ⟨hother, -⟩ := ack_of_syn_spec iR iM eR eM c q w ack wnd pos hpos hwnd
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM
    { c with incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } }
  exact ⟨_, cm, rfl, max_if_val wnd c.incarnation.send.max_window, (hother hns).trans hcm, hcm, hdef, hsound⟩

/-- `ack_of_syn` in SYN-RECEIVED: ESTABLISHED, or FIN-WAIT-1 when a FIN is
queued, the window from the segment, MAX.SND.WND raised to it, and a refreshed
cold mask that keeps the deferred bit and is sound. -/
theorem ack_of_syn_syn_recv_spec (c : conn.Conn B E) (q : U32) (w : U16) (ack wnd pos : U64)
    (hsr : c.incarnation.state = .SynReceived)
    (hpos : seq.lift_seq c.incarnation.recv.next q = ok pos)
    (hwnd : (core.convert.num.FromU64U16.from w <<< c.incarnation.agreed.send_shift) = ok wnd) :
    ∃ (mw : U64) (cm : U8),
      mw = (if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window) ∧
      mw.val = max c.incarnation.send.max_window.val wnd.val ∧
      arrive.Conn.ack_of_syn iR iM eR eM c q w ack =
        ok { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true,
            incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } =
        ok { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } := by
  obtain ⟨-, hsyn⟩ := ack_of_syn_spec iR iM eR eM c q w ack wnd pos hpos hwnd
  obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM
    { c with
      incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
      changed := true,
      incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } }
  exact ⟨_, cm, rfl, max_if_val wnd c.incarnation.send.max_window, (hsyn hsr).trans hcm, hcm, hdef, hsound⟩

/-- An in-range ACK outside SYN-RECEIVED reaches `accept_ack`: with the row as
it is, unless SND.UNA = ISS and the ACK advances SND.UNA; then with the row
`ack_of_syn` leaves (the window from the segment, RFC 9293 section 3.10.7.4). -/
theorem arrive_ack_with_accept_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack low : U64)
    (hack : seq.lift_seq c.incarnation.send.una seg.ack = ok ack)
    (hlow : seq.sub0 c.incarnation.send.una c.incarnation.send.max_window = ok low)
    (hin : ((ack < low) || (ack > c.incarnation.send.max)) = false)
    (hns : c.incarnation.state ≠ .SynReceived) :
    (¬ (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val) →
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        arrive.Conn.accept_ack iR iM eR eM c seg sack sack_len ack) ∧
    (c.incarnation.send.una = c.incarnation.send.iss ∧ c.incarnation.send.una.val < ack.val →
      ∀ wnd pos : U64, seq.lift_seq c.incarnation.recv.next seg.seq = ok pos →
        (core.convert.num.FromU64U16.from seg.window <<< c.incarnation.agreed.send_shift) = ok wnd →
      ∃ cm : U8,
        conn.Conn.refresh_cold_mask iR iM eR eM
            { c with incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } } =
          ok { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } } ∧
        (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
        ColdMaskSound { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } } ∧
        arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
          arrive.Conn.accept_ack iR iM eR eM
            { c with incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window } }
            seg sack sack_len ack) := by
  have hhead : arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
      (do
        let self1 ←
          if (decide (c.incarnation.send.una = c.incarnation.send.iss) && decide (c.incarnation.send.una < ack)) = true then
            arrive.Conn.ack_of_syn iR iM eR eM c seg.seq seg.window ack
          else ok c
        arrive.Conn.accept_ack iR iM eR eM self1 seg sack sack_len ack) := by
    unfold arrive.Conn.arrive_ack_with
    rw [hack, bind_ok, hlow, bind_ok]
    simp only [hin, Bool.false_eq_true, ↓reduceIte]
    refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (c.incarnation.state, false))).trans ?_
    · cases hst : c.incarnation.state <;> first | exact absurd hst hns | rfl
    simp only [bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_or, Bool.false_eq_true,
      ↓reduceIte]
  refine ⟨fun hnt => ?_, fun ht wnd pos hpos hwnd => ?_⟩
  · have hc : (decide (c.incarnation.send.una = c.incarnation.send.iss) && decide (c.incarnation.send.una < ack)) = false := by
      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases h1 : c.incarnation.send.una = c.incarnation.send.iss
      · right; intro h2; exact hnt ⟨h1, h2⟩
      · left; exact h1
    rw [hhead, hc]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
  · obtain ⟨mw, cm, hmw, -, hrun, hcm, hdef, hsound⟩ :=
      ack_of_syn_other_spec iR iM eR eM c seg.seq seg.window ack wnd pos hns hpos hwnd
    subst hmw
    have hc : (decide (c.incarnation.send.una = c.incarnation.send.iss) && decide (c.incarnation.send.una < ack)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨ht.1, ht.2⟩
    refine ⟨cm, hcm, hdef, hsound, ?_⟩
    rw [hhead, hc]
    simp only [↓reduceIte, hrun, bind_ok]

/-- An in-range ACK in SYN-RECEIVED that advances SND.UNA reaches `accept_ack`
with the row `ack_of_syn` leaves: ESTABLISHED or FIN-WAIT-1 and the window from
the segment (RFC 9293 section 3.10.7.4). -/
theorem arrive_ack_with_syn_recv_accept_spec (c : conn.Conn B E) (seg : arrive.Seg)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (ack low wnd pos : U64)
    (hack : seq.lift_seq c.incarnation.send.una seg.ack = ok ack)
    (hlow : seq.sub0 c.incarnation.send.una c.incarnation.send.max_window = ok low)
    (hin : ((ack < low) || (ack > c.incarnation.send.max)) = false)
    (hsr : c.incarnation.state = .SynReceived) (hadv : c.incarnation.send.una.val < ack.val)
    (hpos : seq.lift_seq c.incarnation.recv.next seg.seq = ok pos)
    (hwnd : (core.convert.num.FromU64U16.from seg.window <<< c.incarnation.agreed.send_shift) = ok wnd) :
    ∃ (mw : U64) (cm : U8),
      mw = (if wnd > c.incarnation.send.max_window then wnd else c.incarnation.send.max_window) ∧
      conn.Conn.refresh_cold_mask iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true,
            incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } =
        ok { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound { c with
          incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
          changed := true, incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } } ∧
      arrive.Conn.arrive_ack_with iR iM eR eM c seg sack sack_len =
        arrive.Conn.accept_ack iR iM eR eM
          { c with
            incarnation.state := match c.incarnation.send.fin with | .None => .Established | _ => .FinWait1,
            changed := true, incarnation.cold_mask := cm, incarnation.send := { c.incarnation.send with window := wnd, wl1 := pos, wl2 := ack, max_window := mw } }
          seg sack sack_len ack := by
  obtain ⟨mw, cm, hmw, -, hrun, hcm, hdef, hsound⟩ :=
    ack_of_syn_syn_recv_spec iR iM eR eM c seg.seq seg.window ack wnd pos hsr hpos hwnd
  refine ⟨mw, cm, hmw, hcm, hdef, hsound, ?_⟩
  have hnle : ¬ (ack ≤ c.incarnation.send.una) := by
    intro h; have : ack.val ≤ c.incarnation.send.una.val := h; omega
  have hlt : c.incarnation.send.una < ack := hadv
  have heta : ({ c with incarnation.state := conn.State.SynReceived } : conn.Conn B E) = c := by
    rw [← hsr]
  unfold arrive.Conn.arrive_ack_with
  rw [hack, bind_ok, hlow, bind_ok]
  simp only [hin, Bool.false_eq_true, ↓reduceIte, hsr, bind_ok, uncurry_apply_pair, hnle,
    decide_false, Bool.and_false, hlt, decide_true, Bool.true_or, Bool.and_self, heta, hrun]

end conn

#print axioms TcpLayerTopCloseArriveAckOfSynSpec.refresh_cold_mask_again_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_other_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.ack_of_syn_syn_recv_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_accept_spec
#print axioms TcpLayerTopCloseArriveAckOfSynSpec.arrive_ack_with_syn_recv_accept_spec

end TcpLayerTopCloseArriveAckOfSynSpec
