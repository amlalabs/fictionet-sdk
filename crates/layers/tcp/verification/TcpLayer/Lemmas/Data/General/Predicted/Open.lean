import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSerialEquivalence
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.Progress
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.General.Predicted.Spec
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Seq.Le32
import TcpLayer.Effect.Seq.Sub0

/-! # `Conn::arrive_open`'s header-predicted branches, by the functions they call

`arrive_open`'s own spec for the two header-predicted branches (an
ESTABLISHED row with no FIN queued or sent and the idle probe off; a segment
with only ACK set among SYN, RST, FIN, URG, ECE, CWR and ACK, at RCV.NXT, both
windows open, nothing held out of order, Timestamps present when agreed, PAWS
keeping it):

* `arrive_open_pred_data_spec`: text acknowledging exactly SND.UNA that fits
  the receive window and the ring's room. The row takes the ACK's window
  (`update_window`), TS.Recent (`tsAfter`), the text (`Ring::write`, RCV.NXT,
  `text_taken`); past the sequence-space limit it is reset, else it owes a
  segment as `Owing` says.

Each states what `arrive_open` answered in terms of the results of the
functions it called, and unfolds only `arrive_open`.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace TcpLayerTopDataGeneralPredictedOpen

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerTopDataGeneralPredictedSpec

/-- MAX.SND.WND after an ACK: the larger of the scaled window field and the old
MAX.SND.WND (RFC 5961 section 5.2). -/
def MaxWnd {B E : Type} (c : conn.Conn B E) (seg : arrive.Seg) (mw : U64) : Prop :=
  ∃ off, core.convert.num.FromU64U16.from seg.window <<< c.agreed.send_shift = ok off ∧
    mw = (if off > c.send.max_window then off else c.send.max_window)

/-- A two-way choice of values that ran to `m` chose `m`. -/
theorem ite_ok_eq {α : Type} {p : Prop} [Decidable p] {a b m : α}
    (h : (if p then ok a else ok b : Result α) = ok m) : m = if p then a else b := by
  split at h <;> rename_i hc <;> simp only [hc, ↓reduceIte] <;> exact (ok_inj h).symm

theorem arrive_open_pred_data_spec {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c x : conn.Conn B E) (r : arrive.Reply) (seg : arrive.Seg) (bytes : Slice U8)
    (wnxt wuna : U32) (w rm : U64)
    (hst : c.state = .Established) (hf : c.send.fin = .None) (hid : c.idle = .Off)
    (hka : c.incarnation.last_keep_alive = seq.FAR)
    (hwnxt : seq.wire c.recv.next = ok wnxt) (hseq : seg.seq = wnxt)
    (hflg : (seg.flags &&& ((((((arrive.SYN ||| arrive.RST) ||| arrive.FIN) ||| arrive.URG) |||
        arrive.ECE) ||| arrive.CWR) ||| arrive.ACK)) = arrive.ACK)
    (hearly : c.early.len = 0#usize) (hsw : c.send.window > 0#u64)
    (hwin : seg.window > 0#u16)
    (hts : seg.stamps.isSome = true ∨ c.agreed.stamps = .Off)
    (hpaws : arrive.Conn.paws_rejects_fields iR iM eR eM c seg.flags seg.stamps = ok false)
    (htpos : seg.text > 0#usize)
    (hwuna : seq.wire c.send.una = ok wuna) (hack : seg.ack = wuna)
    (huna : c.send.una ≤ c.send.max)
    (hw : conn.Conn.receive_window iR iM eR eM c = ok w) (htw : UScalar.cast .U64 seg.text ≤ w)
    (hrm : conn.Conn.room iR iM eR eM c = ok rm) (htrm : UScalar.cast .U64 seg.text ≤ rm)
    (hshift : c.agreed.send_shift.val ≤ 14)
    (h : arrive.Conn.arrive_open iR iM eR eM c seg bytes = ok (r, x)) :
    r = .None ∧ ∃ (mw : U64) (y : conn.Conn B E) (i15 : Usize) (sl : Slice U8) (taken : Usize)
      (buf : ring.Ring B) (nxt : U64) (c2 : conn.Conn B E),
      MaxWnd c seg mw ∧
      arrive.Conn.update_window iR iM eR eM
        { c with
          incarnation.has_rx_ack_window := true, incarnation.last_rx_ack_window := seg.window,
          incarnation.send := { c.send with max_window := mw }, recovery_exit := none }
        c.recv.next c.send.una seg.window = ok y ∧
      seg.«at» + seg.text = ok i15 ∧
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) bytes
        { start := seg.«at», «end» := i15 } = ok sl ∧
      ring.Ring.write iR iM y.recv_buffer sl = ok (taken, buf) ∧
      y.recv.next + UScalar.cast .U64 taken = ok nxt ∧
      arrive.Conn.text_taken iR iM eR eM
        { tsAfter y seg.stamps with
          changed := true
          incarnation.recv := { y.recv with next := nxt }, recv_buffer := buf } = ok c2 ∧
      (c2.recv.next >= seq.LIMIT → arrive.Conn.reset iR iM eR eM c2 = ok x) ∧
      (¬ c2.recv.next >= seq.LIMIT → ∃ u, conn.Conn.unsent iR iM eR eM c2 = ok u ∧ x = Owing c2 u) := by
  have hg : (core.option.Option.is_some seg.stamps || !(stampsOn c.agreed.stamps)) = true := by
    rcases hts with h1 | h1
    · simp [core.option.Option.is_some, h1]
    · simp [h1, stampsOn]
  cases c
  cases ‹conn.Incarnation›
  simp only at hst hf hid hka hwnxt hearly hsw hg hpaws hwuna huna hw hrm hshift ⊢
  subst hst hid hka
  cases ‹conn.Sending›
  simp only at hf hsw hwuna huna hpaws hw hrm ⊢
  subst hf
  cases ‹conn.Agreed›
  simp only at hshift hpaws hw hrm hg ⊢
  unfold arrive.Conn.arrive_open at h
  simp only [hwnxt, hseq, bind_ok, uncurry_apply_pair, lift] at h
  cases ‹conn.Stamps›
  all_goals
    simp only [stampsOn, Bool.not_true, Bool.not_false, Bool.or_false, Bool.or_true] at hg
    simp only [bind_ok, uncurry_apply_pair, hpaws, hflg, hearly, hsw, hwin, decide_true, eq_self_iff_true,
      Bool.true_and, Bool.and_true, Bool.false_or, Bool.or_true, Bool.or_false, Bool.not_true,
      Bool.not_false, Bool.false_eq_true, not_false_eq_true, ↓reduceIte] at h
    try simp only [hg, Bool.true_and, Bool.and_true, Bool.not_false, ↓reduceIte] at h
    simp only [htpos, ↓reduceIte, hwuna, hw, hrm, bind_ok, lift, hack, huna, htw, htrm,
      decide_true, Bool.and_true, Bool.true_and, Bool.and_self] at h
    obtain ⟨off, hoff, h⟩ := bind_ok_inv h
    obtain ⟨mw, hmw, h⟩ := bind_ok_inv h
    have hmw' := ite_ok_eq hmw
    obtain ⟨y, hy, h⟩ := bind_ok_inv h
    obtain ⟨hyeq, -⟩ := update_window_out iR iM eR eM (by exact hshift) hy
    have hs := congrArg (fun z : conn.Conn B E => z.agreed.stamps) hyeq
    simp only at hs
    obtain ⟨⟨s2, b6⟩, hsb, h⟩ := bind_ok_inv h
    rw [hs] at hsb
    try simp only at hsb
    have hsb' := Prod.mk.inj (ok_inj hsb)
    obtain ⟨hs2, hb6⟩ := hsb'
    subst hs2 hb6
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨i14, r', rc⟩, hts3, h⟩ := bind_ok_inv h
    have hT : r' = y.recv ∧ tsAfter y seg.stamps = { y with incarnation.ts_recent := i14, incarnation.recv_cold := rc } := by
      unfold tsAfter
      rw [hs]
      first
      | (simp only [Bool.false_eq_true, ↓reduceIte] at hts3
         obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hts3)
         obtain ⟨e2, e3⟩ := Prod.mk.inj e2
         subst e1 e2 e3
         cases seg.stamps <;> exact ⟨rfl, rfl⟩)
      | (simp only [↓reduceIte] at hts3
         cases hss : seg.stamps with
         | none =>
           rw [hss] at hts3
           simp only at hts3
           obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hts3)
           obtain ⟨e2, e3⟩ := Prod.mk.inj e2
           subst e1 e2 e3
           exact ⟨rfl, rfl⟩
         | some p =>
           obtain ⟨v, e⟩ := p
           rw [hss] at hts3
           simp only [uncurry_apply_pair, TcpEffect.le32_eq, TcpEffect.sub0_eq, lift, bind_ok,
             arrive.TS_IDLE_LIMIT_MS_eq, decide_eq_true_eq] at hts3
           dsimp only
           split_ifs at hts3 ⊢ <;>
             simp only [bind_ok, uncurry_apply_pair] at hts3 <;>
             obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj hts3) <;>
             obtain ⟨e2, e3⟩ := Prod.mk.inj e2 <;>
             subst e1 e2 e3 <;>
             exact ⟨rfl, rfl⟩)
    obtain ⟨hr', hT⟩ := hT
    subst hr'
    obtain ⟨i15, hi15, h⟩ := bind_ok_inv h
    obtain ⟨sl, hsl, h⟩ := bind_ok_inv h
    obtain ⟨⟨taken, buf⟩, hwr, h⟩ := bind_ok_inv h
    simp only [uncurry_apply_pair, lift, bind_ok] at h
    obtain ⟨nxt, hnxt, h⟩ := bind_ok_inv h
    obtain ⟨c2, hc2, h⟩ := bind_ok_inv h
    have hc2' : arrive.Conn.text_taken iR iM eR eM
        { tsAfter y seg.stamps with
          changed := true
          incarnation.recv := { y.recv with next := nxt }, recv_buffer := buf } =
        ok c2 := by
      rw [hT]
      try rw [← hs] at hc2
      exact hc2
    by_cases hlim : c2.recv.next >= seq.LIMIT
    · simp only [hlim, ↓reduceIte] at h
      obtain ⟨c3, hc3, h⟩ := bind_ok_inv h
      obtain ⟨e1, e2⟩ := Prod.mk.inj (ok_inj h)
      subst e1 e2
      refine ⟨rfl, mw, y, i15, sl, taken, buf, nxt, c2, ⟨off, hoff, hmw'⟩, hy, hi15, hsl, hwr, hnxt,
        hc2', fun _ => hc3, fun hn => absurd hlim hn⟩
    · simp only [hlim, ↓reduceIte] at h
      obtain ⟨u, hu, h⟩ := bind_ok_inv h
      have hx : r = .None ∧ x = Owing c2 u := by
        split at h <;> rename_i hrs <;> split at h <;> rename_i hka <;>
          simp only [bind_ok, uncurry_apply_pair] at h <;>
          split at h <;> rename_i hc <;>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h) <;>
          refine ⟨rfl, ?_⟩ <;> unfold Owing
        all_goals
          split <;> rename_i hcc
        all_goals
          first
          | (exfalso
             simp only [resendPending, keepAliveDue, hrs, hka, Bool.or_false, Bool.false_or, Bool.or_true,
               Bool.true_or, not_true_eq_false, not_false_eq_true, decide_false, decide_true,
               Bool.false_eq_true] at hc hcc
             first | done | exact absurd hc hcc | exact absurd hcc hc)
          | simp only [← hrs, ← hka]
      obtain ⟨e1, e2⟩ := hx
      subst e1 e2
      exact ⟨rfl, mw, y, i15, sl, taken, buf, nxt, c2, ⟨off, hoff, hmw'⟩, hy, hi15, hsl, hwr, hnxt,
        hc2', fun hl => absurd hl hlim, fun _ => ⟨u, hu, rfl⟩⟩

#print axioms arrive_open_pred_data_spec

end TcpLayerTopDataGeneralPredictedOpen
