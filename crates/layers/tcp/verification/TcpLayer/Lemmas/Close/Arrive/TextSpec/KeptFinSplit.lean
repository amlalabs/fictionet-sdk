import TcpLayer.Effect.Arrive.TakeText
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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Fin.Split
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Frames
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Helpers
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Hold.Early
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Ops
import TcpLayer.Lemmas.Close.Arrive.TextSpec.WriteUncovered
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Effect.Seq.Min64

/-! # TcpLayerTopCloseArriveTextSpec: take_text split at a kept FIN -/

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

/-- **In-order new text with a FIN on a row keeping the peer's FIN** at
`kf` beyond RCV.NXT (`KeptFin`, held text present). The cap at the kept FIN
(`fin_room`, arrive.rs `take_text`) decides: a segment ending at or before
`kf` is taken whole below the edge (`fin_here`, nothing joined), RCV.NXT at
its end; one ending past `kf` is cut at `kf`, never `fin_here`, so
`take_text` reads it as the same segment without its FIN (`seg0`). -/
theorem take_text_kept_fin_split (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (seg seg0 : arrive.Seg) (bytes : Slice U8) (position : U64)
    (hat : seg0.at = seg.at) (htext : seg0.text = seg.text)
    (hb : ((seg.flags &&& arrive.FIN) != 0#u8) = true)
    (hwfB : RingWf lwB c.recv_buffer)
    (hruns : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val c.recv.edge.val)
    (hwin : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnext_le : c.recv.next.val ≤ c.recv.edge.val) (hedge_lim : c.recv.edge.val ≤ seq.LIMIT.val)
    (hat_fit : seg.at.val + seg.text.val ≤ bytes.length)
    (hkept : TcpLayerArrive.KeptFin c) (hne0 : ¬ c.early.len = 0#usize)
    (hle : position.val ≤ c.recv.next.val)
    (hnew : c.recv.next.val < position.val + seg.text.val) :
    (position.val + seg.text.val ≤ c.recv_cold.early_fin.val →
      ∃ x : conn.Conn B E,
        arrive.Conn.take_text iR iM eR eM c seg bytes position = ok (true, x) ∧
        x.recv.next.val = position.val + seg.text.val ∧ x.recv.edge = c.recv.edge ∧
        x.recv.fin = c.recv.fin ∧ x.state = c.state ∧
        (∃ (ao : Bool) (tm : conn.Timers), x = { c with
          incarnation.ack_owed := ao, changed := true, incarnation.cold_mask := c.cold_mask,
          incarnation.timers := tm,
          incarnation.recv := { c.recv with next := x.recv.next, unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
          recv_buffer := x.recv_buffer, early := c.early, incarnation.recv_cold := c.recv_cold } ∧
          TakenTimers c tm) ∧
        FinTextReceiveBytes iR iM eR eM lwB lwE c seg bytes position.val x.recv.next.val
          x.recv_buffer) ∧
    (c.recv_cold.early_fin.val < position.val + seg.text.val →
      arrive.Conn.take_text iR iM eR eM c seg bytes position =
        arrive.Conn.take_text iR iM eR eM c seg0 bytes position ∧
      ∀ (w : Bool) (x : conn.Conn B E),
        arrive.Conn.take_text iR iM eR eM c seg0 bytes position = ok (w, x) → w = false) := by
  have hroomE : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  have hearly : TcpLayerSackInv.RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))) := by
    rw [hroomE]; exact hruns
  have hkf1 : c.recv.next.val ≤ c.recv_cold.early_fin.val := hkept.1
  have hkf2 : c.recv_cold.early_fin.val < c.recv.edge.val := hkept.2
  have hgt : ¬ position > c.recv.next := by
    change ¬ c.recv.next.val < position.val; omega
  have hskip_usize : c.recv.next.val - position.val < 2 ^ UScalarTy.Usize.numBits := by
    have := seg.text.hBounds
    omega
  obtain ⟨diff, hdiff, hdiffv⟩ := sub_ok c.recv.next position hle
  have hskip_v : (UScalar.cast .Usize diff).val = diff.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set skip := UScalar.cast .Usize diff
  have hsk : ¬ skip >= seg.text := by
    change ¬ seg.text.val ≤ skip.val
    rw [hskip_v, hdiffv]; omega
  -- In-order text: the values `take_text` computes.
  have hsk_lt : skip.val < seg.text.val := by have : ¬ (seg.text.val ≤ skip.val) := hsk; omega
  obtain ⟨win, hwin', hwinv⟩ := receive_window_total iR iM eR eM c
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  obtain ⟨offd, hoffd, hoffdv⟩ := sub_ok seg.text skip (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := TcpEffect.min64_exists (UScalar.cast .U64 offd) win
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_total iR iM eR eM lwB c hwfB
  obtain ⟨i4, hi4, hi4v⟩ := TcpEffect.min64_exists i2 rm
  have hoffd_u64 : (UScalar.cast .U64 offd).val = offd.val := cast_u64_usize offd
  have hcap_lt : (lwB.view c.recv_buffer.storage).length < 2 ^ UScalarTy.Usize.numBits :=
    slice_len_lt_usize_bits _
  have hcnt_v : (UScalar.cast .Usize i4).val = i4.val := by
    rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by omega)
  set cnt := UScalar.cast .Usize i4
  have hmaxB := usize_max_ge_slice_len bytes
  obtain ⟨fr, hfr, hfrv⟩ := add_ok seg.at skip (by omega)
  obtain ⟨to_, hto, htov⟩ := add_ok fr cnt (by omega)
  obtain ⟨sl, hsl, hsl_eq, hsl_len⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := fr, «end» := to_ } bytes
      (by change fr.val ≤ to_.val; omega) (by change to_.val ≤ bytes.length; omega))
  dsimp only at hsl_eq hsl_len
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  have hcnt_u64 : (UScalar.cast .U64 cnt).val = cnt.val := cast_u64_usize cnt
  obtain ⟨nxt1, hnxt1, hnxt1v⟩ := add_ok c.recv.next (UScalar.cast .U64 cnt) (by rw [u64_max_eq]; omega)
  -- The count: the segment's rest, cut at the window (no larger than the room).
  have hcnt_eq : cnt.val = min offd.val (c.recv.edge.val - c.recv.next.val) := by
    rw [hcnt_v, hi4v, hi2v, hoffd_u64, hwinv, hrmv]; omega
  have hoffd_eq : offd.val = position.val + seg.text.val - c.recv.next.val := by
    rw [hoffdv, hskip_v, hdiffv]; omega
  have hnxt1_eq : nxt1.val = c.recv.next.val + cnt.val := by rw [hnxt1v, hcnt_u64]
  have fits : ∀ s : arrive.Seg, s.at = seg.at → s.text = seg.text →
      TcpEffect.TakeTextFit iR iM eR eM c s position skip offd cnt fr := fun s hsat hstext =>
    { notPast := hgt
      skipped := ⟨diff, hdiffv, rfl⟩
      someNew := by rw [hstext]; exact hsk
      offered_val := by rw [hstext]; exact hoffdv
      count_val := ⟨win, rm, hwin', hrm, by rw [hcnt_v, hi4v, hi2v, hoffd_u64]⟩
      start_val := by rw [hsat]; exact hfrv }
  have hsl_text : TcpEffect.textFrom bytes fr cnt = ok sl := by
    rw [TcpEffect.textFrom, hto, bind_ok]; exact hsl
  -- What follows once the octets are in the buffer.
  have hinner : ∀ (ao1 : Bool) (cm1 : U8) (nxt' : U64) (buf' : ring.Ring B)
      (early' : assemble.Runs E),
      ∃ ao2 tm2, TakenTimers c tm2 ∧
        ∀ s : arrive.Seg, s.at = seg.at → s.text = seg.text →
        TcpEffect.TakeTextReceived iR iM eR eM c s.flags bytes offd cnt fr
          { c with incarnation.ack_owed := ao1, incarnation.cold_mask := cm1, incarnation.recv.next := nxt', recv_buffer := buf', early := early' } cnt →
        arrive.Conn.take_text iR iM eR eM c s bytes position =
          ok (decide (cnt = offd), { c with
            incarnation.ack_owed := ao2, changed := true, incarnation.cold_mask := cm1,
            incarnation.timers := tm2,
            incarnation.recv := { c.recv with next := nxt', unacknowledged := core.num.U8.saturating_add c.recv.unacknowledged 1#u8 },
            recv_buffer := buf', early := early', incarnation.recv_cold := c.recv_cold }) := by
    intro ao1 cm1 nxt' buf' early'
    let c1 : conn.Conn B E := { c with
      incarnation.ack_owed := ao1, changed := true, incarnation.cold_mask := cm1,
      incarnation.recv.next := nxt', recv_buffer := buf', early := early' }
    obtain ⟨ao2, tm2, htt, t1, t2, t3, t4, t5, -⟩ := text_taken_total_spec iR iM eR eM c1
    exact ⟨ao2, tm2, ⟨t1, t2, t3, t4, t5⟩, fun s hsat hstext receive =>
      (TcpEffect.take_text_effect iR iM eR eM c s bytes position _ _).mpr
        (.new (fits s hsat hstext) receive htt)⟩
  have hcap_win : cnt.val ≤ c.recv.edge.val - c.recv.next.val := by omega
  -- The kept FIN's room and the count cut at it.
  obtain ⟨frm, hfrm, hfrmv⟩ := TcpLayerArrive.fin_room_spec iR iM eR eM c
  change frm.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at hfrmv
  rw [ite_eq_left_of_eq_true _ _ (eq_true hkf1)] at hfrmv
  refine ⟨fun hwithin => ?_, fun hpast => ?_⟩
  · -- At or before the kept FIN: the count is the whole rest, `fin_here`.
    obtain ⟨buf1, hwu, _, hln1, hcp1, hwf1, _⟩ :=
      write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next sl hwfB hearly.len_le
        (Nat.le_refl _) (by omega) (by omega)
    obtain ⟨buf2, hext, -, -, -, -⟩ :=
      ring_extend_total_spec iR iM lwB buf1 cnt hwf1 (by rw [hcp1, hln1]; omega)
    have hhere : cnt = offd ∧ nxt1 < c.recv.edge :=
      ⟨UScalar.eq_of_val_eq (by omega), by change nxt1.val < c.recv.edge.val; omega⟩
    have hjoin : (((seg.flags &&& arrive.FIN) != 0#u8) && (cnt = offd)) && (nxt1 < c.recv.edge) := by
      rw [hb]; simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq]; exact hhere
    have hroomR := hfrm
    have hwithin : cnt.val = min cnt.val frm.val := by omega
    have hmid : TcpEffect.TakeTextReceived iR iM eR eM c seg.flags bytes offd cnt fr
        { c with incarnation.ack_owed := c.ack_owed, incarnation.cold_mask := c.cold_mask, incarnation.recv.next := nxt1, recv_buffer := buf2, early := c.early } cnt :=
      .around hne0 hroomR hwithin hsl_text hwu hext hnxt1_eq (ite_eq_left hjoin)
    obtain ⟨ao2, tm2, htm, runs⟩ := hinner _ _ _ _ _
    have hrunS := runs seg rfl rfl hmid
    have hdec : decide (cnt = offd) = true := decide_eq_true hhere.1
    rw [hdec] at hrunS
    have textEnd : nxt1.val = position.val + seg.text.val := by omega
    exact ⟨_, hrunS, by show nxt1.val = _; omega, rfl, rfl, rfl, ⟨ao2, tm2, rfl, htm⟩,
      finTextReceiveBytes_of_write iR iM eR eM lwB lwE c seg bytes
        position.val nxt1.val sl fr to_ cnt buf1 buf2 hwfB hruns (hcap_win.trans hwin)
        hedge_lim (Nat.le_of_lt hhere.2) (by rw [hsl_len, htov, Nat.add_sub_cancel_left])
        hnxt1_eq hle textEnd (by rw [hfrv, hskip_v, hdiffv]) htov
        (by omega) hsl_eq hwu hext⟩
  · -- Past the kept FIN: cut at it, never `fin_here`; the FIN bit is not read.
    obtain ⟨m, hm, hmv⟩ := TcpEffect.min64_exists (UScalar.cast .U64 (UScalar.cast .Usize i4)) frm
    have hcnt64 : (UScalar.cast .U64 (UScalar.cast .Usize i4)).val = cnt.val := cast_u64_usize cnt
    have hmle : m.val ≤ Usize.max := by
      rw [hmv, hcnt64]; have := TcpLayerArrive.usize_lt cnt; rw [Usize.max_def]
      rcases System.Platform.numBits_eq with h | h <;> simp only [Usize.numBits, h] at * <;> omega
    have hmc : (UScalar.cast .Usize m).val = m.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by have := hmle; rw [Usize.max_def] at this; omega)
    have hcne : ¬ (UScalar.cast .Usize m = offd) := by
      intro heq
      have := congrArg UScalar.val heq
      rw [hmc, hmv, hcnt64, hfrmv] at this
      omega
    set cap := UScalar.cast .Usize m
    obtain ⟨data, htext', -, hdata⟩ :=
      TcpEffect.textFrom_run (bytes := bytes) (start := fr) (count := cap) (by omega)
    obtain ⟨buf1, hwu, _, hln1, hcp1, hwf1, _⟩ :=
      write_uncovered_total_spec iR iM eR eM lwB lwE c c.recv.next data hwfB hearly.len_le
        (Nat.le_refl _) (by omega) (by omega)
    obtain ⟨buf2, hext, -, -, -, -⟩ :=
      ring_extend_total_spec iR iM lwB buf1 cap hwf1 (by rw [hcp1, hln1]; omega)
    obtain ⟨nxt2, -, hnxt2v⟩ := add_ok c.recv.next (UScalar.cast .U64 cap) (by
      rw [u64_max_eq, cast_u64_usize]; omega)
    rw [cast_u64_usize] at hnxt2v
    have joins := fun (s : arrive.Seg) (hsat : s.at = seg.at) (hstext : s.text = seg.text) =>
      TcpEffect.take_text_joins iR iM eR eM (bytes := bytes) (fits s hsat hstext) hne0 hfrm
        (hmc.trans (hmv.trans (by rw [hcnt64]))) htext' hwu hext hnxt2v
        (by simp only [hcne, decide_false, Bool.and_false, Bool.false_and, Bool.false_eq_true,
          not_false_eq_true])
    refine ⟨(joins seg rfl rfl).trans (joins seg0 hat htext).symm, fun w x h => ?_⟩
    rw [joins seg0 hat htext] at h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨_, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    rw [← (Prod.mk.inj (TcpLayerArrive.ok_inj h)).1]
    exact decide_eq_false hcne

#print axioms take_text_kept_fin_split

end ConnText

end TcpLayerTopCloseArriveTextSpec
