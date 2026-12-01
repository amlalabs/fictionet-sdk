import TcpLayerTopCloseArriveSyncSpec
import TcpLayerSackInv
import TcpLayerSackEcn
import RttProofs
import TcpLayerArrive

/-! # Phase 3 (close): total 2H Aeneas `*_spec` lemmas for `arrive_ack_with` sub-helpers

Total, named-projection Aeneas `*_spec` lemmas for the sub-helpers invoked by
`arrive.Conn.arrive_ack_with` on non-`SynReceived`, non-`TimeWait` rows
(`Established`, `FinWait1`, `FinWait2`, `CloseWait`, `Closing`, `LastAck`):
1. `update_window_scaled_spec`, `update_window_spec`
2. `ingest_sack_blocks_total_spec` (via `assemble.Runs.add` totality + `TcpLayerSackInv.ingest_sack_inv`)
3. `sample_total_spec`, `sample_karn_total_spec`, `sample_from_ack_total_spec` (via `RttProofs.tcp_observe_spec`)
4. `handle_ece_total_spec` (via `TcpLayerSackEcn.handle_ece_rfc` + `TcpLayerArrive.handle_ece_frame`)
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopCloseSpec TcpLayerTopCloseArriveSpec
open TcpLayerTopCloseArriveSyncSpec
open TcpLayerAcceptable (ok_of_spec lift_seq_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopCloseArriveAckSpec

section AeneasSpecs

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-! ## 1. `update_window_scaled` and `update_window` -/

theorem update_window_scaled_spec (c : conn.Conn B E) (position ack window : U64) :
    ∃ c', arrive.Conn.update_window_scaled iR iM eR eM c position ack window = ok c' ∧
      (let p32 := UInt32.ofNat position.val
       let wl1_32 := UInt32.ofNat c.incarnation.send.wl1.val
       let isNewer : Bool :=
         TcpProtoSpec.lt32 wl1_32 p32 ||
         (decide (wl1_32 = p32) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val))
       c' = if isNewer then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } }
            else c) := by
  unfold arrive.Conn.update_window_scaled
  obtain ⟨wp, hwp, hwpv⟩ := TcpLayerArrive.wire_val position
  obtain ⟨wl1, hwl1, hwl1v⟩ := TcpLayerArrive.wire_val c.incarnation.send.wl1
  obtain ⟨wl2, hwl2, hwl2v⟩ := TcpLayerArrive.wire_val c.incarnation.send.wl2
  obtain ⟨wa, hwa, hwav⟩ := TcpLayerArrive.wire_val ack
  have h32 : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
  have hwp_eq : UInt32.ofNat wp.val = UInt32.ofNat position.val := by
    apply UInt32.toNat_inj.mp; simp [hwpv]
  have hwl1_eq : UInt32.ofNat wl1.val = UInt32.ofNat c.incarnation.send.wl1.val := by
    apply UInt32.toNat_inj.mp; simp [hwl1v]
  have hwl2_eq : UInt32.ofNat wl2.val = UInt32.ofNat c.incarnation.send.wl2.val := by
    apply UInt32.toNat_inj.mp; simp [hwl2v]
  have hwa_eq : UInt32.ofNat wa.val = UInt32.ofNat ack.val := by
    apply UInt32.toNat_inj.mp; simp [hwav]
  set d := core.num.U32.wrapping_sub wp wl1
  have hd_val : d.val = (wp.val + 4294967296 - wl1.val) % 4294967296 := by
    dsimp only [d]
    rw [core.num.U32.wrapping_sub_val_eq, h32]
    have h1 : wp.val < 4294967296 := wp.hBounds
    have h2 : wl1.val < 4294967296 := wl1.hBounds
    omega
  have hd_zero_iff : d = 0#u32 ↔ UInt32.ofNat c.incarnation.send.wl1.val = UInt32.ofNat position.val := by
    rw [← hwl1_eq, ← hwp_eq]
    have h1 : wp.val < 4294967296 := wp.hBounds
    have h2 : wl1.val < 4294967296 := wl1.hBounds
    constructor
    · intro h0
      have hv : d.val = 0 := by rw [h0]; rfl
      rw [hd_val] at hv
      apply UInt32.toNat_inj.mp; simp only [UInt32.toNat_ofNat']; omega
    · intro heq
      have hv := congrArg UInt32.toNat heq
      simp only [UInt32.toNat_ofNat'] at hv
      apply UScalar.eq_of_val_eq
      change d.val = 0
      rw [hd_val]; omega
  by_cases hd0 : d = 0#u32
  · have hd0' : core.num.U32.wrapping_sub wp wl1 = 0#u32 := hd0
    have heq := hd_zero_iff.mp hd0
    have hlt_f : TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val) = false := by
      rw [heq, TcpLayerArrive.lt32_nat]; simp
    refine ⟨if TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val)
        then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } } else c,
      ?_, ?_⟩
    · simp only [hwp, hwl1, bind_ok, lift, hd0', ↓reduceIte, hwl2, hwa, seq_le32_spec, hwl2_eq, hwa_eq]
      by_cases h : TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    · dsimp only
      rw [hlt_f, heq]
      simp only [Bool.false_or, decide_true, Bool.true_and]
  · have hd0' : core.num.U32.wrapping_sub wp wl1 ≠ 0#u32 := hd0
    have hne : UInt32.ofNat c.incarnation.send.wl1.val ≠ UInt32.ofNat position.val := fun h => hd0 (hd_zero_iff.mpr h)
    have hle_eq : TcpProtoSpec.le32 (UInt32.ofNat (0#u32).val)
        (UInt32.ofNat (core.num.U32.wrapping_sub wp wl1).val) =
        TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val) := by
      change TcpProtoSpec.le32 (UInt32.ofNat (0#u32).val) (UInt32.ofNat d.val) = _
      have hd_ne0 : d.val ≠ 0 := fun hv => hd0 (UScalar.eq_of_val_eq hv)
      have h1 : wp.val < 4294967296 := wp.hBounds
      have h2 : wl1.val < 4294967296 := wl1.hBounds
      have hd_lt : d.val < 4294967296 := d.hBounds
      rw [TcpLayerArrive.le32_nat, TcpLayerArrive.lt32_nat, ← hwl1_eq, ← hwp_eq]
      simp only [UInt32.toNat_ofNat']
      have h0v : (0#u32).val = 0 := rfl
      rw [h0v, Nat.mod_eq_of_lt hd_lt, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
        Nat.mod_eq_of_lt (by omega : 0 < 4294967296)]
      by_cases hlt : (wp.val + 4294967296 - wl1.val) % 4294967296 < 2147483648
      · rw [decide_eq_true (by omega), decide_eq_true (by omega)]
      · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
    refine ⟨if TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val)
        then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } } else c,
      ?_, ?_⟩
    · simp only [hwp, hwl1, bind_ok, lift, hd0', ↓reduceIte, seq_le32_spec, hle_eq]
      by_cases h : TcpProtoSpec.lt32 (UInt32.ofNat c.incarnation.send.wl1.val) (UInt32.ofNat position.val) = true <;>
        simp only [h, Bool.false_eq_true, ↓reduceIte]
    · simp only [hne, decide_false, Bool.false_and, Bool.or_false]

theorem update_window_spec (c : conn.Conn B E) (position ack : U64) (field : U16)
    (hsh : c.incarnation.agreed.send_shift.val ≤ 14) :
    ∃ (window : U64) (c' : conn.Conn B E),
      arrive.Conn.update_window iR iM eR eM c position ack field = ok c' ∧
      window.val = field.val * 2 ^ c.incarnation.agreed.send_shift.val ∧
      (let p32 := UInt32.ofNat position.val
       let wl1_32 := UInt32.ofNat c.incarnation.send.wl1.val
       let isNewer : Bool :=
         TcpProtoSpec.lt32 wl1_32 p32 ||
         (decide (wl1_32 = p32) &&
           TcpProtoSpec.le32 (UInt32.ofNat c.incarnation.send.wl2.val) (UInt32.ofNat ack.val))
       c' = if isNewer then { c with incarnation.send := { c.incarnation.send with window := window, wl1 := position, wl2 := ack } }
            else c) := by
  have hw_lt : field.val < 65536 := by
    have hb := field.hBounds; simp [UScalarTy.numBits] at hb; omega
  have hcast : (UScalar.cast .U64 field).val = field.val := by
    rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]; omega
  obtain ⟨wnd, hwnd, hwndv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec (x := UScalar.cast .U64 field)
      (y := c.incarnation.agreed.send_shift) (UScalar.size .U64) (by simp [UScalarTy.numBits]; omega) rfl)
  have hwnd_val : wnd.val = field.val * 2 ^ c.incarnation.agreed.send_shift.val := by
    rw [hwndv, hcast, Nat.shiftLeft_eq]
    have hpow : 2 ^ c.incarnation.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hsh
    have hprod : field.val * 2 ^ c.incarnation.agreed.send_shift.val < 2 ^ 64 := by
      have : field.val * 2 ^ c.incarnation.agreed.send_shift.val ≤ 65535 * 2 ^ 14 :=
        Nat.mul_le_mul (by omega) hpow
      omega
    exact Nat.mod_eq_of_lt (by simpa [UScalar.size_def, UScalarTy.numBits] using hprod)
  obtain ⟨c', hc', hspec⟩ := update_window_scaled_spec iR iM eR eM c position ack wnd
  refine ⟨wnd, c', ?_, hwnd_val, hspec⟩
  unfold arrive.Conn.update_window
  simp only [lift, bind_ok, hwnd, hc']

/-- `take_window` (RFC 9293 §3.10.7.4, §3.8.6), from the step of
`update_window_scaled` it makes first (`c1`). When that step leaves SND.WL1
and SND.WL2 at the segment's position and ACK, the result is `c1`. Otherwise
SND.WND, an offset from SND.UNA, shrinks by the octets acknowledged,
saturating at zero, so the right edge stays where it was; when that leaves it
zero, `zwp_acked` runs on the shrunk connection. -/
theorem take_window_spec (c c1 : conn.Conn B E) (position una ack window : U64)
    (hua : una.val ≤ ack.val)
    (hc1 : arrive.Conn.update_window_scaled iR iM eR eM c position ack window = ok c1) :
    (c1.incarnation.send.wl1 = position ∧ c1.incarnation.send.wl2 = ack →
      arrive.Conn.take_window iR iM eR eM c position una ack window = ok c1) ∧
    (¬ (c1.incarnation.send.wl1 = position ∧ c1.incarnation.send.wl2 = ack) →
      ∃ w : U64, w.val = c.incarnation.send.window.val - (ack.val - una.val) ∧
        (w.val ≠ 0 → arrive.Conn.take_window iR iM eR eM c position una ack window =
          ok { c1 with incarnation.send := { c1.incarnation.send with window := w } }) ∧
        (w.val = 0 → arrive.Conn.take_window iR iM eR eM c position una ack window =
          alive.Conn.zwp_acked iR iM eR eM { c1 with incarnation.send := { c1.incarnation.send with window := w } })) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun hk => ?_⟩
  · unfold arrive.Conn.take_window
    rw [hc1, bind_ok]
    simp [h1, h2]
  · obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := ack) (y := una) (by omega))
    obtain ⟨w, hw, hwv⟩ := ok_of_spec (TcpLayerAcceptable.sub0_spec c.incarnation.send.window i)
    have hcond : ((c1.incarnation.send.wl1 != position) || (c1.incarnation.send.wl2 != ack)) = true := by
      by_cases h1 : c1.incarnation.send.wl1 = position
      · have h2 : c1.incarnation.send.wl2 ≠ ack := fun h2 => hk ⟨h1, h2⟩
        simp [h2]
      · simp [h1]
    refine ⟨w, by rw [hwv, hiv.1], fun hz => ?_, fun hz => ?_⟩
    · have hw0 : (w = 0#u64) = False := by
        apply propext; constructor
        · intro h; exact hz (by rw [h]; rfl)
        · intro h; exact h.elim
      unfold arrive.Conn.take_window
      rw [hc1, bind_ok]
      simp only [hcond, ↓reduceIte, hi, bind_ok, hw, hw0]
    · have hw0 : w = 0#u64 := UScalar.eq_of_val_eq (by rw [hz]; rfl)
      unfold arrive.Conn.take_window
      rw [hc1, bind_ok]
      simp only [hcond, ↓reduceIte, hi, bind_ok, hw, hw0]

/-! ## 2. Total `assemble.Runs.add` and `arrive.Conn.ingest_sack_blocks` -/

private theorem usize_max_ge_slice_len {α : Type} (s : Slice α) :
    s.length ≤ UScalar.max UScalarTy.Usize := by
  have hb := s.len.hBounds
  rw [UScalar.max_def]
  simp only [Slice.len_val, Slice.length] at hb ⊢
  omega

private theorem slice_index_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x, Slice.index_usize s i = ok x := by
  obtain ⟨x, hx, _⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  exact ⟨x, hx⟩

private theorem slice_update_total {α : Type} (s : Slice α) (i : Usize) (v : α) (hi : i.val < s.length) :
    ∃ s', Slice.update s i v = ok s' ∧ s'.length = s.length := by
  obtain ⟨s', hs', heq⟩ := ok_of_spec (Slice.update_spec s i v hi)
  exact ⟨s', hs', by rw [heq]; simp [Slice.length]⟩

private theorem slice_index_mut_total {α : Type} (s : Slice α) (i : Usize) (hi : i.val < s.length) :
    ∃ x back, Slice.index_mut_usize s i = ok (x, back) ∧ ∀ v, (back v).length = s.length := by
  obtain ⟨x, hx, _⟩ := ok_of_spec (Slice.index_usize_spec s i hi)
  refine ⟨x, Slice.set s i, ?_, fun _ => by simp [Slice.length]⟩
  unfold Slice.index_mut_usize
  simp only [hx, bind_tc_ok]

private theorem first_from_loop_total (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.length) :
    ∀ k (i : Usize), len.val - i.val = k → i.val ≤ len.val →
      ∃ idx : Usize, assemble.first_from_loop rows len at_ i = ok idx ∧ idx.val ≤ len.val := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [assemble.first_from_loop]
    have hnot : ¬ (i < len) := by intro h; have : i.val < len.val := h; omega
    simp only [hnot, ↓reduceIte]; exact ⟨len, rfl, Nat.le_refl _⟩
  | succ k' ih =>
    intro i hk hi
    rw [assemble.first_from_loop]
    have hlt : i < len := by scalar_tac
    obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
    simp only [hlt, ↓reduceIte, hr, bind_ok]
    by_cases hge : r.end >= at_
    · simp only [hge, ↓reduceIte]; exact ⟨i, rfl, hi⟩
    · have hmax := usize_max_ge_slice_len rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
        (UScalar.add_spec (x := i) (y := 1#usize) (by have h1 : (1#usize).val = 1 := rfl; omega))
      obtain ⟨idx, hidx, hidx_le⟩ := ih i1 (by have h1 : (1#usize).val = 1 := rfl; omega)
        (by have h1 : (1#usize).val = 1 := rfl; omega)
      refine ⟨idx, ?_, hidx_le⟩
      simp only [hge, ↓reduceIte, hi1, bind_ok, hidx]

private theorem insert_loop_total (i : Usize) :
    ∀ k (rows : Slice assemble.Run) (j : Usize),
      j.val - i.val = k → i.val ≤ j.val → j.val < rows.length →
      ∃ rows', assemble.insert_loop rows i j = ok rows' ∧ rows'.length = rows.length := by
  intro k
  induction k with
  | zero =>
    intro rows j hk hij hjlt
    rw [assemble.insert_loop]
    have hnot : ¬ (j > i) := by intro h; have : i.val < j.val := h; omega
    simp only [hnot, ↓reduceIte]; exact ⟨rows, rfl, rfl⟩
  | succ k' ih =>
    intro rows j hk hij hjlt
    rw [assemble.insert_loop]
    have hgt : j > i := by scalar_tac
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
    obtain ⟨r, hr⟩ := slice_index_total rows i1 (by omega)
    obtain ⟨s, hs, hslen⟩ := slice_update_total rows j r hjlt
    obtain ⟨rows', hrec, hrlen⟩ := ih s i1 (by omega) (by omega) (by omega)
    refine ⟨rows', ?_, hrlen.trans hslen⟩
    simp only [hgt, ↓reduceIte, hi1, bind_ok, hr, hs, hrec]

private theorem remove_loop_total (len count : Usize) (hcount : 0 < count.val) :
    ∀ fuel (rows : Slice assemble.Run) (k : Usize),
      len.val - (k.val + count.val) ≤ fuel → len.val ≤ rows.length →
      k.val + count.val ≤ len.val →
      ∃ rows', assemble.remove_loop rows len count k = ok rows' ∧ rows'.length = rows.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    have hnot : ¬ (i < len) := by intro h; have : i.val < len.val := h; omega
    refine ⟨rows, ?_, rfl⟩
    simp only [hi, bind_ok, hnot, ↓reduceIte]
  | succ fuel' ih =>
    intro rows k hfuel hlen hk
    rw [assemble.remove_loop]
    have hmax := usize_max_ge_slice_len rows
    obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := count) (by omega))
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
      obtain ⟨s, hs, hslen⟩ := slice_update_total rows k r (by omega)
      have h1 : (1#usize).val = 1 := rfl
      obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec (UScalar.add_spec (x := k) (y := 1#usize) (by omega))
      obtain ⟨rows', hrec, hrlen⟩ := ih s k1 (by omega) (by omega) (by omega)
      refine ⟨rows', ?_, hrlen.trans hslen⟩
      simp only [hi, bind_ok, hlt, ↓reduceIte, hr, hs, hk1, hrec]
    · refine ⟨rows, ?_, rfl⟩
      simp only [hi, bind_ok, hlt, ↓reduceIte]

private theorem merge_from_loop_total (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) :
    ∀ k (hi : U64) (gone j : Usize),
      len.val - j.val = k → j.val ≤ len.val → gone.val + (len.val - j.val) ≤ len.val →
      ∃ hi' gone', assemble.merge_from_loop rows len hi gone j = ok (hi', gone') ∧
        gone'.val ≤ len.val := by
  intro k
  induction k with
  | zero =>
    intro hi gone j hk hj hgl
    rw [assemble.merge_from_loop]
    have hnot : ¬ (j < len) := by intro h; have : j.val < len.val := h; omega
    simp only [hnot, ↓reduceIte]
    exact ⟨hi, gone, rfl, by omega⟩
  | succ k' ih =>
    intro hi gone j hk hj hgl
    rw [assemble.merge_from_loop]
    have hlt : j < len := by scalar_tac
    have hmax := usize_max_ge_slice_len rows
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨run, hrun⟩ := slice_index_total rows j (by omega)
    obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize) (by omega))
    by_cases hle : run.start <= hi
    · obtain ⟨gone2, hg2, hg2v⟩ := ok_of_spec (UScalar.add_spec (x := gone) (y := 1#usize) (by omega))
      set hi2 := if run.end > hi then run.end else hi
      have hhi2 : (if run.end > hi then ok run.end else ok hi) = ok hi2 := by
        dsimp only [hi2]; split <;> rfl
      obtain ⟨hi', gone', hrec, hgle⟩ := ih hi2 gone2 j1 (by omega) (by omega) (by omega)
      refine ⟨hi', gone', ?_, hgle⟩
      simp only [hlt, ↓reduceIte, hrun, bind_ok, hle, hhi2, hg2, uncurry_apply_pair, hj1, hrec]
    · obtain ⟨hi', gone', hrec, hgle⟩ := ih hi gone j1 (by omega) (by omega) (by omega)
      refine ⟨hi', gone', ?_, hgle⟩
      simp only [hlt, ↓reduceIte, hrun, bind_ok, hle, uncurry_apply_pair, hj1, hrec]

private theorem assemble_add_at_total (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ (o : Option Usize) (left : Usize) (rows' : Slice assemble.Run),
      assemble.add_at rows len start stop = ok ((o, left), rows') ∧
      (o = none → left = len) ∧
      (∀ idx, o = some idx → idx.val < left.val) := by
  unfold assemble.add_at assemble.first_from
  by_cases hge : start >= stop
  · exact ⟨none, len, rows, by simp [hge], fun _ => rfl, fun _ h => by cases h⟩
  · simp only [hge, ↓reduceIte]
    obtain ⟨i, hi, hile⟩ := first_from_loop_total rows len start hlen len.val 0#usize
      (by have h0 : (0#usize).val = 0 := rfl; omega) (Nat.zero_le _)
    simp only [hi, bind_ok]
    have hmax := usize_max_ge_slice_len rows
    have h1 : (1#usize).val = 1 := rfl
    have hinsert_ok : ∀ (idx : Usize), idx.val ≤ len.val →
        ∃ (o : Option Usize) (left : Usize) (rows' : Slice assemble.Run),
          assemble.insert rows len idx start stop = ok ((o, left), rows') ∧
          (o = none → left = len) ∧
          (∀ k, o = some k → k.val < left.val) := by
      intro idx hidx_le
      unfold assemble.insert
      by_cases hfull : len >= Slice.len rows
      · exact ⟨none, len, rows, by simp [hfull], fun _ => rfl, fun _ h => by cases h⟩
      · have hlt_len : len.val < rows.length := by
          have hnot : ¬ (len.val ≥ (Slice.len rows).val) := hfull
          have hllen : (Slice.len rows).val = rows.length := by simp [Slice.len, Slice.length]
          omega
        obtain ⟨rows1, hr1, hr1len⟩ := insert_loop_total idx (len.val - idx.val) rows len rfl hidx_le hlt_len
        obtain ⟨rows2, hr2, _⟩ := slice_update_total rows1 idx { start := start, «end» := stop } (by omega)
        obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := len) (y := 1#usize) (by omega))
        exact ⟨some idx, i2, rows2, by simp only [hfull, ↓reduceIte, hr1, bind_ok, hr2, hi2],
          (fun h => by cases h), fun k hk => by cases hk; omega⟩
    by_cases heq : i = len
    · simp only [heq, ↓reduceIte]; exact hinsert_ok len (Nat.le_refl _)
    · have hilt : i.val < len.val := by
        have : i.val ≠ len.val := fun hv => heq (UScalar.eq_of_val_eq hv); omega
      obtain ⟨r, hr⟩ := slice_index_total rows i (by omega)
      simp only [heq, ↓reduceIte, hr, bind_ok]
      by_cases hlt_s : stop < r.start
      · simp only [hlt_s, ↓reduceIte]; exact hinsert_ok i hile
      · simp only [hlt_s, ↓reduceIte]
        have hmerge_ok : ∀ (rs : Slice assemble.Run), rs.length = rows.length →
            ∃ hi' left rs', assemble.merge_from rs len i stop = ok ((hi', left), rs') ∧
              rs'.length = rows.length ∧ i.val < left.val := by
          intro rs hrslen
          unfold assemble.merge_from
          obtain ⟨ri, hri⟩ := slice_index_total rs i (by omega)
          have hmax64 : ∃ hv, seq.max64 stop ri.end = ok hv := by
            unfold seq.max64; split <;> exact ⟨_, rfl⟩
          obtain ⟨hv, hhv⟩ := hmax64
          obtain ⟨j, hj, hjv⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
          obtain ⟨hi', gone, hm, hgle⟩ := merge_from_loop_total rs len (by omega) (len.val - j.val)
            hv 0#usize j rfl (by omega) (by have h0 : (0#usize).val = 0 := rfl; omega)
          have hgle_i : j.val + gone.val ≤ len.val := by
            have hbound : ∀ k (hi0 : U64) (g0 j0 : Usize) (hi1 : U64) (g1 : Usize),
                len.val - j0.val = k → j0.val ≤ len.val →
                assemble.merge_from_loop rs len hi0 g0 j0 = ok (hi1, g1) →
                g1.val ≤ g0.val + (len.val - j0.val) := by
              intro k
              induction k with
              | zero =>
                intro hi0 g0 j0 hi1 g1 hk0 hj0 hml
                rw [assemble.merge_from_loop] at hml
                have hnot : ¬ (j0 < len) := by intro h; have : j0.val < len.val := h; omega
                simp only [hnot, ↓reduceIte] at hml
                obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hml)
                omega
              | succ k' ihb =>
                intro hi0 g0 j0 hi1 g1 hk0 hj0 hml
                rw [assemble.merge_from_loop] at hml
                have hlt0 : j0 < len := by scalar_tac
                simp only [hlt0, ↓reduceIte] at hml
                obtain ⟨run0, _, hml⟩ := TcpLayerArrive.bind_ok_inv hml
                obtain ⟨⟨hi2, g2⟩, hg2, hml⟩ := TcpLayerArrive.bind_ok_inv hml
                obtain ⟨j2, hj2, hml⟩ := TcpLayerArrive.bind_ok_inv hml
                have hj2v : j2.val = j0.val + 1 := TcpLayerArrive.add_ok j0 1#usize j2 hj2
                have hg2_le : g2.val ≤ g0.val + 1 := by
                  split at hg2
                  · obtain ⟨_, _, hg2⟩ := TcpLayerArrive.bind_ok_inv hg2
                    obtain ⟨g3, hg3, hg2⟩ := TcpLayerArrive.bind_ok_inv hg2
                    obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg2)
                    have := TcpLayerArrive.add_ok g0 1#usize g3 hg3; omega
                  · obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hg2); omega
                have hih := ihb hi2 g2 j2 hi1 g1 (by omega) (by omega) hml
                omega
            have h0 : (0#usize).val = 0 := rfl
            have := hbound (len.val - j.val) hv 0#usize j hi' gone rfl (by omega) hm
            omega
          unfold assemble.remove
          by_cases hg0 : gone = 0#usize
          · refine ⟨hi', len, rs, ?_, hrslen, hilt⟩
            simp only [hri, bind_ok, hhv, hj, hm, uncurry_apply_pair, hg0, ↓reduceIte]
          · have hg_pos : 0 < gone.val := by
              have : gone.val ≠ 0 := fun hv0 => hg0 (UScalar.eq_of_val_eq hv0); omega
            obtain ⟨rs1, hrs1, hrs1len⟩ := remove_loop_total len gone hg_pos len.val rs j
              (by omega) (by omega) (by omega)
            obtain ⟨left, hleft, hleftv⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := gone) (by omega))
            refine ⟨hi', left, rs1, ?_, hrs1len.trans hrslen, by omega⟩
            simp only [hri, bind_ok, hhv, hj, hm, uncurry_apply_pair, hg0, ↓reduceIte, hrs1, hleft]
        by_cases hlt_st : start < r.start
        · obtain ⟨r1, back1, hmut1, hblen1⟩ := slice_index_mut_total rows i (by omega)
          obtain ⟨hi', left, rs2, hm, hrs2len, hileft⟩ := hmerge_ok (back1 { r1 with start := start }) (hblen1 _)
          obtain ⟨r2, back2, hmut2, _⟩ := slice_index_mut_total rs2 i (by omega)
          exact ⟨some i, left, back2 { r2 with «end» := hi' }, by
            simp only [hlt_st, ↓reduceIte, hmut1, bind_ok, uncurry_apply_pair, hm, hmut2],
            (fun h => by cases h), fun k hk => by cases hk; exact hileft⟩
        · obtain ⟨hi', left, rs1, hm, hrs1len, hileft⟩ := hmerge_ok rows rfl
          obtain ⟨r1, back1, hmut1, _⟩ := slice_index_mut_total rs1 i (by omega)
          exact ⟨some i, left, back1 { r1 with «end» := hi' }, by
            simp only [hlt_st, ↓reduceIte, hm, bind_ok, uncurry_apply_pair, hmut1],
            (fun h => by cases h), fun k hk => by cases hk; exact hileft⟩

/-- Total spec for `assemble.Runs.add_at`: succeeds whenever `RunsInv` holds,
preserving `RunsInv`, backing capacity, `len` on `none`, and `idx < len` on `some`. -/
theorem runs_add_at_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (start stop : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ (o : Option Usize) (r' : assemble.Runs E),
      assemble.Runs.add_at eR eM r start stop = ok (o, r') ∧
      TcpLayerSackInv.RunsInv lwE r' lo hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length ∧
      (o = none → r'.len = r.len) ∧
      (∀ idx, o = some idx → idx.val < r'.len.val) := by
  obtain ⟨_, hmut, _⟩ := lwE.as_mut r.rows
  have hlen : r.len.val ≤ (lwE.view r.rows).length := hinv.1
  obtain ⟨at_, left, s1, hadd, hnone, hsome⟩ := assemble_add_at_total (lwE.view r.rows) r.len start stop hlen
  have run := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd
  dsimp only at run
  obtain ⟨inv, capacity⟩ :=
    TcpLayerSackInv.runs_add_at_inv lwE r _ at_ start stop lo hi hinv hlo hhi run
  exact ⟨at_, _, run, inv, capacity, hnone, hsome⟩

/-- Total spec for `assemble.Runs.add`: succeeds whenever `RunsInv` holds,
preserving `RunsInv` and backing capacity. -/
theorem runs_add_total (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (start stop : U64) (lo hi : Nat)
    (hinv : TcpLayerSackInv.RunsInv lwE r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ b r', assemble.Runs.add eR eM r start stop = ok (b, r') ∧
      TcpLayerSackInv.RunsInv lwE r' lo hi ∧
      (lwE.view r'.rows).length = (lwE.view r.rows).length := by
  obtain ⟨at_, result, run, inv, capacity, _, _⟩ :=
    runs_add_at_total eR eM lwE r start stop lo hi hinv hlo hhi
  refine ⟨core.option.Option.is_some at_, result, ?_, inv, capacity⟩
  unfold assemble.Runs.add
  simp only [run, bind_ok, uncurry_apply_pair]

private theorem first_hole_loop_total (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) (max : U64) :
    ∀ fuel (cur : U64) (i : Usize), len.val - i.val ≤ fuel → i.val ≤ len.val →
      ∃ a b : U64, assemble.first_hole_loop rows len max cur i = ok (a, b) := by
  have h1u : (1#usize).val = 1 := rfl
  intro fuel
  induction fuel with
  | zero =>
    intro cur i hfuel _
    have hge : ¬ (i < len) := by change ¬ (i.val < len.val); omega
    rw [assemble.first_hole_loop]
    exact ⟨cur, max, by simp [hge]⟩
  | succ k ih =>
    intro cur i hfuel hile
    rw [assemble.first_hole_loop]
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      obtain ⟨run, hrun⟩ := slice_index_total rows i (by omega)
      have hmaxU := usize_max_ge_slice_len rows
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      simp only [hlt, ↓reduceIte, hrun, bind_ok]
      by_cases h1 : run.«end» <= cur
      · obtain ⟨a, b, hrec⟩ := ih cur i1 (by omega) (by omega)
        exact ⟨a, b, by simp only [h1, ↓reduceIte, hi1, bind_ok, hrec]⟩
      · by_cases h2 : run.start > cur
        · obtain ⟨m, hm⟩ : ∃ m, seq.min64 run.start max = ok m := by
            unfold seq.min64; split <;> exact ⟨_, rfl⟩
          exact ⟨cur, m, by simp only [h1, h2, ↓reduceIte, hm, bind_ok]⟩
        · by_cases h3 : run.«end» >= max
          · exact ⟨max, max, by simp [h1, h2, h3]⟩
          · obtain ⟨a, b, hrec⟩ := ih run.«end» i1 (by omega) (by omega)
            exact ⟨a, b, by simp only [h1, h2, h3, ↓reduceIte, hi1, bind_ok, hrec]⟩
    · exact ⟨cur, max, by simp [hlt]⟩

theorem runs_first_hole_total {E : Type}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwE : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (fr max : U64)
    (hlen : r.len.val ≤ (lwE.view r.rows).length) :
    ∃ a b : U64, assemble.Runs.first_hole eR eM r fr max = ok (a, b) := by
  unfold assemble.Runs.first_hole assemble.first_hole
  rw [lwE.as_ref, bind_ok]
  by_cases hge : fr >= max
  · exact ⟨fr, fr, by simp [hge]⟩
  · simp only [hge, ↓reduceIte]
    have h0u : (0#usize).val = 0 := rfl
    exact first_hole_loop_total (lwE.view r.rows) r.len hlen max r.len.val fr 0#usize
      (by omega) (Nat.zero_le _)

theorem smoothed_rtt_total (t : fictionet_core.rtt.Tcp) :
    ∃ o : Option U64, fictionet_core.rtt.Tcp.smoothed_rtt t = ok o := by
  unfold fictionet_core.rtt.Tcp.smoothed_rtt
  cases h : t.estimate with
  | none => exact ⟨none, rfl⟩
  | some est =>
    have hnz : fictionet_core.rtt.SCALE.val ≠ 0 := by unfold fictionet_core.rtt.SCALE; decide
    obtain ⟨q, hq, _⟩ := ok_of_spec (UScalar.div_ceil.spec est.smoothed.upper fictionet_core.rtt.SCALE hnz)
    exact ⟨some (UScalar.cast .U64 q), by simp only [core.num.U128.div_ceil, hq, bind_ok, lift]⟩

theorem ep_round_check_ok (c : conn.Conn B E) (covered : Bool) :
    ∃ d, arrive.Conn.ep_round_check iR iM eR eM c covered = ok d := by
  obtain ⟨smoothed, hsmoothed⟩ := smoothed_rtt_total c.incarnation.rtt
  unfold arrive.Conn.ep_round_check seq.max64
  simp only [lift, bind_ok, hsmoothed, TcpLayerTopCloseSpec.rto_ms_spec]
  cases c.incarnation.min_rtt_sample <;> cases smoothed <;> cases c.incarnation.congestion.repair <;>
    cases c.incarnation.send_cold.ep_last_retransmitted <;> simp <;> split_ifs <;> simp
  all_goals (repeat (first | split | simp only [bind_ok]))
  all_goals simp
  all_goals (split <;> simp)

theorem ep_round_check_total (c : conn.Conn B E) (covered : Bool) :
    ∃ segments : U64,
      arrive.Conn.ep_round_check iR iM eR eM c covered =
        ok { c with incarnation.send_cold.ep_seg_sent := segments } := by
  obtain ⟨d, hd⟩ := ep_round_check_ok iR iM eR eM c covered
  obtain ⟨count, rfl⟩ := TcpLayerArrive.ep_round_check_result iR iM eR eM c d covered hd
  exact ⟨count, hd⟩

theorem ep_round_ack_total (c : conn.Conn B E) (ack : U64) :
    ∃ segments : U64,
      arrive.Conn.ep_round_ack iR iM eR eM c ack =
        ok { c with incarnation.send_cold.ep_seg_sent := segments } := by
  unfold arrive.Conn.ep_round_ack
  exact ep_round_check_total iR iM eR eM c _

/-- SACK ingestion always returns on a well-formed scoreboard. It reports
whether new data was learned and may reset the fast recovery round counter. -/
theorem ingest_sack_blocks_total_spec (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (inspect : Bool)
    (hinv : TcpLayerSackInv.SackBoardInv lwE c)
    (huna_lim : c.incarnation.send.una.val < seq.LIMIT.val) :
    ∃ (learned : Bool) (sk : assemble.Runs E) (segments : U64) (mask : U8),
      let c' := { c with
        sacked := sk, incarnation.send_cold.ep_seg_sent := segments, incarnation.cold_mask := mask }
      arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect = ok (learned, c') ∧
      TcpLayerSackInv.SackBoardInv lwE c' ∧
      (lwE.view sk.rows).length = (lwE.view c.sacked.rows).length ∧
      (mask.val &&& conn.COLD_DEFERRED.val) =
        (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound c' := by
  let sending := c.incarnation.send
  let last := c.incarnation.send_cold.ep_last_seq
  have hlim_val : seq.LIMIT.val = 4611686018427387904 := by unfold seq.LIMIT; rfl
  have hfour : (4#usize).val = 4 := rfl
  have husize_max : 4 ≤ UScalar.max UScalarTy.Usize := by
    rw [UScalar.max_def]
    rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
  have hloop_total (limit : Usize) (hlimit : limit.val ≤ 4) :
      ∀ k (j : Usize) (runs : assemble.Runs E) (covered learned : Bool),
        limit.val - j.val = k → j.val ≤ limit.val →
        TcpLayerSackInv.RunsInv lwE runs sending.una.val sending.max.val →
        ∃ runs' covered' learned',
          arrive.Conn.ingest_sack_blocks_loop eR eM sending runs sack inspect limit
              last covered j learned = ok (sending, runs', covered', learned') ∧
          TcpLayerSackInv.RunsInv lwE runs' sending.una.val sending.max.val ∧
          (lwE.view runs'.rows).length = (lwE.view runs.rows).length := by
    intro k
    induction k with
    | zero =>
      intro j runs covered learned hk hj hruns
      have hnot : ¬ (j < limit) := by change ¬ (j.val < limit.val); omega
      rw [arrive.Conn.ingest_sack_blocks_loop]
      exact ⟨runs, covered, learned, by simp only [hnot, ↓reduceIte], hruns, rfl⟩
    | succ k ih =>
      intro j runs covered learned hk hj hruns
      have hjval : j.val < limit.val := by omega
      have hlt : j < limit := hjval
      have hindex : j.val < sack.val.length := by have := sack.property; omega
      have hblock : Array.index_usize sack j = ok sack.val[j.val] := by
        unfold Array.index_usize
        simp [List.getElem?_eq_getElem hindex]
      obtain ⟨left, hleft, _⟩ := ok_of_spec
        (lift_seq_spec sending.una sack.val[j.val].left (by dsimp [sending]; omega))
      obtain ⟨right, hright, _⟩ := ok_of_spec
        (lift_seq_spec sending.una sack.val[j.val].right (by dsimp [sending]; omega))
      have hone : (1#usize).val = 1 := rfl
      obtain ⟨j', hnext, hnextv⟩ :=
        ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize) (by omega))
      rw [arrive.Conn.ingest_sack_blocks_loop]
      simp only [hlt, ↓reduceIte, hblock, bind_ok, hleft, hright]
      by_cases valid : ((left > sending.una) && (left < right)) && (right <= sending.max)
      · have bounds := valid
        simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
        have hlo : sending.una.val ≤ left.val := Nat.le_of_lt bounds.1.1
        have hhi : right.val ≤ sending.max.val := bounds.2
        obtain ⟨added, next, hadd, hnextinv, hcap⟩ :=
          runs_add_total eR eM lwE runs left right _ _ hruns hlo hhi
        have hnew : ∃ isNew : Bool,
            (if inspect then if learned then ok (runs, false) else do
              let i1 ← seq.max64 left runs.dropped
              let (lo, hi) ← assemble.Runs.first_hole eR eM runs i1 right
              ok (runs, lo < hi)
            else ok (runs, false)) = ok (runs, isNew) := by
          cases inspect <;> cases learned <;> try exact ⟨false, rfl⟩
          have hmax : ∃ m, seq.max64 left runs.dropped = ok m := by
            unfold seq.max64; split <;> exact ⟨_, rfl⟩
          obtain ⟨m, hm⟩ := hmax
          obtain ⟨lo, hi, hhole⟩ := runs_first_hole_total eR eM lwE runs m right hruns.1
          exact ⟨decide (lo < hi), by simp only [Bool.true_eq, ↓reduceIte, Bool.false_eq_true,
            hm, hhole, bind_ok, uncurry_apply_pair]⟩
        obtain ⟨isNew, hisNew⟩ := hnew
        obtain ⟨runs', covered', learned', hrec, hruns', hcap'⟩ :=
          ih j' next
            (covered || ((left <= last) && (last < right)))
            (learned || (added && isNew)) (by omega) (by omega) hnextinv
        refine ⟨runs', covered', learned', ?_, hruns', hcap'.trans hcap⟩
        simp only [valid, ↓reduceIte, hisNew, bind_ok, hadd, uncurry_apply_pair, hnext, hrec]
      · obtain ⟨runs', covered', learned', hrec, hruns', hcap⟩ :=
          ih j' runs covered learned (by omega) (by omega) hruns
        exact ⟨runs', covered', learned', by simp only [valid, Bool.false_eq_true,
          ↓reduceIte, bind_ok, uncurry_apply_pair, hnext, hrec], hruns', hcap⟩
  let count := UScalar.cast .Usize sack_len
  let limit := if count <= 4#usize then count else 4#usize
  have hlimit : limit.val ≤ 4 := by
    dsimp only [limit]
    split
    · exact ‹count ≤ 4#usize›
    · exact hfour.le
  have hlimitResult : (if count <= 4#usize then ok count else ok 4#usize) = ok limit := by
    dsimp only [limit]
    split <;> rfl
  obtain ⟨runs, covered, learned, hloop, hruns, hcap⟩ :=
    hloop_total limit hlimit limit.val 0#usize c.sacked false false (by simp) (Nat.zero_le _) hinv
  let boarded := { c with sacked := runs }
  let checked : Result (conn.Conn B E) :=
    match c.incarnation.congestion.recovery with
    | .Fast => arrive.Conn.ep_round_check iR iM eR eM boarded covered
    | .None | .Timeout => ok boarded
  have hround : ∃ segments : U64,
      checked = ok { boarded with incarnation.send_cold.ep_seg_sent := segments } := by
    unfold checked
    cases c.incarnation.congestion.recovery
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, rfl⟩
    · exact ep_round_check_total iR iM eR eM boarded covered
    · exact ⟨c.incarnation.send_cold.ep_seg_sent, rfl⟩
  obtain ⟨segments, hround⟩ := hround
  obtain ⟨mask, hmask, hdeferred, hsound⟩ :=
    refresh_cold_mask_spec iR iM eR eM { boarded with incarnation.send_cold.ep_seg_sent := segments }
  refine ⟨learned, runs, segments, mask, ?_, hruns, hcap, hdeferred, hsound⟩
  have hboard (mode : congestion.Recovery) (same : c.incarnation.congestion.recovery = mode) :
      { boarded with incarnation.congestion.recovery := mode } = boarded := by
    rw [← same]
  have follows :
      arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect =
        Std.bind checked (fun next =>
          Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM next) (fun masked => ok (learned, masked))) := by
    unfold arrive.Conn.ingest_sack_blocks
    change (if UScalar.cast .Usize sack_len <= 4#usize
      then ok (UScalar.cast .Usize sack_len) else ok 4#usize) = ok limit at hlimitResult
    dsimp only [sending, last] at hloop
    simp only [lift, bind_ok]
    rw [hlimitResult, bind_ok, hloop, bind_ok]
    simp only [uncurry_apply_pair]
    dsimp only [checked]
    cases recovery : c.incarnation.congestion.recovery <;>
      simp only [recovery, bind_ok, uncurry_apply_pair, Bool.true_eq,
        Bool.false_eq_true, ↓reduceIte]
    all_goals
      first
      | exact congrArg
          (fun next => Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM next)
            (fun masked => ok (learned, masked))) (hboard _ recovery)
      | exact congrArg
          (fun next => Std.bind (arrive.Conn.ep_round_check iR iM eR eM next covered)
            (fun checkedRow => Std.bind (conn.Conn.refresh_cold_mask iR iM eR eM checkedRow)
              (fun masked => ok (learned, masked)))) (hboard _ recovery)
  rw [follows, hround, bind_ok, hmask, bind_ok]

/-! ## 3. Total `sample`, `sample_karn`, and `sample_from_ack` -/

/-- An RTT observation at or after its send moves the estimator and records the minimum sample. -/
theorem observe_rtt_ok (c : conn.Conn B E) (obs : fictionet_core.rtt.TcpSample)
    (t : fictionet_core.rtt.Tcp) (hle : obs.sent_at.val ≤ obs.acknowledged_at.val)
    (ht : fictionet_core.rtt.Tcp.observe c.incarnation.rtt_config c.incarnation.rtt obs = ok t) :
    ∃ m : U64, arrive.Conn.observe_rtt iR iM eR eM c obs =
      ok { c with incarnation.rtt := t, incarnation.min_rtt_sample := some m } := by
  unfold arrive.Conn.observe_rtt
  obtain ⟨e, he, -⟩ := ok_of_spec (UScalar.sub_spec (x := obs.acknowledged_at) (y := obs.sent_at) hle)
  rw [he, bind_ok]
  cases hm : c.incarnation.min_rtt_sample with
  | none => exact ⟨e, by simp only [hm, bind_ok, ht]⟩
  | some p =>
    unfold seq.min64
    by_cases hlt : p < e
    · exact ⟨p, by simp only [hm, hlt, ↓reduceIte, bind_ok, ht]⟩
    · exact ⟨e, by simp only [hm, hlt, ↓reduceIte, bind_ok, ht]⟩

theorem sample_total_spec (c : conn.Conn B E) (echo : U32)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m, arrive.Conn.sample iR iM eR eM c echo =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
        let r := core.num.U32.wrapping_sub tv echo
        (r.val ≥ 2147483648 → rtt' = c.incarnation.rtt) ∧
        (r.val < 2147483648 →
          RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
            (RttProofs.tcp c.incarnation.rtt)
            (RttProofs.sample
              { sent_at := 0#u64, acknowledged_at := core.convert.num.FromU64U32.from r,
                retransmitted := false, timestamp_disambiguated := true }))) := by
  obtain ⟨tv, htv, _⟩ := tx_tsval_spec iR iM eR eM c
  set r := core.num.U32.wrapping_sub tv echo
  by_cases hge : r >= 2147483648#u32
  · have hgev : (core.num.U32.wrapping_sub tv echo).val ≥ 2147483648 := hge
    dsimp only [r] at hge
    refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, ?_, hbound, fun tv0 htv0 => by
      rw [htv] at htv0; obtain rfl := Result.ok_injective htv0
      exact ⟨fun _ => rfl, fun hlt => by omega⟩⟩
    unfold arrive.Conn.sample
    simp only [htv, bind_ok, lift, hge, ↓reduceIte]
  · have hltv : (core.num.U32.wrapping_sub tv echo).val < 2147483648 := by
      have : ¬ (r.val ≥ 2147483648) := hge; dsimp only [r] at this; omega
    dsimp only [r] at hge
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := 0#u64, acknowledged_at := core.convert.num.FromU64U32.from r,
        retransmitted := false, timestamp_disambiguated := true }
    obtain ⟨rtt', hrtt', hrtt'_eq⟩ := ok_of_spec
      (RttProofs.tcp_observe_spec c.incarnation.rtt_config c.incarnation.rtt obs hvalid hbound)
    have hrep : (RttProofs.sample obs).Representable := by
      simp only [RttProofs.sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      constructor <;> scalar_tac
    have hbound' : (RttProofs.tcp rtt').Bounded := by
      rw [hrtt'_eq]
      exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample obs) hbound hrep
    obtain ⟨m, hm⟩ := observe_rtt_ok iR iM eR eM c obs rtt' (by dsimp only [obs]; simp) hrtt'
    refine ⟨rtt', some m, ?_, hbound', fun tv0 htv0 => by
      rw [htv] at htv0; obtain rfl := Result.ok_injective htv0
      exact ⟨fun h => by omega, fun _ => hrtt'_eq⟩⟩
    unfold arrive.Conn.sample
    dsimp only [obs, r] at hm
    simp only [htv, bind_ok, lift, hge, ↓reduceIte, hm]

theorem sample_karn_total_spec (c : conn.Conn B E)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ rtt' m, arrive.Conn.sample_karn iR iM eR eM c =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.now.val < c.incarnation.karn.sent_at.val → rtt' = c.incarnation.rtt) ∧
      (c.incarnation.karn.sent_at.val ≤ c.now.val →
        RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
          (RttProofs.tcp c.incarnation.rtt)
          (RttProofs.sample
            { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
              retransmitted := false, timestamp_disambiguated := false })) := by
  unfold arrive.Conn.sample_karn
  by_cases hlt : c.now < c.incarnation.karn.sent_at
  · have hltv : c.now.val < c.incarnation.karn.sent_at.val := hlt
    exact ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, by simp [hlt], hbound, fun _ => rfl,
      fun h => by omega⟩
  · have hgev : c.incarnation.karn.sent_at.val ≤ c.now.val := by
      have : ¬ (c.now.val < c.incarnation.karn.sent_at.val) := hlt; omega
    let obs : fictionet_core.rtt.TcpSample :=
      { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
        retransmitted := false, timestamp_disambiguated := false }
    obtain ⟨rtt', hrtt', hrtt'_eq⟩ := ok_of_spec
      (RttProofs.tcp_observe_spec c.incarnation.rtt_config c.incarnation.rtt obs hvalid hbound)
    have hrep : (RttProofs.sample obs).Representable := by
      simp only [RttProofs.sample, RttSpec.Tcp.Sample.Representable, RttSpec.clockLimit]
      constructor <;> scalar_tac
    have hbound' : (RttProofs.tcp rtt').Bounded := by
      rw [hrtt'_eq]
      exact RttSpec.FiniteTcp.observe_bounded ⟨RttProofs.config c.incarnation.rtt_config, hvalid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample obs) hbound hrep
    obtain ⟨m, hm⟩ := observe_rtt_ok iR iM eR eM
      { c with incarnation.karn := { c.incarnation.karn with active := false } } obs rtt' hgev hrtt'
    dsimp only [obs] at hm
    exact ⟨rtt', some m, by simp only [hlt, ↓reduceIte]; exact hm, hbound',
      fun h => by omega, fun _ => hrtt'_eq⟩

/-- Subtracting a timestamp emitted with the same connection offset gives
elapsed time modulo the wire clock period. -/
theorem ack_timestamp_elapsed (c : conn.Conn B E) {tv echo : U32} {sent : Nat}
    (current : conn.Conn.tx_tsval iR iM eR eM c = ok tv)
    (encoded : UInt32.ofNat echo.val =
      UInt32.ofNat sent + UInt32.ofNat c.incarnation.send_cold.ts_offset.val)
    (chronology : sent ≤ c.now.val) :
    (core.num.U32.wrapping_sub tv echo).val = (c.now.val - sent) % 4294967296 := by
  obtain ⟨actual, written, encoding⟩ := tx_tsval_spec iR iM eR eM c
  rw [current] at written
  obtain rfl := Result.ok_injective written
  change UInt32.ofNat tv.val =
    UInt32.ofNat c.now.val + UInt32.ofNat c.incarnation.send_cold.ts_offset.val at encoding
  have nowWire := congrArg UInt32.toNat encoding
  have sentWire := congrArg UInt32.toNat encoded
  have tvBound : tv.val < 4294967296 := tv.hBounds
  have echoBound : echo.val < 4294967296 := echo.hBounds
  simp only [UInt32.toNat_add, UInt32.toNat_ofNat'] at nowWire sentWire
  rw [Nat.mod_eq_of_lt tvBound] at nowWire
  rw [Nat.mod_eq_of_lt echoBound] at sentWire
  rw [core.num.U32.wrapping_sub_val_eq]
  have period : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]
    rfl
  rw [period]
  omega

#print axioms ack_timestamp_elapsed

/-- The native estimator's input after timestamp and Karn selection. -/
def ackRttSample (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (tv : U32) : Option fictionet_core.rtt.TcpSample :=
  match c.incarnation.agreed.stamps with
  | .On => match stamps with
    | none => none
    | some (_, echo) =>
      let delta := core.num.U32.wrapping_sub tv echo
      if delta.val < 2147483648 then
        some { sent_at := 0#u64,
               acknowledged_at := core.convert.num.FromU64U32.from delta,
               retransmitted := false, timestamp_disambiguated := true }
      else none
  | .Off => if c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val ∧
      c.incarnation.karn.sent_at.val ≤ c.now.val then
    some { sent_at := c.incarnation.karn.sent_at, acknowledged_at := c.now,
           retransmitted := false, timestamp_disambiguated := false }
  else none

/-- An ACK's native RTT update, or the unchanged estimator when there is no sample. -/
def AckRttObservation (c : conn.Conn B E) (stamps : Option (U32 × U32)) (ack : U64)
    (rtt' : fictionet_core.rtt.Tcp) (valid : (RttProofs.config c.incarnation.rtt_config).Valid) : Prop :=
  ∀ tv : U32, conn.Conn.tx_tsval iR iM eR eM c = ok tv →
    match ackRttSample c stamps ack tv with
    | none => rtt' = c.incarnation.rtt
    | some observed =>
      RttProofs.tcp rtt' = RttSpec.FiniteTcp.observe ⟨RttProofs.config c.incarnation.rtt_config, valid⟩
        (RttProofs.tcp c.incarnation.rtt) (RttProofs.sample observed)

theorem sample_from_ack_observation_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps ack =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := kact } } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.incarnation.agreed.stamps = conn.Stamps.On →
        kact = false ∧
        (stamps = none → rtt' = c.incarnation.rtt) ∧
        (∀ v echo, stamps = some (v, echo) →
          arrive.Conn.sample iR iM eR eM { c with incarnation.karn := { c.incarnation.karn with active := false } } echo =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } })) ∧
      (c.incarnation.agreed.stamps = conn.Stamps.Off →
        (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val →
          kact = false ∧
          arrive.Conn.sample_karn iR iM eR eM c =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } }) ∧
        (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) →
          kact = c.incarnation.karn.active ∧ rtt' = c.incarnation.rtt ∧
            m = c.incarnation.min_rtt_sample)) ∧
      AckRttObservation iR iM eR eM c stamps ack rtt' hvalid := by
  unfold arrive.Conn.sample_from_ack
  cases hst : c.incarnation.agreed.stamps with
  | On =>
    have heta :
        ({ c with
           incarnation.agreed := { c.incarnation.agreed with stamps := conn.Stamps.On },
           incarnation.karn := { c.incarnation.karn with active := false } } : conn.Conn B E) =
        { c with incarnation.karn := { c.incarnation.karn with active := false } } := by
      rw [← hst]
    cases hss : stamps with
    | none =>
      refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, false, ?_, hbound,
        fun _ => ⟨rfl, fun _ => rfl, fun _ _ h => by cases h⟩,
        (fun h => by cases h), fun _ _ => by simp only [ackRttSample, hst]⟩
      simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, heta]
    | some p =>
      rcases p with ⟨v, echo⟩
      obtain ⟨rtt', m, hs, hbound', exactSample⟩ :=
        sample_total_spec iR iM eR eM { c with incarnation.karn := { c.incarnation.karn with active := false } } echo hvalid hbound
      refine ⟨rtt', m, false, ?_, hbound', fun _ => ⟨rfl, (fun h => by cases h), fun v0 e0 h => by
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact hs⟩,
        (fun h => by cases h), ?_⟩
      · simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, heta, hs]
      · intro tv htv
        have tx : conn.Conn.tx_tsval iR iM eR eM
            { c with incarnation.karn := { c.incarnation.karn with active := false } } = ok tv := htv
        obtain ⟨rejected, observed⟩ := exactSample tv tx
        by_cases accepted : (core.num.U32.wrapping_sub tv echo).val < 2147483648
        · simpa only [ackRttSample, hst, accepted, ↓reduceIte] using observed accepted
        · simpa only [ackRttSample, hst, accepted, ↓reduceIte] using rejected (by omega)
  | Off =>
    have heta : { c with incarnation.agreed := { c.incarnation.agreed with stamps := conn.Stamps.Off } } = c := by rw [← hst]
    by_cases hka : c.incarnation.karn.active && decide (ack >= c.incarnation.karn.seq)
    · have hkap : c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hka; exact hka
      obtain ⟨rtt', m, hk, hbound', rejected, observed⟩ := sample_karn_total_spec iR iM eR eM c hvalid hbound
      refine ⟨rtt', m, false, ?_, hbound', (fun h => by cases h), fun _ =>
        ⟨fun _ => ⟨rfl, hk⟩, fun h => absurd hkap h⟩, ?_⟩
      · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hka, heta, hk]
      · intro tv htv
        by_cases chronology : c.incarnation.karn.sent_at.val ≤ c.now.val
        · simpa only [ackRttSample, hst, hkap.1, hkap.2, chronology, true_and, ↓reduceIte] using
            observed chronology
        · simpa only [ackRttSample, hst, hkap.1, hkap.2, chronology, true_and, ↓reduceIte] using
            rejected (by omega)
    · have hkan : ¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) := by
        rintro ⟨h1, h2⟩; apply hka
        simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨h1, h2⟩
      refine ⟨c.incarnation.rtt, c.incarnation.min_rtt_sample, c.incarnation.karn.active, ?_, hbound,
        (fun h => by cases h), fun _ => ⟨fun h => absurd h hkan, fun _ => ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      · simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hka, heta]
      · intro tv htv
        have absent : ¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val ∧
            c.incarnation.karn.sent_at.val ≤ c.now.val) := fun selected => hkan ⟨selected.1, selected.2.1⟩
        simp only [ackRttSample, hst, absent, ↓reduceIte]

theorem sample_from_ack_total_spec (c : conn.Conn B E)
    (stamps : Option (U32 × U32)) (ack : U64)
    (hvalid : (RttProofs.config c.incarnation.rtt_config).Valid)
    (hbound : (RttProofs.tcp c.incarnation.rtt).Bounded) :
    ∃ (rtt' : fictionet_core.rtt.Tcp) (m : Option U64) (kact : Bool),
      arrive.Conn.sample_from_ack iR iM eR eM c stamps ack =
        ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := kact } } ∧
      (RttProofs.tcp rtt').Bounded ∧
      (c.incarnation.agreed.stamps = conn.Stamps.On →
        kact = false ∧
        (stamps = none → rtt' = c.incarnation.rtt) ∧
        (∀ v echo, stamps = some (v, echo) →
          arrive.Conn.sample iR iM eR eM { c with incarnation.karn := { c.incarnation.karn with active := false } } echo =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } })) ∧
      (c.incarnation.agreed.stamps = conn.Stamps.Off →
        (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val →
          kact = false ∧
          arrive.Conn.sample_karn iR iM eR eM c =
            ok { c with incarnation.rtt := rtt', incarnation.min_rtt_sample := m, incarnation.karn := { c.incarnation.karn with active := false } }) ∧
        (¬ (c.incarnation.karn.active = true ∧ c.incarnation.karn.seq.val ≤ ack.val) →
          kact = c.incarnation.karn.active ∧ rtt' = c.incarnation.rtt ∧
            m = c.incarnation.min_rtt_sample)) := by
  obtain ⟨rtt', m, active, run, bounded, stampsOn, stampsOff, _⟩ :=
    sample_from_ack_observation_spec iR iM eR eM c stamps ack hvalid hbound
  exact ⟨rtt', m, active, run, bounded, stampsOn, stampsOff⟩

#print axioms sample_from_ack_observation_spec

/-! ## 4. Total `loss_threshold`, `cubic_w_max_update`, `cubic_on_ece`, and `handle_ece` -/

theorem seq_min64_spec (a b : U64) : ∃ v : U64, seq.min64 a b = ok v ∧ v.val = min a.val b.val := by
  unfold seq.min64
  by_cases h : a < b
  · have hv : a.val < b.val := h; exact ⟨a, by simp only [h, ↓reduceIte], by omega⟩
  · have hv : ¬ (a.val < b.val) := h; exact ⟨b, by simp only [h, ↓reduceIte], by omega⟩

theorem seq_max64_spec (a b : U64) : ∃ v : U64, seq.max64 a b = ok v ∧ v.val = max a.val b.val := by
  unfold seq.max64
  by_cases h : a < b
  · have hv : a.val < b.val := h; exact ⟨b, by simp only [h, ↓reduceIte], by omega⟩
  · have hv : ¬ (a.val < b.val) := h; exact ⟨a, by simp only [h, ↓reduceIte], by omega⟩

theorem timers_settle_spec (t : conn.Timers) :
    ∃ w : U64, conn.Timers.settle t = ok { t with wake := w } ∧
      w.val = min t.retransmit.val (min t.ack.val (min t.time_wait.val (min t.persist.val t.idle.val))) := by
  unfold conn.Timers.settle
  obtain ⟨first, h1, h1v⟩ := seq_min64_spec t.retransmit t.persist
  obtain ⟨second, h2, h2v⟩ := seq_min64_spec t.time_wait t.ack
  obtain ⟨i, h3, h3v⟩ := seq_min64_spec first second
  obtain ⟨i1, h4, h4v⟩ := seq_min64_spec i t.idle
  refine ⟨i1, by simp only [h1, bind_ok, h2, h3, h4], ?_⟩
  omega

theorem conn_rto_ms_spec (c : conn.Conn B E) :
    ∃ rto : U64, conn.Conn.rto_ms iR iM eR eM c = ok rto := by
  obtain ⟨r128, hr128, _⟩ := ok_of_spec (RttProofs.tcp_rto_spec c.incarnation.rtt)
  unfold conn.Conn.rto_ms
  simp only [hr128, bind_ok, lift]
  split <;> exact ⟨_, rfl⟩

theorem loss_threshold_total_spec (flight mss : U64) (hmss : mss.val ≤ 65535) :
    ∃ th : U64, congestion.loss_threshold flight mss = ok th ∧
      th.val = max (flight.val / 2) (2 * mss.val) := by
  unfold congestion.loss_threshold
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := flight) (y := 2#u64) (by decide)
  obtain ⟨m2, hm2, hm2v⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := mss) (by rw [h2, hmax64]; omega))
  obtain ⟨th, hth, hthv⟩ := seq_max64_spec q m2
  refine ⟨th, ?_, by rw [hthv, hqv, hm2v, h2]⟩
  simp only [hq, bind_ok, hm2, hth]

theorem cubic_w_max_update_total_spec (cwnd w_max : U64) (fast_convergence : Bool) :
    ∃ w' : U64, congestion.cubic_w_max_update cwnd w_max fast_convergence = ok w' := by
  unfold congestion.cubic_w_max_update
  by_cases h : fast_convergence && decide (cwnd < w_max)
  · simp only [h, ↓reduceIte, lift, bind_ok]
    have hmax128 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
      rw [UScalar.max_def]; simp [UScalarTy.numBits]
    have hcw : (UScalar.cast .U128 cwnd).val < 2 ^ 64 := by
      rw [UScalar.cast_val_eq]
      have hb : cwnd.val < 2 ^ 64 := cwnd.hBounds
      simp only [UScalarTy.numBits]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb
    have h17 : (17#u128).val = 17 := rfl
    obtain ⟨i1, hi1, _⟩ := ok_of_spec
      (UScalar.mul_spec (x := UScalar.cast .U128 cwnd) (y := 17#u128) (by rw [h17, hmax128]; omega))
    obtain ⟨i2, hi2, _⟩ := UScalar.div_spec (x := i1) (y := 20#u128) (by decide)
    exact ⟨UScalar.cast .U64 i2, by simp only [hi1, bind_ok, hi2]⟩
  · exact ⟨cwnd, by simp only [h, Bool.false_eq_true, ↓reduceIte]⟩

theorem cubic_on_ece_total_spec (c : congestion.Congestion) (cb : congestion.Cubic)
    (flight : U64) (hmss : c.mss.val ≤ 65535) :
    ∃ c' cb', congestion.cubic_on_ece c cb flight = ok (c', cb') ∧
      c'.mss = c.mss ∧ c'.recover = c.recover ∧ c'.recovery = c.recovery ∧
      c'.repair = c.repair ∧ c'.round_end = c.round_end ∧
      c'.duplicate_acks = c.duplicate_acks := by
  unfold congestion.cubic_on_ece
  obtain ⟨w', hw'⟩ := cubic_w_max_update_total_spec c.cwnd cb.w_max cb.fast_convergence
  have hmax128 : UScalar.max UScalarTy.U128 = 2 ^ 128 - 1 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hmax64 : UScalar.max UScalarTy.U64 = 18446744073709551615 := by
    rw [UScalar.max_def]; simp [UScalarTy.numBits]
  have hfl : (UScalar.cast .U128 flight).val < 2 ^ 64 := by
    rw [UScalar.cast_val_eq]
    have hb : flight.val < 2 ^ 64 := flight.hBounds
    simp only [UScalarTy.numBits]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb
  have h7 : (7#u128).val = 7 := rfl
  have h2 : (2#u64).val = 2 := rfl
  obtain ⟨i2, hi2, _⟩ := ok_of_spec
    (UScalar.mul_spec (x := UScalar.cast .U128 flight) (y := 7#u128) (by rw [h7, hmax128]; omega))
  obtain ⟨i3, hi3, _⟩ := UScalar.div_spec (x := i2) (y := 10#u128) (by decide)
  set raw := UScalar.cast .U64 i3
  obtain ⟨i4, hi4, _⟩ := seq_max64_spec raw c.mss
  obtain ⟨i5, hi5, _⟩ := ok_of_spec (UScalar.mul_spec (x := 2#u64) (y := c.mss) (by rw [h2, hmax64]; omega))
  obtain ⟨i6, hi6, _⟩ := seq_max64_spec raw i5
  refine ⟨{ c with cwnd := i4, ssthresh := i6 },
    { cb with w_max := w', cwnd_prior := c.cwnd, epoch_active := false, cwnd_cnt := 0#u64, est_rem := 0#u64 },
    ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
  dsimp only [raw] at hi4 hi6
  simp only [hw', bind_ok, lift, hi2, hi3, hi4, hi5, hi6]

/-- ECE does not start or end loss recovery and does not change its duplicate
ACK count or repair mode. Its congestion update only reduces the current window or threshold. -/
def EceAckFrame (old new : congestion.Congestion) : Prop :=
  new.mss = old.mss ∧ new.recover = old.recover ∧ new.recovery = old.recovery ∧
  new.duplicate_acks = old.duplicate_acks ∧ new.cwnd.val ≤ old.cwnd.val ∧
  new.ssthresh.val ≤ old.ssthresh.val ∧ new.repair = old.repair

private theorem min64_le_left {a b n : U64} (h : seq.min64 a b = ok n) :
    n.val ≤ a.val := by
  obtain ⟨x, hx, hv⟩ := seq_min64_spec a b
  have he := h.symm.trans hx
  simp only [ok.injEq] at he
  rw [he, hv]
  exact Nat.min_le_left _ _

/-- Total spec for `arrive.Conn.handle_ece`, exposing the exact struct-update shape
and preserving `CongestionWf`, `COLD_DEFERRED`, `ColdMaskSound`, and timer wake. The
retransmission timer is kept or armed at now + RTO (saturating). An already
finite timer can only be extended. -/
theorem handle_ece_total_frame_spec (c : conn.Conn B E) (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (tm : conn.Timers) (cg : congestion.Congestion)
      (ecn' : conn.EcnState) (cb : congestion.Cubic),
      let c' : conn.Conn B E :=
        { c with
          incarnation.cold_mask := cm, incarnation.timers := tm, incarnation.congestion := cg,
          incarnation.ecn := ecn', incarnation.cc := { c.incarnation.cc with cubic := cb } }
      arrive.Conn.handle_ece iR iM eR eM c = ok c' ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (ColdMaskSound c → ColdMaskSound c') ∧
      tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      (tm.retransmit = c.incarnation.timers.retransmit ∨
       tm.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.incarnation.timers) ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
        c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) ∧ EceAckFrame c.incarnation.congestion cg := by
  have hmss : c.incarnation.congestion.mss.val ≤ 65535 := hwf.1
  have heta_c :
      ({ c with
         incarnation.cold_mask := c.incarnation.cold_mask, incarnation.timers := c.incarnation.timers, incarnation.congestion := c.incarnation.congestion,
         incarnation.ecn := c.incarnation.ecn, incarnation.cc := { c.incarnation.cc with cubic := c.incarnation.cc.cubic } } : conn.Conn B E) = c := rfl
  unfold arrive.Conn.handle_ece
  simp only [TcpLayerTier1.eceDataEnd_read, bind_ok]
  by_cases hguard : (((c.incarnation.send.una = c.incarnation.send.iss) || (c.incarnation.send.una < c.incarnation.ecn.reduced_until)) || (TcpLayerTier1.eceDataEnd c.incarnation.send <= c.incarnation.ecn.reduced_until)) = true
  · refine ⟨c.incarnation.cold_mask, c.incarnation.timers, c.incarnation.congestion, c.incarnation.ecn, c.incarnation.cc.cubic, ?_,
      hwf, rfl, id, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
      fun _ => Nat.le_refl _, ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl, rfl⟩⟩
    simp only [hguard, ↓reduceIte, heta_c]
  · simp only [hguard, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨flight, hfl, _⟩ : ∃ fl, congestion.flight c.incarnation.send.una c.incarnation.send.max = ok fl ∧
        fl.val = c.incarnation.send.max.val - c.incarnation.send.una.val := by
      unfold congestion.flight; exact seq_sub0_spec c.incarnation.send.max c.incarnation.send.una
    simp only [hfl, bind_ok]
    by_cases hle : c.incarnation.congestion.cwnd <= c.incarnation.congestion.mss
    · simp only [hle, ↓reduceIte]
      set ecn1 : conn.EcnState := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send, timer_hold := true }
      set c_ecn : conn.Conn B E := { c with incarnation.ecn := ecn1 }
      have hrto := TcpLayerTopCloseSpec.rto_ms_spec iR iM eR eM c_ecn
      simp only [hrto, bind_ok, lift]
      set at_ := core.num.U64.saturating_add c.now (connRtoU64 c_ecn)
      have hself1 : ∃ tm : conn.Timers,
          (if ((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)
           then conn.Conn.set_retransmit iR iM eR eM c_ecn at_ else ok c_ecn) =
          ok { c_ecn with incarnation.timers := tm } ∧
          tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
          tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
          (tm.retransmit = c.incarnation.timers.retransmit ∨ tm.retransmit = at_) ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨ tm = c.incarnation.timers) ∧
          (c.incarnation.timers.retransmit ≠ seq.FAR ∨ c.incarnation.ecn.timer_hold = true →
            c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) := by
        by_cases hrt : (((c.incarnation.timers.retransmit = seq.FAR) && (¬ c.incarnation.ecn.timer_hold)) ||
            (at_ > c.incarnation.timers.retransmit)) = true
        · obtain ⟨w, hw, hwv⟩ := timers_settle_spec { c.incarnation.timers with retransmit := at_ }
          refine ⟨{ c.incarnation.timers with retransmit := at_, wake := w }, ?_, rfl, rfl, rfl, rfl,
            Or.inr rfl, Or.inl hwv, ?_⟩
          · simp only [hrt, ↓reduceIte]
            unfold conn.Conn.set_retransmit
            dsimp only [c_ecn]
            simp only [hw, bind_ok]
          · intro running
            simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
              Bool.not_eq_true'] at hrt
            rcases hrt with ⟨far, notHeld⟩ | later
            · rcases running with finite | held
              · exact (finite far).elim
              · exact (notHeld held).elim
            · exact Nat.le_of_lt later
        · refine ⟨c.incarnation.timers, ?_, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl,
            fun _ => Nat.le_refl _⟩
          simp only [hrt, Bool.false_eq_true, ↓reduceIte]
          rfl
      obtain ⟨tm, hs1, hta, httw, htp, hti, htrt, htwk, hdeadline⟩ := hself1
      rw [hs1, bind_ok]
      let s1 : conn.Conn B E := { c_ecn with incarnation.timers := tm }
      have halg_ex : ∃ (i1 : U64),
          (match c.settings.algorithm with
           | congestion.Algorithm.Reno =>
               ∃ th i2, congestion.loss_threshold flight c.incarnation.congestion.mss = ok th ∧
                 seq.min64 c.incarnation.congestion.ssthresh th = ok i2 ∧
                 seq.min64 i2 c.incarnation.congestion.cwnd = ok i1
           | congestion.Algorithm.Cubic =>
               ∃ c1 cb1, congestion.cubic_on_ece c.incarnation.congestion c.incarnation.cc.cubic flight = ok (c1, cb1) ∧
                 seq.min64 c.incarnation.congestion.ssthresh c1.ssthresh = ok i1) := by
        cases c.settings.algorithm
        · obtain ⟨th, hth, _⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          obtain ⟨i2, hi2, _⟩ := seq_min64_spec c.incarnation.congestion.ssthresh th
          obtain ⟨i3, hi3, _⟩ := seq_min64_spec i2 c.incarnation.congestion.cwnd
          exact ⟨i3, th, i2, hth, hi2, hi3⟩
        · obtain ⟨c1, cb1, hce, _⟩ := cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          obtain ⟨i2, hi2, _⟩ := seq_min64_spec c.incarnation.congestion.ssthresh c1.ssthresh
          exact ⟨i2, c1, cb1, hce, hi2⟩
      obtain ⟨i1, halg_w⟩ := halg_ex
      let cg1 : congestion.Congestion := { c.incarnation.congestion with ssthresh := i1, round_end := c.incarnation.send.max }
      let s2 : conn.Conn B E := { c with incarnation.timers := tm, incarnation.congestion := cg1, incarnation.ecn := ecn1 }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      refine ⟨cm, tm, cg1, ecn1, c.incarnation.cc.cubic, ?_, hwf, hdef, fun _ => hsound,
        hta, httw, htp, hti, htrt, htwk, rfl, rfl, hdeadline, ?_⟩
      swap
      · refine ⟨rfl, rfl, rfl, rfl, le_rfl, ?_, rfl⟩
        cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨th, i2, _, hi2, hi3⟩ := halg_w
          exact (min64_le_left hi3).trans (min64_le_left hi2)
        · rw [halg] at halg_w
          obtain ⟨c1, cb1, _, hi2⟩ := halg_w
          exact min64_le_left hi2
      refine (congrArg (fun x => Std.bind x _) (?_ : _ = ok (i1, c.incarnation.cc))).trans ?_
      · cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨th, i2, hth, hi2, hi3⟩ := halg_w
          simp only [c_ecn, hth, bind_ok, hi2, hi3]
        · rw [halg] at halg_w
          obtain ⟨c1, cb1, hce, hi2⟩ := halg_w
          simp only [c_ecn, hce, bind_ok, uncurry_apply_pair, hi2]
      simp only [bind_ok, uncurry_apply_pair]
      simpa [s2, s1, c_ecn, cg1] using hcm
    · simp only [hle, ↓reduceIte]
      have halg_ex : ∃ (i i1 i2 i3 : U64) (r : congestion.Recovery) (i4 i5 : U64)
          (r1 : congestion.Repair) (cb : congestion.Cubic),
          (match c.settings.algorithm with
           | congestion.Algorithm.Reno =>
               ∃ i6 th i7, c.incarnation.congestion.cwnd / 2#u64 = ok i6 ∧
                 seq.max64 i6 c.incarnation.congestion.mss = ok i ∧
                 congestion.loss_threshold flight c.incarnation.congestion.mss = ok th ∧
                 seq.min64 c.incarnation.congestion.ssthresh th = ok i7 ∧
                 seq.min64 i7 i = ok i1 ∧
                 i2 = c.incarnation.congestion.mss ∧ i3 = c.incarnation.congestion.duplicate_acks ∧
                 r = c.incarnation.congestion.recovery ∧ i4 = c.incarnation.send.max ∧
                 i5 = c.incarnation.congestion.recover ∧ r1 = c.incarnation.congestion.repair ∧ cb = c.incarnation.cc.cubic
           | congestion.Algorithm.Cubic =>
               ∃ c1, congestion.cubic_on_ece c.incarnation.congestion c.incarnation.cc.cubic flight = ok (c1, cb) ∧
                 seq.min64 c.incarnation.congestion.cwnd c1.cwnd = ok i ∧
                 seq.min64 c.incarnation.congestion.ssthresh c1.ssthresh = ok i1 ∧
                 i2 = c1.mss ∧ i3 = c1.duplicate_acks ∧ r = c1.recovery ∧
                 i4 = c1.round_end ∧ i5 = c1.recover ∧ r1 = c1.repair) ∧
          i2 = c.incarnation.congestion.mss ∧ i5 = c.incarnation.congestion.recover ∧
          r = c.incarnation.congestion.recovery ∧ i3 = c.incarnation.congestion.duplicate_acks ∧
          i.val ≤ c.incarnation.congestion.cwnd.val ∧ i1.val ≤ c.incarnation.congestion.ssthresh.val ∧
          r1 = c.incarnation.congestion.repair := by
        cases c.settings.algorithm
        · obtain ⟨i6, hi6, hi6v⟩ := UScalar.div_spec (x := c.incarnation.congestion.cwnd) (y := 2#u64) (by decide)
          obtain ⟨nc, hnc, hncv⟩ := seq_max64_spec i6 c.incarnation.congestion.mss
          obtain ⟨th, hth, _⟩ := loss_threshold_total_spec flight c.incarnation.congestion.mss hmss
          obtain ⟨i7, hi7, _⟩ := seq_min64_spec c.incarnation.congestion.ssthresh th
          obtain ⟨i8, hi8, _⟩ := seq_min64_spec i7 nc
          refine ⟨nc, i8, c.incarnation.congestion.mss, c.incarnation.congestion.duplicate_acks, c.incarnation.congestion.recovery,
            c.incarnation.send.max, c.incarnation.congestion.recover, c.incarnation.congestion.repair, c.incarnation.cc.cubic,
            ⟨i6, th, i7, hi6, hnc, hth, hi7, hi8, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            rfl, rfl, rfl, rfl, ?_, (min64_le_left hi8).trans (min64_le_left hi7), rfl⟩
          rw [hncv, hi6v]
          change ¬ c.incarnation.congestion.cwnd.val ≤ c.incarnation.congestion.mss.val at hle
          exact max_le (Nat.div_le_self c.incarnation.congestion.cwnd.val (2#u64).val)
            (Nat.le_of_lt (Nat.lt_of_not_ge hle))
        · obtain ⟨c1, cb1, hce, hm_eq, hr_eq, hrec, repair, _, hdup⟩ := cubic_on_ece_total_spec c.incarnation.congestion c.incarnation.cc.cubic flight hmss
          obtain ⟨i6, hi6, _⟩ := seq_min64_spec c.incarnation.congestion.cwnd c1.cwnd
          obtain ⟨i7, hi7, _⟩ := seq_min64_spec c.incarnation.congestion.ssthresh c1.ssthresh
          exact ⟨i6, i7, c1.mss, c1.duplicate_acks, c1.recovery, c1.round_end,
            c1.recover, c1.repair, cb1,
            ⟨c1, hce, hi6, hi7, rfl, rfl, rfl, rfl, rfl, rfl⟩,
            hm_eq, hr_eq, hrec, hdup, min64_le_left hi6, min64_le_left hi7, repair⟩
      obtain ⟨i, i1, i2, i3, r, i4, i5, r1, cb, halg_w, hi2_eq, hi5_eq, hrec_eq, hdup_eq, hcw_le, hss_le, repair⟩ := halg_ex
      let cg1 : congestion.Congestion :=
        { cwnd := i, ssthresh := i1, mss := i2, duplicate_acks := i3,
          recovery := r, round_end := i4, recover := i5, repair := r1 }
      let ecn1 : conn.EcnState := { c.incarnation.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd c.incarnation.send }
      let s2 : conn.Conn B E := { c with incarnation.congestion := cg1, incarnation.ecn := ecn1, incarnation.cc := { c.incarnation.cc with cubic := cb } }
      obtain ⟨cm, hcm, hdef, hsound⟩ := refresh_cold_mask_spec iR iM eR eM s2
      refine ⟨cm, c.incarnation.timers, cg1, ecn1, cb, ?_,
        ⟨by dsimp only [cg1]; rw [hi2_eq]; exact hwf.1,
         by dsimp only [cg1]; rw [hi5_eq]; exact hwf.2.1,
         by dsimp only [cg1]; rw [hi5_eq]; exact hwf.2.2⟩,
        hdef, fun _ => hsound, rfl, rfl, rfl, rfl, Or.inl rfl, Or.inr rfl, rfl, rfl,
        fun _ => Nat.le_refl _, ⟨hi2_eq, hi5_eq, hrec_eq, hdup_eq, hcw_le, hss_le, repair⟩⟩
      refine (congrArg (fun x => Std.bind x _)
        (?_ : _ = ok (i, i1, i2, i3, r, i4, i5, r1, ({ cubic := cb } : conn.Cc)))).trans ?_
      · cases halg : c.settings.algorithm
        · rw [halg] at halg_w
          obtain ⟨i6, th, i7, hi6, hnc, hth, hi7, hi8, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := halg_w
          simp only [hi6, bind_ok, hnc, hth, hi7, hi8]
        · rw [halg] at halg_w
          obtain ⟨c1, hce, hi6, hi7, rfl, rfl, rfl, rfl, rfl, rfl⟩ := halg_w
          simp only [hce, bind_ok, uncurry_apply_pair, hi6, hi7]
      simp only [bind_ok, uncurry_apply_pair]
      simpa [s2, cg1, ecn1] using hcm

theorem handle_ece_total_spec (c : conn.Conn B E) (hwf : CongestionWf c.incarnation.congestion c.incarnation.cc.cubic) :
    ∃ (cm : U8) (tm : conn.Timers) (cg : congestion.Congestion)
      (ecn' : conn.EcnState) (cb : congestion.Cubic),
      let c' : conn.Conn B E :=
        { c with
          incarnation.cold_mask := cm, incarnation.timers := tm, incarnation.congestion := cg,
          incarnation.ecn := ecn', incarnation.cc := { c.incarnation.cc with cubic := cb } }
      arrive.Conn.handle_ece iR iM eR eM c = ok c' ∧
      CongestionWf cg cb ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (c.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (ColdMaskSound c → ColdMaskSound c') ∧
      tm.ack = c.incarnation.timers.ack ∧ tm.time_wait = c.incarnation.timers.time_wait ∧
      tm.persist = c.incarnation.timers.persist ∧ tm.idle = c.incarnation.timers.idle ∧
      (tm.retransmit = c.incarnation.timers.retransmit ∨
       tm.retransmit = core.num.U64.saturating_add c.now (connRtoU64 c)) ∧
      (tm.wake.val = min tm.retransmit.val
        (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
       tm = c.incarnation.timers) ∧
      ecn'.enabled = c.incarnation.ecn.enabled ∧ ecn'.ece_owed = c.incarnation.ecn.ece_owed ∧
      (c.incarnation.timers.retransmit ≠ seq.FAR →
        c.incarnation.timers.retransmit.val ≤ tm.retransmit.val) := by
  obtain ⟨cm, tm, cg, ecn', cb, hrun, hwf', hdef, hmask, hack, htw, hpersist,
    hidle, hrt, hwake, he1, he2, hdeadline, _⟩ := handle_ece_total_frame_spec iR iM eR eM c hwf
  exact ⟨cm, tm, cg, ecn', cb, hrun, hwf', hdef, hmask, hack, htw, hpersist,
    hidle, hrt, hwake, he1, he2, fun finite => hdeadline (Or.inl finite)⟩

/-- `handle_ece` keeps `ece_owed` and never clears the timer hold; it sets the
hold only on a cut at one segment (RFC 3168 section 6.1.2). -/
theorem handle_ece_hold {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.ecn.ece_owed = x.ecn.ece_owed ∧
    (x.ecn.timer_hold = true → d.ecn.timer_hold = true) ∧
    (d.ecn.timer_hold = true → x.ecn.timer_hold = true ∨
      (¬ (x.send.una.val < x.ecn.reduced_until.val ∨ (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) ∧
        x.congestion.cwnd.val ≤ x.congestion.mss.val)) := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← TcpLayerArrive.ok_inj h]; exact ⟨rfl, id, fun h => Or.inl h⟩
  rename_i hnoguard
  have hnotg : ¬ (x.send.una.val < x.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) := by
    intro hg; apply hnoguard
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hg with hg | hg
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg
  obtain ⟨flight, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · rename_i hle
    have hlev : x.congestion.cwnd.val ≤ x.congestion.mss.val := hle
    obtain ⟨rto, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨i1, cc1⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    have he : self1.ecn =
        ({ x.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd x.send, timer_hold := true } :
          conn.EcnState) := by
      split at hself1
      · unfold conn.Conn.set_retransmit at hself1
        obtain ⟨t, -, hself1⟩ := TcpLayerArrive.bind_ok_inv hself1
        rw [← TcpLayerArrive.ok_inj hself1]
      · rw [← TcpLayerArrive.ok_inj hself1]
    rw [hm]
    dsimp only
    rw [he]
    exact ⟨rfl, fun _ => rfl, fun _ => Or.inr ⟨hnotg, hlev⟩⟩
  · obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    rw [hm]
    exact ⟨rfl, id, fun h => Or.inl h⟩

/-- `handle_ece` inside the reduced window (SND.UNA below `reduced_until`, or
the data end at most `reduced_until`) returns at its guard and leaves the row
as it was (RFC 3168 section 6.1.2: at most one reduction per window of data). -/
theorem handle_ece_guard_same {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (hg : x.send.una.val < x.ecn.reduced_until.val ∨
      (TcpLayerTier1.eceDataEnd x.send).val ≤ x.ecn.reduced_until.val) :
    d = x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · exact (TcpLayerArrive.ok_inj h).symm
  rename_i hnoguard
  exact absurd (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    rcases hg with hg | hg
    · exact Or.inl (Or.inr hg)
    · exact Or.inr hg) hnoguard

/-- `handle_ece` while our SYN is unacknowledged (SND.UNA = ISS) returns at its guard and
leaves the row as it was: nothing we sent before then was ECN-Capable (RFC 3168 section
6.1.1), so ECN-Echo reports nothing about our data (arrive.rs `handle_ece`, its
`syn_unacked` guard). -/
theorem handle_ece_syn_unacked {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (hui : x.send.una = x.send.iss) :
    d = x := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · exact (TcpLayerArrive.ok_inj h).symm
  rename_i hnoguard
  exact absurd (by
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact Or.inl (Or.inl hui)) hnoguard

/-- `handle_ece` moves the retransmission deadline only on a cut at one segment, and
there it sets the RFC 3168 section 6.1.2 hold (arrive.rs `handle_ece`: `timer_hold = true`
before `set_retransmit`). -/
theorem handle_ece_rearm_held {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (h : arrive.Conn.handle_ece iR iM eR eM x = ok d) :
    d.timers.retransmit = x.timers.retransmit ∨ d.ecn.timer_hold = true := by
  unfold arrive.Conn.handle_ece at h
  rw [TcpLayerTier1.eceDataEnd_read, bind_ok] at h
  split at h
  · rw [← TcpLayerArrive.ok_inj h]; exact Or.inl rfl
  obtain ⟨flight, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  split at h
  · obtain ⟨rto, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨⟨i1, cc1⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    have he : self1.ecn =
        ({ x.ecn with cwr_owed := true, reduced_until := TcpLayerTier1.eceDataEnd x.send, timer_hold := true } :
          conn.EcnState) := by
      split at hself1
      · unfold conn.Conn.set_retransmit at hself1
        obtain ⟨t, -, hself1⟩ := TcpLayerArrive.bind_ok_inv hself1
        rw [← TcpLayerArrive.ok_inj hself1]
      · rw [← TcpLayerArrive.ok_inj hself1]
    rw [hm]
    dsimp only
    rw [he]
    exact Or.inr rfl
  · obtain ⟨⟨ci, ci1, ci2, ci3, cr, ci4, ci5, cr1, cb_out⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨m, hm⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ h
    rw [hm]
    exact Or.inl rfl

/-- A saturated hold came from a retained deadline or an allocation with the
pre-ACK timeout estimate. -/
def EcnHoldSource {B E : Type} (row : conn.Conn B E) : Prop :=
  (row.ecn.timer_hold = true ∧ row.timers.retransmit = seq.FAR) ∨
    core.num.U64.saturating_add row.now (connRtoU64 row) = seq.FAR

theorem handle_ece_hold_source {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {x d : conn.Conn B E}
    (run : arrive.Conn.handle_ece iR iM eR eM x = ok d)
    (wellFormed : CongestionWf x.congestion x.cc.cubic)
    (held : d.ecn.timer_hold = true) (far : d.timers.retransmit = seq.FAR) :
    EcnHoldSource x := by
  obtain ⟨cm, tm, cg, ecn, cb, chosen, _, _, _, _, _, _, _, timer, _, _, _, _, _⟩ :=
    handle_ece_total_frame_spec iR iM eR eM x wellFormed
  rw [run] at chosen
  obtain rfl := TcpLayerArrive.ok_inj chosen
  change tm.retransmit = seq.FAR at far
  rcases timer with kept | allocated
  · have oldFar := kept.symm.trans far
    by_cases previous : x.ecn.timer_hold = true
    · exact Or.inl ⟨previous, oldFar⟩
    · have off : x.ecn.timer_hold = false := Bool.eq_false_iff.mpr previous
      rcases (handle_ece_hold run).2.2 held with already | ⟨outside, small⟩
      · exact (previous already).elim
      · obtain ⟨_, cut, same⟩ := TcpLayerSackEcn.handle_ece_rfc iR iM eR eM x _ run
        have lower : x.ecn.reduced_until.val ≤ x.send.una.val := by omega
        have upper : x.ecn.reduced_until.val < (TcpLayerTier1.eceDataEnd x.send).val := by omega
        have hne : x.incarnation.send.una ≠ x.incarnation.send.iss := fun hi => by
          have hd := same hi
          rw [hd] at held
          rw [held] at off
          cases off
        obtain ⟨_, rto, rtoRun, set, _⟩ := (cut hne lower upper).2.2.1 small
        rw [TcpLayerTopCloseSpec.rto_ms_spec] at rtoRun
        obtain rfl := TcpLayerArrive.ok_inj rtoRun
        have deadline := (set (Or.inl ⟨oldFar, off⟩)).1
        exact Or.inr (deadline.symm.trans far)
  · exact Or.inr (allocated.symm.trans far)

/-- The source of a saturated pacing deadline after processing an ACK. -/
def AckHoldSource {B E : Type} (before after : conn.Conn B E) : Prop :=
  after.ecn.timer_hold = true → after.timers.retransmit = seq.FAR →
    EcnHoldSource before ∨ seq.FAR.val ≤ after.now.val + max 1000 after.rtt.rto.val

/-- A partial ACK leaves a finite timer, a saturated allocation after RTT
sampling, or a held timer whose saturated deadline originated before sampling. -/
def AckRtoArmed {B E : Type} (before after : conn.Conn B E) : Prop :=
  after.timers.retransmit ≠ seq.FAR ∨
    seq.FAR.val ≤ after.now.val + max 1000 after.rtt.rto.val ∨
    (after.ecn.timer_hold = true ∧ EcnHoldSource before)

end AeneasSpecs

#print axioms TcpLayerTopCloseArriveAckSpec.update_window_spec
#print axioms TcpLayerTopCloseArriveAckSpec.ingest_sack_blocks_total_spec
#print axioms TcpLayerTopCloseArriveAckSpec.sample_from_ack_total_spec
#print axioms TcpLayerTopCloseArriveAckSpec.handle_ece_total_frame_spec
#print axioms TcpLayerTopCloseArriveAckSpec.handle_ece_total_spec

end TcpLayerTopCloseArriveAckSpec
