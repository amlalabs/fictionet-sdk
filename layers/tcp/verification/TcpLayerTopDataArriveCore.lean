import TcpLayerTopDataUser

/-! # Per-function `*_spec` lemmas for synchronized RX helpers (`arrive.rs`)

Total, invariant-independent per-function specifications for:
* `assemble.Runs.reached` (totality + `RunsInv` preservation + `end ≤ hi`)
* `arrive.Conn.update_window_scaled`, `arrive.Conn.update_window`
* `arrive.Conn.text_taken`
* `arrive.Conn.note_timestamp`, `arrive.Conn.note_urgent`

All proofs use named field projections (`c.field`, `{ c with ... }`) and compose
strictly through callee `*_spec` lemmas.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataArriveCore

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-! ## `assemble.remove`, `assemble.reached`, `assemble.Runs.reached` -/

private theorem remove_one_head_spec (rows : Slice assemble.Run) (len : Usize)
    (hpos : 0 < len.val) (hlen : len.val ≤ rows.length) (hcap : rows.length < Usize.max) :
    ∃ left rows', assemble.remove rows len 0#usize 1#usize = ok (left, rows') ∧
      left.val = len.val - 1 ∧ rows'.length = rows.length ∧
      ∀ j, j < left.val → ∀ (hl' : j < rows'.val.length) (hl : j + 1 < rows.val.length),
        rows'.val[j]'hl' = rows.val[j + 1]'hl := by
  unfold assemble.remove
  have hne : (1#usize : Usize) ≠ 0#usize := by decide
  simp only [hne, ↓reduceIte]
  have h1v : (1#usize).val = 1 := rfl
  have hloop_aux : ∀ (fuel : Nat) (rs : Slice assemble.Run) (k : Usize),
      rs.length = rows.length → k.val ≤ len.val → len.val - k.val ≤ fuel →
      ∃ rs', assemble.remove_loop rs len 1#usize k = ok rs' ∧
        rs'.length = rs.length ∧
        (∀ j, j < k.val → ∀ (hl : j < rs.val.length) (hl' : j < rs'.val.length),
          rs'.val[j]'hl' = rs.val[j]'hl) ∧
        (∀ j, k.val ≤ j → j + 1 < len.val →
          ∀ (hl' : j < rs'.val.length) (hl2 : j + 1 < rs.val.length),
          rs'.val[j]'hl' = rs.val[j + 1]'hl2) := by
    intro fuel
    induction fuel with
    | zero =>
      intro rs k hrs hk hfuel
      unfold assemble.remove_loop
      obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
        (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
      have hge : ¬ (idx < len) := fun hlt => by have : idx.val < len.val := hlt; omega
      rw [hidx, bind_ok]
      simp only [hge, ↓reduceIte]
      exact ⟨rs, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
    | succ fuel ih =>
      intro rs k hrs hk hfuel
      unfold assemble.remove_loop
      obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
        (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
      rw [hidx, bind_ok]
      by_cases hlt : idx < len
      · have hltv : idx.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rs idx (by omega))
        obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs k r (by omega))
        have hsl : s.length = rs.length := by
          rw [hsv]; show (rs.set k r).val.length = rs.val.length; rw [Slice.set_val_eq, List.length_set]
        simp only [hr, hs, bind_ok]
        obtain ⟨rs', hlp, hlen', hlow, hhigh⟩ := ih s idx (hsl.trans hrs) (by omega) (by omega)
        refine ⟨rs', hlp, hlen'.trans hsl, ?_, ?_⟩
        · intro j hj hl hl'
          have hl_s : j < s.val.length := by show j < s.length; omega
          rw [hlow j (by omega) hl_s hl']
          simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : k.val ≠ j)]
        · intro j hj1 hj2 hl' hl2
          by_cases hjk : j = k.val
          · subst hjk
            have hl_s : k.val < s.val.length := by show k.val < s.length; omega
            rw [hlow k.val (by omega) hl_s hl']
            simp only [hsv, Slice.set_val_eq, List.getElem_set_self, hrv]
            congr 1
          · have hl2_s : j + 1 < s.val.length := by show j + 1 < s.length; omega
            rw [hhigh j (by omega) hj2 hl' hl2_s]
            simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : k.val ≠ j + 1)]
      · simp only [hlt, ↓reduceIte]
        have hge : ¬ idx.val < len.val := hlt
        exact ⟨rs, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
  obtain ⟨rows1, hlp, hlen1, -, hhigh⟩ := hloop_aux len.val rows 0#usize rfl (Nat.zero_le _) (by
    have h0 : (0#usize).val = 0 := rfl; omega)
  obtain ⟨left, hleft, hleftv, -⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := 1#usize) (by omega))
  rw [hlp, bind_ok, hleft, bind_ok]
  refine ⟨left, rows1, rfl, by omega, hlen1, fun j hj hl' hl => ?_⟩
  exact hhigh j (Nat.zero_le _) (by omega) hl' hl

theorem assemble_runs_reached_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (next : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hcap : (lw.view r.rows).length < Usize.max)
    (hnext_le : next.val ≤ hi) :
    ∃ end_ r', assemble.Runs.reached eR eM r next = ok (end_, r') ∧
      (lw.view r'.rows).length = (lw.view r.rows).length ∧
      next.val ≤ end_.val ∧ end_.val ≤ hi ∧
      RunsInv lw r' lo hi := by
  unfold assemble.Runs.reached assemble.reached
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  simp only [hmut, bind_ok, uncurry_apply_pair]
  set s := lw.view r.rows with hs_def
  have hok : SliceRunsOk s.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  by_cases hz : r.len = 0#usize
  · simp only [hz, ↓reduceIte, bind_ok]
    have hv : lw.view (back s) = s := hback s rfl
    refine ⟨next, { rows := back s, len := 0#usize }, rfl, by rw [hv], Nat.le_refl _, hnext_le, ?_⟩
    apply sliceRunsOk_to_runsInv (r := { rows := back s, len := 0#usize })
    rw [hv, ← hz]; exact hok
  · simp only [hz, ↓reduceIte]
    have hpos : 0 < r.len.val := by
      have h0 : (0#usize).val = 0 := rfl
      by_contra hc; apply hz; apply UScalar.eq_of_val_eq; omega
    have h0_lt : 0 < s.val.length := by have := hok.le_len; omega
    obtain ⟨first, hfirst, hfirstv⟩ := ok_of_spec (Slice.index_usize_spec s 0#usize (by
      have h0 : (0#usize).val = 0 := rfl; show 0 < s.length; exact h0_lt))
    rw [hfirst, bind_ok]
    have hf_eq : s.val[0]'h0_lt = first := by simpa using hfirstv.symm
    by_cases hgt : first.start > next
    · simp only [hgt, ↓reduceIte, bind_ok]
      have hv : lw.view (back s) = s := hback s rfl
      refine ⟨next, { rows := back s, len := r.len }, rfl, by rw [hv], Nat.le_refl _, hnext_le, ?_⟩
      apply sliceRunsOk_to_runsInv (r := { rows := back s, len := r.len })
      rw [hv]; exact hok
    · simp only [hgt, ↓reduceIte]
      obtain ⟨left, rows1, hrem, hleftv, hlen1, hshift⟩ :=
        remove_one_head_spec s r.len hpos hok.le_len hcap
      obtain ⟨end_, hend, hendv⟩ := max64_spec first.«end» next
      simp only [hrem, hend, bind_ok, uncurry_apply_pair]
      have hv : lw.view (back rows1) = rows1 := hback rows1 hlen1
      have hb0 := hok.bounds 0 hpos
      rw [hf_eq] at hb0
      have hs_len : rows1.val.length = s.val.length := hlen1
      have hok_le : r.len.val ≤ s.val.length := hok.le_len
      refine ⟨end_, { rows := back rows1, len := left }, rfl, by rw [hv]; exact hlen1,
        by omega, by omega, ?_⟩
      apply sliceRunsOk_to_runsInv (r := { rows := back rows1, len := left })
      rw [hv]
      refine ⟨by show left.val ≤ rows1.val.length; omega, ?_, ?_⟩
      · intro j hj
        have hj' : j < left.val := hj
        have hget := hshift j hj' (by omega) (by omega)
        rw [hget]
        exact hok.bounds (j + 1) (by omega)
      · intro j hj
        have hj' : j + 1 < left.val := hj
        have hget1 := hshift j (by omega) (by omega) (by omega)
        have hget2 := hshift (j + 1) hj' (by omega) (by omega)
        rw [hget1, hget2]
        exact hok.apart (j + 1) (by omega)

/-! ## `arrive.Conn.update_window_scaled` & `arrive.Conn.update_window` -/

theorem arrive_update_window_scaled_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pos ack win : U64) :
    ∃ c', arrive.Conn.update_window_scaled bR bM eR eM c pos ack win = ok c' ∧
      c' = { c with send := { c.send with window := c'.send.window, wl1 := c'.send.wl1, wl2 := c'.send.wl2 } } ∧
      (c'.send.window = win ∨ c'.send.window = c.send.window) := by
  unfold arrive.Conn.update_window_scaled
  by_cases h : ((c.send.wl1 < pos) || ((c.send.wl1 = pos) && (c.send.wl2 <= ack))) = true
  · simp only [h, ↓reduceIte]
    exact ⟨{ c with send := { c.send with window := win, wl1 := pos, wl2 := ack } }, rfl, rfl, Or.inl rfl⟩
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    exact ⟨c, rfl, rfl, Or.inr rfl⟩

theorem arrive_update_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pos ack : U64) (field : U16)
    (hshift : c.agreed.send_shift.val ≤ 14) :
    ∃ c', arrive.Conn.update_window bR bM eR eM c pos ack field = ok c' ∧
      c' = { c with send := { c.send with window := c'.send.window, wl1 := c'.send.wl1, wl2 := c'.send.wl2 } } ∧
      (c'.send.window.val = field.val * 2 ^ c.agreed.send_shift.val ∨
        c'.send.window = c.send.window) ∧
      (c.send.window.val ≤ 1073741824 → c'.send.window.val ≤ 1073741824) := by
  unfold arrive.Conn.update_window
  simp only [lift, bind_ok]
  have hf_lt : field.val < 65536 := by have := field.hBounds; simpa using this
  have hcast : (UScalar.cast .U64 field).val = field.val := by
    rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)
  obtain ⟨win, hwin, hwinv, -⟩ := ok_of_spec
    (UScalar.ShiftLeft_spec (UScalar.cast .U64 field) c.agreed.send_shift (UScalar.size .U64)
      (by simp only [UScalarTy.numBits]; omega) rfl)
  have hpow : 2 ^ c.agreed.send_shift.val ≤ 16384 := by
    have : 2 ^ c.agreed.send_shift.val ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) hshift
    omega
  have hmul_le : field.val * 2 ^ c.agreed.send_shift.val ≤ 1073741824 := by
    calc field.val * 2 ^ c.agreed.send_shift.val
        ≤ 65535 * 16384 := Nat.mul_le_mul (by omega) hpow
      _ ≤ 1073741824 := by decide
  have hwin_eq : win.val = field.val * 2 ^ c.agreed.send_shift.val := by
    have hsz : UScalar.size .U64 = 2 ^ 64 := by simp only [UScalar.size, UScalarTy.numBits]
    have hlt64 : field.val * 2 ^ c.agreed.send_shift.val < 2 ^ 64 := by
      have : 1073741824 < 2 ^ 64 := by decide
      omega
    rw [hwinv, hsz, hcast, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64]
  rw [hwin, bind_ok]
  obtain ⟨c', hc', hce, hcase⟩ := arrive_update_window_scaled_spec bR bM eR eM c pos ack win
  refine ⟨c', hc', hce, ?_, ?_⟩
  · rcases hcase with h1 | h1
    · left; rw [h1, hwin_eq]
    · right; exact h1
  · intro hle
    rcases hcase with h1 | h1
    · rw [h1, hwin_eq]; exact hmul_le
    · rw [h1]; exact hle

/-! ## `arrive.Conn.text_taken` -/

theorem arrive_text_taken_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', arrive.Conn.text_taken bR bM eR eM c = ok c' ∧
      c' = { c with
        ack_owed := c'.ack_owed
        timers := c'.timers
        recv := { c.recv with unacknowledged := c'.recv.unacknowledged } } ∧
      (c.ack_owed = true → c'.ack_owed = true) ∧
      c'.timers.retransmit = c.timers.retransmit ∧
      c'.timers.time_wait = c.timers.time_wait ∧
      c'.timers.persist = c.timers.persist ∧
      c'.timers.idle = c.timers.idle ∧
      (c'.timers.wake.val =
        min c'.timers.retransmit.val
          (min c'.timers.ack.val (min c'.timers.time_wait.val (min c'.timers.persist.val c'.timers.idle.val))) ∨
       c'.timers = c.timers) ∧
      (c'.ack_owed = true ∨
        (c.timers.ack = seq.FAR ∧ c'.timers.ack = core.num.U64.saturating_add c.now c.ack_delay_ms) ∨
        (c.timers.ack ≠ seq.FAR ∧ c'.timers = c.timers)) := by
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  set i := core.num.U8.saturating_add c.recv.unacknowledged 1#u8
  by_cases himm : ((c.ack_delay_ms = 0#u64) || (i >= 2#u8)) = true
  · simp only [himm, ↓reduceIte]
    exact ⟨{ c with ack_owed := true, recv := { c.recv with unacknowledged := i } }, rfl, rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl rfl⟩
  · simp only [himm, Bool.false_eq_true, ↓reduceIte]
    by_cases hfar : c.timers.ack = seq.FAR
    · simp only [hfar, ↓reduceIte, lift, bind_ok]
      set at_ := core.num.U64.saturating_add c.now c.ack_delay_ms
      obtain ⟨c', hc', hceq, hrt, hack, htw, hper, hidle, hwake⟩ :=
        set_ack_spec bR bM eR eM { c with recv := { c.recv with unacknowledged := i } } at_
      refine ⟨c', hc', ?_, ?_, hrt, htw, hper, hidle, Or.inl (by rw [hrt, hack, htw, hper, hidle]; exact hwake),
        Or.inr (Or.inl ⟨trivial, hack⟩)⟩
      · rw [hceq]
      · intro ha; rw [hceq]; exact ha
    · simp only [hfar, ↓reduceIte]
      exact ⟨{ c with recv := { c.recv with unacknowledged := i } }, rfl, rfl,
        fun h => h, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inr (Or.inr ⟨hfar, rfl⟩)⟩

/-! ## `arrive.Conn.note_timestamp` & `arrive.Conn.note_urgent` -/

theorem arrive_note_timestamp_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (hnext : c.recv.next.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_timestamp bR bM eR eM c seg = ok c' ∧
      c' = { c with ts_recent := c'.ts_recent } := by
  unfold arrive.Conn.note_timestamp
  cases hst : seg.stamps with
  | none => exact ⟨c, rfl, rfl⟩
  | some p =>
    obtain ⟨val, echo⟩ := p
    obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext)
    simp only [hpos, bind_ok]
    by_cases hle : pos <= c.last_ack_sent
    · simp only [hle, ↓reduceIte]; exact ⟨{ c with ts_recent := val }, rfl, rfl⟩
    · simp only [hle, ↓reduceIte]; exact ⟨c, rfl, rfl⟩

theorem arrive_note_urgent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hcap : c.recv.buffer.len.val ≤ Usize.max / 2)
    (hbase : base.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c' = { c with
        recv := { c.recv with urgent := c'.recv.urgent }
        reports := c'.reports
        recv_cold := c'.recv_cold
        cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.reports.pending = true → c'.reports.pending = true) := by
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok]
  have hb_len : (UScalar.cast .U64 c.recv.buffer.len).val = c.recv.buffer.len.val := cast_usize_u64 _
  have hb_fin : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
  obtain ⟨held, hheld, hheldv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv.buffer.len)
      (y := UScalar.cast_fromBool .U64 c.recv.fin)
      (by
        rw [h64, hb_len, hb_fin]
        cases h : c.recv.fin <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (sub0_spec c.recv.next held)
  set i4 := core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)
  obtain ⟨up, hup, hupv⟩ := ok_of_spec (lift_seq_spec base i4 hbase)
  rw [hheld, bind_ok, hi2, bind_ok, hup, bind_ok]
  let i5 : U64 := if up > c.recv.urgent then up else c.recv.urgent
  have hi5_eq : (if up > c.recv.urgent then ok up else ok c.recv.urgent) = ok i5 := by
    by_cases h : up > c.recv.urgent <;> simp [i5, h]
  have hi5_ge : up.val ≤ i5.val := by
    by_cases h : up > c.recv.urgent
    · simp [i5, h]
    · have : ¬ c.recv.urgent.val < up.val := h; simp [i5, h]; omega
  rw [hi5_eq, bind_ok]
  by_cases hgt : up > i2
  · have hgtv : i2.val < up.val := hgt
    simp only [hgt, ↓reduceIte]
    by_cases hnot : (decide (¬ c.recv_cold.urgent_signaled = true) || decide (up > c.recv.urgent)) = true
    · simp only [hnot, ↓reduceIte]
      obtain ⟨i6, hi6, hi6v, -⟩ := ok_of_spec (UScalar.sub_spec (x := i5) (y := i2) (by omega))
      rw [hi6, bind_ok]
      obtain ⟨c', hc', hceq, hdef⟩ := refresh_cold_mask_spec bR bM eR eM
        { c with
          recv := { c.recv with urgent := i5 }
          reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true }
          recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      refine ⟨c', hc', ?_, hdef, fun _ => by rw [hceq]⟩
      rw [hceq]
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ c with
        recv := { c.recv with urgent := i5 }
        recv_cold := { c.recv_cold with consumed := i2 } }, rfl, rfl, rfl, fun h => h⟩
  · simp only [hgt, ↓reduceIte]
    exact ⟨{ c with
      recv := { c.recv with urgent := i5 }
      recv_cold := { c.recv_cold with consumed := i2 } }, rfl, rfl, rfl, fun h => h⟩

#print axioms assemble_runs_reached_spec
#print axioms arrive_update_window_scaled_spec
#print axioms arrive_update_window_spec
#print axioms arrive_text_taken_spec
#print axioms arrive_note_timestamp_spec
#print axioms arrive_note_urgent_spec

end TcpLayerTopDataArriveCore
