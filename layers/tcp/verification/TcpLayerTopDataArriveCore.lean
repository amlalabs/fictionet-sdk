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

private theorem remove_head_spec (rows : Slice assemble.Run) (len count : Usize)
    (hcnt : count.val ≤ len.val) (hlen : len.val ≤ rows.length) :
    ∃ left rows', assemble.remove rows len 0#usize count = ok (left, rows') ∧
      left.val = len.val - count.val ∧ rows'.length = rows.length ∧
      ∀ j, j < left.val → ∀ (hl' : j < rows'.val.length) (hl : j + count.val < rows.val.length),
        rows'.val[j]'hl' = rows.val[j + count.val]'hl := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.remove
  by_cases h0 : count = 0#usize
  · simp only [h0, ↓reduceIte]
    have h0v : (0#usize).val = 0 := rfl
    refine ⟨len, rows, rfl, by rw [h0v]; omega, rfl, fun j _ hl' hl => ?_⟩
    simp only [h0v, Nat.add_zero]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < count.val := by
      have h0v : (0#usize).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop_aux : ∀ (fuel : Nat) (rs : Slice assemble.Run) (k : Usize),
        rs.length = rows.length → k.val + count.val ≤ len.val → len.val - (k.val + count.val) ≤ fuel →
        ∃ rs', assemble.remove_loop rs len count k = ok rs' ∧
          rs'.length = rs.length ∧
          (∀ j, j < k.val → ∀ (hl : j < rs.val.length) (hl' : j < rs'.val.length),
            rs'.val[j]'hl' = rs.val[j]'hl) ∧
          (∀ j, k.val ≤ j → j + count.val < len.val →
            ∀ (hl' : j < rs'.val.length) (hl2 : j + count.val < rs.val.length),
            rs'.val[j]'hl' = rs.val[j + count.val]'hl2) := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs k hrs hk hfuel
        unfold assemble.remove_loop
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        have hge : ¬ (idx < len) := fun hlt => by have : idx.val < len.val := hlt; omega
        rw [hidx, bind_ok]
        simp only [hge, ↓reduceIte]
        exact ⟨rs, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
      | succ fuel ih =>
        intro rs k hrs hk hfuel
        unfold assemble.remove_loop
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        rw [hidx, bind_ok]
        by_cases hlt : idx < len
        · have hltv : idx.val < len.val := hlt
          simp only [hlt, ↓reduceIte]
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rs idx (by omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs k r (by omega))
          have hsl : s.length = rs.length := by
            rw [hsv]; show (rs.set k r).val.length = rs.val.length; rw [Slice.set_val_eq, List.length_set]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          simp only [hr, hs, hk1, bind_ok]
          obtain ⟨rs', hlp, hlen', hlow, hhigh⟩ := ih s k1 (hsl.trans hrs) (by omega) (by omega)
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
            · have hl2_s : j + count.val < s.val.length := by show j + count.val < s.length; omega
              rw [hhigh j (by omega) hj2 hl' hl2_s]
              simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : k.val ≠ j + count.val)]
        · simp only [hlt, ↓reduceIte]
          have hge : ¬ idx.val < len.val := hlt
          exact ⟨rs, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
    obtain ⟨rows1, hlp, hlen1, -, hhigh⟩ := hloop_aux (len.val - count.val) rows 0#usize rfl
      (by have h0v : (0#usize).val = 0 := rfl; omega) (by have h0v : (0#usize).val = 0 := rfl; omega)
    obtain ⟨left, hleft, hleftv, -⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := count) hcnt)
    rw [hlp, bind_ok, hleft, bind_ok]
    refine ⟨left, rows1, rfl, by omega, hlen1, fun j hj hl' hl => ?_⟩
    exact hhigh j (Nat.zero_le _) (by omega) hl' hl

private theorem reached_loop_spec (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : SliceRunsOk rows.val len.val lo hi) :
    ∀ (fuel : Nat) (cur : U64) (gone : Usize),
      gone.val ≤ len.val → len.val - gone.val ≤ fuel → cur.val ≤ hi →
      ∃ cur' gone', assemble.reached_loop rows len cur gone = ok (cur', gone') ∧
        cur.val ≤ cur'.val ∧ cur'.val ≤ hi ∧ gone'.val ≤ len.val ∧
        (∀ j, gone'.val ≤ j → j < len.val → ∀ (hl : j < rows.val.length),
          cur'.val < (rows.val[j]'hl).start.val) := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone hle hfuel hcur
    unfold assemble.reached_loop
    have hge : ¬ (gone < len) := fun hlt => by have : gone.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte]
    exact ⟨cur, gone, rfl, Nat.le_refl _, hcur, hle, fun _ _ _ _ => by omega⟩
  | succ fuel ih =>
    intro cur gone hle hfuel hcur
    unfold assemble.reached_loop
    by_cases hlt : gone < len
    · have hltv : gone.val < len.val := hlt
      simp only [hlt, ↓reduceIte]
      have hgl : gone.val < rows.val.length := by have := hok.le_len; omega
      obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows gone hgl)
      have hr_eq : rows.val[gone.val]'hgl = run := by simpa using hrunv.symm
      rw [hrun, bind_ok]
      by_cases hgt : run.start > cur
      · have hgtv : cur.val < run.start.val := hgt
        simp only [hgt, ↓reduceIte]
        refine ⟨cur, gone, rfl, Nat.le_refl _, hcur, hle, fun j hj1 hj2 hl => ?_⟩
        by_cases heq : j = gone.val
        · subst heq; rw [hr_eq]; exact hgtv
        · have hmono : ∀ d, gone.val + d < len.val →
              ∀ (h1 : gone.val < rows.val.length) (h2 : gone.val + d < rows.val.length),
              (rows.val[gone.val]'h1).start.val ≤ (rows.val[gone.val + d]'h2).start.val := by
            intro d
            induction d with
            | zero => intro _ _ _; exact Nat.le_refl _
            | succ d ihd =>
              intro hd h1 h2
              have hprev : gone.val + d < rows.val.length := by have := hok.le_len; omega
              have h1d := ihd (by omega) h1 hprev
              have hap := hok.apart (gone.val + d) (by omega)
              have hbd := hok.bounds (gone.val + d) (by omega)
              have hassoc : gone.val + (d + 1) = gone.val + d + 1 := by omega
              simp only [hassoc]
              omega
          have hstep := hmono (j - gone.val) (by omega) hgl (by omega)
          have heq_idx : gone.val + (j - gone.val) = j := by omega
          have hge_s : (rows.val[gone.val]'hgl).start.val ≤ (rows.val[j]'hl).start.val := by
            simpa [heq_idx] using hstep
          rw [hr_eq] at hge_s
          omega
      · simp only [hgt, ↓reduceIte]
        let cur1 : U64 := if run.«end» > cur then run.«end» else cur
        have hcur1_eq : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
          by_cases h : run.«end» > cur <;> simp [cur1, h]
        have hbd := hok.bounds gone.val hltv
        rw [hr_eq] at hbd
        have hcur1_ge : cur.val ≤ cur1.val := by
          by_cases h : run.«end» > cur
          · have : cur.val < run.«end».val := h; simp [cur1, h]; omega
          · simp [cur1, h]
        have hcur1_le : cur1.val ≤ hi := by
          by_cases h : run.«end» > cur
          · simp [cur1, h]; exact hbd.2.2
          · simp [cur1, h]; exact hcur
        have h1v : (1#usize).val = 1 := rfl
        have hgl_cap : gone.val < rows.length := hgl
        obtain ⟨gone1, hgone1, hgone1v⟩ := ok_of_spec
          (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; omega))
        rw [hcur1_eq, bind_ok, hgone1, bind_ok]
        obtain ⟨cur', gone', hlp, hge', hle', hg', hall⟩ :=
          ih cur1 gone1 (by omega) (by omega) hcur1_le
        exact ⟨cur', gone', hlp, Nat.le_trans hcur1_ge hge', hle', hg', hall⟩
    · simp only [hlt, ↓reduceIte]
      have hge : ¬ gone.val < len.val := hlt
      exact ⟨cur, gone, rfl, Nat.le_refl _, hcur, hle, fun _ _ _ _ => by omega⟩

theorem assemble_runs_reached_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (next : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hnext_le : next.val ≤ hi) :
    ∃ end_ r', assemble.Runs.reached eR eM r next = ok (end_, r') ∧
      (lw.view r'.rows).length = (lw.view r.rows).length ∧
      next.val ≤ end_.val ∧ end_.val ≤ hi ∧
      RunsInv lw r' lo hi ∧
      RunsInv lw r' end_.val hi := by
  unfold assemble.Runs.reached assemble.reached
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  simp only [hmut, bind_ok, uncurry_apply_pair]
  set s := lw.view r.rows with hs_def
  have hok : SliceRunsOk s.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨cur, gone, hlp, hge_next, hle_hi, hgone_le, hall⟩ :=
    reached_loop_spec s r.len lo hi hok r.len.val next 0#usize
      (Nat.zero_le _) (by omega) hnext_le
  obtain ⟨left, rows1, hrem, hleftv, hlen1, hshift⟩ :=
    remove_head_spec s r.len gone hgone_le hok.le_len
  simp only [hlp, hrem, bind_ok, uncurry_apply_pair]
  have hv : lw.view (back rows1) = rows1 := hback rows1 hlen1
  have hs_len : rows1.val.length = s.val.length := hlen1
  have hok_le : r.len.val ≤ s.val.length := hok.le_len
  refine ⟨cur, { r with rows := back rows1, len := left }, rfl, by rw [hv]; exact hlen1,
    hge_next, hle_hi, ?_, ?_⟩
  · apply sliceRunsOk_to_runsInv (r := { r with rows := back rows1, len := left })
    rw [hv]
    refine ⟨by show left.val ≤ rows1.val.length; omega, ?_, ?_⟩
    · intro j hj
      have hj' : j < left.val := hj
      have hget := hshift j hj' (by omega) (by omega)
      rw [hget]
      exact hok.bounds (j + gone.val) (by omega)
    · intro j hj
      have hj' : j + 1 < left.val := hj
      have hget1 := hshift j (by omega) (by omega) (by omega)
      have hget2 := hshift (j + 1) hj' (by omega) (by omega)
      rw [hget1, hget2]
      have hidx : j + 1 + gone.val = j + gone.val + 1 := by omega
      simpa [hidx] using hok.apart (j + gone.val) (by omega)
  · apply sliceRunsOk_to_runsInv (r := { r with rows := back rows1, len := left })
    rw [hv]
    refine ⟨by show left.val ≤ rows1.val.length; omega, ?_, ?_⟩
    · intro j hj
      have hj' : j < left.val := hj
      have hget := hshift j hj' (by omega) (by omega)
      rw [hget]
      have hbd := hok.bounds (j + gone.val) (by omega)
      have hgt := hall (j + gone.val) (by omega) (by omega) (by omega)
      exact ⟨Nat.le_of_lt hgt, hbd.2.1, hbd.2.2⟩
    · intro j hj
      have hj' : j + 1 < left.val := hj
      have hget1 := hshift j (by omega) (by omega) (by omega)
      have hget2 := hshift (j + 1) hj' (by omega) (by omega)
      rw [hget1, hget2]
      have hidx : j + 1 + gone.val = j + gone.val + 1 := by omega
      simpa [hidx] using hok.apart (j + gone.val) (by omega)

/-! ## `arrive.Conn.update_window_scaled` & `arrive.Conn.update_window` -/

private theorem seq_wire_spec (x : U64) :
    ∃ w : U32, seq.wire x = ok w ∧ w.val = x.val % 4294967296 := by
  unfold seq.wire
  simp only [lift, bind_ok]
  refine ⟨UScalar.cast .U32 (x &&& 4294967295#u64), rfl, ?_⟩
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits, UScalar.val_and, Nat.and_two_pow_sub_one_eq_mod]
  have h42 : (4294967295#u64).val = 2 ^ 32 - 1 := by decide
  rw [h42, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem seq_le32_spec (s t : U32) :
    ∃ b : Bool, seq.le32 s t = ok b ∧
      b = decide ((t.val + 4294967296 - s.val) % 4294967296 < 2147483648) := by
  unfold seq.le32
  simp only [lift, bind_ok]
  refine ⟨core.num.U32.wrapping_sub t s < 2147483648#u32, rfl, ?_⟩
  have hw : (core.num.U32.wrapping_sub t s).val = (t.val + 4294967296 - s.val) % 4294967296 := by
    have hs := s.hBounds; have ht := t.hBounds
    simp only [core.num.U32.wrapping_sub, UScalar.wrapping_sub, UScalar.size, UScalarTy.numBits]
    change (t.bv - s.bv).toNat = _
    rw [BitVec.toNat_sub]
    have h1 : t.bv.toNat = t.val := rfl
    have h2 : s.bv.toNat = s.val := rfl
    rw [h1, h2]
    have hsz : 2 ^ 32 = 4294967296 := by decide
    rw [hsz]
    have heq : 4294967296 - s.val + t.val = t.val + 4294967296 - s.val := by omega
    rw [heq]
  simp only [UScalar.lt_equiv, hw]
  rfl

theorem arrive_update_window_scaled_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pos ack win : U64) :
    ∃ c', arrive.Conn.update_window_scaled bR bM eR eM c pos ack win = ok c' ∧
      c' = { c with incarnation.send := { c.send with window := c'.send.window, wl1 := c'.send.wl1, wl2 := c'.send.wl2 },
                    owes := c'.owes } ∧
      (c'.send.window = win ∨ c'.send.window = c.send.window) ∧
      (c'.owes = c.owes ∨ c'.owes = true) := by
  unfold arrive.Conn.update_window_scaled
  obtain ⟨i, hi, -⟩ := seq_wire_spec pos
  obtain ⟨i1, hi1, -⟩ := seq_wire_spec c.send.wl1
  rw [hi, bind_ok, hi1, bind_ok]
  simp only [lift, bind_ok]
  set d := core.num.U32.wrapping_sub i i1
  by_cases hd : d = 0#u32
  · simp only [hd, ↓reduceIte]
    obtain ⟨i2, hi2, -⟩ := seq_wire_spec c.send.wl2
    obtain ⟨i3, hi3, -⟩ := seq_wire_spec ack
    obtain ⟨b, hb, -⟩ := seq_le32_spec i2 i3
    rw [hi2, bind_ok, hi3, bind_ok, hb, bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, eq_self_iff_true, ↓reduceIte]
      split
      · rw [show flight.Flight.has_retry c.flight = ok (c.flight.retry_end != 0#u64) from rfl, bind_ok]
        split
        · exact ⟨_, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨_, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨_, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · simp only [hbt, ↓reduceIte]
      exact ⟨c, rfl, rfl, Or.inr rfl, Or.inl rfl⟩
  · simp only [hd, ↓reduceIte]
    obtain ⟨b, hb, -⟩ := seq_le32_spec 0#u32 d
    rw [hb, bind_ok]
    by_cases hbt : b = true
    · simp only [hbt, eq_self_iff_true, ↓reduceIte]
      split
      · rw [show flight.Flight.has_retry c.flight = ok (c.flight.retry_end != 0#u64) from rfl, bind_ok]
        split
        · exact ⟨_, rfl, rfl, Or.inl rfl, Or.inr rfl⟩
        · exact ⟨_, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
      · exact ⟨_, rfl, rfl, Or.inl rfl, Or.inl rfl⟩
    · simp only [hbt, ↓reduceIte]
      exact ⟨c, rfl, rfl, Or.inr rfl, Or.inl rfl⟩

theorem arrive_update_window_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (pos ack : U64) (field : U16)
    (hshift : c.agreed.send_shift.val ≤ 14) :
    ∃ c', arrive.Conn.update_window bR bM eR eM c pos ack field = ok c' ∧
      c' = { c with incarnation.send := { c.send with window := c'.send.window, wl1 := c'.send.wl1, wl2 := c'.send.wl2 },
                    owes := c'.owes } ∧
      (c'.send.window.val = field.val * 2 ^ c.agreed.send_shift.val ∨
        c'.send.window = c.send.window) ∧
      (c.send.window.val ≤ 1073741824 → c'.send.window.val ≤ 1073741824) ∧
      (c'.owes = c.owes ∨ c'.owes = true) := by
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
  obtain ⟨c', hc', hce, hcase, howes⟩ := arrive_update_window_scaled_spec bR bM eR eM c pos ack win
  refine ⟨c', hc', hce, ?_, ?_, howes⟩
  · rcases hcase with h1 | h1
    · left; rw [h1, hwin_eq]
    · right; exact h1
  · intro hle
    rcases hcase with h1 | h1
    · rw [h1, hwin_eq]; exact hmul_le
    · rw [h1]; exact hle

/-! ## `seq.arm`, `arrive.Conn.text_taken_delayed`, and `arrive.Conn.text_taken` -/

theorem seq_arm_spec (base delay : U64) :
    ∃ at_, seq.arm base delay = ok at_ ∧
      at_ ≠ seq.FAR ∧
      at_.val = min (base.val + delay.val) (seq.FAR.val - 1) := by
  unfold seq.arm
  simp only [lift, bind_ok]
  set s := core.num.U64.saturating_add base delay
  have hfar : seq.FAR.val = 2 ^ 64 - 1 := by unfold seq.FAR; decide
  have h1v : (1#u64).val = 1 := rfl
  have hsv : s.val = min (base.val + delay.val) (2 ^ 64 - 1) := by
    have h := core.num.U64.saturating_add_val_eq base delay
    have hmax : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [u64_max_eq, U64.max_def, U64.numBits]
    rw [hmax] at h
    show (core.num.U64.saturating_add base delay).val = _
    omega
  by_cases h : s = seq.FAR
  · simp only [h, ↓reduceIte]
    obtain ⟨m, hm, hmv, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) (by omega))
    refine ⟨m, hm, ?_, ?_⟩
    · intro heq; rw [heq] at hmv; omega
    · have hsv' : seq.FAR.val = min (base.val + delay.val) (2 ^ 64 - 1) := by rw [← h]; exact hsv
      omega
  · simp only [h, ↓reduceIte]
    have hne_val : s.val ≠ seq.FAR.val := fun heq => h (UScalar.eq_of_val_eq heq)
    exact ⟨s, rfl, h, by omega⟩

theorem arrive_text_taken_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) :
    ∃ c', arrive.Conn.text_taken bR bM eR eM c = ok c' ∧
      c' = { c with
        incarnation.ack_owed := c'.ack_owed
        incarnation.timers := c'.timers
        incarnation.recv := { c.recv with unacknowledged := c'.recv.unacknowledged } } ∧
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
        (c.timers.ack = seq.FAR ∧ c'.timers.ack ≠ seq.FAR ∧
          c'.timers.ack.val ≤ c.now.val + c.ack_delay_ms.val) ∨
        (c.timers.ack ≠ seq.FAR ∧ c'.timers = c.timers)) := by
  unfold arrive.Conn.text_taken
  simp only [lift, bind_ok]
  set i := core.num.U8.saturating_add c.recv.unacknowledged 1#u8
  by_cases himm : ((c.ack_delay_ms = 0#u64) || (i >= 2#u8)) = true
  · simp only [himm, ↓reduceIte]
    exact ⟨{ c with incarnation.ack_owed := true, incarnation.recv := { c.recv with unacknowledged := i } }, rfl, rfl,
      fun _ => rfl, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl rfl⟩
  · simp only [himm, Bool.false_eq_true, ↓reduceIte]
    unfold arrive.Conn.text_taken_delayed
    have hfar : seq.FAR.val = 2 ^ 64 - 1 := by unfold seq.FAR; decide
    have h1v : (1#u64).val = 1 := rfl
    obtain ⟨fm1, hfm1, -, -⟩ := ok_of_spec (UScalar.sub_spec (x := seq.FAR) (y := 1#u64) (by omega))
    rw [hfm1, bind_ok]
    by_cases hhi : c.now >= fm1
    · simp only [hhi, ↓reduceIte]
      exact ⟨{ c with incarnation.ack_owed := true, incarnation.recv := { c.recv with unacknowledged := i } }, rfl, rfl,
        fun _ => rfl, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inl rfl⟩
    · simp only [hhi, ↓reduceIte]
      by_cases hfar_ack : c.timers.ack = seq.FAR
      · simp only [hfar_ack, ↓reduceIte]
        obtain ⟨at_, hat, hat_ne, hatv⟩ := seq_arm_spec c.now c.ack_delay_ms
        rw [hat, bind_ok]
        obtain ⟨c', hc', hceq, hrt, hack, htw, hper, hidle, hwake⟩ :=
          set_ack_spec bR bM eR eM { c with incarnation.recv := { c.recv with unacknowledged := i } } at_
        refine ⟨c', hc', ?_, ?_, hrt, htw, hper, hidle,
          Or.inl (by rw [hrt, hack, htw, hper, hidle]; exact hwake),
          Or.inr (Or.inl ⟨trivial, by rw [hack]; exact hat_ne, by rw [hack, hatv]; exact Nat.min_le_left _ _⟩)⟩
        · rw [hceq]
        · intro ha; rw [hceq]; exact ha
      · simp only [hfar_ack, ↓reduceIte]
        exact ⟨{ c with incarnation.recv := { c.recv with unacknowledged := i } }, rfl, rfl,
          fun h => h, rfl, rfl, rfl, rfl, Or.inr rfl, Or.inr (Or.inr ⟨hfar_ack, rfl⟩)⟩

/-! ## `arrive.Conn.note_timestamp` & `arrive.Conn.note_urgent` -/

theorem arrive_ts_idle_limit_spec :
    ∃ lim : U64, arrive.TS_IDLE_LIMIT_MS = ok lim ∧ lim.val = 2073600000 := by
  unfold arrive.TS_IDLE_LIMIT_MS
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by simp [u64_max_eq, U64.max_def, U64.numBits]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.mul_spec (x := 24#u64) (y := 24#u64) (by rw [h64]; decide))
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.mul_spec (x := i) (y := 60#u64) (by rw [h64, hiv]; decide))
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.mul_spec (x := i1) (y := 60#u64) (by rw [h64, hi1v, hiv]; decide))
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (UScalar.mul_spec (x := i2) (y := 1000#u64) (by rw [h64, hi2v, hi1v, hiv]; decide))
  rw [hi, bind_ok, hi1, bind_ok, hi2, bind_ok, hi3]
  refine ⟨i3, rfl, ?_⟩
  rw [hi3v, hi2v, hi1v, hiv]; decide

theorem arrive_note_timestamp_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (hnext : c.recv.next.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_timestamp bR bM eR eM c seg = ok c' ∧
      c' = { c with
        incarnation.ts_recent := c'.ts_recent
        incarnation.recv_cold := { c.recv_cold with ts_recent_at := c'.recv_cold.ts_recent_at } } := by
  unfold arrive.Conn.note_timestamp
  cases hst : seg.stamps with
  | none => exact ⟨c, rfl, rfl⟩
  | some p =>
    rcases p with ⟨val, echo⟩
    change ∃ c',
      (do
        let position ← seq.lift_seq c.recv.next seg.seq
        if position <= c.last_ack_sent then do
          let b ← seq.le32 c.ts_recent val
          if b then
            ok { c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }
          else do
            let i ← seq.sub0 c.now c.recv_cold.ts_recent_at
            let i1 ← arrive.TS_IDLE_LIMIT_MS
            if i > i1 then
              ok { c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }
            else ok c
        else ok c) = ok c' ∧ _
    obtain ⟨pos, hpos, -⟩ := ok_of_spec (lift_seq_spec c.recv.next seg.seq hnext)
    simp only [hpos, bind_ok]
    by_cases hle : pos <= c.last_ack_sent
    · simp only [hle, ↓reduceIte]
      have hle32 : ∃ b : Bool, seq.le32 c.ts_recent val = ok b := by
        unfold seq.le32; simp only [lift, bind_ok]; exact ⟨_, rfl⟩
      obtain ⟨b, hb⟩ := hle32
      rw [hb, bind_ok]
      cases b with
      | true =>
        simp only [↓reduceIte]
        exact ⟨{ c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }, rfl, rfl⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        obtain ⟨diff, hdiff, -⟩ := ok_of_spec (sub0_spec c.now c.recv_cold.ts_recent_at)
        obtain ⟨lim, hlim, -⟩ := arrive_ts_idle_limit_spec
        rw [hdiff, bind_ok, hlim, bind_ok]
        by_cases hgt : diff > lim
        · simp only [hgt, ↓reduceIte]
          exact ⟨{ c with incarnation.ts_recent := val, incarnation.recv_cold := { c.recv_cold with ts_recent_at := c.now } }, rfl, rfl⟩
        · simp only [hgt, ↓reduceIte]
          exact ⟨c, rfl, rfl⟩
    · simp only [hle, ↓reduceIte]; exact ⟨c, rfl, rfl⟩

theorem arrive_note_urgent_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hcap : c.recv_buffer.len.val ≤ Usize.max / 2)
    (hbase : base.val < 2 ^ 62) :
    ∃ c', arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c' = { c with
        incarnation.recv := { c.recv with urgent := c'.recv.urgent }
        reports := c'.reports
        incarnation.recv_cold := c'.recv_cold
        incarnation.cold_mask := c'.cold_mask } ∧
      (c'.cold_mask.val &&& conn.COLD_DEFERRED.val) =
        (c.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      (c.reports.pending = true → c'.reports.pending = true) := by
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok]
  have hb_len : (UScalar.cast .U64 c.recv_buffer.len).val = c.recv_buffer.len.val := cast_usize_u64 _
  have hb_fin : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := usize_max_le_u64_max
    simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
  obtain ⟨held, hheld, hheldv⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv_buffer.len)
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
          incarnation.recv := { c.recv with urgent := i5 }
          reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true }
          incarnation.recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      refine ⟨c', hc', ?_, hdef, fun _ => by rw [hceq]⟩
      rw [hceq]
    · simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨{ c with
        incarnation.recv := { c.recv with urgent := i5 }
        incarnation.recv_cold := { c.recv_cold with consumed := i2 } }, rfl, rfl, rfl, fun h => h⟩
  · simp only [hgt, ↓reduceIte]
    exact ⟨{ c with
      incarnation.recv := { c.recv with urgent := i5 }
      incarnation.recv_cold := { c.recv_cold with consumed := i2 } }, rfl, rfl, rfl, fun h => h⟩

#print axioms assemble_runs_reached_spec
#print axioms arrive_update_window_scaled_spec
#print axioms arrive_update_window_spec
#print axioms arrive_text_taken_spec
#print axioms arrive_note_timestamp_spec
#print axioms arrive_note_urgent_spec

end TcpLayerTopDataArriveCore
