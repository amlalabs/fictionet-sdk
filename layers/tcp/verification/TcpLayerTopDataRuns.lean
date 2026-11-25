import TcpLayerTopDataUser

/-! # Totality and `RunsInv` preservation for `assemble.Runs` (`prune_below`, `add_at`, `add`)

Thin forward totality lemmas for `assemble.{remove, insert, first_from, merge_from,
prune_below, add_at}` and `assemble.Runs.{prune_below, add_at, add}`, composed directly
with `TcpLayerSackInv.{runs_prune_below_inv, assemble_add_at_inv, runs_add_inv}` so
callers get both totality (`∃ ..., f = ok ...`) and `RunsInv` preservation in one call.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRuns

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-! ## `assemble.remove` totality -/

theorem assemble_remove_total (rows : Slice assemble.Run) (len i count : Usize)
    (hlen : len.val ≤ rows.length)
    (hbound : i.val + count.val ≤ len.val) :
    ∃ left rows', assemble.remove rows len i count = ok (left, rows') ∧
      left.val = len.val - count.val ∧
      rows'.length = rows.length := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.remove
  by_cases h0 : count = 0#usize
  · simp only [h0, ↓reduceIte]
    have hz : (0#usize).val = 0 := rfl
    exact ⟨len, rows, rfl, by omega, rfl⟩
  · simp only [h0, ↓reduceIte]
    have hc_pos : 0 < count.val := by
      have hz : (0#usize).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (k : Usize),
        rs.length = rows.length → k.val + count.val ≤ len.val →
        len.val - (k.val + count.val) ≤ fuel →
        ∃ rs', assemble.remove_loop rs len count k = ok rs' ∧ rs'.length = rs.length := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs k hrs hk hfuel
        unfold assemble.remove_loop
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        have hge : ¬ (idx < len) := fun hlt => by have : idx.val < len.val := hlt; omega
        simp only [hidx, hge, ↓reduceIte, bind_ok]
        exact ⟨rs, rfl, rfl⟩
      | succ fuel ih =>
        intro rs k hrs hk hfuel
        unfold assemble.remove_loop
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        rw [hidx, bind_ok]
        by_cases hlt : idx < len
        · have hltv : idx.val < len.val := hlt
          simp only [hlt, ↓reduceIte]
          obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rs idx (by omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs k r (by omega))
          have hsl : s.length = rs.length := by
            rw [hsv]; show (rs.set k r).val.length = rs.val.length; rw [Slice.set_val_eq, List.length_set]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          rw [hr, bind_ok, hs, bind_ok, hk1, bind_ok]
          obtain ⟨rs', hlp, hlen'⟩ := ih s k1 (hsl.trans hrs) (by omega) (by omega)
          exact ⟨rs', hlp, hlen'.trans hsl⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨rs, rfl, rfl⟩
    obtain ⟨rows1, hlp, hlen1⟩ := hloop (len.val - (i.val + count.val)) rows i rfl hbound (Nat.le_refl _)
    obtain ⟨left, hleft, hleftv, -⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := count) (by omega))
    rw [hlp, bind_ok, hleft, bind_ok]
    exact ⟨left, rows1, rfl, hleftv, hlen1⟩

/-! ## `assemble.prune_below` & `assemble.Runs.prune_below` totality + `RunsInv` -/

theorem assemble_prune_below_total (rows : Slice assemble.Run) (len : Usize) (ack : U64)
    (hlen : len.val ≤ rows.length) (hcap : rows.length < Usize.max) :
    ∃ left rows', assemble.prune_below rows len ack = ok (left, rows') ∧
      left.val ≤ len.val ∧ rows'.length = rows.length := by
  unfold assemble.prune_below
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (d : Usize),
      d.val ≤ len.val → len.val - d.val ≤ fuel →
      ∃ d', assemble.prune_below_loop rows len ack d = ok d' ∧ d'.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro d hd hfuel
      unfold assemble.prune_below_loop
      have hge : ¬ (d < len) := fun hlt => by have : d.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨d, rfl, hd⟩
    | succ fuel ih =>
      intro d hd hfuel
      unfold assemble.prune_below_loop
      by_cases hlt : d < len
      · have hltv : d.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows d (by omega))
        rw [hr, bind_ok]
        by_cases hle : r.«end» <= ack
        · simp only [hle, ↓reduceIte]
          obtain ⟨d1, hd1, hd1v⟩ := ok_of_spec
            (UScalar.add_spec (x := d) (y := 1#usize) (by rw [usize_max_eq]; omega))
          rw [hd1, bind_ok]
          exact ih d1 (by omega) (by omega)
        · simp only [hle, ↓reduceIte]
          exact ⟨d, rfl, hd⟩
      · simp only [hlt, ↓reduceIte]
        exact ⟨d, rfl, hd⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨drop, hdrop, hdrop_le⟩ := hloop len.val 0#usize (by omega) (by omega)
  obtain ⟨left, rows1, hrem, hleftv, hlen1⟩ :=
    assemble_remove_total rows len 0#usize drop hlen (by omega)
  simp only [hdrop, hrem, bind_ok, uncurry_apply_pair]
  by_cases hpos : left > 0#usize
  · have hposv : 0 < left.val := hpos
    simp only [hpos, ↓reduceIte]
    obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows1 0#usize (by omega))
    rw [hr, bind_ok]
    by_cases hlt : r.start < ack
    · simp only [hlt, ↓reduceIte]
      unfold Slice.index_mut_usize
      simp only [hr, bind_tc_ok, bind_ok]
      exact ⟨left, Slice.set rows1 0#usize { r with start := ack }, rfl, by omega,
        by show (Slice.set rows1 0#usize _).val.length = rows.length; rw [Slice.set_val_eq, List.length_set]; exact hlen1⟩
    · simp only [hlt, ↓reduceIte]
      exact ⟨left, rows1, rfl, by omega, hlen1⟩
  · simp only [hpos, ↓reduceIte]
    exact ⟨left, rows1, rfl, by omega, hlen1⟩

theorem runs_prune_below_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (ack : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hcap : (lw.view r.rows).length < Usize.max) :
    ∃ r', assemble.Runs.prune_below eR eM r ack = ok r' ∧
      RunsInv lw r' (max lo ack.val) hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  unfold assemble.Runs.prune_below
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  obtain ⟨left, rows1, hpb, -, hlen1⟩ :=
    assemble_prune_below_total (lw.view r.rows) r.len ack hinv.len_le hcap
  have hok : assemble.Runs.prune_below eR eM r ack = ok { rows := back rows1, len := left } := by
    unfold assemble.Runs.prune_below
    simp only [hmut, hpb, bind_ok, uncurry_apply_pair]
  obtain ⟨hinv', hcap'⟩ := TcpLayerSackInv.runs_prune_below_inv lw r { rows := back rows1, len := left }
    ack lo hi hinv hok
  exact ⟨{ rows := back rows1, len := left }, by simp only [hmut, hpb, bind_ok, uncurry_apply_pair], hinv', hcap'⟩

/-! ## `assemble.insert`, `first_from`, `merge_from`, `add_at`, `Runs.add_at` totality + `RunsInv` -/

private theorem assemble_insert_total (rows : Slice assemble.Run) (len i : Usize)
    (start stop : U64)
    (_hlen : len.val ≤ rows.length) (hi : i.val ≤ len.val) :
    ∃ at_ left rows', assemble.insert rows len i start stop = ok ((at_, left), rows') ∧
      rows'.length = rows.length ∧
      (∀ idx, at_ = some idx → idx.val < left.val) ∧
      (at_ = none → left = len) := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.insert
  have hcapv : (Slice.len rows).val = rows.length := Slice.len_val _
  by_cases hfull : len >= Slice.len rows
  · simp only [hfull, ↓reduceIte]
    exact ⟨none, len, rows, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl)⟩
  · have hlt : len.val < rows.length := by
      have : ¬ (Slice.len rows).val ≤ len.val := hfull; omega
    simp only [hfull, ↓reduceIte]
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (j : Usize),
        rs.length = rows.length → i.val ≤ j.val → j.val ≤ len.val → j.val - i.val ≤ fuel →
        ∃ rs', assemble.insert_loop rs i j = ok rs' ∧ rs'.length = rs.length := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs j hrs hij hj hfuel
        unfold assemble.insert_loop
        have hle : ¬ (j > i) := fun hgt => by have : i.val < j.val := hgt; omega
        simp only [hle, ↓reduceIte]
        exact ⟨rs, rfl, rfl⟩
      | succ fuel ih =>
        intro rs j hrs hij hj hfuel
        unfold assemble.insert_loop
        by_cases hgt : j > i
        · have hgtv : i.val < j.val := hgt
          simp only [hgt, ↓reduceIte]
          obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
          obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rs j1 (by omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs j r (by omega))
          have hsl : s.length = rs.length := by
            rw [hsv]; show (rs.set j r).val.length = rs.val.length; rw [Slice.set_val_eq, List.length_set]
          rw [hj1, bind_ok, hr, bind_ok, hs, bind_ok]
          obtain ⟨rs', hlp, hlen'⟩ := ih s j1 (hsl.trans hrs) (by omega) (by omega) (by omega)
          exact ⟨rs', hlp, hlen'.trans hsl⟩
        · simp only [hgt, ↓reduceIte]
          exact ⟨rs, rfl, rfl⟩
    obtain ⟨rows1, hlp, hlen1⟩ := hloop (len.val - i.val) rows len rfl hi (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨rows2, hupd, hupd_eq⟩ := ok_of_spec (Slice.update_spec rows1 i { start := start, «end» := stop } (by omega))
    have hlen2 : rows2.length = rows1.length := by
      rw [hupd_eq]; show (rows1.set i _).val.length = rows1.val.length; rw [Slice.set_val_eq, List.length_set]
    obtain ⟨len1, hlen1_op, hlen1_v⟩ := ok_of_spec (UScalar.add_spec (x := len) (y := 1#usize) (by rw [usize_max_eq]; omega))
    rw [hlp, bind_ok, hupd, bind_ok, hlen1_op, bind_ok]
    exact ⟨some i, len1, rows2, rfl, hlen2.trans hlen1,
      (fun idx hidx => by cases hidx; omega), (fun h => by cases h)⟩

private theorem assemble_first_from_total (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ i : Usize, assemble.first_from rows len at_ = ok i ∧ i.val ≤ len.val := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.first_from
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (k : Usize),
      k.val ≤ len.val → len.val - k.val ≤ fuel →
      ∃ i, assemble.first_from_loop rows len at_ k = ok i ∧ i.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel
      unfold assemble.first_from_loop
      have hge : ¬ (k < len) := fun hlt => by have : k.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨len, rfl, Nat.le_refl _⟩
    | succ fuel ih =>
      intro k hk hfuel
      unfold assemble.first_from_loop
      by_cases hlt : k < len
      · have hltv : k.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows k (by omega))
        rw [hr, bind_ok]
        by_cases hge : r.«end» >= at_
        · simp only [hge, ↓reduceIte]
          exact ⟨k, rfl, hk⟩
        · simp only [hge, ↓reduceIte]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          rw [hk1, bind_ok]
          exact ih k1 (by omega) (by omega)
      · simp only [hlt, ↓reduceIte]
        exact ⟨len, rfl, Nat.le_refl _⟩
  have h0v : (0#usize).val = 0 := rfl
  exact hloop len.val 0#usize (by omega) (by omega)

private theorem assemble_merge_from_total (rows : Slice assemble.Run) (len i : Usize) (stop : U64)
    (hi : i.val < len.val) (hlen : len.val ≤ rows.length) :
    ∃ hi_out left rows', assemble.merge_from rows len i stop = ok ((hi_out, left), rows') ∧
      i.val < left.val ∧ left.val ≤ len.val ∧ rows'.length = rows.length := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.merge_from
  have h1v : (1#usize).val = 1 := rfl
  obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
  obtain ⟨hi0, hhi0, -⟩ := max64_spec stop r.«end»
  obtain ⟨j0, hj0, hj0v⟩ := ok_of_spec
    (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
  have hloop : ∀ (fuel : Nat) (hi_cur : U64) (gone j : Usize),
      j.val ≤ len.val → i.val + 1 + gone.val ≤ j.val → len.val - j.val ≤ fuel →
      ∃ hi' gone', assemble.merge_from_loop rows len hi_cur gone j = ok (hi', gone') ∧
        i.val + 1 + gone'.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro hi_cur gone j hj hgone hfuel
      unfold assemble.merge_from_loop
      have hge : ¬ (j < len) := fun hlt => by have : j.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨hi_cur, gone, rfl, by omega⟩
    | succ fuel ih =>
      intro hi_cur gone j hj hgone hfuel
      unfold assemble.merge_from_loop
      by_cases hlt : j < len
      · have hltv : j.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec rows j (by omega))
        rw [hrun, bind_ok]
        have hstep : ∃ hi1 gone1,
            (if run.start <= hi_cur then do
              let hi2 ← if run.«end» > hi_cur then ok run.«end» else ok hi_cur
              let gone2 ← gone + 1#usize
              ok (hi2, gone2)
            else ok (hi_cur, gone)) = ok (hi1, gone1) ∧
            i.val + 1 + gone1.val ≤ j.val + 1 := by
          by_cases hle : run.start <= hi_cur
          · simp only [hle, ↓reduceIte]
            let hi2 : U64 := if run.«end» > hi_cur then run.«end» else hi_cur
            have hhi2 : (if run.«end» > hi_cur then ok run.«end» else ok hi_cur) = ok hi2 := by
              by_cases h : run.«end» > hi_cur <;> simp [hi2, h]
            obtain ⟨gone2, hgone2, hgone2v⟩ := ok_of_spec
              (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; omega))
            simp only [hhi2, hgone2, bind_ok]
            exact ⟨hi2, gone2, rfl, by omega⟩
          · simp only [hle, ↓reduceIte]
            exact ⟨hi_cur, gone, rfl, by omega⟩
        obtain ⟨hi1, gone1, hst, hgone1⟩ := hstep
        obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec
          (UScalar.add_spec (x := j) (y := 1#usize) (by rw [usize_max_eq]; omega))
        simp only [hst, hj1, bind_ok, uncurry_apply_pair]
        exact ih hi1 gone1 j1 (by omega) (by omega) (by omega)
      · simp only [hlt, ↓reduceIte]
        exact ⟨hi_cur, gone, rfl, by omega⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨hi1, gone, hlp, hgone_le⟩ := hloop (len.val - j0.val) hi0 0#usize j0 (by omega) (by omega) (Nat.le_refl _)
  obtain ⟨left, rows1, hrem, hleftv, hlen1⟩ :=
    assemble_remove_total rows len j0 gone hlen (by omega)
  simp only [hr, hhi0, hj0, hlp, hrem, bind_ok, uncurry_apply_pair]
  exact ⟨hi1, left, rows1, rfl, by omega, by omega, hlen1⟩

private theorem assemble_add_at_total_idx (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ at_ left rows', assemble.add_at rows len start stop = ok ((at_, left), rows') ∧
      rows'.length = rows.length ∧
      (∀ idx, at_ = some idx → idx.val < left.val) ∧
      (at_ = none → left = len) := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.add_at
  by_cases hge : start >= stop
  · simp only [hge, ↓reduceIte]
    exact ⟨none, len, rows, rfl, rfl, (fun _ h => by cases h), (fun _ => rfl)⟩
  · simp only [hge, ↓reduceIte]
    obtain ⟨i, hi, hi_le⟩ := assemble_first_from_total rows len start hlen
    rw [hi, bind_ok]
    by_cases hieq : i = len
    · simp only [hieq, ↓reduceIte]
      exact assemble_insert_total rows len len start stop hlen (Nat.le_refl _)
    · simp only [hieq, ↓reduceIte]
      have hi_lt : i.val < len.val := by
        have : i.val ≠ len.val := fun heq => hieq (UScalar.eq_of_val_eq heq); omega
      obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
      rw [hr, bind_ok]
      by_cases hlt_s : stop < r.start
      · simp only [hlt_s, ↓reduceIte]
        exact assemble_insert_total rows len i start stop hlen hi_le
      · simp only [hlt_s, ↓reduceIte]
        by_cases hlt_st : start < r.start
        · simp only [hlt_st, ↓reduceIte]
          unfold Slice.index_mut_usize
          simp only [hr, bind_tc_ok, bind_ok, uncurry_apply_pair]
          set rows1 := Slice.set rows i { r with start := start }
          have hlen1 : rows1.length = rows.length := by
            show (Slice.set rows i _).val.length = rows.length
            rw [Slice.set_val_eq, List.length_set]
          obtain ⟨hi_out, left, rows2, hm, hi_left, hleft_le, hlen2⟩ :=
            assemble_merge_from_total rows1 len i stop hi_lt (by omega)
          obtain ⟨r2, hr2, -⟩ := ok_of_spec (Slice.index_usize_spec rows2 i (by omega))
          simp only [hm, bind_ok, uncurry_apply_pair, hr2, bind_tc_ok]
          exact ⟨some i, left, Slice.set rows2 i { r2 with «end» := hi_out }, rfl,
            by show (Slice.set rows2 i _).val.length = rows.length
               rw [Slice.set_val_eq, List.length_set]; exact hlen2.trans hlen1,
            fun idx hidx => by cases hidx; exact hi_left, fun h => by cases h⟩
        · simp only [hlt_st, ↓reduceIte]
          obtain ⟨hi_out, left, rows1, hm, hi_left, hleft_le, hlen1⟩ :=
            assemble_merge_from_total rows len i stop hi_lt hlen
          obtain ⟨r1, hr1, -⟩ := ok_of_spec (Slice.index_usize_spec rows1 i (by omega))
          unfold Slice.index_mut_usize
          simp only [hm, bind_ok, uncurry_apply_pair, hr1, bind_tc_ok]
          exact ⟨some i, left, Slice.set rows1 i { r1 with «end» := hi_out }, rfl,
            by show (Slice.set rows1 i _).val.length = rows.length
               rw [Slice.set_val_eq, List.length_set]; exact hlen1,
            fun idx hidx => by cases hidx; exact hi_left, fun h => by cases h⟩

theorem assemble_add_at_total (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) (hcap : rows.length < Usize.max) :
    ∃ at_ left rows', assemble.add_at rows len start stop = ok ((at_, left), rows') ∧
      rows'.length = rows.length := by
  have _ := hcap
  obtain ⟨at_, left, rows', h, hlen', -, -⟩ := assemble_add_at_total_idx rows len start stop hlen
  exact ⟨at_, left, rows', h, hlen'⟩

theorem runs_add_at_idx_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ at_ r', assemble.Runs.add_at eR eM r start stop = ok (at_, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length ∧
      (∀ idx, at_ = some idx → idx.val < r'.len.val) ∧
      (at_ = none → r'.len = r.len) := by
  unfold assemble.Runs.add_at
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  obtain ⟨at_, left, s1, hadd, hlen1, hidx_lt, hnone_len⟩ :=
    assemble_add_at_total_idx (lw.view r.rows) r.len start stop hinv.len_le
  obtain ⟨-, hok'⟩ := TcpLayerSackInv.assemble_add_at_inv (runsInv_to_sliceRunsOk hinv) hlo hhi hadd
  have hv : lw.view (back s1) = s1 := hback s1 hlen1
  refine ⟨at_, { rows := back s1, len := left },
    by simp only [hmut, hadd, bind_ok, uncurry_apply_pair], ?_, by rw [hv]; exact hlen1,
    hidx_lt, hnone_len⟩
  apply sliceRunsOk_to_runsInv (r := { rows := back s1, len := left })
  rw [hv]; exact hok'

theorem runs_add_at_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hcap : (lw.view r.rows).length < Usize.max)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ at_ r', assemble.Runs.add_at eR eM r start stop = ok (at_, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  have _ := hcap
  obtain ⟨at_, r', h, hi', hc', -, -⟩ := runs_add_at_idx_spec lw r start stop lo hi hinv hlo hhi
  exact ⟨at_, r', h, hi', hc'⟩

theorem runsInv_drop_len {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (len' : Usize) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) (hle : len'.val ≤ r.len.val) :
    RunsInv lw { r with len := len' } lo hi := by
  have hok := runsInv_to_sliceRunsOk hinv
  apply sliceRunsOk_to_runsInv (r := { r with len := len' })
  exact ⟨Nat.le_trans hle hok.le_len,
    fun j hj => hok.bounds j (Nat.lt_of_lt_of_le hj hle),
    fun j hj => hok.apart j (Nat.lt_of_lt_of_le hj hle)⟩

#print axioms assemble_remove_total
#print axioms assemble_prune_below_total
#print axioms runs_prune_below_spec
#print axioms assemble_add_at_total
#print axioms runs_add_at_spec

end TcpLayerTopDataRuns
