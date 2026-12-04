import TcpLayer.Lemmas.Data.Arrive.Text
import TcpLayer.Lemmas.Data.User.Helpers
/-! # Exact board-membership (`inBoard`) and ring-storage byte specs for Phase 2 RX assembly

Extends `TcpLayerTopDataArriveCore` / `TcpLayerTopDataArriveText` / `TcpLayerTopDataRuns` with:
* `inBoard` / `boardSeqs` membership equivalences over `RunsInv` tables
* `assemble_runs_reached_mem_spec`: exact `inBoard` characterization of `assemble.Runs.reached`
* `runs_add_at_mem_spec`: exact `inBoard` characterization of `assemble.Runs.add_at`
* `ringByteAt` pointwise preservation lemmas for `ring.Ring.{write, write_at, extend}`
* `arrive_write_uncovered_bytes_spec`, `arrive_hold_early_bytes_spec`,
  `arrive_join_early_held_bytes_spec`, `arrive_note_urgent_exact_spec`
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser TcpLayerTopDataRuns
open TcpLayerTopDataArriveCore TcpLayerTopDataArriveText TcpLayerTopDataUserHelpers

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj bind_ok_inv add_ok sub_ok cast_usize_u64)
open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-- Every run of an `Apart` board is nonempty. -/
theorem apart_mem_lt : ∀ {b : Board} {r : Nat × Nat}, Apart b → r ∈ b → r.1 < r.2
  | [], _, _, hm => by cases hm
  | [s], r, ha, hm => by
    rw [List.mem_singleton] at hm
    subst hm
    exact ha
  | s :: t :: rest, r, ha, hm => by
    have ha' : s.1 < s.2 ∧ s.2 < t.1 ∧ Apart (t :: rest) := ha
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact ha'.1
    · exact apart_mem_lt ha'.2.2 hm'

/-! ## `inBoard` and `boardSeqs` membership over `RunsInv` -/

/-- Whether stream position `p` is covered by some run in scoreboard `b`. -/
def inBoard (b : Board) (p : Nat) : Prop :=
  ∃ r ∈ b, r.1 ≤ p ∧ p < r.2

instance instDecidableInBoard (b : Board) (p : Nat) : Decidable (inBoard b p) := by
  unfold inBoard; infer_instance


private theorem apart_head_start {head run : Nat × Nat} {rest : Board}
    (apart : Apart (head :: rest)) (member : run ∈ head :: rest) :
    head.1 ≤ run.1 ∧ run.1 < run.2 := by
  induction rest generalizing head with
  | nil =>
    have same : run = head := by simpa using member
    subst run
    exact ⟨Nat.le_refl _, by simpa [Apart] using apart⟩
  | cons second rest ih =>
    have headNonempty : head.1 < head.2 := apart.1
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨Nat.le_refl _, headNonempty⟩
    · have gap : head.2 < second.1 := apart.2.1
      obtain ⟨start, nonempty⟩ := ih apart.2.2 later
      exact ⟨by omega, nonempty⟩

/-- A run's right endpoint is uncovered. Later runs may exist, but the
scoreboard's gap keeps all of them strictly past the endpoint. -/
theorem run_end_not_inBoard {b : Board} {run : Nat × Nat}
    (apart : Apart b) (member : run ∈ b) : ¬ inBoard b run.2 := by
  induction b generalizing run with
  | nil => cases member
  | cons head rest ih =>
    intro covered
    obtain ⟨cover, coverMember, left, right⟩ := covered
    cases rest with
    | nil =>
      have runEq : run = head := by simpa using member
      have coverEq : cover = head := by simpa using coverMember
      rw [runEq, coverEq] at right
      omega
    | cons second rest =>
      have gap : head.2 < second.1 := apart.2.1
      have tailApart : Apart (second :: rest) := apart.2.2
      rcases List.mem_cons.mp member with rfl | later
      · rcases List.mem_cons.mp coverMember with rfl | coverLater
        · omega
        · have h := (apart_head_start tailApart coverLater).1
          omega
      · rcases List.mem_cons.mp coverMember with rfl | coverLater
        · obtain ⟨start, nonempty⟩ := apart_head_start tailApart later
          omega
        · exact ih tailApart later ⟨cover, coverLater, left, right⟩

private theorem run_start_preceded_by_gap {b : Board} {run : Nat × Nat} {q : Nat}
    (apart : Apart b) (member : run ∈ b) (before : q + 1 = run.1) :
    ¬ inBoard b q := by
  induction b generalizing run with
  | nil => cases member
  | cons head rest ih =>
    rintro ⟨cover, coverMember, left, right⟩
    cases rest with
    | nil =>
      have selected : run = head := by simpa using member
      have covering : cover = head := by simpa using coverMember
      rw [selected] at before
      rw [covering] at left
      omega
    | cons second rest =>
      have headNonempty : head.1 < head.2 := apart.1
      have gap : head.2 < second.1 := apart.2.1
      have tailApart : Apart (second :: rest) := apart.2.2
      rcases List.mem_cons.mp member with rfl | selected
      · rcases List.mem_cons.mp coverMember with rfl | later
        · omega
        · have sorted := (apart_head_start tailApart later).1
          omega
      · rcases List.mem_cons.mp coverMember with rfl | later
        · have sorted := (apart_head_start tailApart selected).1
          omega
        · exact ih tailApart selected before ⟨cover, later, left, right⟩

/-- The list of 32-bit wire sequence numbers covered by all runs in `b`. -/
def boardSeqs (b : Board) : List UInt32 :=
  b.flatMap (fun r => (List.range (r.2 - r.1)).map (fun k => UInt32.ofNat (r.1 + k)))

theorem inBoard_nil (p : Nat) : ¬ inBoard [] p := by
  rintro ⟨r, hr, -⟩; cases hr

theorem boardSeqs_nil : boardSeqs [] = [] := rfl

theorem boardOf_zero {rows : Slice assemble.Run} : boardOf rows 0#usize = [] := by
  simp [boardOf]

theorem mem_boardSeqs_exists {b : Board} {lo hi : Nat}
    (hwin : ∀ r ∈ b, lo ≤ r.1 ∧ r.2 ≤ hi) {y : UInt32} (hy : y ∈ boardSeqs b) :
    ∃ p, lo ≤ p ∧ p < hi ∧ inBoard b p ∧ y = UInt32.ofNat p := by
  simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range] at hy
  obtain ⟨r, hr, k, hk, rfl⟩ := hy
  have hb := hwin r hr
  exact ⟨r.1 + k, by omega, by omega, ⟨r, hr, by omega, by omega⟩, rfl⟩

theorem mem_boardSeqs_iff {b : Board} {lo hi p : Nat}
    (hwin : ∀ r ∈ b, lo ≤ r.1 ∧ r.2 ≤ hi) (hspan : hi - lo < 4294967296)
    (hp_lo : lo ≤ p) (hp_hi : p < hi) :
    UInt32.ofNat p ∈ boardSeqs b ↔ inBoard b p := by
  constructor
  · intro hy
    obtain ⟨q, hq1, hq2, hq_in, hq_eq⟩ := mem_boardSeqs_exists hwin hy
    have hmod : p % 4294967296 = q % 4294967296 := by
      have := congrArg UInt32.toNat hq_eq
      simpa [UInt32.toNat, UInt32.ofNat, BitVec.toNat_ofNat] using this
    have hpq : p = q := by omega
    rwa [hpq]
  · rintro ⟨r, hr, h1, h2⟩
    simp only [boardSeqs, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨r, hr, p - r.1, by omega, by congr 1; omega⟩

theorem inBoard_iff_slice_idx {rows : Slice assemble.Run} {len : Usize}
    (hlen : len.val ≤ rows.val.length) (p : Nat) :
    inBoard (boardOf rows len) p ↔
      ∃ (i : Nat) (hi : i < len.val),
        let run := rows.val[i]'(Nat.lt_of_lt_of_le hi hlen)
        run.start.val ≤ p ∧ p < run.«end».val := by
  unfold inBoard boardOf
  constructor
  · rintro ⟨x, hx, h1, h2⟩
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    simp only [List.length_take, List.length_map, Nat.min_eq_left hlen] at hi
    simp only [List.getElem_take, List.getElem_map] at h1 h2
    exact ⟨i, hi, h1, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    refine ⟨((rows.val[i]'(Nat.lt_of_lt_of_le hi hlen)).start.val,
      (rows.val[i]'(Nat.lt_of_lt_of_le hi hlen)).«end».val), ?_, h1, h2⟩
    rw [List.mem_iff_getElem]
    exact ⟨i, by simp [Nat.min_eq_left hlen, hi], by simp⟩

theorem sliceRunsOk_start_mono {l : List assemble.Run} {n lo hi : Nat}
    (hok : SliceRunsOk l n lo hi) {i j : Nat} (hij : i ≤ j) (hj : j < n) :
    (l[i]'(Nat.lt_of_lt_of_le (by omega) hok.le_len)).start.val ≤
      (l[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).start.val := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · have h1 := (hok.bounds i (by omega)).2.1
    have h2 := TcpLayerSackInv.sliceRunsOk_lt_of_lt hok hlt hj
    omega

theorem sliceRunsOk_end_mono {l : List assemble.Run} {n lo hi : Nat}
    (hok : SliceRunsOk l n lo hi) {i j : Nat} (hij : i ≤ j) (hj : j < n) :
    (l[i]'(Nat.lt_of_lt_of_le (by omega) hok.le_len)).«end».val ≤
      (l[j]'(Nat.lt_of_lt_of_le hj hok.le_len)).«end».val := by
  rcases Nat.eq_or_lt_of_le hij with rfl | hlt
  · exact Nat.le_refl _
  · have h1 := TcpLayerSackInv.sliceRunsOk_lt_of_lt hok hlt hj
    have h2 := (hok.bounds j hj).2.1
    omega

/-! ## Exact `assemble.remove` and `assemble.Runs.reached` membership -/

private theorem remove_shift_spec (rows : Slice assemble.Run) (len i count : Usize)
    (hlen : len.val ≤ rows.val.length)
    (hbound : i.val + count.val ≤ len.val) :
    ∃ left rows', assemble.remove rows len i count = ok (left, rows') ∧
      left.val = len.val - count.val ∧
      rows'.val.length = rows.val.length ∧
      (∀ j, j < i.val → ∀ (hl' : j < rows'.val.length) (hl : j < rows.val.length),
        rows'.val[j]'hl' = rows.val[j]'hl) ∧
      (∀ j, i.val ≤ j → j < left.val → ∀ (hl' : j < rows'.val.length) (hl : j + count.val < rows.val.length),
        rows'.val[j]'hl' = rows.val[j + count.val]'hl) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.remove
  by_cases h0 : count = 0#usize
  · simp only [h0, ↓reduceIte]
    have h0v : (0#usize).val = 0 := rfl
    refine ⟨len, rows, rfl, by omega, rfl, fun _ _ _ _ => rfl, fun j _ _ hl' hl => ?_⟩
    simp only [h0v, Nat.add_zero]
  · simp only [h0, ↓reduceIte]
    have hpos : 0 < count.val := by
      have h0v : (0#usize).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (k : Usize),
        rs.val.length = rows.val.length → i.val ≤ k.val → k.val + count.val ≤ len.val →
        len.val - (k.val + count.val) ≤ fuel →
        ∃ rs', assemble.remove_loop rs len count k = ok rs' ∧
          rs'.val.length = rs.val.length ∧
          (∀ j, j < k.val → ∀ (hl' : j < rs'.val.length) (hl : j < rs.val.length),
            rs'.val[j]'hl' = rs.val[j]'hl) ∧
          (∀ j, k.val ≤ j → j + count.val < len.val →
            ∀ (hl' : j < rs'.val.length) (hl : j + count.val < rs.val.length),
            rs'.val[j]'hl' = rs.val[j + count.val]'hl) := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs k hrs _ hk hfuel
        unfold assemble.remove_loop
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        have hge : ¬ (idx < len) := fun hlt => by have : idx.val < len.val := hlt; omega
        simp only [hidx, hge, ↓reduceIte, bind_ok]
        exact ⟨rs, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
      | succ fuel ih =>
        intro rs k hrs hik hk hfuel
        unfold assemble.remove_loop
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        rw [hidx, bind_ok]
        by_cases hlt : idx < len
        · have hltv : idx.val < len.val := hlt
          simp only [hlt, ↓reduceIte]
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rs idx (by show idx.val < rs.val.length; omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs k r (by show k.val < rs.val.length; omega))
          have hsl : s.val.length = rs.val.length := by
            rw [hsv, Slice.set_val_eq, List.length_set]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          simp only [hr, hs, hk1, bind_ok]
          obtain ⟨rs', hlp, hlen', hlow, hhigh⟩ := ih s k1 (hsl.trans hrs) (by omega) (by omega) (by omega)
          refine ⟨rs', hlp, hlen'.trans hsl, ?_, ?_⟩
          · intro j hj hl' hl
            have hl_s : j < s.val.length := by omega
            rw [hlow j (by omega) hl' hl_s]
            simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : k.val ≠ j)]
          · intro j hj1 hj2 hl' hl2
            by_cases hjk : j = k.val
            · subst hjk
              have hl_s : k.val < s.val.length := by omega
              rw [hlow k.val (by omega) hl' hl_s]
              simp only [hsv, Slice.set_val_eq, List.getElem_set_self, hrv]
              congr 1
            · have hl2_s : j + count.val < s.val.length := by omega
              rw [hhigh j (by omega) hj2 hl' hl2_s]
              simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : k.val ≠ j + count.val)]
        · simp only [hlt, ↓reduceIte]
          have hge : ¬ idx.val < len.val := hlt
          exact ⟨rs, rfl, rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
    obtain ⟨rows1, hlp, hlen1, hlow, hhigh⟩ :=
      hloop (len.val - (i.val + count.val)) rows i rfl (Nat.le_refl _) hbound (Nat.le_refl _)
    obtain ⟨left, hleft, hleftv, -⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := count) (by omega))
    rw [hlp, bind_ok, hleft, bind_ok]
    exact ⟨left, rows1, rfl, hleftv, hlen1, hlow, fun j hj1 hj2 hl' hl => hhigh j hj1 (by omega) hl' hl⟩

private theorem reached_loop_mem_spec (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : SliceRunsOk rows.val len.val lo hi) (next : U64) :
    ∀ (fuel : Nat) (cur : U64) (gone : Usize),
      gone.val ≤ len.val → len.val - gone.val ≤ fuel →
      next.val ≤ cur.val → cur.val ≤ hi →
      (∀ p, next.val ≤ p → p < cur.val → inBoard (boardOf rows len) p) →
      (∀ j, j < gone.val → ∀ (hl : j < rows.val.length), (rows.val[j]'hl).«end».val ≤ cur.val) →
      ∃ cur' gone', assemble.reached_loop rows len cur gone = ok (cur', gone') ∧
        cur.val ≤ cur'.val ∧ cur'.val ≤ hi ∧ gone'.val ≤ len.val ∧
        (∀ p, next.val ≤ p → p < cur'.val → inBoard (boardOf rows len) p) ∧
        (∀ j, j < gone'.val → ∀ (hl : j < rows.val.length), (rows.val[j]'hl).«end».val ≤ cur'.val) ∧
        (∀ j, gone'.val ≤ j → j < len.val → ∀ (hl : j < rows.val.length), cur'.val < (rows.val[j]'hl).start.val) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone hle hfuel _ hcur hcov hdrop
    unfold assemble.reached_loop
    have hge : ¬ (gone < len) := fun hlt => by have : gone.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte]
    exact ⟨cur, gone, rfl, Nat.le_refl _, hcur, hle, hcov, hdrop, fun _ _ _ _ => by omega⟩
  | succ fuel ih =>
    intro cur gone hle hfuel hnc hcur hcov hdrop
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
        refine ⟨cur, gone, rfl, Nat.le_refl _, hcur, hle, hcov, hdrop, fun j hj1 hj2 hl => ?_⟩
        have hm := sliceRunsOk_start_mono hok hj1 hj2
        rw [hr_eq] at hm; omega
      · have hle_st : run.start.val ≤ cur.val := by have : ¬ cur.val < run.start.val := hgt; omega
        simp only [hgt, ↓reduceIte]
        let cur1 : U64 := if run.«end» > cur then run.«end» else cur
        have hcur1_eq : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
          by_cases h : run.«end» > cur <;> simp [cur1, h]
        have hbd := hok.bounds gone.val hltv
        rw [hr_eq] at hbd
        have hcur1_val : cur1.val = max cur.val run.«end».val := by
          dsimp only [cur1]; by_cases h : run.«end» > cur
          · have : cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
          · have : ¬ cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
        have h1v : (1#usize).val = 1 := rfl
        obtain ⟨gone1, hgone1, hgone1v⟩ := ok_of_spec
          (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
        rw [hcur1_eq, bind_ok, hgone1, bind_ok]
        have hcov1 : ∀ p, next.val ≤ p → p < cur1.val → inBoard (boardOf rows len) p := by
          intro p hp1 hp2
          by_cases hpc : p < cur.val
          · exact hcov p hp1 hpc
          · rw [inBoard_iff_slice_idx hok.le_len]
            exact ⟨gone.val, hltv, by rw [hr_eq]; omega, by rw [hr_eq]; omega⟩
        have hdrop1 : ∀ j, j < gone1.val → ∀ (hl : j < rows.val.length), (rows.val[j]'hl).«end».val ≤ cur1.val := by
          intro j hj hl
          by_cases hjg : j < gone.val
          · have := hdrop j hjg hl; omega
          · have hjeq : j = gone.val := by omega
            subst hjeq; rw [hr_eq]; omega
        obtain ⟨cur', gone', hlp, hge', hle', hg', hcov', hdrop', hall'⟩ :=
          ih cur1 gone1 (by omega) (by omega) (by omega) (by omega) hcov1 hdrop1
        exact ⟨cur', gone', hlp, by omega, hle', hg', hcov', hdrop', hall'⟩
    · simp only [hlt, ↓reduceIte]
      have hge : ¬ gone.val < len.val := hlt
      exact ⟨cur, gone, rfl, Nat.le_refl _, hcur, hle, hcov, hdrop, fun _ _ _ _ => by omega⟩

theorem assemble_runs_reached_mem_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (next : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hnext_le : next.val ≤ hi) :
    ∃ end_ r', assemble.Runs.reached eR eM r next = ok (end_, r') ∧
      (lw.view r'.rows).length = (lw.view r.rows).length ∧
      next.val ≤ end_.val ∧ end_.val ≤ hi ∧
      RunsInv lw r' end_.val hi ∧
      (∀ p, next.val ≤ p → p < end_.val → inBoard (boardOf (lw.view r.rows) r.len) p) ∧
      (¬ inBoard (boardOf (lw.view r.rows) r.len) end_.val) ∧
      (∀ p, inBoard (boardOf (lw.view r'.rows) r'.len) p ↔
        (inBoard (boardOf (lw.view r.rows) r.len) p ∧ end_.val ≤ p)) := by
  unfold assemble.Runs.reached assemble.reached
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  simp only [hmut, bind_ok, uncurry_apply_pair]
  set s := lw.view r.rows with hs_def
  have hok : SliceRunsOk s.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨cur, gone, hlp, hge_next, hle_hi, hgone_le, hcov, hdrop, hall⟩ :=
    reached_loop_mem_spec s r.len lo hi hok next r.len.val next 0#usize
      (Nat.zero_le _) (by omega) (Nat.le_refl _) hnext_le
      (fun _ hp1 hp2 => by omega) (fun _ hj _ => by omega)
  obtain ⟨left, rows1, hrem, hleftv, hlen1, -, hshift⟩ :=
    remove_shift_spec s r.len 0#usize gone hok.le_len (by omega)
  simp only [hlp, hrem, bind_ok, uncurry_apply_pair]
  have hv : lw.view (back rows1) = rows1 := hback rows1 hlen1
  have hleft_le : left.val ≤ rows1.val.length := by have := hok.le_len; omega
  have hinv' : RunsInv lw { r with rows := back rows1, len := left } cur.val hi := by
    apply sliceRunsOk_to_runsInv (r := { r with rows := back rows1, len := left })
    rw [hv]
    refine ⟨hleft_le, ?_, ?_⟩
    · intro j hj
      dsimp only at hj
      have hget := hshift j (Nat.zero_le _) hj (by omega) (by have := hok.le_len; omega)
      rw [hget]
      have hbd := hok.bounds (j + gone.val) (by omega)
      have hgt := hall (j + gone.val) (by omega) (by omega) (by have := hok.le_len; omega)
      exact ⟨Nat.le_of_lt hgt, hbd.2.1, hbd.2.2⟩
    · intro j hj
      dsimp only at hj
      have hget1 := hshift j (Nat.zero_le _) (by omega) (by omega) (by have := hok.le_len; omega)
      have hget2 := hshift (j + 1) (Nat.zero_le _) hj (by omega) (by have := hok.le_len; omega)
      rw [hget1, hget2]
      have hidx : j + 1 + gone.val = j + gone.val + 1 := by omega
      simpa [hidx] using hok.apart (j + gone.val) (by omega)
  refine ⟨cur, { r with rows := back rows1, len := left }, rfl, by rw [hv]; exact hlen1,
    hge_next, hle_hi, hinv', hcov, ?_, ?_⟩
  · intro hin
    rw [inBoard_iff_slice_idx hok.le_len] at hin
    obtain ⟨j, hj, h1, h2⟩ := hin
    by_cases hjg : j < gone.val
    · have := hdrop j hjg (by have := hok.le_len; omega); omega
    · have := hall j (by omega) hj (by have := hok.le_len; omega); omega
  · intro p
    dsimp only
    rw [hv, inBoard_iff_slice_idx hleft_le, inBoard_iff_slice_idx hok.le_len]
    constructor
    · rintro ⟨j, hj, h1, h2⟩
      have hget := hshift j (Nat.zero_le _) hj (by omega) (by have := hok.le_len; omega)
      rw [hget] at h1 h2
      have hgt := hall (j + gone.val) (by omega) (by omega) (by have := hok.le_len; omega)
      exact ⟨⟨j + gone.val, by omega, h1, h2⟩, by omega⟩
    · rintro ⟨⟨j, hj, h1, h2⟩, hp_ge⟩
      have hj_ge : gone.val ≤ j := by
        by_contra hlt
        have := hdrop j (by omega) (by have := hok.le_len; omega); omega
      refine ⟨j - gone.val, by omega, ?_, ?_⟩
      · have hget := hshift (j - gone.val) (Nat.zero_le _) (by omega) (by omega) (by have := hok.le_len; omega)
        rw [hget]; have hidx : j - gone.val + gone.val = j := by omega
        simpa [hidx] using h1
      · have hget := hshift (j - gone.val) (Nat.zero_le _) (by omega) (by omega) (by have := hok.le_len; omega)
        rw [hget]; have hidx : j - gone.val + gone.val = j := by omega
        simpa [hidx] using h2

/-- From the start or interior of the FIN's backing run, the native scan
reaches exactly its end, even with further separated runs in the table. -/
theorem assemble_runs_reaches_stored_fin {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (next fin : U64) (lo hi : Nat)
    (inv : RunsInv lw r lo hi)
    (backed : ∃ run ∈ boardOf (lw.view r.rows) r.len,
      run.2 = fin.val ∧ run.1 ≤ next.val ∧ next.val ≤ run.2) :
    ∃ rem, assemble.Runs.reached eR eM r next = ok (fin, rem) := by
  obtain ⟨run, member, endAt, start, beforeEnd⟩ := backed
  have window := (inv.within run member).2
  obtain ⟨end_, remaining, reached, _, after, _, _, covered, firstGap, _⟩ :=
    assemble_runs_reached_mem_spec lw r next lo hi inv (by omega)
  have noCross : end_.val ≤ run.2 := by
    by_contra h
    exact run_end_not_inBoard inv.apart member (covered run.2 beforeEnd (by omega))
  have allTaken : run.2 ≤ end_.val := by
    by_contra h
    exact firstGap ⟨run, member, by omega, by omega⟩
  have endEq : end_ = fin := UScalar.eq_of_val_eq (by omega)
  exact ⟨remaining, endEq ▸ reached⟩


/-- A scan that starts below a backed FIN and stops without reaching it
leaves a run ending at that same FIN. -/
theorem assemble_runs_retains_fin_before_gap {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) {r remaining : assemble.Runs E}
    {next fin joined : U64} {lo hi : Nat} (inv : RunsInv lw r lo hi)
    (backed : ∃ run ∈ boardOf (lw.view r.rows) r.len, run.2 = fin.val)
    (before : next.val ≤ fin.val) (notFinished : joined ≠ fin)
    (run : assemble.Runs.reached eR eM r next = ok (joined, remaining)) :
    joined.val < fin.val ∧ ∃ held ∈ boardOf (lw.view remaining.rows) remaining.len,
      held.2 = fin.val := by
  obtain ⟨backing, member, endAt⟩ := backed
  have within := (inv.within backing member).2
  have inWindow : next.val ≤ hi := by omega
  obtain ⟨actual, rest, scanned, _, _, _, _, consumed, _, retained⟩ :=
    assemble_runs_reached_mem_spec lw r next lo hi inv inWindow
  rw [run] at scanned
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj scanned)
  have boundary : ¬ inBoard (boardOf (lw.view r.rows) r.len) fin.val := by
    rw [← endAt]
    exact run_end_not_inBoard inv.apart member
  have noCross : joined.val ≤ fin.val := by
    by_contra past
    exact boundary (consumed fin.val before (by omega))
  have distinct : joined.val ≠ fin.val :=
    fun equal => notFinished (UScalar.eq_of_val_eq equal)
  have stopped : joined.val < fin.val := Nat.lt_of_le_of_ne noCross distinct
  have nonempty : backing.1 < backing.2 := by
    generalize board : boardOf (lw.view r.rows) r.len = table
    rw [board] at member
    have apart := inv.apart
    rw [board] at apart
    cases table with
    | nil => cases member
    | cons first rest => exact (apart_head_start apart member).2
  have lastByte : inBoard (boardOf (lw.view r.rows) r.len) (fin.val - 1) :=
    ⟨backing, member, by omega, by omega⟩
  obtain ⟨held, retainedRun, left, right⟩ :=
    (retained (fin.val - 1)).mpr ⟨lastByte, by omega⟩
  have noLater : held.2 ≤ fin.val := by
    by_contra past
    exact boundary ((retained fin.val).mp ⟨held, retainedRun, by omega, by omega⟩).1
  exact ⟨stopped, held, retainedRun, by omega⟩

#print axioms assemble_runs_retains_fin_before_gap

/-- The run scan cannot reach a stored FIN when it starts before the
backing run. The final cursor stays before that run and the FIN remains
backed by the returned run table. -/
theorem assemble_runs_stops_before_backed_fin {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) {r remaining : assemble.Runs E}
    {next fin joined : U64} {lo hi : Nat} {backing : Nat × Nat} (inv : RunsInv lw r lo hi)
    (member : backing ∈ boardOf (lw.view r.rows) r.len) (finish : backing.2 = fin.val)
    (before : next.val < backing.1)
    (scan : assemble.Runs.reached eR eM r next = ok (joined, remaining)) :
    joined.val < backing.1 ∧ joined.val < fin.val ∧
    ∃ held ∈ boardOf (lw.view remaining.rows) remaining.len, held.2 = fin.val := by
  have size : backing.1 < backing.2 := by
    generalize table : boardOf (lw.view r.rows) r.len = board at member
    have apart := inv.apart
    rw [table] at apart
    cases board with
    | nil => cases member
    | cons first rest => exact (apart_head_start apart member).2
  have bound := (inv.within backing member).2
  obtain ⟨actual, rest, reached, _, _, _, _, consumed, _, _⟩ :=
    assemble_runs_reached_mem_spec lw r next lo hi inv (by omega)
  rw [scan] at reached
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj reached)
  have outside : ¬ inBoard (boardOf (lw.view r.rows) r.len) (backing.1 - 1) :=
    run_start_preceded_by_gap inv.apart member (by omega)
  have stops : joined.val < backing.1 := by
    by_contra continues
    exact outside (consumed _ (by omega) (by omega))
  have distinct : joined ≠ fin := by
    intro same
    have value := congrArg UScalar.val same
    omega
  exact ⟨stops, assemble_runs_retains_fin_before_gap lw inv ⟨backing, member, finish⟩
    (by omega) distinct scan⟩

#print axioms assemble_runs_stops_before_backed_fin

/-- Cutting the run at `index` (the last kept) at `at_`, inside it, and
keeping the runs up to it keeps a well-formed table. -/
theorem sliceRunsOk_cut {l : List assemble.Run} {n lo hi : Nat} (h : SliceRunsOk l n lo hi)
    (index : Nat) (run : assemble.Run) (at_ : U64) (hidx : index < n)
    (hget : l[index]? = some run) (hstart : run.start.val < at_.val)
    (hend : at_.val ≤ run.end.val) :
    SliceRunsOk (l.set index { run with «end» := at_ }) (index + 1) lo hi := by
  have hlen : index < l.length := Nat.lt_of_lt_of_le hidx h.le_len
  have hrun : l[index]'hlen = run := by
    rw [List.getElem?_eq_getElem hlen] at hget
    exact Option.some.inj hget
  refine ⟨by rw [List.length_set]; omega, ?_, ?_⟩
  · intro i hi
    dsimp only
    rw [List.getElem_set]
    by_cases same : index = i
    · rw [ite_eq_left same]
      have hb := h.bounds index hidx
      dsimp only at hb
      rw [hrun] at hb
      exact ⟨hb.1, hstart, Nat.le_trans hend hb.2.2⟩
    · rw [ite_eq_right same]
      exact h.bounds i (by omega)
  · intro i hi
    have ha := h.apart i (by omega)
    have ne : index ≠ i := by omega
    rw [List.getElem_set, List.getElem_set, ite_eq_right ne]
    by_cases same : index = i + 1
    · rw [ite_eq_left same]
      have next : l[i + 1]? = some run := by rw [← same]; exact hget
      rw [List.getElem?_eq_getElem (by omega)] at next
      rw [Option.some.inj next] at ha
      exact ha
    · rw [ite_eq_right same]
      exact ha

#print axioms sliceRunsOk_cut

/-- After the native FIN store changes a row: either the FIN is kept at `at_`
and the run it cut is the last active entry of the resulting board, ending
at `at_`; or no FIN is kept (`FAR`) and held runs were dropped from the end
of the table. -/
theorem hold_fin_changes_backed_board {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM) {c final : conn.Conn B E} {at_ : U64}
    (fits : c.early.len.val ≤ (lwE.view c.early.rows).length)
    (run : arrive.Conn.hold_fin bR bM eR eM c at_ = ok final) (changed : final ≠ c) :
    (final.recv_cold.early_fin = at_ ∧
      ∃ i : Nat, ∃ valid : i < (boardOf (lwE.view final.early.rows) final.early.len).length,
        i + 1 = (boardOf (lwE.view final.early.rows) final.early.len).length ∧
        ((boardOf (lwE.view final.early.rows) final.early.len)[i]'valid).2 = at_.val) ∨
    (final.recv_cold.early_fin = seq.FAR ∧ final.early.rows = c.early.rows ∧
      final.early.len.val < c.early.len.val) := by
  obtain ⟨final', run', cases⟩ := TcpLayerTier1.hold_fin_exact bR bM lwE c at_ fits
  rw [run] at run'
  obtain rfl := ok_inj run'
  rcases cases with ⟨same, -⟩ |
    ⟨-, -, -, index, held, hidx, -, -, -, ⟨-, tbl, n, hn, hview, rfl⟩ | ⟨-, _, -, rfl⟩⟩
  · exact (changed same).elim
  · left
    have hlen : index.val < (lwE.view c.early.rows).length := by omega
    have short : n.val ≤ (lwE.view tbl).length := by
      have fits' : c.early.len.val ≤ (lwE.view c.early.rows).val.length := fits
      show n.val ≤ (lwE.view tbl).val.length
      rw [hview, List.length_set]
      omega
    have length : (boardOf (lwE.view tbl) n).length = n.val := by
      simp [boardOf, Nat.min_eq_left short]
    have valid : index.val < (boardOf (lwE.view tbl) n).length := by rw [length]; omega
    have entry : (lwE.view tbl).val[index.val]? = some { held with «end» := at_ } := by
      rw [hview]
      exact List.getElem?_set_self hlen
    obtain ⟨_, entry'⟩ := List.getElem?_eq_some_iff.mp entry
    refine ⟨rfl, index.val, valid, by rw [length, hn], ?_⟩
    change ((boardOf (lwE.view tbl) n)[index.val]'valid).2 = at_.val
    simp only [boardOf, List.getElem_map, List.getElem_take]
    rw [entry']
  · exact Or.inr ⟨rfl, rfl, hidx⟩

#print axioms hold_fin_changes_backed_board

/-! ## Exact `assemble.Runs.add_at` membership -/

theorem insert_mem_spec (rows : Slice assemble.Run) (len i : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.val.length) (hi : i.val ≤ len.val) :
    ∃ at_ left rows', assemble.insert rows len i start stop = ok ((at_, left), rows') ∧
      rows'.val.length = rows.val.length ∧
      (at_ = none → left = len ∧ rows' = rows ∧ rows.val.length ≤ len.val) ∧
      (∀ idx, at_ = some idx →
        left.val = len.val + 1 ∧ left.val ≤ rows'.val.length ∧
        (∀ p, inBoard (boardOf rows' left) p ↔
          (inBoard (boardOf rows len) p ∨ (start.val ≤ p ∧ p < stop.val))) ∧
        idx = i ∧ ∃ h : i.val < rows'.val.length, rows'.val[i.val]'h = { start, «end» := stop }) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.insert
  have hcapv : (Slice.len rows).val = rows.val.length := Slice.len_val _
  by_cases hfull : len >= Slice.len rows
  · simp only [hfull, ↓reduceIte]
    exact ⟨none, len, rows, rfl, rfl,
      fun _ => ⟨rfl, rfl, by have : (Slice.len rows).val ≤ len.val := hfull; omega⟩,
      fun _ h => by cases h⟩
  · have hlt : len.val < rows.val.length := by have : ¬ (Slice.len rows).val ≤ len.val := hfull; omega
    simp only [hfull, ↓reduceIte]
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (j : Usize),
        rs.val.length = rows.val.length → i.val ≤ j.val → j.val ≤ len.val → j.val - i.val ≤ fuel →
        (∀ k, k < j.val → ∀ (hl1 : k < rs.val.length) (hl2 : k < rows.val.length), rs.val[k]'hl1 = rows.val[k]'hl2) →
        (∀ k, j.val < k → k ≤ len.val → ∀ (hl1 : k < rs.val.length) (hl2 : k - 1 < rows.val.length),
          rs.val[k]'hl1 = rows.val[k - 1]'hl2) →
        ∃ rs', assemble.insert_loop rs i j = ok rs' ∧
          rs'.val.length = rows.val.length ∧
          (∀ k, k < i.val → ∀ (hl1 : k < rs'.val.length) (hl2 : k < rows.val.length), rs'.val[k]'hl1 = rows.val[k]'hl2) ∧
          (∀ k, i.val < k → k ≤ len.val → ∀ (hl1 : k < rs'.val.length) (hl2 : k - 1 < rows.val.length),
            rs'.val[k]'hl1 = rows.val[k - 1]'hl2) := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs j hrs hij _ hfuel hlow hhigh
        unfold assemble.insert_loop
        have hle : ¬ (j > i) := fun hgt => by have : i.val < j.val := hgt; omega
        have hj_eq : j.val = i.val := by omega
        simp only [hle, ↓reduceIte]
        exact ⟨rs, rfl, hrs, fun k hk => hlow k (by omega), fun k hk1 hk2 => hhigh k (by omega) hk2⟩
      | succ fuel ih =>
        intro rs j hrs hij hj hfuel hlow hhigh
        unfold assemble.insert_loop
        by_cases hgt : j > i
        · have hgtv : i.val < j.val := hgt
          simp only [hgt, ↓reduceIte]
          obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rs j1 (by show j1.val < rs.val.length; omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs j r (by show j.val < rs.val.length; omega))
          have hsl : s.val.length = rows.val.length := by
            rw [hsv, Slice.set_val_eq, List.length_set]; exact hrs
          simp only [hj1, hr, hs, bind_ok]
          apply ih s j1 hsl (by omega) (by omega) (by omega)
          · intro k hk hl1 hl2
            simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : j.val ≠ k)]
            exact hlow k (by omega) (by omega) hl2
          · intro k hk1 hk2 hl1 hl2
            by_cases hkj : k = j.val
            · subst hkj
              simp only [hsv, Slice.set_val_eq, List.getElem_set_self, hrv]
              have hget := hlow j1.val (by omega) (by omega) (by omega)
              simpa [hj1v] using hget
            · simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : j.val ≠ k)]
              exact hhigh k (by omega) hk2 (by omega) hl2
        · simp only [hgt, ↓reduceIte]
          have hj_eq : j.val = i.val := by have : ¬ i.val < j.val := hgt; omega
          exact ⟨rs, rfl, hrs, fun k hk => hlow k (by omega), fun k hk1 hk2 => hhigh k (by omega) hk2⟩
    obtain ⟨rows1, hlp, hlen1, hlow, hhigh⟩ :=
      hloop (len.val - i.val) rows len rfl hi (Nat.le_refl _) (Nat.le_refl _)
        (fun _ _ _ _ => rfl) (fun _ h1 h2 _ _ => by omega)
    obtain ⟨rows2, hupd, hupd_eq⟩ := ok_of_spec
      (Slice.update_spec rows1 i { start := start, «end» := stop } (by show i.val < rows1.val.length; omega))
    have hlen2 : rows2.val.length = rows.val.length := by
      rw [hupd_eq, Slice.set_val_eq, List.length_set]; exact hlen1
    obtain ⟨len1, hlen1_op, hlen1v⟩ := ok_of_spec
      (UScalar.add_spec (x := len) (y := 1#usize) (by rw [usize_max_eq]; omega))
    rw [hlp, bind_ok, hupd, bind_ok, hlen1_op, bind_ok]
    refine ⟨some i, len1, rows2, rfl, hlen2, (fun h => by cases h), fun idx hidx => ?_⟩
    obtain rfl := Option.some.inj hidx
    have hlen1_le : len1.val ≤ rows2.val.length := by omega
    refine ⟨by omega, hlen1_le, fun p => ?_, rfl, by omega,
      by simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_self]⟩
    rw [inBoard_iff_slice_idx hlen1_le, inBoard_iff_slice_idx hlen]
    constructor
    · rintro ⟨k, hk, h1, h2⟩
      by_cases hki : k < i.val
      · left
        have hget : rows2.val[k]'(by omega) = rows.val[k]'(by omega) := by
          simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
          exact hlow k hki (by omega) (by omega)
        exact ⟨k, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
      · by_cases hkeq : k = i.val
        · subst hkeq; right
          simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_self] at h1 h2
          exact ⟨h1, h2⟩
        · left
          have hget : rows2.val[k]'(by omega) = rows.val[k - 1]'(by omega) := by
            simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
            exact hhigh k (by omega) (by omega) (by omega) (by omega)
          exact ⟨k - 1, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
    · rintro (⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩)
      · by_cases hki : k < i.val
        · have hget : rows2.val[k]'(by omega) = rows.val[k]'(by omega) := by
            simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
            exact hlow k hki (by omega) (by omega)
          exact ⟨k, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
        · have hget : rows2.val[k + 1]'(by omega) = rows.val[k]'(by omega) := by
            simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k + 1)]
            simpa using hhigh (k + 1) (by omega) (by omega) (by omega) (by omega)
          exact ⟨k + 1, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
      · refine ⟨i.val, by omega, ?_, ?_⟩ <;> simp only [hupd_eq, Slice.set_val_eq, List.getElem_set_self]
        · exact h1
        · exact h2

theorem first_from_mem_spec (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ i : Usize, assemble.first_from rows len at_ = ok i ∧ i.val ≤ len.val ∧
      (∀ k, k < i.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val < at_.val) ∧
      (∀ (_ : i.val < len.val) (hl : i.val < rows.val.length), at_.val ≤ (rows.val[i.val]'hl).«end».val) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.first_from
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (k : Usize),
      k.val ≤ len.val → len.val - k.val ≤ fuel →
      (∀ m, m < k.val → ∀ (hl : m < rows.val.length), (rows.val[m]'hl).«end».val < at_.val) →
      ∃ i, assemble.first_from_loop rows len at_ k = ok i ∧ i.val ≤ len.val ∧
        (∀ m, m < i.val → ∀ (hl : m < rows.val.length), (rows.val[m]'hl).«end».val < at_.val) ∧
        (∀ (hi : i.val < len.val) (hl : i.val < rows.val.length), at_.val ≤ (rows.val[i.val]'hl).«end».val) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel hprev
      unfold assemble.first_from_loop
      have hge : ¬ (k < len) := fun hlt => by have : k.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨len, rfl, Nat.le_refl _, fun m hm => hprev m (by omega), fun hi => by omega⟩
    | succ fuel ih =>
      intro k hk hfuel hprev
      unfold assemble.first_from_loop
      by_cases hlt : k < len
      · have hltv : k.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        have hkl : k.val < rows.val.length := by omega
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rows k hkl)
        have hreq : rows.val[k.val]'hkl = r := by simpa using hrv.symm
        rw [hr, bind_ok]
        by_cases hge : r.«end» >= at_
        · have hgev : at_.val ≤ r.«end».val := hge
          simp only [hge, ↓reduceIte]
          exact ⟨k, rfl, hk, hprev, fun _ _ => by rw [hreq]; exact hgev⟩
        · have hlt_e : r.«end».val < at_.val := by have : ¬ at_.val ≤ r.«end».val := hge; omega
          simp only [hge, ↓reduceIte]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          rw [hk1, bind_ok]
          apply ih k1 (by omega) (by omega)
          intro m hm hl
          by_cases hmk : m < k.val
          · exact hprev m hmk hl
          · have hmeq : m = k.val := by omega
            subst hmeq; rw [hreq]; exact hlt_e
      · simp only [hlt, ↓reduceIte]
        have hk_eq : k.val = len.val := by have : ¬ k.val < len.val := hlt; omega
        exact ⟨len, rfl, Nat.le_refl _, fun m hm => hprev m (by omega), fun hi => by omega⟩
  have h0v : (0#usize).val = 0 := rfl
  exact hloop len.val 0#usize (Nat.zero_le _) (by omega) (fun _ hm _ => by omega)

theorem merge_from_mem_spec (rows : Slice assemble.Run) (len i : Usize) (stop : U64) (lo hi : Nat)
    (hok : SliceRunsOk rows.val len.val lo hi) (hi_lt : i.val < len.val) :
    ∃ hi_out left rows', assemble.merge_from rows len i stop = ok ((hi_out, left), rows') ∧
      i.val < left.val ∧ left.val ≤ len.val ∧ rows'.val.length = rows.val.length ∧
      stop.val ≤ hi_out.val ∧
      (rows.val[i.val]'(Nat.lt_of_lt_of_le hi_lt hok.le_len)).«end».val ≤ hi_out.val ∧
      (∀ k, k ≤ i.val → ∀ (hl' : k < rows'.val.length) (hl : k < rows.val.length),
        rows'.val[k]'hl' = rows.val[k]'hl) ∧
      (∀ p, (rows.val[i.val]'(Nat.lt_of_lt_of_le hi_lt hok.le_len)).start.val ≤ p → p < hi_out.val →
        p < stop.val ∨ inBoard (boardOf rows len) p) ∧
      (∀ k, i.val < k → k < len.val - (left.val - (i.val + 1)) →
        ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi_out.val) ∧
      (∀ k, i.val < k → k < left.val →
        ∀ (hl' : k < rows'.val.length) (hl : k + (len.val - left.val) < rows.val.length),
          rows'.val[k]'hl' = rows.val[k + (len.val - left.val)]'hl) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  unfold assemble.merge_from
  have h1v : (1#usize).val = 1 := rfl
  have hil : i.val < rows.val.length := Nat.lt_of_lt_of_le hi_lt hok.le_len
  obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rows i hil)
  have hreq : rows.val[i.val]'hil = r := by simpa using hrv.symm
  obtain ⟨hi0, hhi0, hhi0v⟩ := max64_spec stop r.«end»
  obtain ⟨j0, hj0, hj0v⟩ := ok_of_spec
    (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
  have hloop : ∀ (fuel : Nat) (hi_cur : U64) (gone j : Usize),
      j.val ≤ len.val → i.val + 1 + gone.val ≤ j.val → len.val - j.val ≤ fuel →
      stop.val ≤ hi_cur.val → r.«end».val ≤ hi_cur.val →
      (∀ p, r.start.val ≤ p → p < hi_cur.val → p < stop.val ∨ inBoard (boardOf rows len) p) →
      (∀ k, i.val < k → k < i.val + 1 + gone.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi_cur.val) →
      (∀ k, i.val + 1 + gone.val ≤ k → k < j.val → ∀ (hl : k < rows.val.length), hi_cur.val < (rows.val[k]'hl).start.val) →
      ∃ hi' gone', assemble.merge_from_loop rows len hi_cur gone j = ok (hi', gone') ∧
        i.val + 1 + gone'.val ≤ len.val ∧
        hi_cur.val ≤ hi'.val ∧
        (∀ p, r.start.val ≤ p → p < hi'.val → p < stop.val ∨ inBoard (boardOf rows len) p) ∧
        (∀ k, i.val < k → k < i.val + 1 + gone'.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi'.val) := by
    intro fuel
    induction fuel with
    | zero =>
      intro hi_cur gone j hj hgone hfuel _ _ hcov hless _
      unfold assemble.merge_from_loop
      have hge : ¬ (j < len) := fun hlt => by have : j.val < len.val := hlt; omega
      simp only [hge, ↓reduceIte]
      exact ⟨hi_cur, gone, rfl, by omega, Nat.le_refl _, hcov, hless⟩
    | succ fuel ih =>
      intro hi_cur gone j hj hgone hfuel hstop hre hcov hless hmore
      unfold assemble.merge_from_loop
      by_cases hlt : j < len
      · have hltv : j.val < len.val := hlt
        simp only [hlt, ↓reduceIte]
        have hjl : j.val < rows.val.length := Nat.lt_of_lt_of_le hltv hok.le_len
        obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows j hjl)
        have hrun_eq : rows.val[j.val]'hjl = run := by simpa using hrunv.symm
        rw [hrun, bind_ok]
        obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec
          (UScalar.add_spec (x := j) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
        by_cases hle : run.start <= hi_cur
        · have hlev : run.start.val ≤ hi_cur.val := hle
          simp only [hle, ↓reduceIte]
          -- Note: since `rows` is strictly increasing and `hmore` says every `k` in `[i+1+gone, j)` has `start > hi_cur`,
          -- we must have `i + 1 + gone = j`!
          have hjeq : i.val + 1 + gone.val = j.val := by
            by_contra hne
            have hlt_k : i.val + 1 + gone.val < j.val := by omega
            have h1 := hmore (i.val + 1 + gone.val) (Nat.le_refl _) hlt_k (by have := hok.le_len; omega)
            have h2 := sliceRunsOk_start_mono hok (Nat.le_of_lt hlt_k) hltv
            rw [hrun_eq] at h2; omega
          let hi2 : U64 := if run.«end» > hi_cur then run.«end» else hi_cur
          have hhi2 : (if run.«end» > hi_cur then ok run.«end» else ok hi_cur) = ok hi2 := by
            by_cases h : run.«end» > hi_cur <;> simp [hi2, h]
          have hhi2v : hi2.val = max hi_cur.val run.«end».val := by
            dsimp only [hi2]; by_cases h : run.«end» > hi_cur
            · have : hi_cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
            · have : ¬ hi_cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
          obtain ⟨gone2, hgone2, hgone2v⟩ := ok_of_spec
            (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
          simp only [hhi2, hgone2, hj1, bind_ok, uncurry_apply_pair]
          have hcov2 : ∀ p, r.start.val ≤ p → p < hi2.val → p < stop.val ∨ inBoard (boardOf rows len) p := by
            intro p hp1 hp2
            by_cases hpc : p < hi_cur.val
            · exact hcov p hp1 hpc
            · right; rw [inBoard_iff_slice_idx hok.le_len]
              exact ⟨j.val, hltv, by rw [hrun_eq]; omega, by rw [hrun_eq]; omega⟩
          have hless2 : ∀ k, i.val < k → k < i.val + 1 + gone2.val → ∀ (hl : k < rows.val.length), (rows.val[k]'hl).«end».val ≤ hi2.val := by
            intro k hk1 hk2 hl
            by_cases hkj : k < j.val
            · have := hless k hk1 (by omega) hl; omega
            · have hkeq : k = j.val := by omega
              subst hkeq; rw [hrun_eq]; omega
          obtain ⟨hi', gone', hlp, hg', hge', hcov', hless'⟩ :=
            ih hi2 gone2 j1 (by omega) (by omega) (by omega) (by omega) (by omega) hcov2 hless2 (fun _ h1 h2 _ => by omega)
          exact ⟨hi', gone', hlp, hg', by omega, hcov', hless'⟩
        · have hgtv : hi_cur.val < run.start.val := by have : ¬ run.start.val ≤ hi_cur.val := hle; omega
          simp only [hle, ↓reduceIte, bind_ok, uncurry_apply_pair, hj1]
          have hmore2 : ∀ k, i.val + 1 + gone.val ≤ k → k < j1.val → ∀ (hl : k < rows.val.length), hi_cur.val < (rows.val[k]'hl).start.val := by
            intro k hk1 hk2 hl
            by_cases hkj : k < j.val
            · exact hmore k hk1 hkj hl
            · have hkeq : k = j.val := by omega
              subst hkeq; rw [hrun_eq]; exact hgtv
          exact ih hi_cur gone j1 (by omega) (by omega) (by omega) hstop hre hcov hless hmore2
      · simp only [hlt, ↓reduceIte]
        exact ⟨hi_cur, gone, rfl, by omega, Nat.le_refl _, hcov, hless⟩
  have h0v : (0#usize).val = 0 := rfl
  have hcov0 : ∀ p, r.start.val ≤ p → p < hi0.val → p < stop.val ∨ inBoard (boardOf rows len) p := by
    intro p hp1 hp2
    by_cases hps : p < stop.val
    · exact Or.inl hps
    · right; rw [inBoard_iff_slice_idx hok.le_len]
      exact ⟨i.val, hi_lt, by rw [hreq]; exact hp1, by rw [hreq]; omega⟩
  obtain ⟨hi1, gone, hlp, hgone_le, hge0, hcov1, hless1⟩ :=
    hloop (len.val - j0.val) hi0 0#usize j0 (by omega) (by omega) (Nat.le_refl _) (by omega) (by omega)
      hcov0 (fun _ h1 h2 _ => by omega) (fun _ h1 h2 _ => by omega)
  obtain ⟨left, rows1, hrem, hleftv, hlen1, hlow, hhigh⟩ :=
    remove_shift_spec rows len j0 gone hok.le_len (by omega)
  simp only [hr, hhi0, hj0, hlp, hrem, bind_ok, uncurry_apply_pair]
  have hgone_eq : len.val - left.val = gone.val := by omega
  refine ⟨hi1, left, rows1, rfl, by omega, by omega, hlen1, by omega, by rw [hreq]; omega,
    fun k hk hl' hl => hlow k (by omega) hl' hl,
    fun p hp1 hp2 => hcov1 p (by rw [← hreq]; exact hp1) hp2,
    fun k hk1 hk2 hl => hless1 k hk1 (by omega) hl,
    fun k hk1 hk2 hl' hl => by simpa [hgone_eq] using hhigh k (by omega) hk2 hl' (by omega)⟩

theorem runs_add_at_mem_spec {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E) (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ at_ r', assemble.Runs.add_at eR eM r start stop = ok (at_, r') ∧
      RunsInv lw r' lo hi ∧
      (lw.view r'.rows).length = (lw.view r.rows).length ∧
      (at_ = none → boardOf (lw.view r'.rows) r'.len = boardOf (lw.view r.rows) r.len) ∧
      (∀ idx, at_ = some idx →
        ∀ p, inBoard (boardOf (lw.view r'.rows) r'.len) p ↔
          (inBoard (boardOf (lw.view r.rows) r.len) p ∨ (start.val ≤ p ∧ p < stop.val))) := by
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  set s := lw.view r.rows with hs_def
  have hok : SliceRunsOk s.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have hadd : ∃ at_ left s1, assemble.add_at s r.len start stop = ok ((at_, left), s1) ∧
      s1.val.length = s.val.length ∧
      (at_ = none → boardOf s1 left = boardOf s r.len) ∧
      (∀ idx, at_ = some idx →
        ∀ p, inBoard (boardOf s1 left) p ↔ (inBoard (boardOf s r.len) p ∨ (start.val ≤ p ∧ p < stop.val))) := by
    unfold assemble.add_at
    by_cases hge : start >= stop
    · simp only [hge, ↓reduceIte]
      exact ⟨none, r.len, s, rfl, rfl, fun _ => rfl, fun _ h => by cases h⟩
    · have hord : start.val < stop.val := by have : ¬ stop.val ≤ start.val := hge; omega
      simp only [hge, ↓reduceIte]
      obtain ⟨i, hi_eq, hi_le, hprev, hge_i⟩ := first_from_mem_spec s r.len start hok.le_len
      rw [hi_eq, bind_ok]
      by_cases hieq : i = r.len
      · simp only [hieq, ↓reduceIte]
        obtain ⟨at_, left, s1, hins, hlen1, hnone, hsome⟩ := insert_mem_spec s r.len r.len start stop hok.le_len (Nat.le_refl _)
        exact ⟨at_, left, s1, hins, hlen1,
          fun hn => by obtain ⟨rfl, rfl, -⟩ := hnone hn; rfl,
          fun idx hidx => (hsome idx hidx).2.2.1⟩
      · simp only [hieq, ↓reduceIte]
        have hi_lt : i.val < r.len.val := by
          have : i.val ≠ r.len.val := fun h => hieq (UScalar.eq_of_val_eq h); omega
        have hil : i.val < s.val.length := Nat.lt_of_lt_of_le hi_lt hok.le_len
        obtain ⟨run_i, hrun_i, hrun_iv⟩ := ok_of_spec (Slice.index_usize_spec s i hil)
        have hrun_eq : s.val[i.val]'hil = run_i := by simpa using hrun_iv.symm
        rw [hrun_i, bind_ok]
        by_cases hlt_s : stop < run_i.start
        · simp only [hlt_s, ↓reduceIte]
          obtain ⟨at_, left, s1, hins, hlen1, hnone, hsome⟩ := insert_mem_spec s r.len i start stop hok.le_len hi_le
          exact ⟨at_, left, s1, hins, hlen1,
            fun hn => by obtain ⟨rfl, rfl, -⟩ := hnone hn; rfl,
            fun idx hidx => (hsome idx hidx).2.2.1⟩
        · have hstop_ge : run_i.start.val ≤ stop.val := by have : ¬ stop.val < run_i.start.val := hlt_s; omega
          have hstart_le_end : start.val ≤ run_i.«end».val := by rw [← hrun_eq]; exact hge_i hi_lt hil
          simp only [hlt_s, ↓reduceIte]
          -- Helper for both `start < run_i.start` and `start ≥ run_i.start` after `merge_from`:
          have hmerge_finish : ∀ (s_in : Slice assemble.Run) (st_new : U64)
              (hlen_in : s_in.val.length = s.val.length),
              SliceRunsOk s_in.val r.len.val lo hi →
              st_new.val = min start.val run_i.start.val →
              (∀ k, k < r.len.val → k ≠ i.val →
                ∀ (hl1 : k < s_in.val.length) (hl2 : k < s.val.length), s_in.val[k]'hl1 = s.val[k]'hl2) →
              (s_in.val[i.val]'(by rw [hlen_in]; exact hil)) = { start := st_new, «end» := run_i.«end» } →
              ∃ left s_out,
                (do
                  let ((hi1, left1), rows1) ← assemble.merge_from s_in r.len i stop
                  let (r1, back1) ← Slice.index_mut_usize rows1 i
                  ok ((some i, left1), back1 { r1 with «end» := hi1 })) = ok ((some i, left), s_out) ∧
                s_out.val.length = s.val.length ∧
                ∀ p, inBoard (boardOf s_out left) p ↔ (inBoard (boardOf s r.len) p ∨ (start.val ≤ p ∧ p < stop.val)) := by
            intro s_in st_new hlen_in hok_in hst_min hother_in hi_in
            have hs_len : r.len.val ≤ s.val.length := hok.le_len
            obtain ⟨hi1, left, rows1, hm, hilt_l, hle_l, hlen_r1, hstop_hi, hend_hi, hlow1, hcov1, hless1, hhigh1⟩ :=
              merge_from_mem_spec s_in r.len i stop lo hi hok_in hi_lt
            have hil_r1 : i.val < rows1.val.length := by omega
            obtain ⟨r1, hr1, hr1v⟩ := ok_of_spec (Slice.index_usize_spec rows1 i hil_r1)
            have hr1_eq : r1 = { start := st_new, «end» := run_i.«end» } := by
              have h1 : rows1.val[i.val]'hil_r1 = r1 := by simpa using hr1v.symm
              rw [← h1, hlow1 i.val (Nat.le_refl _) hil_r1 (by omega), hi_in]
            unfold Slice.index_mut_usize
            simp only [hm, hr1, bind_tc_ok, bind_ok, uncurry_apply_pair]
            set s_out := Slice.set rows1 i { r1 with «end» := hi1 }
            have hlen_out : s_out.val.length = s.val.length := by
              simp only [s_out, Slice.set_val_eq, List.length_set]; omega
            have hleft_le_out : left.val ≤ s_out.val.length := by omega
            refine ⟨left, s_out, rfl, hlen_out, fun p => ?_⟩
            rw [inBoard_iff_slice_idx hleft_le_out, inBoard_iff_slice_idx hok.le_len]
            have hin_s_in : ∀ q, inBoard (boardOf s_in r.len) q →
                inBoard (boardOf s r.len) q ∨ (start.val ≤ q ∧ q < stop.val) := by
              intro q hq
              rw [inBoard_iff_slice_idx hok_in.le_len] at hq
              obtain ⟨k, hk, hq1, hq2⟩ := hq
              by_cases hki : k = i.val
              · subst hki
                rw [hi_in] at hq1 hq2
                dsimp only at hq1 hq2
                by_cases hq_st : run_i.start.val ≤ q
                · left; rw [inBoard_iff_slice_idx hok.le_len]
                  exact ⟨i.val, hi_lt, by rw [hrun_eq]; exact hq_st, by rw [hrun_eq]; exact hq2⟩
                · right; omega
              · left; rw [inBoard_iff_slice_idx hok.le_len]
                have heq := hother_in k hk hki (by omega) (by omega)
                exact ⟨k, hk, by simpa [heq] using hq1, by simpa [heq] using hq2⟩
            constructor
            · rintro ⟨k, hk, h1, h2⟩
              by_cases hki : k = i.val
              · subst hki
                simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq] at h1 h2
                rcases hcov1 p (by rw [hi_in]; exact h1) h2 with hps | hin
                · by_cases hps2 : start.val ≤ p
                  · exact Or.inr ⟨hps2, hps⟩
                  · left; exact ⟨i.val, hi_lt, by rw [hrun_eq]; omega, by rw [hrun_eq]; omega⟩
                · rcases hin_s_in p hin with h | h
                  · rw [inBoard_iff_slice_idx hok.le_len] at h; exact Or.inl h
                  · exact Or.inr h
              · by_cases hkl : k < i.val
                · left
                  have hget : s_out.val[k]'(by omega) = s.val[k]'(by omega) := by
                    simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                    rw [hlow1 k (by omega) (by omega) (by omega), hother_in k (by omega) hki (by omega) (by omega)]
                  exact ⟨k, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
                · left
                  have hget : s_out.val[k]'(by omega) = s.val[k + (r.len.val - left.val)]'(by omega) := by
                    simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                    rw [hhigh1 k (by omega) hk (by omega) (by omega),
                        hother_in (k + (r.len.val - left.val)) (by omega) (by omega) (by omega) (by omega)]
                  exact ⟨k + (r.len.val - left.val), by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
            · rintro (⟨k, hk, h1, h2⟩ | ⟨h1, h2⟩)
              · by_cases hkl : k < i.val
                · have hget : s_out.val[k]'(by omega) = s.val[k]'(by omega) := by
                    simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                    rw [hlow1 k (by omega) (by omega) (by omega), hother_in k hk (by omega) (by omega) (by omega)]
                  exact ⟨k, by omega, by simpa [hget] using h1, by simpa [hget] using h2⟩
                · by_cases hkeq : k = i.val
                  · subst hkeq; rw [hrun_eq] at h1 h2
                    refine ⟨i.val, hilt_l, ?_, ?_⟩ <;> simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq]
                    · omega
                    · rw [hi_in] at hend_hi; dsimp only at hend_hi; omega
                  · by_cases hkabs : k < r.len.val - (left.val - (i.val + 1))
                    · have he := hless1 k (by omega) hkabs (by omega)
                      rw [hother_in k hk (by omega) (by omega) (by omega)] at he
                      have hst_ge : run_i.start.val ≤ (s.val[k]'(by omega)).start.val := by
                        have := sliceRunsOk_start_mono hok (by omega : i.val ≤ k) hk
                        rw [hrun_eq] at this; exact this
                      refine ⟨i.val, hilt_l, ?_, ?_⟩ <;> simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq]
                      · omega
                      · omega
                    · refine ⟨k - (r.len.val - left.val), by omega, ?_, ?_⟩
                      · have hget : s_out.val[k - (r.len.val - left.val)]'(by omega) = s.val[k]'(by omega) := by
                          simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k - (r.len.val - left.val))]
                          rw [hhigh1 (k - (r.len.val - left.val)) (by omega) (by omega) (by omega) (by omega)]
                          have hidx : k - (r.len.val - left.val) + (r.len.val - left.val) = k := by omega
                          have := hother_in k hk (by omega) (by omega) (by omega)
                          simpa [hidx] using this
                        simpa [hget] using h1
                      · have hget : s_out.val[k - (r.len.val - left.val)]'(by omega) = s.val[k]'(by omega) := by
                          simp only [s_out, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k - (r.len.val - left.val))]
                          rw [hhigh1 (k - (r.len.val - left.val)) (by omega) (by omega) (by omega) (by omega)]
                          have hidx : k - (r.len.val - left.val) + (r.len.val - left.val) = k := by omega
                          have := hother_in k hk (by omega) (by omega) (by omega)
                          simpa [hidx] using this
                        simpa [hget] using h2
              · refine ⟨i.val, hilt_l, ?_, ?_⟩ <;> simp only [s_out, Slice.set_val_eq, List.getElem_set_self, hr1_eq]
                · omega
                · omega
          by_cases hst_lt : start < run_i.start
          · have hst_ltv : start.val < run_i.start.val := hst_lt
            simp only [hst_lt, ↓reduceIte]
            unfold Slice.index_mut_usize
            simp only [hrun_i, bind_tc_ok, bind_ok, uncurry_apply_pair]
            set s1 := Slice.set s i { run_i with start := start }
            have hlen_s1 : s1.val.length = s.val.length := by simp [s1, Slice.set_val_eq]
            have hok1 : SliceRunsOk s1.val r.len.val lo hi := by
              refine ⟨by rw [hlen_s1]; exact hok.le_len, ?_, ?_⟩
              · intro k hk
                by_cases hki : k = i.val
                · subst hki; simp only [s1, Slice.set_val_eq, List.getElem_set_self]
                  have hb := hok.bounds i.val hi_lt; rw [hrun_eq] at hb
                  exact ⟨hlo, by omega, hb.2.2⟩
                · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)]
                  exact hok.bounds k hk
              · intro k hk
                by_cases hki1 : k + 1 = i.val
                · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k), hki1, List.getElem_set_self]
                  exact hprev k (by omega) (by omega)
                · by_cases hki : k = i.val
                  · subst hki
                    simp only [s1, Slice.set_val_eq, List.getElem_set_self, List.getElem_set_ne (by omega : i.val ≠ i.val + 1)]
                    simpa [hrun_eq] using hok.apart i.val hk
                  · simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k),
                      List.getElem_set_ne (by omega : i.val ≠ k + 1)]
                    exact hok.apart k hk
            obtain ⟨left, s_out, hm, hlen_out, hmem_out⟩ :=
              hmerge_finish s1 start hlen_s1 hok1 (by omega)
                (fun k _ hne _ _ => by simp only [s1, Slice.set_val_eq, List.getElem_set_ne (by omega : i.val ≠ k)])
                (by simp [s1, Slice.set_val_eq])
            exact ⟨some i, left, s_out, hm, hlen_out, (fun h => by cases h), fun _ _ => hmem_out⟩
          · have hst_gev : run_i.start.val ≤ start.val := by have : ¬ start.val < run_i.start.val := hst_lt; omega
            simp only [hst_lt, ↓reduceIte]
            obtain ⟨left, s_out, hm, hlen_out, hmem_out⟩ :=
              hmerge_finish s run_i.start rfl hok (by omega)
                (fun _ _ _ _ _ => rfl)
                (by rw [hrun_eq])
            exact ⟨some i, left, s_out, hm, hlen_out, (fun h => by cases h), fun _ _ => hmem_out⟩
  obtain ⟨at_, left, s1, hadd_eq, hlen1, hnone, hsome⟩ := hadd
  obtain ⟨_, hok'⟩ := TcpLayerSackInv.assemble_add_at_inv hok hlo hhi hadd_eq
  have hv : lw.view (back s1) = s1 := hback s1 hlen1
  have run := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd_eq
  dsimp only at run
  refine ⟨at_, _, run, ?_, by rw [hv]; exact hlen1,
    fun hn => by dsimp only; rw [hv]; exact hnone hn,
    fun idx hidx => by dsimp only; rw [hv]; exact hsome idx hidx⟩
  apply sliceRunsOk_to_runsInv
  rw [hv]; exact hok'

/-! ## Pointwise `ringByteAt` helpers for `ring.Ring.{write, write_at, extend}` -/

theorem ringByteAt_of_storage_eq {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r1 r2 : ring.Ring B) (k : Nat)
    (hst : r1.storage = r2.storage) (hs : r1.start = r2.start) :
    ringByteAt lw r1 k = ringByteAt lw r2 k := by
  unfold ringByteAt; rw [hst, hs]

theorem ringByteAt_of_getElem? {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (k : Nat) (b : U8)
    (hpos : 0 < (lw.view r.storage).length)
    (hget : (lw.view r.storage).val[(r.start.val + k) % (lw.view r.storage).length]? = some b) :
    ringByteAt lw r k = UInt8.ofNat b.val := by
  unfold ringByteAt
  have hne : (lw.view r.storage).length ≠ 0 := by omega
  simp only [hne, ↓reduceIte]
  have hlt : (r.start.val + k) % (lw.view r.storage).length < (lw.view r.storage).val.length :=
    Nat.mod_lt _ hpos
  rw [List.getD_eq_getElem _ _ hlt]
  have heq : (lw.view r.storage).val[(r.start.val + k) % (lw.view r.storage).length]'hlt = b := by
    have := List.getElem?_eq_getElem hlt; rw [this] at hget; exact Option.some.inj hget
  rw [heq]

theorem ringByteAt_eq_of_slot_eq {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r1 r2 : ring.Ring B) (k : Nat)
    (hcap : (lw.view r1.storage).length = (lw.view r2.storage).length)
    (heq : (lw.view r1.storage).val[(r1.start.val + k) % (lw.view r1.storage).length]? =
      (lw.view r2.storage).val[(r2.start.val + k) % (lw.view r2.storage).length]?) :
    ringByteAt lw r1 k = ringByteAt lw r2 k := by
  unfold ringByteAt
  by_cases h0 : (lw.view r1.storage).length = 0
  · have h0' : (lw.view r2.storage).length = 0 := by omega
    simp [h0, h0']
  · have hpos1 : 0 < (lw.view r1.storage).length := Nat.pos_of_ne_zero h0
    have hpos2 : 0 < (lw.view r2.storage).length := by omega
    have hne2 : (lw.view r2.storage).length ≠ 0 := by omega
    simp only [h0, hne2, ↓reduceIte]
    have hlt1 : (r1.start.val + k) % (lw.view r1.storage).length < (lw.view r1.storage).val.length := Nat.mod_lt _ hpos1
    have hlt2 : (r2.start.val + k) % (lw.view r2.storage).length < (lw.view r2.storage).val.length := Nat.mod_lt _ hpos2
    rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2]
    rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2] at heq
    rw [Option.some.inj heq]

theorem ringByteAt_write_at_spec {B : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (lw : PoolProofs.Lawful bR bM) (r : ring.Ring B) (offset : Usize) (data : Slice U8)
    (hwf : RingWf lw r)
    (hfit : offset.val + data.length ≤ (lw.view r.storage).length - r.len.val) :
    ∃ r', ring.Ring.write_at bR bM r offset data = ok r' ∧
      RingWf lw r' ∧
      (lw.view r'.storage).length = (lw.view r.storage).length ∧
      r'.start = r.start ∧ r'.len = r.len ∧
      ringBytes lw r' = ringBytes lw r ∧
      (∀ k, k < r.len.val → ringByteAt lw r' k = ringByteAt lw r k) ∧
      (∀ j, j < data.length →
        ringByteAt lw r' (r.len.val + offset.val + j) = UInt8.ofNat (data.val.getD j 0#u8).val) ∧
      (∀ k, k < (lw.view r.storage).length - r.len.val →
        (k < offset.val ∨ offset.val + data.length ≤ k) →
        ringByteAt lw r' (r.len.val + k) = ringByteAt lw r (r.len.val + k)) := by
  obtain ⟨r', hr', hwf', hcap', hst', hlen', hrb', hwr, hrem⟩ :=
    ring_write_at_spec lw r offset data hwf hfit
  refine ⟨r', hr', hwf', hcap', hst', hlen', hrb', ?_, ?_, ?_⟩
  · intro k hk
    have h1 := (ringByteAt_eq_of_ringBytes_getElem? lw r' hwf' (by rw [hlen']; exact hk)).1.symm
    have h2 := (ringByteAt_eq_of_ringBytes_getElem? lw r hwf hk).1
    have hget_eq := Option.some.inj (h1.trans (by rw [hrb']; exact h2))
    unfold ringByteAt
    have hpos1 : (lw.view r'.storage).length ≠ 0 := by have := hwf'.2.1; rw [hlen'] at this; omega
    have hpos2 : (lw.view r.storage).length ≠ 0 := by have := hwf.2.1; omega
    simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
  · intro j hj
    have hpos : 0 < (lw.view r'.storage).length := by omega
    have hget := hwr j hj
    have hdj : data.val[j]? = some (data.val[j]'hj) := List.getElem?_eq_getElem hj
    rw [hdj] at hget
    have hidx : r'.start.val + (r.len.val + offset.val + j) = r.start.val + r.len.val + offset.val + j := by
      rw [hst']; omega
    have hget' : (lw.view r'.storage).val[(r'.start.val + (r.len.val + offset.val + j)) % (lw.view r'.storage).length]? =
        some (data.val[j]'hj) := by rw [hidx, hcap']; exact hget
    rw [ringByteAt_of_getElem? lw r' _ _ hpos hget', List.getD_eq_getElem _ _ hj]
  · intro k hk hdisj
    apply ringByteAt_eq_of_slot_eq lw r' r (r.len.val + k) hcap'
    have hidx : r'.start.val + (r.len.val + k) = r.start.val + r.len.val + k := by rw [hst']; omega
    have hidx2 : r.start.val + (r.len.val + k) = r.start.val + r.len.val + k := by omega
    rw [hidx, hidx2, hcap']
    exact hrem k hk hdisj

/-! ## Byte-exact `arrive.Conn.write_uncovered`, `hold_early`, `join_early_held`, `note_urgent` -/

theorem arrive_write_uncovered_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (start_pos : U64) (data : Slice U8) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hstart_ge : c.recv.next.val ≤ start_pos.val)
    (hfit : (start_pos.val - c.recv.next.val) + data.length ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hend_u64 : start_pos.val + data.length ≤ U64.max) :
    ∃ c', arrive.Conn.write_uncovered bR bM eR eM c start_pos data = ok c' ∧
      c' = { c with recv_buffer := c'.recv_buffer } ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      (∀ k, k < c.recv_buffer.len.val → ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ k, k < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val →
        let p := c.recv.next.val + k
        ringByteAt lwB c'.recv_buffer (c.recv_buffer.len.val + k) =
          if start_pos.val ≤ p ∧ p < start_pos.val + data.length ∧
              ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p then
            UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
          else
            ringByteAt lwB c.recv_buffer (c.recv_buffer.len.val + k)) := by
  classical
  unfold arrive.Conn.write_uncovered
  simp only [lift, bind_ok]
  have hlen64 : (UScalar.cast .U64 (Slice.len data)).val = data.length := by
    rw [cast_usize_u64, Slice.len_val]
  obtain ⟨end_pos, hend, hendv⟩ := ok_of_spec
    (UScalar.add_spec (x := start_pos) (y := UScalar.cast .U64 (Slice.len data))
      (by rw [u64_max_eq, hlen64]; exact hend_u64))
  rw [hend, bind_ok]
  set b := boardOf (lwE.view c.early.rows) c.early.len with hb_def
  set cap := (lwB.view c.recv_buffer.storage).length
  set blen := c.recv_buffer.len.val
  have hok_early : SliceRunsOk (lwE.view c.early.rows).val c.early.len.val lo hi :=
    runsInv_to_sliceRunsOk hinv_early
  have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
  have hdata_us : data.length ≤ Usize.max := by
    have := (Slice.len data).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
  have hloop : ∀ (fuel : Nat) (r : ring.Ring B) (cur : U64) (i : Usize),
      RingWf lwB r → (lwB.view r.storage).length = cap → r.start = c.recv_buffer.start →
      r.len = c.recv_buffer.len → ringBytes lwB r = ringBytes lwB c.recv_buffer →
      start_pos.val ≤ cur.val → i.val ≤ c.early.len.val → c.early.len.val - i.val ≤ fuel →
      (∀ j, j < i.val → ∀ (hl : j < (lwE.view c.early.rows).val.length),
        ((lwE.view c.early.rows).val[j]'hl).«end».val ≤ cur.val) →
      (∀ k, k < cap - blen →
        let p := c.recv.next.val + k
        ringByteAt lwB r (blen + k) =
          if start_pos.val ≤ p ∧ p < min cur.val end_pos.val ∧ ¬ inBoard b p then
            UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
          else ringByteAt lwB c.recv_buffer (blen + k)) →
      ∃ r' cur', arrive.Conn.write_uncovered_loop bR bM eR r c.early.rows
          start_pos data c.recv.next end_pos cur i c.early.len = ok (r', cur') ∧
        RingWf lwB r' ∧ (lwB.view r'.storage).length = cap ∧ r'.start = c.recv_buffer.start ∧
        r'.len = c.recv_buffer.len ∧ ringBytes lwB r' = ringBytes lwB c.recv_buffer ∧
        start_pos.val ≤ cur'.val ∧
        (∀ p, cur'.val ≤ p → p < end_pos.val → ¬ inBoard b p) ∧
        (∀ k, k < cap - blen →
          let p := c.recv.next.val + k
          ringByteAt lwB r' (blen + k) =
            if start_pos.val ≤ p ∧ p < min cur'.val end_pos.val ∧ ¬ inBoard b p then
              UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
            else ringByteAt lwB c.recv_buffer (blen + k)) := by
    intro fuel
    induction fuel with
    | zero =>
      intro r cur i hwf hcap hst hlen hrb hcur hi hfuel hprev hbytes
      unfold arrive.Conn.write_uncovered_loop
      have hge : ¬ (i < c.early.len) := fun hlt => by have : i.val < c.early.len.val := hlt; omega
      simp only [hge, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      refine ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur, ?_, hbytes⟩
      intro p hp1 _ hin
      rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
      obtain ⟨j, hj, _, h2⟩ := hin
      have := hprev j (by omega) (by have := hok_early.le_len; omega); omega
    | succ fuel ih =>
      intro r cur i hwf hcap hst hlen hrb hcur hi hfuel hprev hbytes
      unfold arrive.Conn.write_uncovered_loop
      by_cases hcond : ((i < c.early.len) && (cur < end_pos)) = true
      · simp only [hcond, ↓reduceIte]
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hilt : i.val < c.early.len.val := hcond.1
        have hcur_lt : cur.val < end_pos.val := hcond.2
        have hilt_cap : i.val < (lwE.view c.early.rows).val.length :=
          Nat.lt_of_lt_of_le hilt hok_early.le_len
        rw [lwE.as_ref, bind_ok]
        obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view c.early.rows) i hilt_cap)
        have hrun_eq : (lwE.view c.early.rows).val[i.val]'hilt_cap = run := by simpa using hrunv.symm
        rw [hrun, bind_ok]
        have h1v : (1#usize).val = 1 := rfl
        have hcap_ev : (lwE.view c.early.rows).val.length ≤ Usize.max :=
          Slice.length_ineq (lwE.view c.early.rows)
        obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec
          (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
        by_cases hskip : run.«end» <= cur
        · have hskipv : run.«end».val ≤ cur.val := hskip
          simp only [hskip, ↓reduceIte, hi1, bind_ok]
          apply ih r cur i1 hwf hcap hst hlen hrb hcur (by omega) (by omega) _ hbytes
          intro j hj hl
          by_cases hji : j < i.val
          · exact hprev j hji hl
          · have hjeq : j = i.val := by omega
            subst hjeq; rw [hrun_eq]; exact hskipv
        · simp only [hskip, ↓reduceIte]
          by_cases hstop : run.start >= end_pos
          · have hstopv : end_pos.val ≤ run.start.val := hstop
            simp only [hstop, ↓reduceIte]
            refine ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur, ?_, hbytes⟩
            intro p hp1 hp2 hin
            rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
            obtain ⟨j, hj, h1, h2⟩ := hin
            by_cases hji : j < i.val
            · have := hprev j hji (by have := hok_early.le_len; omega); omega
            · have hm := sliceRunsOk_start_mono hok_early (by omega : i.val ≤ j) hj
              rw [hrun_eq] at hm; omega
          · have hrs_lt : run.start.val < end_pos.val := by have : ¬ end_pos.val ≤ run.start.val := hstop; omega
            simp only [hstop, ↓reduceIte]
            let cur1 : U64 := if run.«end» > cur then run.«end» else cur
            have hcur1_eq : (if run.«end» > cur then ok run.«end» else ok cur) = ok cur1 := by
              by_cases h : run.«end» > cur <;> simp [cur1, h]
            have hcur1v : cur1.val = max cur.val run.«end».val := by
              dsimp only [cur1]; by_cases h : run.«end» > cur
              · have : cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
              · have : ¬ cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
            have hgap_not_in : ∀ p, cur.val ≤ p → p < run.start.val → ¬ inBoard b p := by
              intro p hp1 hp2 hin
              rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
              obtain ⟨j, hj, h1, h2⟩ := hin
              by_cases hji : j < i.val
              · have := hprev j hji (by have := hok_early.le_len; omega); omega
              · have hm := sliceRunsOk_start_mono hok_early (by omega : i.val ≤ j) hj
                rw [hrun_eq] at hm; omega
            have hrun_in : ∀ p, run.start.val ≤ p → p < run.«end».val → inBoard b p := by
              intro p hp1 hp2
              rw [hb_def, inBoard_iff_slice_idx hok_early.le_len]
              exact ⟨i.val, hilt, by rw [hrun_eq]; exact hp1, by rw [hrun_eq]; exact hp2⟩
            have hr1_step : ∃ r1,
                (if cur < run.start then do
                  let j1 ← cur - c.recv.next
                  let off ← lift (UScalar.cast .Usize j1)
                  let j2 ← cur - start_pos
                  let d_from ← lift (UScalar.cast .Usize j2)
                  let j3 ← run.start - start_pos
                  let d_to ← lift (UScalar.cast .Usize j3)
                  let s1 ← core.slice.index.Slice.index
                    (core.slice.index.SliceIndexRangeUsizeSlice U8) data { start := d_from, «end» := d_to }
                  ring.Ring.write_at bR bM r off s1
                else ok r) = ok r1 ∧
                RingWf lwB r1 ∧ (lwB.view r1.storage).length = cap ∧ r1.start = c.recv_buffer.start ∧
                r1.len = c.recv_buffer.len ∧ ringBytes lwB r1 = ringBytes lwB c.recv_buffer ∧
                (∀ k, k < cap - blen →
                  let p := c.recv.next.val + k
                  ringByteAt lwB r1 (blen + k) =
                    if start_pos.val ≤ p ∧ p < min cur1.val end_pos.val ∧ ¬ inBoard b p then
                      UInt8.ofNat (data.val.getD (p - start_pos.val) 0#u8).val
                    else ringByteAt lwB c.recv_buffer (blen + k)) := by
              by_cases hgap : cur < run.start
              · have hgapv : cur.val < run.start.val := hgap
                simp only [hgap, ↓reduceIte]
                obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := c.recv.next) (by omega))
                obtain ⟨j2, hj2, hj2v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := start_pos) hcur)
                obtain ⟨j3, hj3, hj3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := run.start) (y := start_pos) (by omega))
                have hj1c : (UScalar.cast .Usize j1).val = j1.val := cast_u64_usize j1 (by have := hwf_buf.1; omega)
                have hj2c : (UScalar.cast .Usize j2).val = j2.val := cast_u64_usize j2 (by omega)
                have hj3c : (UScalar.cast .Usize j3).val = j3.val := cast_u64_usize j3 (by omega)
                obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
                  (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
                    { start := UScalar.cast .Usize j2, «end» := UScalar.cast .Usize j3 } data
                    (by change (UScalar.cast .Usize j2).val ≤ (UScalar.cast .Usize j3).val; omega)
                    (by dsimp only; omega))
                dsimp only at hs1v hs1l
                obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, hwr1, hrem1⟩ :=
                  ringByteAt_write_at_spec lwB r (UScalar.cast .Usize j1) s1 hwf (by rw [hcap, hlen]; omega)
                simp only [hj1, hj2, hj3, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs1, hr1, bind_ok]
                refine ⟨r1, rfl, hwf1, hcap1.trans hcap, hst1.trans hst, hlen1.trans hlen, hrb1.trans hrb, fun k hk => ?_⟩
                by_cases hin_gap : cur.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < run.start.val
                · have hnot_in := hgap_not_in (c.recv.next.val + k) hin_gap.1 hin_gap.2
                  have hrun_ord : run.start.val < run.«end».val := by
                    have := (hok_early.bounds i.val hilt).2.1; rwa [hrun_eq] at this
                  have hcond_t : start_pos.val ≤ c.recv.next.val + k ∧
                      c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k) :=
                    ⟨by omega, by omega, hnot_in⟩
                  rw [ite_eq_left_of_eq_true _ _ (eq_true hcond_t)]
                  set j_off := c.recv.next.val + k - cur.val
                  have hj_off_lt : j_off < s1.length := by omega
                  have hidx_eq : blen + k = r.len.val + (UScalar.cast .Usize j1).val + j_off := by
                    rw [hlen]; omega
                  rw [hidx_eq, hwr1 j_off hj_off_lt]
                  congr 1
                  have hd_len : data.val.length = data.length := rfl
                  rw [List.getD_eq_getElem _ _ hj_off_lt, List.getD_eq_getElem _ _ (by omega : c.recv.next.val + k - start_pos.val < data.val.length)]
                  have hget_s1 : s1.val[j_off]? = data.val[c.recv.next.val + k - start_pos.val]? := by
                    rw [hs1v]; simp only [List.slice, List.getElem?_take_of_lt (by omega : j_off < (UScalar.cast .Usize j3).val - (UScalar.cast .Usize j2).val), List.getElem?_drop]
                    congr 1; omega
                  rw [List.getElem?_eq_getElem hj_off_lt, List.getElem?_eq_getElem (by omega)] at hget_s1
                  rw [Option.some.inj hget_s1]
                · have hrem_eq : ringByteAt lwB r1 (blen + k) = ringByteAt lwB r (blen + k) := by
                    dsimp only [blen]; rw [← hlen]
                    exact hrem1 k (by rw [hcap, hlen]; exact hk) (by omega)
                  rw [hrem_eq, hbytes k hk]
                  by_cases hlt_c : c.recv.next.val + k < cur.val
                  · have hiff : (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) ↔
                        (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
                      constructor <;> rintro ⟨a, h_b, c_⟩ <;> exact ⟨a, by omega, c_⟩
                    exact if_congr hiff rfl rfl
                  · have hge_rs : run.start.val ≤ c.recv.next.val + k := by omega
                    have hf1 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by omega
                    have hf2 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
                      rintro ⟨_, hlt_m, hni⟩
                      exact hni (hrun_in _ hge_rs (by omega))
                    rw [ite_eq_right_of_eq_false _ _ (eq_false hf1), ite_eq_right_of_eq_false _ _ (eq_false hf2)]
              · have hge_rs : run.start.val ≤ cur.val := by have : ¬ cur.val < run.start.val := hgap; omega
                simp only [hgap, ↓reduceIte]
                refine ⟨r, rfl, hwf, hcap, hst, hlen, hrb, fun k hk => ?_⟩
                rw [hbytes k hk]
                by_cases hlt_c : c.recv.next.val + k < cur.val
                · have hiff : (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) ↔
                      (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
                    constructor <;> rintro ⟨a, h_b, c_⟩ <;> exact ⟨a, by omega, c_⟩
                  exact if_congr hiff rfl rfl
                · have hf1 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by omega
                  have hf2 : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur1.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) := by
                    rintro ⟨_, hlt_m, hni⟩
                    exact hni (hrun_in _ (by omega) (by omega))
                  rw [ite_eq_right_of_eq_false _ _ (eq_false hf1), ite_eq_right_of_eq_false _ _ (eq_false hf2)]
            obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, hbytes1⟩ := hr1_step
            rw [hr1, bind_ok, hcur1_eq, bind_ok, hi1, bind_ok]
            apply ih r1 cur1 i1 hwf1 hcap1 hst1 hlen1 hrb1 (by omega) (by omega) (by omega) _ hbytes1
            intro j hj hl
            by_cases hji : j < i.val
            · have := hprev j hji hl; omega
            · have hjeq : j = i.val := by omega
              subst hjeq; rw [hrun_eq]; omega
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ⟨r, cur, rfl, hwf, hcap, hst, hlen, hrb, hcur, ?_, hbytes⟩
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and_or, not_lt] at hcond
        intro p hp1 hp2 hin
        rcases hcond with hge_i | hge_c
        · rw [hb_def, inBoard_iff_slice_idx hok_early.le_len] at hin
          obtain ⟨j, hj, _, h2⟩ := hin
          have hge_iv : c.early.len.val ≤ i.val := hge_i
          have := hprev j (by omega) (by have := hok_early.le_len; omega); omega
        · have hge_cv : end_pos.val ≤ cur.val := hge_c; omega
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨r, cur, hlp, hwf_r, hcap_r, hst_r, hlen_r, hrb_r, hcur_ge, htail_not_in, hbytes_r⟩ :=
    hloop c.early.len.val c.recv_buffer start_pos 0#usize hwf_buf rfl rfl rfl rfl
      (Nat.le_refl _) (Nat.zero_le _) (by omega) (fun _ hj _ => by omega)
      (fun k _ => by
        have hf : ¬ (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min start_pos.val end_pos.val ∧
            ¬ inBoard b (c.recv.next.val + k)) := by omega
        simp only [hf, ↓reduceIte])
  simp only [hlp, bind_ok, uncurry_apply_pair]
  have hbuf_eq : ∀ r_fin, RingWf lwB r_fin → r_fin.len = c.recv_buffer.len →
      ringBytes lwB r_fin = ringBytes lwB c.recv_buffer →
      ∀ k, k < blen → ringByteAt lwB r_fin k = ringByteAt lwB c.recv_buffer k := by
    intro r_fin hwf_f hlen_f hrb_f k hk
    have h1 := (ringByteAt_eq_of_ringBytes_getElem? lwB r_fin hwf_f (by rw [hlen_f]; exact hk)).1.symm
    have h2 := (ringByteAt_eq_of_ringBytes_getElem? lwB c.recv_buffer hwf_buf hk).1
    have hget_eq := Option.some.inj (h1.trans (by rw [hrb_f]; exact h2))
    unfold ringByteAt
    have hpos1 : (lwB.view r_fin.storage).length ≠ 0 := by have := hwf_f.2.1; rw [hlen_f] at this; dsimp only [blen] at hk; omega
    have hpos2 : (lwB.view c.recv_buffer.storage).length ≠ 0 := by have := hwf_buf.2.1; dsimp only [blen] at hk; omega
    simp only [hpos1, hpos2, ↓reduceIte, hget_eq]
  by_cases htail : cur < end_pos
  · have htailv : cur.val < end_pos.val := htail
    simp only [htail, ↓reduceIte]
    obtain ⟨j2, hj2, hj2v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := c.recv.next) (by omega))
    obtain ⟨j3, hj3, hj3v, -⟩ := ok_of_spec (UScalar.sub_spec (x := cur) (y := start_pos) hcur_ge)
    have hj2c : (UScalar.cast .Usize j2).val = j2.val := cast_u64_usize j2 (by have := hwf_buf.1; omega)
    have hj3c : (UScalar.cast .Usize j3).val = j3.val := cast_u64_usize j3 (by omega)
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
        { start := UScalar.cast .Usize j3 } data (by dsimp only; omega))
    dsimp only at hsv hsl
    obtain ⟨r1, hr1, hwf1, hcap1, hst1, hlen1, hrb1, -, hwr1, hrem1⟩ :=
      ringByteAt_write_at_spec lwB r (UScalar.cast .Usize j2) s hwf_r (by rw [hcap_r, hlen_r]; omega)
    simp only [hj2, hj3, lift, Slice.index_SliceIndexRangeFromUsizeSliceInst, hs, hr1, bind_ok]
    refine ⟨{ c with recv_buffer := r1 }, rfl, rfl,
      hwf1, hcap1.trans hcap_r, hst1.trans hst_r, hlen1.trans hlen_r, hrb1.trans hrb_r,
      hbuf_eq r1 hwf1 (hlen1.trans hlen_r) (hrb1.trans hrb_r), fun k hk => ?_⟩
    dsimp only
    by_cases hin_tail : cur.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < end_pos.val
    · have hnot_in := htail_not_in (c.recv.next.val + k) hin_tail.1 hin_tail.2
      have hcond_t : start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < start_pos.val + data.length ∧
          ¬ inBoard b (c.recv.next.val + k) := ⟨by omega, by omega, hnot_in⟩
      simp only [hcond_t, and_self, ↓reduceIte]
      set j_off := c.recv.next.val + k - cur.val
      have hj_off_lt : j_off < s.length := by omega
      have hidx_eq : blen + k = r.len.val + (UScalar.cast .Usize j2).val + j_off := by rw [hlen_r]; omega
      rw [hidx_eq, hwr1 j_off hj_off_lt]
      congr 1
      have hd_len : data.val.length = data.length := rfl
      rw [List.getD_eq_getElem _ _ hj_off_lt, List.getD_eq_getElem _ _ (by omega : c.recv.next.val + k - start_pos.val < data.val.length)]
      have hget_s : s.val[j_off]? = data.val[c.recv.next.val + k - start_pos.val]? := by
        rw [hsv, List.getElem?_drop]; congr 1; omega
      rw [List.getElem?_eq_getElem hj_off_lt, List.getElem?_eq_getElem (by omega : c.recv.next.val + k - start_pos.val < data.val.length)] at hget_s
      rw [Option.some.inj hget_s]
    · have hrem_eq : ringByteAt lwB r1 (blen + k) = ringByteAt lwB r (blen + k) := by
        dsimp only [blen]; rw [← hlen_r]; exact hrem1 k (by rw [hcap_r, hlen_r]; exact hk) (by omega)
      rw [hrem_eq, hbytes_r k hk]
      have hiff : (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < min cur.val end_pos.val ∧ ¬ inBoard b (c.recv.next.val + k)) ↔
          (start_pos.val ≤ c.recv.next.val + k ∧ c.recv.next.val + k < start_pos.val + data.length ∧ ¬ inBoard b (c.recv.next.val + k)) := by
        constructor <;> rintro ⟨a, h_b, c_⟩ <;> exact ⟨a, by omega, c_⟩
      simp only [hiff]
  · have hge_end : end_pos.val ≤ cur.val := by have : ¬ cur.val < end_pos.val := htail; omega
    simp only [htail, ↓reduceIte]
    refine ⟨{ c with recv_buffer := r }, rfl, rfl,
      hwf_r, hcap_r, hst_r, hlen_r, hrb_r, hbuf_eq r hwf_r hlen_r hrb_r, fun k hk => ?_⟩
    dsimp only
    rw [hbytes_r k hk]
    have hmin : min cur.val end_pos.val = start_pos.val + data.length := by omega
    rw [hmin]

theorem arrive_hold_early_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (at_ text : Usize) (bytes : Slice U8) (position : U64) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hpos_ge : c.recv.next.val ≤ position.val)
    (hlo_ge : c.recv.next.val ≤ lo)
    (hlo : lo ≤ position.val)
    (hseg : at_.val + text.val ≤ bytes.length)
    (hwin_le_rm : c.recv.edge.val - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hhi_eq : hi = c.recv.edge.val)
    (hhi_u64 : hi ≤ U64.max) :
    ∃ c', arrive.Conn.hold_early bR bM eR eM c at_ text bytes position = ok c' ∧
      c' = { c with
        incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
        incarnation.recv_cold := { c.recv_cold with
          early_last := c'.recv_cold.early_last
          sack_recent := c'.recv_cold.sack_recent
          sack_recent_len := c'.recv_cold.sack_recent_len
          early_fin := c'.recv_cold.early_fin },
        recv_buffer := c'.recv_buffer, early := c'.early } ∧
      (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
      -- The FIN's backing run keeps its octets while the FIN stays kept.
      (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
        c'.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
          inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p) ∧
      RingWf lwB c'.recv_buffer ∧
      (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      c'.recv_buffer.len = c.recv_buffer.len ∧
      ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
      RunsInv lwE c'.early lo hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      (let b0 := boardOf (lwE.view c.early.rows) c.early.len
       let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
       let cnt := min text.val (c.recv.edge.val - position.val)
       (∀ p, inBoard b1 p → inBoard b0 p ∨ (position.val ≤ p ∧ p < position.val + cnt ∧
         (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val))) ∧
       (∀ p, inBoard b1 p →
         let k := c.recv_buffer.len.val + (p - c.recv.next.val)
         ringByteAt lwB c'.recv_buffer k =
           if inBoard b0 p then ringByteAt lwB c.recv_buffer k
           else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val)) := by
  classical
  unfold arrive.Conn.hold_early
  obtain ⟨offset, hoff, hoffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := position) (y := c.recv.next) hpos_ge)
  obtain ⟨win, hwin, hwinv⟩ := receive_window_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨rm, hrm, hrmv⟩ := conn_room_spec eR eM lwB { c with incarnation.ack_owed := true } hwf_buf
  obtain ⟨room, hroom, hroomVal⟩ := min64_spec win rm
  obtain ⟨finCap, hfin, hfinCapV⟩ := fin_room_spec bR bM eR eM { c with incarnation.ack_owed := true }
  obtain ⟨lim, hlim, hlimv⟩ := min64_spec room finCap
  change finCap.val = (if c.recv.next.val ≤ c.recv_cold.early_fin.val then
    c.recv_cold.early_fin.val - c.recv.next.val else 18446744073709551615) at hfinCapV
  change win.val = c.recv.edge.val - c.recv.next.val at hwinv
  change rm.val = (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val at hrmv
  have limitWindow : lim.val ≤ c.recv.edge.val - c.recv.next.val := by
    rw [hlimv, hroomVal, hwinv]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_left _ _)
  have limitRoom : lim.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by
    rw [hlimv, hroomVal, hrmv]
    exact (Nat.min_le_left _ _).trans (Nat.min_le_right _ _)
  rw [hoff, bind_ok, hwin, bind_ok, hrm, bind_ok, hroom, bind_ok, hfin, bind_ok, hlim, bind_ok]
  by_cases hge : offset >= lim
  · simp only [hge, ↓reduceIte]
    refine ⟨{ c with incarnation.ack_owed := true }, rfl, rfl, Or.inl rfl,
      fun held hm _ _ p h1 h2 => ⟨held, hm, h1, h2⟩, hwf_buf, rfl, rfl, rfl, rfl, hinv_early, rfl,
      fun _ hp => Or.inl hp, fun p hp => ?_⟩
    dsimp only at hp ⊢; rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
  · have hlt : offset.val < lim.val := by have : ¬ lim.val ≤ offset.val := hge; omega
    simp only [hge, ↓reduceIte, lift, bind_ok]
    obtain ⟨i1, hi1, hi1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := lim) (y := offset) (by omega))
    obtain ⟨cnt, hcnt, hcntv⟩ := min64_spec (UScalar.cast .U64 text) i1
    have htext64 : (UScalar.cast .U64 text).val = text.val := cast_usize_u64 text
    have countWindow : cnt.val ≤ min text.val (c.recv.edge.val - position.val) := by
      rw [hcntv, htext64, hi1v, hoffv]
      exact Nat.le_min.mpr ⟨Nat.min_le_left _ _, (Nat.min_le_right _ _).trans (by omega)⟩
    have countFin : c.recv.next.val ≤ c.recv_cold.early_fin.val →
        position.val + cnt.val ≤ c.recv_cold.early_fin.val := by
      intro hk
      rw [ite_eq_left_of_eq_true _ _ (eq_true hk)] at hfinCapV
      have hl2 : lim.val ≤ finCap.val := by rw [hlimv]; exact Nat.min_le_right _ _
      have hc2 : cnt.val ≤ i1.val := by rw [hcntv]; exact Nat.min_le_right _ _
      omega
    have hnb : Usize.numBits = UScalarTy.Usize.numBits := by simp [Usize.numBits, UScalarTy.numBits]
    have hcnt_us : cnt.val ≤ Usize.max := by have := text.hBounds; rw [Usize.max_def, hnb]; omega
    have hcnt_cast : (UScalar.cast .Usize cnt).val = cnt.val := cast_u64_usize cnt hcnt_us
    have hoff_cast : (UScalar.cast .Usize offset).val = offset.val := cast_u64_usize offset (by have := hwf_buf.1; omega)
    have hbytes_le : bytes.length ≤ Usize.max := by
      have := (Slice.len bytes).hBounds; rw [Slice.len_val] at this; rw [Usize.max_def, hnb]; omega
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (UScalar.add_spec (x := position) (y := cnt) (by rw [u64_max_eq]; omega))
    obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := UScalar.cast .Usize cnt) (by rw [usize_max_eq]; omega))
    obtain ⟨s, hs, hsv, hsl⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
        { start := at_, «end» := i4 } bytes (by change at_.val ≤ i4.val; omega) (by dsimp only; omega))
    dsimp only at hsv hsl
    simp only [hi1, hcnt, lift, bind_ok]
    have hs_get : ∀ j, j < cnt.val → s.val.getD j 0#u8 = bytes.val.getD (at_.val + j) 0#u8 := by
      intro j hj
      have hj_s : j < s.val.length := by show j < s.length; omega
      have hj_b : at_.val + j < bytes.val.length := by show at_.val + j < bytes.length; omega
      rw [List.getD_eq_getElem _ _ hj_s, List.getD_eq_getElem _ _ hj_b]
      have hg : s.val[j]? = bytes.val[at_.val + j]? := by
        rw [hsv]; simp only [List.slice, List.getElem?_take_of_lt (by omega : j < i4.val - at_.val), List.getElem?_drop]
      rw [List.getElem?_eq_getElem hj_s, List.getElem?_eq_getElem hj_b] at hg
      exact Option.some.inj hg
    by_cases hz : c.early.len = 0#usize
    · simp only [hz, ↓reduceIte]
      have hb0_nil : boardOf (lwE.view c.early.rows) c.early.len = [] := by rw [hz]; exact boardOf_zero
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hnone, hsome⟩ :=
        runs_add_at_mem_spec lwE c.early position i2 lo hi hinv_early hlo (by omega)
      obtain ⟨o', r', hadd', -, -, hidx_r, -⟩ :=
        runs_add_at_idx_spec lwE c.early position i2 lo hi hinv_early hlo (by omega)
      rw [hadd'] at hadd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd)
      simp only [hi2, hadd', bind_ok, uncurry_apply_pair]
      cases o' with
      | none =>
        refine ⟨{ c with incarnation.ack_owed := true, early := r' }, rfl, rfl, Or.inl rfl,
          (fun held hm => by simp [boardOf, hz] at hm),
          hwf_buf, rfl, rfl, rfl, rfl, hinv_r, hcap_r,
          fun p hp => Or.inl (by dsimp only at hp; rwa [hnone rfl, hz] at hp), fun p hp => ?_⟩
        dsimp only at hp ⊢; rw [hnone rfl, hz] at hp; rw [ite_eq_left_of_eq_true _ _ (eq_true hp)]
      | some idx =>
        have hidx_len : idx.val < (lwE.view r'.rows).length := Nat.lt_of_lt_of_le (hidx_r idx rfl) hinv_r.len_le
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r'.rows) idx hidx_len)
        set c0 := { c with
          incarnation.ack_owed := true
          early := r'
          incarnation.recv_cold := { c.recv_cold with early_last := idx } }
        obtain ⟨c1, hc1, hc1eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c0 run.start run.«end»
        have hc1_buf : c1.recv_buffer = c.recv_buffer := by rw [hc1eq]
        obtain ⟨r1, hr1, hr1_wf, hr1_cap, hr1_st, hr1_len, hr1_rb, -, hwr1, -⟩ :=
          ringByteAt_write_at_spec lwB c1.recv_buffer (UScalar.cast .Usize offset) s
            (by rw [hc1_buf]; exact hwf_buf) (by rw [hc1_buf]; omega)
        set c2 := { c1 with recv_buffer := r1 }
        obtain ⟨c', hc', hc'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM c2
        dsimp only [c2] at hc'
        dsimp only [c0] at hc1
        simp only [lwE.as_ref, hrun, hc1, hi4, lift, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hr1, hc', bind_ok]
        have hmem_r := hsome idx rfl
        have hc1_early : c1.early = r' := by rw [hc1eq]
        refine ⟨c', rfl, by rw [hc'eq]; dsimp only [c2]; rw [hc1eq],
          Or.inl (by rw [hc'eq]; change c1.recv_cold.early_fin = _; rw [hc1eq]),
          (fun held hm => by simp [boardOf, hz] at hm),
          by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; rw [hr1_cap, hc1_buf],
          by rw [hc'eq]; rw [hr1_st, hc1_buf], by rw [hc'eq]; rw [hr1_len, hc1_buf],
          by rw [hc'eq]; rw [hr1_rb, hc1_buf],
          by rw [hc'eq]; dsimp only [c2]; rw [hc1_early]; exact hinv_r,
          by rw [hc'eq]; dsimp only [c2]; rw [hc1_early]; exact hcap_r, ?_, ?_⟩
        · intro p hp
          rw [hc'eq] at hp; dsimp only [c2] at hp; rw [hc1_early] at hp
          rw [hmem_r p, hi2v, hz] at hp
          exact hp.imp_right (fun h => ⟨h.1, by omega, fun hk => by have := countFin hk; omega⟩)
        · intro p hp
          rw [hc'eq] at hp ⊢; dsimp only [c2] at hp ⊢; rw [hc1_early] at hp
          rw [hmem_r p, hb0_nil] at hp
          rcases hp with hnil | ⟨hp1, hp2⟩
          · exact False.elim (inBoard_nil p hnil)
          · have hnot0 : ¬ inBoard (boardOf (lwE.view c.early.rows) 0#usize) p := by
              rw [boardOf_zero]; exact inBoard_nil p
            rw [ite_eq_right_of_eq_false _ _ (eq_false hnot0)]
            have hidx : c.recv_buffer.len.val + (p - c.recv.next.val) =
                c1.recv_buffer.len.val + (UScalar.cast .Usize offset).val + (p - position.val) := by
              rw [hc1_buf]; omega
            rw [hidx, hwr1 (p - position.val) (by omega), hs_get (p - position.val) (by omega)]
    · simp only [hz, ↓reduceIte]
      have hlen_pos : 0 < c.early.len.val := by
        have h0v : (0#usize).val = 0 := rfl
        by_contra h0; apply hz; apply UScalar.eq_of_val_eq; omega
      obtain ⟨c1, hc1, hc1eq, hwf1, hcap1, hst1, hlen1, hrb1, -, hbytes1⟩ :=
        arrive_write_uncovered_bytes_spec lwB lwE { c with incarnation.ack_owed := true } position s lo hi
          hwf_buf hinv_early hpos_ge
            (by
              change (position.val - c.recv.next.val) + s.length ≤
                (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val
              omega)
            (by omega)
      have hc1_early : c1.early = c.early := by rw [hc1eq]
      obtain ⟨o, r, hadd, hinv_r, hcap_r, hnone, hsome⟩ :=
        runs_add_at_mem_spec lwE c1.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) hlo (by omega)
      obtain ⟨o', r', hadd', -, -, hidx_r, hnone_len⟩ :=
        runs_add_at_idx_spec lwE c1.early position i2 lo hi
          (by rw [hc1_early]; exact hinv_early) hlo (by omega)
      rw [hadd'] at hadd; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd)
      have hfin_evict : ∀ (base : conn.Conn B E) (r1 : assemble.Runs E) (added : Option Usize),
          base = { c1 with early := base.early, incarnation.recv_cold := base.recv_cold } →
          base.recv_cold = { c1.recv_cold with early_fin := base.recv_cold.early_fin } →
          (base.recv_cold.early_fin = c.recv_cold.early_fin ∨ base.recv_cold.early_fin = seq.FAR) →
          RunsInv lwE r1 lo hi →
          (lwE.view r1.rows).length = (lwE.view c.early.rows).length →
          (∀ idx, added = some idx → idx.val < r1.len.val) →
          (∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
            inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
              (position.val ≤ p ∧ p < position.val + cnt.val)) →
          (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
            base.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
              inBoard (boardOf (lwE.view r1.rows) r1.len) p) →
          ∃ c',
            (match added with
             | none => ok { base with early := r1 }
             | some idx => do
               let s1 ← eR.as_ref r1.rows
               let run ← Slice.index_usize s1 idx
               let self1 ← arrive.Conn.record_sack_recent bR bM eR eM
                 { base with early := r1, incarnation.recv_cold := { base.recv_cold with early_last := idx } }
                 run.start run.«end»
               conn.Conn.refresh_cold_mask bR bM eR eM self1) = ok c' ∧
            c' = { c with
              incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
              incarnation.recv_cold := { c.recv_cold with
                early_last := c'.recv_cold.early_last
                sack_recent := c'.recv_cold.sack_recent
                sack_recent_len := c'.recv_cold.sack_recent_len
                early_fin := c'.recv_cold.early_fin },
              recv_buffer := c'.recv_buffer, early := c'.early } ∧
            (c'.recv_cold.early_fin = c.recv_cold.early_fin ∨ c'.recv_cold.early_fin = seq.FAR) ∧
            (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
              c'.recv_cold.early_fin ≠ seq.FAR → ∀ p, held.1 ≤ p → p < held.2 →
                inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p) ∧
            RingWf lwB c'.recv_buffer ∧
            (lwB.view c'.recv_buffer.storage).length = (lwB.view c.recv_buffer.storage).length ∧
            c'.recv_buffer.start = c.recv_buffer.start ∧
            c'.recv_buffer.len = c.recv_buffer.len ∧
            ringBytes lwB c'.recv_buffer = ringBytes lwB c.recv_buffer ∧
            RunsInv lwE c'.early lo hi ∧
            (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
            (let b0 := boardOf (lwE.view c.early.rows) c.early.len
             let b1 := boardOf (lwE.view c'.early.rows) c'.early.len
             let cnt := min text.val (c.recv.edge.val - position.val)
             (∀ p, inBoard b1 p → inBoard b0 p ∨ (position.val ≤ p ∧ p < position.val + cnt ∧
         (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val))) ∧
             (∀ p, inBoard b1 p →
               let k := c.recv_buffer.len.val + (p - c.recv.next.val)
               ringByteAt lwB c'.recv_buffer k =
                 if inBoard b0 p then ringByteAt lwB c.recv_buffer k
                 else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val)) := by
        intro base r1 added hbase hcold marker hinv_r1 hcap_r1 hidx_r1 hsub_r1 hback_r1
        have hbuf : base.recv_buffer = c1.recv_buffer := by rw [hbase]
        have hsub_window (p : Nat) (hp : inBoard (boardOf (lwE.view r1.rows) r1.len) p) :
            inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∨
              (position.val ≤ p ∧ p < position.val + min text.val (c.recv.edge.val - position.val) ∧
              (c.recv.next.val ≤ c.recv_cold.early_fin.val → p < c.recv_cold.early_fin.val)) :=
          (hsub_r1 p hp).imp_right (fun h => ⟨h.1, by omega, fun hk => by have := countFin hk; omega⟩)
        have hbytes_r1 : ∀ p, inBoard (boardOf (lwE.view r1.rows) r1.len) p →
            let k := c.recv_buffer.len.val + (p - c.recv.next.val)
            ringByteAt lwB c1.recv_buffer k =
              if inBoard (boardOf (lwE.view c.early.rows) c.early.len) p
              then ringByteAt lwB c.recv_buffer k
              else UInt8.ofNat (bytes.val.getD (at_.val + (p - position.val)) 0#u8).val := by
          intro p hp
          have hp_w := hinv_r1.within
          rcases hp with ⟨run0, hrun0, h1, h2⟩
          have hb_r := hp_w run0 hrun0
          have hk_lt : p - c.recv.next.val < (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val := by omega
          have hby := hbytes1 (p - c.recv.next.val) hk_lt
          dsimp only at hby
          have hp_eq : c.recv.next.val + (p - c.recv.next.val) = p := by omega
          rw [hp_eq] at hby
          dsimp only
          rw [hby]
          by_cases hin0 : inBoard (boardOf (lwE.view c.early.rows) c.early.len) p
          · have hf0 : ¬ (position.val ≤ p ∧ p < position.val + s.length ∧
                ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) :=
              fun h => h.2.2 hin0
            rw [ite_eq_left_of_eq_true _ _ (eq_true hin0), ite_eq_right_of_eq_false _ _ (eq_false hf0)]
          · rcases hsub_r1 p ⟨run0, hrun0, h1, h2⟩ with h0 | ⟨hp1, hp2⟩
            · exact absurd h0 hin0
            · have hcond : position.val ≤ p ∧ p < position.val + s.length ∧
                  ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) p :=
                ⟨hp1, by omega, hin0⟩
              rw [ite_eq_right_of_eq_false _ _ (eq_false hin0), ite_eq_left_of_eq_true _ _ (eq_true hcond)]
              rw [hs_get (p - position.val) (by omega)]
        cases added with
        | none =>
          refine ⟨{ base with early := r1 }, rfl, ?_, marker, hback_r1, ?_, ?_, ?_, ?_, ?_,
            hinv_r1, hcap_r1, hsub_window, ?_⟩
          · rw [hbase, hcold, hc1eq]
          · rw [hbuf]; exact hwf1
          · rw [hbuf]; exact hcap1
          · rw [hbuf]; exact hst1
          · rw [hbuf]; exact hlen1
          · rw [hbuf]; exact hrb1
          · intro p hp
            change ringByteAt lwB base.recv_buffer _ = _
            rw [hbuf]
            exact hbytes_r1 p hp
        | some idx =>
          have hidx_len : idx.val < (lwE.view r1.rows).length := Nat.lt_of_lt_of_le (hidx_r1 idx rfl) hinv_r1.len_le
          obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r1.rows) idx hidx_len)
          set c2 := { base with
            early := r1
            incarnation.recv_cold := { base.recv_cold with early_last := idx } }
          obtain ⟨c3, hc3, hc3eq⟩ := arrive_record_sack_recent_spec bR bM eR eM c2 run.start run.«end»
          obtain ⟨c', hc', hc'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM c3
          dsimp only [c2] at hc3
          simp only [lwE.as_ref, hrun, hc3, hc', bind_ok]
          refine ⟨c', rfl, by
              rw [hc'eq, hc3eq]
              dsimp only [c2]
              rw [hbase, hcold, hc1eq],
            by rw [hc'eq, hc3eq]; exact marker, by rw [hc'eq, hc3eq]; exact hback_r1,
            by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hwf1, by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hcap1,
            by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hst1, by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hlen1,
            by rw [hc'eq, hc3eq]; dsimp only [c2]; rw [hbuf]; exact hrb1, by rw [hc'eq, hc3eq]; exact hinv_r1,
            by rw [hc'eq, hc3eq]; exact hcap_r1, ?_, ?_⟩
          · intro p hp; rw [hc'eq, hc3eq] at hp; exact hsub_window p hp
          · intro p hp; rw [hc'eq, hc3eq] at hp ⊢; dsimp only [c2]; rw [hbuf]; exact hbytes_r1 p hp
      simp only [hi4, Slice.index_SliceIndexRangeUsizeSliceInst, hs, hc1, hi2, hadd',
        bind_ok, uncurry_apply_pair]
      cases o' with
      | some idx =>
        simp only [bind_ok, uncurry_apply_pair]
        refine hfin_evict c1 r' (some idx) rfl (by cases c1; rfl)
          (Or.inl (by rw [hc1eq])) hinv_r (by rw [hcap_r, hc1_early]) hidx_r ?_ ?_
        · intro p hp
          have hm := (hsome idx rfl p).mp hp
          rw [hc1_early, hi2v] at hm
          exact hm.imp_right (fun h => ⟨h.1, by omega⟩)
        · intro held hm _ _ p h1 h2
          exact (hsome idx rfl p).mpr (Or.inl (by rw [hc1_early]; exact ⟨held, hm, h1, h2⟩))
      | none =>
        have hr_pos : 0 < r'.len.val := by rw [hnone_len rfl, hc1_early]; exact hlen_pos
        obtain ⟨i4_sub, removed, ev, hi4_v, hremoved, hev, hev_eq⟩ :=
          evict_highest_kept_fin_spec (bR := bR) (bM := bM) lwE
            { c1 with early := r' } hr_pos hinv_r.len_le
        have hev_early : ev.early = { r' with len := i4_sub } := by rw [hev_eq]
        have hev_frame : ev = { c1 with early := ev.early, incarnation.recv_cold := ev.recv_cold } := by
          rw [hev_eq]
        have hev_cold :
            ev.recv_cold = { c1.recv_cold with early_fin := ev.recv_cold.early_fin } := by
          rw [hev_eq]
          split <;> cases c1.recv_cold <;> rfl
        have evictedMarker : ev.recv_cold.early_fin = c.recv_cold.early_fin ∨
            ev.recv_cold.early_fin = seq.FAR := by
          rw [hev_eq]
          split
          · exact Or.inr rfl
          · left
            change c1.recv_cold.early_fin = _
            rw [hc1eq]
        change i4_sub.val + 1 = r'.len.val at hi4_v
        have hinv_drop : RunsInv lwE { r' with len := i4_sub } lo hi :=
          runsInv_drop_len lwE r' i4_sub lo hi hinv_r (by omega)
        have hsub_drop : ∀ p, inBoard (boardOf (lwE.view r'.rows) i4_sub) p →
            inBoard (boardOf (lwE.view c.early.rows) c.early.len) p := by
          rintro p ⟨run0, hrun0, h1, h2⟩
          rw [← hc1_early, ← hnone rfl]
          refine ⟨run0, ?_, h1, h2⟩
          simp only [boardOf, List.mem_map] at hrun0 ⊢
          rcases hrun0 with ⟨x, hx, rfl⟩
          refine ⟨x, ?_, rfl⟩
          rw [List.mem_iff_getElem] at hx ⊢
          rcases hx with ⟨j, hj, rfl⟩
          simp only [List.length_take] at hj
          refine ⟨j, by simp only [List.length_take]; omega, ?_⟩
          simp only [List.getElem_take]
        -- The FIN's backing run is not the evicted one while the FIN stays kept.
        have hback_drop : ∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
            held.2 = c.recv_cold.early_fin.val → ev.recv_cold.early_fin ≠ seq.FAR →
            held ∈ boardOf (lwE.view r'.rows) i4_sub := by
          intro held hm hend hne
          rw [← hc1_early, ← hnone rfl] at hm
          simp only [boardOf, List.mem_map] at hm ⊢
          obtain ⟨x, hx, rfl⟩ := hm
          refine ⟨x, ?_, rfl⟩
          rw [List.mem_iff_getElem] at hx ⊢
          obtain ⟨j, hj, rfl⟩ := hx
          simp only [List.length_take] at hj
          by_cases hjl : j = i4_sub.val
          · exfalso
            apply hne
            obtain ⟨rem, hrem, hremv⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r'.rows) i4_sub
              (by have := hinv_r.len_le; omega))
            rw [hremoved] at hrem
            obtain rfl := ok_inj hrem
            have hfe : removed.«end» = c1.recv_cold.early_fin := by
              apply UScalar.eq_of_val_eq
              rw [hremv]
              simp only [List.getElem_take] at hend
              have hc1fin : c1.recv_cold.early_fin = c.recv_cold.early_fin := by rw [hc1eq]
              rw [hc1fin, ← hend]
              simp only [hjl]
            rw [hev_eq]
            simp only [hfe, ↓reduceIte]
          · exact ⟨j, by simp only [List.length_take]; omega, by simp only [List.getElem_take]⟩
        obtain ⟨added1, r2, hadd2, hinv_r2, hcap_r2, hnone2, hsome2⟩ :=
          runs_add_at_mem_spec lwE { r' with len := i4_sub } position i2 lo hi hinv_drop
            hlo (by omega)
        obtain ⟨added1', r2', hadd2', -, -, hidx_r2, -⟩ :=
          runs_add_at_idx_spec lwE { r' with len := i4_sub } position i2 lo hi hinv_drop
            hlo (by omega)
        rw [hadd2'] at hadd2; obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hadd2)
        simp only [hev, hev_early, hadd2', bind_ok, uncurry_apply_pair]
        cases added1' with
        | none =>
          exact hfin_evict ev r2' none hev_frame hev_cold evictedMarker hinv_r2
            (by rw [hcap_r2]; show (lwE.view r'.rows).length = _; rw [hcap_r, hc1_early]) hidx_r2
            (fun p hp => Or.inl (hsub_drop p (by rwa [hnone2 rfl] at hp)))
            (fun held hm hend hne p h1 h2 => by
              rw [hnone2 rfl]; exact ⟨held, hback_drop held hm hend hne, h1, h2⟩)
        | some idx =>
          refine hfin_evict ev r2' (some idx) hev_frame hev_cold evictedMarker hinv_r2
            (by rw [hcap_r2]; show (lwE.view r'.rows).length = _; rw [hcap_r, hc1_early]) hidx_r2 ?_
            (fun held hm hend hne p h1 h2 => (hsome2 idx rfl p).mpr
              (Or.inl ⟨held, hback_drop held hm hend hne, h1, h2⟩))
          intro p hp
          rcases (hsome2 idx rfl p).mp hp with hd | ⟨hp1, hp2⟩
          · exact Or.inl (hsub_drop p hd)
          · exact Or.inr ⟨hp1, by omega⟩

theorem arrive_join_early_held_bytes_spec {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    (c : conn.Conn B E) (lo hi : Nat)
    (hwf_buf : RingWf lwB c.recv_buffer)
    (hinv_early : RunsInv lwE c.early lo hi)
    (hnext_le : c.recv.next.val ≤ hi)
    (hhi_room : hi - c.recv.next.val ≤ (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val) :
    ∃ c', arrive.Conn.join_early_held bR bM eR eM c =
        (if c'.recv.next = c.recv_cold.early_fin ∧ c'.recv.next < c.recv.edge
          then arrive.Conn.arrive_fin bR bM eR eM c' else ok c') ∧
      c' = { c with
        incarnation.ack_owed := true, incarnation.cold_mask := c'.cold_mask,
        incarnation.recv.next := c'.recv.next, recv_buffer := c'.recv_buffer, early := c'.early } ∧
      RingWf lwB c'.recv_buffer ∧
      c'.recv_buffer.storage = c.recv_buffer.storage ∧
      c'.recv_buffer.start = c.recv_buffer.start ∧
      RunsInv lwE c'.early c'.recv.next.val hi ∧
      (lwE.view c'.early.rows).length = (lwE.view c.early.rows).length ∧
      c.recv.next.val ≤ c'.recv.next.val ∧ c'.recv.next.val ≤ hi ∧
      c'.recv_buffer.len.val = c.recv_buffer.len.val + (c'.recv.next.val - c.recv.next.val) ∧
      (∀ k, ringByteAt lwB c'.recv_buffer k = ringByteAt lwB c.recv_buffer k) ∧
      (∀ p, c.recv.next.val ≤ p → p < c'.recv.next.val →
        inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) ∧
      (¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c'.recv.next.val) ∧
      (∀ p, inBoard (boardOf (lwE.view c'.early.rows) c'.early.len) p ↔
        (inBoard (boardOf (lwE.view c.early.rows) c.early.len) p ∧ c'.recv.next.val ≤ p)) := by
  unfold arrive.Conn.join_early_held
  obtain ⟨end_, r, hreach, hcap_r, hle_next, hle_hi, hinv_r, hcov, hnot_end, hmem_r⟩ :=
    assemble_runs_reached_mem_spec lwE c.early c.recv.next lo hi hinv_early hnext_le
  simp only [hreach, bind_ok, uncurry_apply_pair]
  have hkc := fun (x : conn.Conn B E) {α : Type} (t u : Result α) => join_kept_cond c x end_ (α := α) t u
  by_cases hgt : end_ > c.recv.next
  · have hgtv : c.recv.next.val < end_.val := hgt
    simp only [hgt, ↓reduceIte]
    obtain ⟨diff, hdiff, hdiffv, -⟩ := ok_of_spec (UScalar.sub_spec (x := end_) (y := c.recv.next) (by omega))
    have hcast : (UScalar.cast .Usize diff).val = diff.val := cast_u64_usize diff (by have := hwf_buf.1; omega)
    obtain ⟨r1, hr1, hr1_st, hr1_start, hr1_wf, hr1_len⟩ :=
      ring_extend_spec lwB c.recv_buffer (UScalar.cast .Usize diff) hwf_buf
    set c1 := { c with incarnation.ack_owed := true, incarnation.recv.next := end_, recv_buffer := r1, early := r }
    obtain ⟨c', hc', hc'eq, -⟩ := refresh_cold_mask_spec bR bM eR eM c1
    dsimp only [c1] at hc'
    simp only [hdiff, lift, hr1, hc', bind_ok]
    refine ⟨c', hkc c' _ _ (by rw [hc'eq]) (by rw [hc'eq]) (by rw [hc'eq]), by rw [hc'eq], by rw [hc'eq]; exact hr1_wf, by rw [hc'eq]; exact hr1_st,
      by rw [hc'eq]; exact hr1_start, by rw [hc'eq]; exact hinv_r, by rw [hc'eq]; exact hcap_r,
      by rw [hc'eq]; exact hle_next, by rw [hc'eq]; exact hle_hi,
      by rw [hc'eq]; show r1.len.val = c.recv_buffer.len.val + (end_.val - c.recv.next.val); omega,
      fun k => ringByteAt_of_storage_eq lwB c'.recv_buffer c.recv_buffer k (by rw [hc'eq]; exact hr1_st) (by rw [hc'eq]; exact hr1_start),
      by rw [hc'eq]; exact hcov, by rw [hc'eq]; exact hnot_end, by rw [hc'eq]; exact hmem_r⟩
  · simp only [hgt, ↓reduceIte]
    have heq : end_.val = c.recv.next.val := by have : ¬ c.recv.next.val < end_.val := hgt; omega
    have hinv_r' : RunsInv lwE r c.recv.next.val hi := by rw [← heq]; exact hinv_r
    have heq' : c.recv.next = end_ := UScalar.eq_of_val_eq heq.symm
    exact ⟨{ c with incarnation.ack_owed := true, early := r },
      by rw [bind_ok]; exact hkc _ _ _ rfl rfl heq', rfl,
      hwf_buf, rfl, rfl, hinv_r', hcap_r, Nat.le_refl _, hnext_le, by simp, fun _ => rfl,
      fun p h1 h2 => by
        change p < c.recv.next.val at h2
        exact (Nat.not_lt_of_ge h1 h2).elim,
      by rw [← heq]; exact hnot_end, by intro p; rw [← heq]; exact hmem_r p⟩

theorem arrive_note_urgent_exact_spec {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (seg : arrive.Seg) (base : U64)
    (hcap : c.recv_buffer.len.val ≤ Usize.max / 2) (hbase : base.val < 2 ^ 62) :
    let held : Nat := c.recv_buffer.len.val + (if c.recv.fin then 1 else 0)
    let cons : Nat := c.recv.next.val - held
    let up : Nat := TcpLayerAcceptable.lifted base.val ((seg.seq.val + seg.urgent.val) % 4294967296)
    let newUrg : Nat := max c.recv.urgent.val up
    let notify : Bool := decide (cons < up) && ((!c.recv_cold.urgent_signaled) || decide (c.recv.urgent.val < up))
    ∃ c', arrive.Conn.note_urgent bR bM eR eM c seg base = ok c' ∧
      c' = { c with
        incarnation.recv.urgent := c'.recv.urgent
        reports := c'.reports, incarnation.recv_cold := c'.recv_cold, incarnation.cold_mask := c'.cold_mask } ∧
      c'.recv_cold.consumed.val = cons ∧
      c'.recv.urgent.val = newUrg ∧
      c'.recv_cold.urgent_signaled = (notify || c.recv_cold.urgent_signaled) ∧
      (notify = true →
        c'.reports = { c.reports with urgent := true, urgent_remaining := c'.reports.urgent_remaining, pending := true } ∧
        c'.reports.urgent_remaining.val = newUrg - cons) ∧
      (notify = false → c'.reports = c.reports) := by
  intro held cons up newUrg notify
  unfold arrive.Conn.note_urgent
  simp only [lift, bind_ok]
  have hb_len : (UScalar.cast .U64 c.recv_buffer.len).val = c.recv_buffer.len.val := cast_usize_u64 _
  have hb_fin : (UScalar.cast_fromBool .U64 c.recv.fin).val = if c.recv.fin then 1 else 0 := by
    cases c.recv.fin <;> rfl
  have h64 : UScalar.max .U64 = 2 ^ 64 - 1 := by
    simp only [u64_max_eq, U64.max_def, U64.numBits, UScalarTy.numBits]
  have husize_le : Usize.max ≤ 2 ^ 64 - 1 := by
    have h := usize_max_le_u64_max; simp only [U64.max_def, U64.numBits, UScalarTy.numBits] at h; exact h
  obtain ⟨h_u64, hh_u64, hh_v⟩ := ok_of_spec
    (UScalar.add_spec (x := UScalar.cast .U64 c.recv_buffer.len)
      (y := UScalar.cast_fromBool .U64 c.recv.fin)
      (by rw [h64, hb_len, hb_fin]; cases h : c.recv.fin <;> simp only [h, Bool.false_eq_true, ↓reduceIte] <;> omega))
  have hh_eq : h_u64.val = held := by rw [hh_v, hb_len, hb_fin]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (sub0_spec c.recv.next h_u64)
  have hi2_eq : i2.val = cons := by rw [hi2v, hh_eq]
  set i4 := core.num.U32.wrapping_add seg.seq (UScalar.cast .U32 seg.urgent)
  have hi4v : i4.val = (seg.seq.val + seg.urgent.val) % 4294967296 := by
    have hu16 : (UScalar.cast .U32 seg.urgent).val = seg.urgent.val := by
      rw [UScalar.cast_val_eq]
      have hlt : seg.urgent.val < 2 ^ 32 := Nat.lt_trans seg.urgent.bv.isLt (by decide)
      exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hlt)
    simp only [i4, core.num.U32.wrapping_add, UScalar.wrapping_add, UScalar.val, BitVec.toNat_add, hu16]; rfl
  obtain ⟨up_u, hup, hupv⟩ := ok_of_spec (lift_seq_spec base i4 hbase)
  have hup_eq : up_u.val = up := by rw [hupv, hi4v]
  rw [hh_u64, bind_ok, hi2, bind_ok, hup, bind_ok]
  let i5 : U64 := if up_u > c.recv.urgent then up_u else c.recv.urgent
  have hi5_eq : (if up_u > c.recv.urgent then ok up_u else ok c.recv.urgent) = ok i5 := by
    by_cases h : up_u > c.recv.urgent <;> simp [i5, h]
  have hi5_val : i5.val = newUrg := by
    dsimp only [i5, newUrg]; by_cases h : up_u > c.recv.urgent
    · have : c.recv.urgent.val < up_u.val := h; simp only [h, ↓reduceIte]; omega
    · have : ¬ c.recv.urgent.val < up_u.val := h; simp only [h, ↓reduceIte]; omega
  rw [hi5_eq, bind_ok]
  by_cases hgt : up_u > i2
  · have hgtv : cons < up := by have : i2.val < up_u.val := hgt; omega
    simp only [hgt, ↓reduceIte]
    by_cases hnot : (decide (¬ c.recv_cold.urgent_signaled = true) || decide (up_u > c.recv.urgent)) = true
    · have hnot_eq : notify = true := by
        simp only [notify, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true']
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hnot
        refine ⟨hgtv, ?_⟩
        rcases hnot with hn | hlt
        · left; cases hs : c.recv_cold.urgent_signaled <;> simp [hs] at hn ⊢
        · right; have : c.recv.urgent.val < up_u.val := hlt; omega
      simp only [hnot, ↓reduceIte]
      obtain ⟨i6, hi6, hi6v, -⟩ := ok_of_spec (UScalar.sub_spec (x := i5) (y := i2) (by omega))
      rw [hi6, bind_ok]
      obtain ⟨c', hc', hceq, -⟩ := refresh_cold_mask_spec bR bM eR eM
        { c with
          incarnation.recv.urgent := i5
          reports := { c.reports with urgent := true, urgent_remaining := i6, pending := true }
          incarnation.recv_cold := { c.recv_cold with consumed := i2, urgent_signaled := true } }
      refine ⟨c', hc', by rw [hceq], by rw [hceq]; exact hi2_eq, by rw [hceq]; exact hi5_val,
        by rw [hceq, hnot_eq]; rfl,
        fun _ => ⟨by rw [hceq], by rw [hceq]; dsimp only; omega⟩,
        fun hf => by rw [hnot_eq] at hf; cases hf⟩
    · have hnot_eq : notify = false := by
        simp only [notify, hgtv, decide_true, Bool.true_and]
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hnot
        have hs : c.recv_cold.urgent_signaled = true := by
          cases h : c.recv_cold.urgent_signaled <;> simp [h] at hnot ⊢
        have hle : ¬ (c.recv.urgent.val < up) := fun hlt => hnot.2 (by show c.recv.urgent.val < up_u.val; omega)
        simp [hs, hle]
      simp only [hnot, Bool.false_eq_true, ↓reduceIte]
      exact ⟨_, rfl, rfl, hi2_eq, hi5_val, by rw [hnot_eq]; simp,
        (fun ht => by rw [hnot_eq] at ht; cases ht), fun _ => rfl⟩
  · have hnot_eq : notify = false := by
      have hle : ¬ (cons < up) := by have : ¬ i2.val < up_u.val := hgt; omega
      simp [notify, hle]
    simp only [hgt, ↓reduceIte]
    exact ⟨_, rfl, rfl, hi2_eq, hi5_val, by rw [hnot_eq]; simp,
      (fun ht => by rw [hnot_eq] at ht; cases ht), fun _ => rfl⟩

#print axioms mem_boardSeqs_exists
#print axioms mem_boardSeqs_iff
#print axioms assemble_runs_reached_mem_spec
#print axioms runs_add_at_mem_spec
#print axioms ringByteAt_write_at_spec
#print axioms arrive_write_uncovered_bytes_spec
#print axioms arrive_hold_early_bytes_spec
#print axioms arrive_join_early_held_bytes_spec
#print axioms arrive_note_urgent_exact_spec

#print axioms remove_shift_spec
#print axioms reached_loop_mem_spec
#print axioms insert_mem_spec
#print axioms first_from_mem_spec
#print axioms merge_from_mem_spec

end TcpLayerTopDataRunsMem

#print axioms TcpLayerTopDataRunsMem.run_end_not_inBoard
#print axioms TcpLayerTopDataRunsMem.assemble_runs_reaches_stored_fin
