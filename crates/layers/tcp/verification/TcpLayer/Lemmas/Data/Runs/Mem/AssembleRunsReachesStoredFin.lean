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
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.Reached
import TcpLayer.Effect.Assemble.RunsReached
import TcpLayer.Effect.Assemble.Insert
import TcpLayer.Effect.Assemble.FirstFrom

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRunsMem

open TcpLayerAcceptable (ok_of_spec sub0_spec lift_seq_spec)
open TcpLayerSackInv (boardOf RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-! # Exact board-membership (`inBoard`) and ring-storage byte specs for Phase 2 RX assembly

Extends `TcpLayerTopDataArriveCore` / `TcpLayerTopDataArriveText` / `TcpLayerTopDataRuns` with:
* `inBoard` / `boardSeqs` membership equivalences over `RunsInv` tables
* `assemble_runs_reached_mem_spec`: exact `inBoard` characterization of `assemble.Runs.reached`
* `runs_add_at_mem_spec`: exact `inBoard` characterization of `assemble.Runs.add_at`
* `ringByteAt` pointwise preservation lemmas for `ring.Ring.{write, write_at, extend}`
* `arrive_write_uncovered_bytes_spec`, `arrive_hold_early_bytes_spec`,
  `arrive_join_early_held_bytes_spec`, `arrive_note_urgent_exact_spec`
-/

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

theorem apart_head_start {head run : Nat × Nat} {rest : Board}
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

theorem run_start_preceded_by_gap {b : Board} {run : Nat × Nat} {q : Nat}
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

/-! ## Exact `assemble.remove` and `assemble.Runs.reached` membership -/

theorem remove_shift_spec (rows : Slice assemble.Run) (len i count : Usize)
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
  by_cases h0 : count = 0#usize
  · have hcv : count.val = 0 := by rw [h0]; rfl
    refine ⟨len, rows, (TcpEffect.remove_effect rows len i count (len, rows)).mpr (.zero h0),
      by omega, rfl, fun _ _ _ _ => rfl, fun j _ _ hl' hl => ?_⟩
    simp only [hcv, Nat.add_zero]
  · have hpos : 0 < count.val := by
      have h0v : (0#usize).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (k : Usize),
        rs.val.length = rows.val.length → i.val ≤ k.val → k.val + count.val ≤ len.val →
        len.val - (k.val + count.val) ≤ fuel →
        ∃ rs', TcpEffect.RemoveShiftRun len count rs k rs' ∧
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
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        have hge : ¬ (idx < len) := fun hlt => by have : idx.val < len.val := hlt; omega
        exact ⟨rs, .done (.mk hidx hge), rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
      | succ fuel ih =>
        intro rs k hrs hik hk hfuel
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        by_cases hlt : idx < len
        · have hltv : idx.val < len.val := hlt
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rs idx (by show idx.val < rs.val.length; omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs k r (by show k.val < rs.val.length; omega))
          have hsl : s.val.length = rs.val.length := by
            rw [hsv, Slice.set_val_eq, List.length_set]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          obtain ⟨rs', hlp, hlen', hlow, hhigh⟩ := ih s k1 (hsl.trans hrs) (by omega) (by omega) (by omega)
          refine ⟨rs', .step (.mk hidx hlt hr hs hk1) hlp, hlen'.trans hsl, ?_, ?_⟩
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
        · have hge : ¬ idx.val < len.val := hlt
          exact ⟨rs, .done (.mk hidx hlt), rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
    obtain ⟨rows1, hlp, hlen1, hlow, hhigh⟩ :=
      hloop (len.val - (i.val + count.val)) rows i rfl (Nat.le_refl _) hbound (Nat.le_refl _)
    obtain ⟨left, hleft, hleftv, -⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := count) (by omega))
    exact ⟨left, rows1,
      (TcpEffect.remove_effect rows len i count (left, rows1)).mpr (.shifted h0 hlp hleft),
      hleftv, hlen1, hlow, fun j hj1 hj2 hl' hl => hhigh j hj1 (by omega) hl' hl⟩

private theorem reached_loop_mem_spec (rows : Slice assemble.Run) (len : Usize) (lo hi : Nat)
    (hok : SliceRunsOk rows.val len.val lo hi) (next : U64) :
    ∀ (fuel : Nat) (cur : U64) (gone : Usize),
      gone.val ≤ len.val → len.val - gone.val ≤ fuel →
      next.val ≤ cur.val → cur.val ≤ hi →
      (∀ p, next.val ≤ p → p < cur.val → inBoard (boardOf rows len) p) →
      (∀ j, j < gone.val → ∀ (hl : j < rows.val.length), (rows.val[j]'hl).«end».val ≤ cur.val) →
      ∃ cur' gone', TcpEffect.ReachedLoopRun rows len (cur, gone) (cur', gone') ∧
        cur.val ≤ cur'.val ∧ cur'.val ≤ hi ∧ gone'.val ≤ len.val ∧
        (∀ p, next.val ≤ p → p < cur'.val → inBoard (boardOf rows len) p) ∧
        (∀ j, j < gone'.val → ∀ (hl : j < rows.val.length), (rows.val[j]'hl).«end».val ≤ cur'.val) ∧
        (∀ j, gone'.val ≤ j → j < len.val → ∀ (hl : j < rows.val.length), cur'.val < (rows.val[j]'hl).start.val) := by
  have hcap : rows.val.length ≤ Usize.max := Slice.length_ineq rows
  intro fuel
  induction fuel with
  | zero =>
    intro cur gone hle hfuel _ hcur hcov hdrop
    have hge : ¬ (gone < len) := fun hlt => by have : gone.val < len.val := hlt; omega
    exact ⟨cur, gone, .done (.past hge), Nat.le_refl _, hcur, hle, hcov, hdrop,
      fun _ _ _ _ => by omega⟩
  | succ fuel ih =>
    intro cur gone hle hfuel hnc hcur hcov hdrop
    by_cases hlt : gone < len
    · have hltv : gone.val < len.val := hlt
      have hgl : gone.val < rows.val.length := by have := hok.le_len; omega
      obtain ⟨run, hrun, hrunv⟩ := ok_of_spec (Slice.index_usize_spec rows gone hgl)
      have hr_eq : rows.val[gone.val]'hgl = run := by simpa using hrunv.symm
      by_cases hgt : run.start > cur
      · have hgtv : cur.val < run.start.val := hgt
        refine ⟨cur, gone, .done (.gap hlt hrun hgt), Nat.le_refl _, hcur, hle, hcov, hdrop,
          fun j hj1 hj2 hl => ?_⟩
        have hm := sliceRunsOk_start_mono hok hj1 hj2
        rw [hr_eq] at hm; omega
      · have hle_st : run.start.val ≤ cur.val := by have : ¬ cur.val < run.start.val := hgt; omega
        let cur1 : U64 := if run.«end» > cur then run.«end» else cur
        have hbd := hok.bounds gone.val hltv
        rw [hr_eq] at hbd
        have hcur1_val : cur1.val = max cur.val run.«end».val := by
          dsimp only [cur1]; by_cases h : run.«end» > cur
          · have : cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
          · have : ¬ cur.val < run.«end».val := h; simp only [h, ↓reduceIte]; omega
        have h1v : (1#usize).val = 1 := rfl
        obtain ⟨gone1, hgone1, hgone1v⟩ := ok_of_spec
          (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; have := hok.le_len; omega))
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
        exact ⟨cur', gone', .step (.mk hlt hrun hgt hgone1) hlp,
          by omega, hle', hg', hcov', hdrop', hall'⟩
    · have hge : ¬ gone.val < len.val := hlt
      exact ⟨cur, gone, .done (.past hlt), Nat.le_refl _, hcur, hle, hcov, hdrop,
        fun _ _ _ _ => by omega⟩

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
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  set s := lw.view r.rows with hs_def
  have hok : SliceRunsOk s.val r.len.val lo hi := runsInv_to_sliceRunsOk hinv
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨cur, gone, hlp, hge_next, hle_hi, hgone_le, hcov, hdrop, hall⟩ :=
    reached_loop_mem_spec s r.len lo hi hok next r.len.val next 0#usize
      (Nat.zero_le _) (by omega) (Nat.le_refl _) hnext_le
      (fun _ hp1 hp2 => by omega) (fun _ hj _ => by omega)
  obtain ⟨left, rows1, hrem, hleftv, hlen1, -, hshift⟩ :=
    remove_shift_spec s r.len 0#usize gone hok.le_len (by omega)
  have hreach : assemble.reached s r.len next = ok ((cur, left), rows1) :=
    (TcpEffect.reached_effect s r.len next ((cur, left), rows1)).mpr (.mk hlp hrem)
  have hruns_reach : assemble.Runs.reached eR eM r next =
      ok (cur, { r with rows := back rows1, len := left }) :=
    (TcpEffect.runs_reached_effect eR eM r next
      (cur, { r with rows := back rows1, len := left })).mpr (.mk hmut hreach)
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
  refine ⟨cur, { r with rows := back rows1, len := left }, hruns_reach, by rw [hv]; exact hlen1,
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
  have hcapv : (Slice.len rows).val = rows.val.length := Slice.len_val _
  by_cases hfull : len >= Slice.len rows
  · exact ⟨none, len, rows,
      (TcpEffect.insert_effect rows len i start stop ((none, len), rows)).mpr (.full hfull),
      rfl, fun _ => ⟨rfl, rfl, by have : (Slice.len rows).val ≤ len.val := hfull; omega⟩,
      fun _ h => by cases h⟩
  · have hlt : len.val < rows.val.length := by have : ¬ (Slice.len rows).val ≤ len.val := hfull; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (j : Usize),
        rs.val.length = rows.val.length → i.val ≤ j.val → j.val ≤ len.val → j.val - i.val ≤ fuel →
        (∀ k, k < j.val → ∀ (hl1 : k < rs.val.length) (hl2 : k < rows.val.length), rs.val[k]'hl1 = rows.val[k]'hl2) →
        (∀ k, j.val < k → k ≤ len.val → ∀ (hl1 : k < rs.val.length) (hl2 : k - 1 < rows.val.length),
          rs.val[k]'hl1 = rows.val[k - 1]'hl2) →
        ∃ rs', TcpEffect.InsertShiftRun i rs j rs' ∧
          rs'.val.length = rows.val.length ∧
          (∀ k, k < i.val → ∀ (hl1 : k < rs'.val.length) (hl2 : k < rows.val.length), rs'.val[k]'hl1 = rows.val[k]'hl2) ∧
          (∀ k, i.val < k → k ≤ len.val → ∀ (hl1 : k < rs'.val.length) (hl2 : k - 1 < rows.val.length),
            rs'.val[k]'hl1 = rows.val[k - 1]'hl2) := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs j hrs hij _ hfuel hlow hhigh
        have hle : ¬ (j > i) := fun hgt => by have : i.val < j.val := hgt; omega
        have hj_eq : j.val = i.val := by omega
        exact ⟨rs, .done (.mk hle), hrs, fun k hk => hlow k (by omega), fun k hk1 hk2 => hhigh k (by omega) hk2⟩
      | succ fuel ih =>
        intro rs j hrs hij hj hfuel hlow hhigh
        by_cases hgt : j > i
        · have hgtv : i.val < j.val := hgt
          obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rs j1 (by show j1.val < rs.val.length; omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs j r (by show j.val < rs.val.length; omega))
          have hsl : s.val.length = rows.val.length := by
            rw [hsv, Slice.set_val_eq, List.length_set]; exact hrs
          have hs_low : ∀ k, k < j1.val → ∀ (hl1 : k < s.val.length) (hl2 : k < rows.val.length),
              s.val[k]'hl1 = rows.val[k]'hl2 := by
            intro k hk hl1 hl2
            simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : j.val ≠ k)]
            exact hlow k (by omega) (by omega) hl2
          have hs_high : ∀ k, j1.val < k → k ≤ len.val →
              ∀ (hl1 : k < s.val.length) (hl2 : k - 1 < rows.val.length),
              s.val[k]'hl1 = rows.val[k - 1]'hl2 := by
            intro k hk1 hk2 hl1 hl2
            by_cases hkj : k = j.val
            · subst hkj
              simp only [hsv, Slice.set_val_eq, List.getElem_set_self, hrv]
              have hget := hlow j1.val (by omega) (by omega) (by omega)
              simpa [hj1v] using hget
            · simp only [hsv, Slice.set_val_eq, List.getElem_set_ne (by omega : j.val ≠ k)]
              exact hhigh k (by omega) hk2 (by omega) hl2
          obtain ⟨rs', hlp, hlen', hlow', hhigh'⟩ :=
            ih s j1 hsl (by omega) (by omega) (by omega) hs_low hs_high
          exact ⟨rs', .step (.mk hgt hj1 hr hs) hlp, hlen', hlow', hhigh'⟩
        · have hj_eq : j.val = i.val := by have : ¬ i.val < j.val := hgt; omega
          exact ⟨rs, .done (.mk hgt), hrs, fun k hk => hlow k (by omega), fun k hk1 hk2 => hhigh k (by omega) hk2⟩
    obtain ⟨rows1, hlp, hlen1, hlow, hhigh⟩ :=
      hloop (len.val - i.val) rows len rfl hi (Nat.le_refl _) (Nat.le_refl _)
        (fun _ _ _ _ => rfl) (fun _ h1 h2 _ _ => by omega)
    obtain ⟨rows2, hupd, hupd_eq⟩ := ok_of_spec
      (Slice.update_spec rows1 i { start := start, «end» := stop } (by show i.val < rows1.val.length; omega))
    have hlen2 : rows2.val.length = rows.val.length := by
      rw [hupd_eq, Slice.set_val_eq, List.length_set]; exact hlen1
    obtain ⟨len1, hlen1_op, hlen1v⟩ := ok_of_spec
      (UScalar.add_spec (x := len) (y := 1#usize) (by rw [usize_max_eq]; omega))
    refine ⟨some i, len1, rows2,
      (TcpEffect.insert_effect rows len i start stop ((some i, len1), rows2)).mpr
        (.placed hfull hlp hupd hlen1_op),
      hlen2, (fun h => by cases h), fun idx hidx => ?_⟩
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
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (k : Usize),
      k.val ≤ len.val → len.val - k.val ≤ fuel →
      (∀ m, m < k.val → ∀ (hl : m < rows.val.length), (rows.val[m]'hl).«end».val < at_.val) →
      ∃ i, Loop.LoopFirst len (TcpEffect.FirstFromSkip rows at_)
          (TcpEffect.FirstFromHit rows at_) len k i ∧ i.val ≤ len.val ∧
        (∀ m, m < i.val → ∀ (hl : m < rows.val.length), (rows.val[m]'hl).«end».val < at_.val) ∧
        (∀ (hi : i.val < len.val) (hl : i.val < rows.val.length), at_.val ≤ (rows.val[i.val]'hl).«end».val) := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel hprev
      exact ⟨len, .none (fun j hj1 hj2 => by omega), Nat.le_refl _,
        fun m hm => hprev m (by omega), fun hi => by omega⟩
    | succ fuel ih =>
      intro k hk hfuel hprev
      by_cases hlt : k.val < len.val
      · have hkl : k.val < rows.val.length := by omega
        obtain ⟨r, hr, hrv⟩ := ok_of_spec (Slice.index_usize_spec rows k hkl)
        have hreq : rows.val[k.val]'hkl = r := by simpa using hrv.symm
        by_cases hge : r.«end» >= at_
        · have hgev : at_.val ≤ r.«end».val := hge
          exact ⟨k, .hit (Nat.le_refl _) hlt (fun j hj1 hj2 => by omega) (.mk hr hge),
            hk, hprev, fun _ _ => by rw [hreq]; exact hgev⟩
        · have hlt_e : r.«end».val < at_.val := by have : ¬ at_.val ≤ r.«end».val := hge; omega
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          obtain ⟨i, hi_run, hi_le, hlow, hhit⟩ := ih k1 (by omega) (by omega) fun m hm hl => by
            by_cases hmk : m < k.val
            · exact hprev m hmk hl
            · have hmeq : m = k.val := by omega
              subst hmeq; rw [hreq]; exact hlt_e
          refine ⟨i, ?_, hi_le, hlow, hhit⟩
          cases hi_run with
          | hit _ h2 hb hh =>
            refine .hit (by omega) h2 (fun j hj1 hj2 => ?_) hh
            by_cases hj : j.val = k.val
            · rw [UScalar.eq_of_val_eq hj]; exact .mk hr hge
            · exact hb j (by omega) hj2
          | none hall =>
            refine .none (fun j hj1 hj2 => ?_)
            by_cases hj : j.val = k.val
            · rw [UScalar.eq_of_val_eq hj]; exact .mk hr hge
            · exact hall j (by omega) hj2
      · have hk_eq : k.val = len.val := by omega
        exact ⟨len, .none (fun j hj1 hj2 => by omega), Nat.le_refl _,
          fun m hm => hprev m (by omega), fun hi => by omega⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨i, hi_run, hi_le, hlow, hhit⟩ :=
    hloop len.val 0#usize (Nat.zero_le _) (by omega) (fun _ hm _ => by omega)
  exact ⟨i, (TcpEffect.first_from_effect rows len at_ i).mpr hi_run, hi_le, hlow, hhit⟩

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

#print axioms mem_boardSeqs_exists
#print axioms mem_boardSeqs_iff
#print axioms assemble_runs_reached_mem_spec
#print axioms remove_shift_spec
#print axioms reached_loop_mem_spec
#print axioms insert_mem_spec
#print axioms first_from_mem_spec
end TcpLayerTopDataRunsMem

#print axioms TcpLayerTopDataRunsMem.run_end_not_inBoard
#print axioms TcpLayerTopDataRunsMem.assemble_runs_reaches_stored_fin
