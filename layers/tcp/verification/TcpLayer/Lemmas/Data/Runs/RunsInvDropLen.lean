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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Data.Ring.RingReadAtSpec
import TcpLayer.Lemmas.Data.User.UserSendDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.Insert
import TcpLayer.Effect.Assemble.FirstFrom
import TcpLayer.Effect.Assemble.MergeFrom
import TcpLayer.Effect.Assemble.AddAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing TcpLayerTopDataUser

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopDataRuns

open TcpLayerArrive (ok_inj bind_ok_inv)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (RunsInv SliceRunsOk runsInv_to_sliceRunsOk sliceRunsOk_to_runsInv)

/-! # Totality and `RunsInv` preservation for `assemble.Runs` (`prune_below`, `add_at`, `add`)

Thin forward totality lemmas for `assemble.{remove, insert, first_from, merge_from,
prune_below, add_at}` and `assemble.Runs.{prune_below, add_at, add}`, composed directly
with `TcpLayerSackInv.{runs_prune_below_inv, assemble_add_at_inv, runs_add_inv}` so
callers get both totality (`∃ ..., f = ok ...`) and `RunsInv` preservation in one call.
-/

/-! ## `assemble.remove` totality -/

theorem assemble_remove_total (rows : Slice assemble.Run) (len i count : Usize)
    (hlen : len.val ≤ rows.length)
    (hbound : i.val + count.val ≤ len.val) :
    ∃ left rows', assemble.remove rows len i count = ok (left, rows') ∧
      left.val = len.val - count.val ∧
      rows'.length = rows.length := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  by_cases h0 : count = 0#usize
  · have hcv : count.val = 0 := by rw [h0]; rfl
    exact ⟨len, rows, (TcpEffect.remove_effect rows len i count (len, rows)).mpr (.zero h0),
      by omega, rfl⟩
  · have hc_pos : 0 < count.val := by
      have hz : (0#usize).val = 0 := rfl
      by_contra hc; apply h0; apply UScalar.eq_of_val_eq; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (k : Usize),
        rs.length = rows.length → k.val + count.val ≤ len.val →
        len.val - (k.val + count.val) ≤ fuel →
        ∃ rs', TcpEffect.RemoveShiftRun len count rs k rs' ∧ rs'.length = rs.length := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs k hrs hk hfuel
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        have hge : ¬ (idx < len) := fun hlt => by have : idx.val < len.val := hlt; omega
        exact ⟨rs, .done (.mk hidx hge), rfl⟩
      | succ fuel ih =>
        intro rs k hrs hk hfuel
        obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
          (UScalar.add_spec (x := k) (y := count) (by rw [usize_max_eq]; omega))
        by_cases hlt : idx < len
        · have hltv : idx.val < len.val := hlt
          obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rs idx (by omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs k r (by omega))
          have hsl : s.length = rs.length := by
            rw [hsv]; show (rs.set k r).val.length = rs.val.length; rw [Slice.set_val_eq, List.length_set]
          obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          obtain ⟨rs', hlp, hlen'⟩ := ih s k1 (hsl.trans hrs) (by omega) (by omega)
          exact ⟨rs', .step (.mk hidx hlt hr hs hk1) hlp, hlen'.trans hsl⟩
        · exact ⟨rs, .done (.mk hidx hlt), rfl⟩
    obtain ⟨rows1, hlp, hlen1⟩ := hloop (len.val - (i.val + count.val)) rows i rfl hbound (Nat.le_refl _)
    obtain ⟨left, hleft, hleftv, -⟩ := ok_of_spec (UScalar.sub_spec (x := len) (y := count) (by omega))
    exact ⟨left, rows1,
      (TcpEffect.remove_effect rows len i count (left, rows1)).mpr (.shifted h0 hlp hleft),
      hleftv, hlen1⟩

/-! ## `assemble.insert`, `first_from`, `merge_from`, `add_at`, `Runs.add_at` totality + `RunsInv` -/

private theorem assemble_insert_total (rows : Slice assemble.Run) (len i : Usize)
    (start stop : U64) (hi : i.val ≤ len.val) :
    ∃ at_ left rows', assemble.insert rows len i start stop = ok ((at_, left), rows') ∧
      rows'.length = rows.length ∧
      (∀ idx, at_ = some idx → idx.val < left.val) ∧
      (at_ = none → left = len) := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  have hcapv : (Slice.len rows).val = rows.length := Slice.len_val _
  by_cases hfull : len >= Slice.len rows
  · exact ⟨none, len, rows,
      (TcpEffect.insert_effect rows len i start stop ((none, len), rows)).mpr (.full hfull),
      rfl, (fun _ h => by cases h), (fun _ => rfl)⟩
  · have hlt : len.val < rows.length := by
      have : ¬ (Slice.len rows).val ≤ len.val := hfull; omega
    have h1v : (1#usize).val = 1 := rfl
    have hloop : ∀ (fuel : Nat) (rs : Slice assemble.Run) (j : Usize),
        rs.length = rows.length → i.val ≤ j.val → j.val ≤ len.val → j.val - i.val ≤ fuel →
        ∃ rs', TcpEffect.InsertShiftRun i rs j rs' ∧ rs'.length = rs.length := by
      intro fuel
      induction fuel with
      | zero =>
        intro rs j hrs hij hj hfuel
        have hle : ¬ (j > i) := fun hgt => by have : i.val < j.val := hgt; omega
        exact ⟨rs, .done (.mk hle), rfl⟩
      | succ fuel ih =>
        intro rs j hrs hij hj hfuel
        by_cases hgt : j > i
        · have hgtv : i.val < j.val := hgt
          obtain ⟨j1, hj1, hj1v, -⟩ := ok_of_spec (UScalar.sub_spec (x := j) (y := 1#usize) (by omega))
          obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rs j1 (by omega))
          obtain ⟨s, hs, hsv⟩ := ok_of_spec (Slice.update_spec rs j r (by omega))
          have hsl : s.length = rs.length := by
            rw [hsv]; show (rs.set j r).val.length = rs.val.length; rw [Slice.set_val_eq, List.length_set]
          obtain ⟨rs', hlp, hlen'⟩ := ih s j1 (hsl.trans hrs) (by omega) (by omega) (by omega)
          exact ⟨rs', .step (.mk hgt hj1 hr hs) hlp, hlen'.trans hsl⟩
        · exact ⟨rs, .done (.mk hgt), rfl⟩
    obtain ⟨rows1, hlp, hlen1⟩ := hloop (len.val - i.val) rows len rfl hi (Nat.le_refl _) (Nat.le_refl _)
    obtain ⟨rows2, hupd, hupd_eq⟩ := ok_of_spec (Slice.update_spec rows1 i { start := start, «end» := stop } (by omega))
    have hlen2 : rows2.length = rows1.length := by
      rw [hupd_eq]; show (rows1.set i _).val.length = rows1.val.length; rw [Slice.set_val_eq, List.length_set]
    obtain ⟨len1, hlen1_op, hlen1_v⟩ := ok_of_spec (UScalar.add_spec (x := len) (y := 1#usize) (by rw [usize_max_eq]; omega))
    exact ⟨some i, len1, rows2,
      (TcpEffect.insert_effect rows len i start stop ((some i, len1), rows2)).mpr
        (.placed hfull hlp hupd hlen1_op),
      hlen2.trans hlen1, (fun idx hidx => by cases hidx; omega), (fun h => by cases h)⟩

private theorem assemble_first_from_total (rows : Slice assemble.Run) (len : Usize) (at_ : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ i : Usize, assemble.first_from rows len at_ = ok i ∧ i.val ≤ len.val := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  have h1v : (1#usize).val = 1 := rfl
  have hloop : ∀ (fuel : Nat) (k : Usize),
      k.val ≤ len.val → len.val - k.val ≤ fuel →
      ∃ i, Loop.LoopFirst len (TcpEffect.FirstFromSkip rows at_)
          (TcpEffect.FirstFromHit rows at_) len k i ∧ i.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro k hk hfuel
      exact ⟨len, .none (fun j hj1 hj2 => by omega), Nat.le_refl _⟩
    | succ fuel ih =>
      intro k hk hfuel
      by_cases hlt : k.val < len.val
      · obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows k (by omega))
        by_cases hge : r.«end» >= at_
        · exact ⟨k, .hit (Nat.le_refl _) hlt (fun j hj1 hj2 => by omega) (.mk hr hge), hk⟩
        · obtain ⟨k1, hk1, hk1v⟩ := ok_of_spec
            (UScalar.add_spec (x := k) (y := 1#usize) (by rw [usize_max_eq]; omega))
          obtain ⟨i, hi_run, hi_le⟩ := ih k1 (by omega) (by omega)
          refine ⟨i, ?_, hi_le⟩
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
      · exact ⟨len, .none (fun j hj1 hj2 => by omega), Nat.le_refl _⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨i, hi_run, hi_le⟩ := hloop len.val 0#usize (by omega) (by omega)
  exact ⟨i, (TcpEffect.first_from_effect rows len at_ i).mpr hi_run, hi_le⟩

private theorem assemble_merge_from_total (rows : Slice assemble.Run) (len i : Usize) (stop : U64)
    (hi : i.val < len.val) (hlen : len.val ≤ rows.length) :
    ∃ hi_out left rows', assemble.merge_from rows len i stop = ok ((hi_out, left), rows') ∧
      i.val < left.val ∧ left.val ≤ len.val ∧ rows'.length = rows.length := by
  have hcap : rows.length ≤ Usize.max := Slice.length_ineq rows
  have h1v : (1#usize).val = 1 := rfl
  obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
  obtain ⟨hi0, hhi0, -⟩ := TcpEffect.max64_exists stop r.«end»
  obtain ⟨j0, hj0, hj0v⟩ := ok_of_spec
    (UScalar.add_spec (x := i) (y := 1#usize) (by rw [usize_max_eq]; omega))
  have hloop : ∀ (fuel : Nat) (hi_cur : U64) (gone j : Usize),
      j.val ≤ len.val → i.val + 1 + gone.val ≤ j.val → len.val - j.val ≤ fuel →
      ∃ hi' gone', TcpEffect.MergeFromLoopRun rows len j (hi_cur, gone) (hi', gone') ∧
        i.val + 1 + gone'.val ≤ len.val := by
    intro fuel
    induction fuel with
    | zero =>
      intro hi_cur gone j hj hgone hfuel
      have hge : ¬ (j < len) := fun h => by have : j.val < len.val := h; omega
      exact ⟨hi_cur, gone, .done (.past hge), by omega⟩
    | succ fuel ih =>
      intro hi_cur gone j hj hgone hfuel
      by_cases hlt : j < len
      · have hltv : j.val < len.val := hlt
        obtain ⟨run, hrun, -⟩ := ok_of_spec (Slice.index_usize_spec rows j (by omega))
        by_cases hgt : run.start > hi_cur
        · exact ⟨hi_cur, gone, .done (.gap hlt hrun hgt), by omega⟩
        · obtain ⟨j1, hj1, hj1v⟩ := ok_of_spec
            (UScalar.add_spec (x := j) (y := 1#usize) (by rw [usize_max_eq]; omega))
          obtain ⟨gone2, hgone2, hgone2v⟩ := ok_of_spec
            (UScalar.add_spec (x := gone) (y := 1#usize) (by rw [usize_max_eq]; omega))
          obtain ⟨hi', gone', hrec, hgone'⟩ :=
            ih (if run.«end» > hi_cur then run.«end» else hi_cur) gone2 j1
              (by omega) (by omega) (by omega)
          exact ⟨hi', gone', .step (.mk hlt hrun hgt hgone2 hj1) hrec, hgone'⟩
      · exact ⟨hi_cur, gone, .done (.past hlt), by omega⟩
  have h0v : (0#usize).val = 0 := rfl
  obtain ⟨hi1, gone, hlp, hgone_le⟩ := hloop (len.val - j0.val) hi0 0#usize j0 (by omega) (by omega) (Nat.le_refl _)
  obtain ⟨left, rows1, hrem, hleftv, hlen1⟩ :=
    assemble_remove_total rows len j0 gone hlen (by omega)
  exact ⟨hi1, left, rows1,
    (TcpEffect.merge_from_effect rows len i stop ((hi1, left), rows1)).mpr
      (.mk hr hhi0 hj0 hlp hrem),
    by omega, by omega, hlen1⟩

theorem assemble_add_at_total_idx (rows : Slice assemble.Run) (len : Usize) (start stop : U64)
    (hlen : len.val ≤ rows.length) :
    ∃ at_ left rows', assemble.add_at rows len start stop = ok ((at_, left), rows') ∧
      rows'.length = rows.length ∧
      (∀ idx, at_ = some idx → idx.val < left.val) ∧
      (at_ = none → left = len) := by
  by_cases hge : start >= stop
  · exact ⟨none, len, rows,
      (TcpEffect.add_at_effect rows len start stop ((none, len), rows)).mpr (.empty hge),
      rfl, (fun _ h => by cases h), (fun _ => rfl)⟩
  · obtain ⟨i, hi, hi_le⟩ := assemble_first_from_total rows len start hlen
    by_cases hieq : i = len
    · obtain ⟨at_, left, rows', hins, hlen', hidx, hnone⟩ :=
        assemble_insert_total rows len len start stop (Nat.le_refl _)
      exact ⟨at_, left, rows',
        (TcpEffect.add_at_effect rows len start stop ((at_, left), rows')).mpr
          (.append hge hi hieq (by simpa [hieq] using hins)),
        hlen', hidx, hnone⟩
    · have hi_lt : i.val < len.val := by
        have : i.val ≠ len.val := fun heq => hieq (UScalar.eq_of_val_eq heq); omega
      obtain ⟨r, hr, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
      by_cases hlt_s : stop < r.start
      · obtain ⟨at_, left, rows', hins, hlen', hidx, hnone⟩ :=
          assemble_insert_total rows len i start stop hi_le
        exact ⟨at_, left, rows',
          (TcpEffect.add_at_effect rows len start stop ((at_, left), rows')).mpr
            (.before hge hi hieq hr hlt_s hins),
          hlen', hidx, hnone⟩
      · by_cases hlt_st : start < r.start
        · obtain ⟨r1, hr1, -⟩ := ok_of_spec (Slice.index_usize_spec rows i (by omega))
          have hmut1 : Slice.index_mut_usize rows i = ok (r1, Slice.set rows i) := by
            unfold Slice.index_mut_usize
            simp only [hr1, bind_tc_ok]
          set rows1 := Slice.set rows i { r1 with start := start }
          have hlen1 : rows1.length = rows.length := by
            show (Slice.set rows i _).val.length = rows.length
            rw [Slice.set_val_eq, List.length_set]
          obtain ⟨hi_out, left, rows2, hm, hi_left, hleft_le, hlen2⟩ :=
            assemble_merge_from_total rows1 len i stop hi_lt (by omega)
          obtain ⟨r2, hr2, -⟩ := ok_of_spec (Slice.index_usize_spec rows2 i (by omega))
          have hmut2 : Slice.index_mut_usize rows2 i = ok (r2, Slice.set rows2 i) := by
            unfold Slice.index_mut_usize
            simp only [hr2, bind_tc_ok]
          exact ⟨some i, left, Slice.set rows2 i { r2 with «end» := hi_out },
            (TcpEffect.add_at_effect rows len start stop
              ((some i, left), Slice.set rows2 i { r2 with «end» := hi_out })).mpr
              (.extendLeft hge hi hieq hr hlt_s hlt_st hmut1 hm hmut2),
            by show (Slice.set rows2 i _).val.length = rows.length
               rw [Slice.set_val_eq, List.length_set]; exact hlen2.trans hlen1,
            fun idx hidx => by cases hidx; exact hi_left, fun h => by cases h⟩
        · obtain ⟨hi_out, left, rows1, hm, hi_left, hleft_le, hlen1⟩ :=
            assemble_merge_from_total rows len i stop hi_lt hlen
          obtain ⟨r1, hr1, -⟩ := ok_of_spec (Slice.index_usize_spec rows1 i (by omega))
          have hmut1 : Slice.index_mut_usize rows1 i = ok (r1, Slice.set rows1 i) := by
            unfold Slice.index_mut_usize
            simp only [hr1, bind_tc_ok]
          exact ⟨some i, left, Slice.set rows1 i { r1 with «end» := hi_out },
            (TcpEffect.add_at_effect rows len start stop
              ((some i, left), Slice.set rows1 i { r1 with «end» := hi_out })).mpr
              (.merge hge hi hieq hr hlt_s hlt_st hm hmut1),
            by show (Slice.set rows1 i _).val.length = rows.length
               rw [Slice.set_val_eq, List.length_set]; exact hlen1,
            fun idx hidx => by cases hidx; exact hi_left, fun h => by cases h⟩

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
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  obtain ⟨at_, left, s1, hadd, hlen1, hidx_lt, hnone_len⟩ :=
    assemble_add_at_total_idx (lw.view r.rows) r.len start stop hinv.len_le
  obtain ⟨-, hok'⟩ := TcpLayerSackInv.assemble_add_at_inv (runsInv_to_sliceRunsOk hinv) hlo hhi hadd
  have hv : lw.view (back s1) = s1 := hback s1 hlen1
  have run := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd
  dsimp only at run
  refine ⟨at_, _, run, ?_, by rw [hv]; exact hlen1, hidx_lt, hnone_len⟩
  apply sliceRunsOk_to_runsInv
  rw [hv]; exact hok'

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
end TcpLayerTopDataRuns
