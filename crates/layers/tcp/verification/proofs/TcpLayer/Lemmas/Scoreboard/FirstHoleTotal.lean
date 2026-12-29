import Library
import Pool
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Seq.Min64

/-! # `Runs::first_hole` always answers -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpEffect

set_option autoImplicit false

namespace TcpLayerScoreboard

private theorem first_hole_loop_total (rows : Slice assemble.Run) (len : Usize)
    (hlen : len.val ≤ rows.length) (max : U64) :
    ∀ (d : Nat) (cur : U64) (i : Usize), len.val - i.val ≤ d → i.val ≤ len.val →
      cur.val < max.val →
      ∃ hs he : U64, FirstHoleLoopRun rows len max (cur, i) (hs, he) ∧
        (hs.val < he.val → cur.val ≤ hs.val ∧ he.val ≤ max.val) := by
  have h1u : (1#usize).val = 1 := rfl
  intro d
  induction d with
  | zero =>
    intro cur i hd hi _
    have hge : ¬ i < len := by change ¬ i.val < len.val; omega
    exact ⟨cur, max, .done (.past hge), fun _ => ⟨le_refl _, le_refl _⟩⟩
  | succ d ih =>
    intro cur i hd hi hcur_lt
    by_cases hlt : i < len
    · have hltv : i.val < len.val := hlt
      have hlen_u : len.val ≤ Usize.max := by scalar_tac
      have hi_len : i.val < rows.val.length := by simpa [Slice.length] using hltv.trans_le hlen
      obtain ⟨run, hread, _⟩ := Library.ok_of_spec (Slice.index_usize_spec rows i hi_len)
      obtain ⟨i1, hi1, hi1v⟩ := Library.usize_add_ok i 1#usize (by omega)
      by_cases hbeh : run.end ≤ cur
      · obtain ⟨hs, he, hrest, hpost⟩ := ih cur i1 (by omega) (by omega) hcur_lt
        exact ⟨hs, he, .step (.skip hlt hread hbeh hi1) hrest, hpost⟩
      · by_cases hgap : run.start > cur
        · set m := lesser run.start max
          have hm_ok : seq.min64 run.start max = ok m := min64_eq run.start max
          have hmv : m.val = min run.start.val max.val := lesser_val run.start max
          exact ⟨cur, m, .done (.gap hlt hread hbeh hgap hm_ok), fun _ => ⟨le_refl _, by omega⟩⟩
        · by_cases hmax : run.end ≥ max
          · exact ⟨max, max, .done (.covered hlt hread hbeh hgap hmax), fun h => by omega⟩
          · have hrun_gt : cur.val < run.end.val := by change ¬ run.end.val ≤ cur.val at hbeh; omega
            have hrun_lt : run.end.val < max.val := by change ¬ max.val ≤ run.end.val at hmax; omega
            obtain ⟨hs, he, hrest, hpost⟩ := ih run.end i1 (by omega) (by omega) hrun_lt
            exact ⟨hs, he, .step (.advance hlt hread hbeh hgap hmax hi1) hrest,
              fun hlt2 => by have := hpost hlt2; omega⟩
    · exact ⟨cur, max, .done (.past hlt), fun _ => ⟨le_refl _, le_refl _⟩⟩

/-- `Runs::first_hole` always answers; an interval it finds lies between `frm` and `mx`. -/
theorem runs_first_hole_total {E : Type _}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (hlen : r.len.val ≤ (lw.view r.rows).length) (frm mx : U64) :
    ∃ hs he : U64, assemble.Runs.first_hole eR eM r frm mx = ok (hs, he) ∧
      (hs.val < he.val → frm.val ≤ hs.val ∧ he.val ≤ mx.val) := by
  by_cases hge : frm ≥ mx
  · exact ⟨frm, frm,
      (runs_first_hole_effect eR eM r frm mx (frm, frm)).mpr
        (.mk (lw.as_ref r.rows) ((first_hole_effect (lw.view r.rows) r.len frm mx (frm, frm)).mpr
          (.empty hge))),
      fun h => by omega⟩
  · have hlt : frm.val < mx.val := by change ¬ mx.val ≤ frm.val at hge; omega
    obtain ⟨hs, he, hloop, hpost⟩ :=
      first_hole_loop_total (lw.view r.rows) r.len hlen mx r.len.val frm 0#usize
        (by simp) (by simp) hlt
    exact ⟨hs, he,
      (runs_first_hole_effect eR eM r frm mx (hs, he)).mpr
        (.mk (lw.as_ref r.rows) ((first_hole_effect (lw.view r.rows) r.len frm mx (hs, he)).mpr
          (.scan hge hloop))),
      hpost⟩

end TcpLayerScoreboard
