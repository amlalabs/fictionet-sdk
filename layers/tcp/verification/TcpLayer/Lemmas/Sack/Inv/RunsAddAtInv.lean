import StorageLaws
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.AddAt
import TcpLayer.Effect.Assemble.Insert
import TcpLayer.Effect.Assemble.MergeFrom
import TcpLayer.Effect.Assemble.PruneBelow
import TcpLayer.Effect.Assemble.RunsAddAt
import TcpLayer.Effect.Assemble.RunsPruneBelow

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSackInv

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

/-- **`assemble.prune_below`, what it does.** It drops the first `drop` runs,
each starting at or below `ack` and ending at or below it or at the `cut` it
answers, and keeps the rest as they were, the first of them starting above
`ack`. -/
theorem prune_below_shape {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack cut : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) :
    ∃ drop : Nat, drop ≤ len.val ∧ left.val = len.val - drop ∧
      rows'.val.length = rows.val.length ∧
      (∀ j (hj : j + drop < len.val) (hl' : j < rows'.val.length),
        rows'.val[j]'hl' = rows.val[j + drop]'(Nat.lt_of_lt_of_le hj hok.le_len)) ∧
      (∀ m, m < drop → ∀ (hl : m < rows.val.length),
        (rows.val[m]'hl).start.val ≤ ack.val ∧
        ((rows.val[m]'hl).«end».val ≤ ack.val ∨ (rows.val[m]'hl).«end» = cut)) ∧
      (drop < len.val → ∀ (hl : drop < rows.val.length),
        ack.val < (rows.val[drop]'hl).start.val) := by
  cases (TcpEffect.prune_below_effect rows len ack ((left, cut), rows')).mp h with
  | mk hloop hrem =>
    obtain ⟨-, hdrop_le, hdropped, hdrop_gt⟩ :=
      prune_below_loop_ok hok (0#usize, 0#u64) _ hloop (by simp)
        (fun _ hm _ => by dsimp only at hm; simp at hm)
    dsimp only at hdrop_le hdropped hdrop_gt
    obtain ⟨hleft1, hlen1, -, hs1⟩ := remove_ok hrem
    refine ⟨_, hdrop_le, hleft1, hlen1, fun j hj hl' => ?_, fun m hm hl => ?_, hdrop_gt⟩
    · exact hs1 j (Nat.zero_le _) hj hl' (Nat.lt_of_lt_of_le hj hok.le_len)
    · obtain ⟨hs, he⟩ := hdropped m hm hl
      exact ⟨hs, he.imp id (fun e => e.2)⟩

/-- Every run `prune_below` keeps starts above `ack`. -/
theorem prune_below_kept_above {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack cut : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) :
    ∀ j, j < left.val → ∀ (hl' : j < rows'.val.length),
      ack.val < (rows'.val[j]'hl').start.val := by
  obtain ⟨drop, hdrop_le, hleft, hlen, hkeep, -, hgt⟩ := prune_below_shape hok h
  intro j hj hl'
  rw [hkeep j (by omega) hl']
  have h0 := hgt (by omega) (by have := hok.le_len; omega)
  by_cases hj0 : j = 0
  · subst hj0; simpa using h0
  · have hlt := sliceRunsOk_lt_of_lt hok (i := drop) (j := j + drop) (by omega) (by omega)
    have hb := (hok.bounds drop (by omega)).2.1
    exact Nat.lt_trans h0 (Nat.lt_trans hb hlt)

theorem assemble_prune_below_inv {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack cut : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) :
    rows'.val.length = rows.val.length ∧
    SliceRunsOk rows'.val left.val (max lo ack.val) hi := by
  obtain ⟨drop, hdrop_le, hleft, hlen, hkeep, -, -⟩ := prune_below_shape hok h
  have habove := prune_below_kept_above hok h
  refine ⟨hlen, ⟨by have := hok.le_len; omega, fun j hj => ?_, fun j hj => ?_⟩⟩
  · have hb := hok.bounds (j + drop) (by omega)
    have ha := habove j hj (by have := hok.le_len; omega)
    rw [hkeep j (by omega)] at ha ⊢
    exact ⟨Nat.max_le.mpr ⟨hb.1, Nat.le_of_lt ha⟩, hb.2.1, hb.2.2⟩
  · rw [hkeep j (by omega), hkeep (j + 1) (by omega)]
    have := hok.apart (j + drop) (by omega)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this

/-- `Runs::prune_below`, field by field: the rows and count `prune_below`
answers, and the dropped marker raised to the `cut` it answers. -/
theorem runs_prune_below_result {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E} {ack : U64}
    (h : assemble.Runs.prune_below eR eM r ack = ok r') :
    ∃ left cut s1, assemble.prune_below (lw.view r.rows) r.len ack = ok ((left, cut), s1) ∧
      r'.len = left ∧ lw.view r'.rows = s1 ∧
      r'.dropped.val = max r.dropped.val cut.val := by
  obtain ⟨back0, hmut0, hback⟩ := lw.as_mut r.rows
  cases (TcpEffect.runs_prune_below_effect eR eM r ack r').mp h with
  | @raised _ s1 back left cut hmut hp hgt =>
    rw [hmut0] at hmut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
    have hlen_eq : s1.length = (lw.view r.rows).length := by
      simpa [Slice.length] using prune_below_len hp
    have hv : lw.view (back0 s1) = s1 := hback s1 hlen_eq
    have hgtv : r.dropped.val < cut.val := hgt
    refine ⟨left, cut, s1, hp, rfl, hv, ?_⟩
    show cut.val = max r.dropped.val cut.val
    rw [Nat.max_def]; split <;> omega
  | @kept _ s1 back left cut hmut hp hng =>
    rw [hmut0] at hmut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
    have hlen_eq : s1.length = (lw.view r.rows).length := by
      simpa [Slice.length] using prune_below_len hp
    have hv : lw.view (back0 s1) = s1 := hback s1 hlen_eq
    have hngv : ¬ (r.dropped.val < cut.val) := hng
    refine ⟨left, cut, s1, hp, rfl, hv, ?_⟩
    show r.dropped.val = max r.dropped.val cut.val
    rw [Nat.max_def]; split <;> omega

theorem runs_prune_below_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (ack : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (h : assemble.Runs.prune_below eR eM r ack = ok r') :
    RunsInv lw r' (max lo ack.val) hi ∧
    (lw.view r'.rows).length = (lw.view r.rows).length := by
  obtain ⟨left, cut, s1, hp, hlen, hv, -⟩ := runs_prune_below_result lw h
  obtain ⟨hlen_eq, hok'⟩ := assemble_prune_below_inv (runsInv_to_sliceRunsOk hinv) hp
  have hlen_eq' : s1.length = (lw.view r.rows).length := by
    simpa [Slice.length] using hlen_eq
  refine ⟨?_, by rw [hv]; exact hlen_eq'⟩
  have hok_view : SliceRunsOk (lw.view r'.rows).val r'.len.val (max lo ack.val) hi := by
    rw [hv, hlen]; exact hok'
  exact sliceRunsOk_to_runsInv (r := r') hok_view

private theorem insert_inv {rows rows' : Slice assemble.Run} {len i left : Usize}
    {at_ : Option Usize} {start stop : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (hi_le : i.val ≤ len.val)
    (hprev : ∀ k, k < i.val → ∀ (hl : k < rows.val.length),
      (rows.val[k]'hl).«end».val < start.val)
    (hnext : i.val < len.val → ∀ (hl : i.val < rows.val.length),
      stop.val < (rows.val[i.val]'hl).start.val)
    (hlo : lo ≤ start.val) (hord : start.val < stop.val) (hhi : stop.val ≤ hi)
    (h : assemble.insert rows len i start stop = ok ((at_, left), rows')) :
    rows'.val.length = rows.val.length ∧ SliceRunsOk rows'.val left.val lo hi := by
  cases (TcpEffect.insert_effect rows len i start stop ((at_, left), rows')).mp h with
  | full => exact ⟨rfl, hok⟩
  | placed hlt_cap hloop hupd hlen1 =>
    have hlt_capv : len.val < rows.val.length := by
      have : ¬ ((Slice.len rows).val ≤ len.val) := hlt_cap
      rw [Slice.len_val] at this; simp only [Slice.length] at this; omega
    have hlen1v : left.val = len.val + 1 := add_ok len 1#usize left hlen1
    obtain ⟨hlen_l, hlow, hshift, -⟩ := insert_loop_ok (rows, len) hloop hi_le hlt_capv
    dsimp only at hlen_l hlow hshift
    obtain ⟨hi_rlt, hupd_val, hupd_len⟩ :=
      slice_update_ok _ rows' i { start := start, «end» := stop } hupd
    have hlen_eq : rows'.val.length = rows.val.length := hupd_len.trans hlen_l
    refine ⟨hlen_eq, ⟨by omega, ?_, ?_⟩⟩
    · intro k hk
      by_cases hki : k < i.val
      · simp only [hupd_val, List.getElem_set_ne (by omega : i.val ≠ k)]
        rw [hlow k hki (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
        exact hok.bounds k (by omega)
      · by_cases hkeq : k = i.val
        · subst hkeq
          simp only [hupd_val, List.getElem_set_self]
          exact ⟨hlo, hord, hhi⟩
        · simp only [hupd_val, List.getElem_set_ne (by omega : i.val ≠ k)]
          rw [hshift k (by omega) (by omega) (by have := hok.le_len; omega)]
          exact hok.bounds (k - 1) (by omega)
    · intro k hk
      by_cases hki1 : k + 1 < i.val
      · simp only [hupd_val, List.getElem_set_ne (by omega : i.val ≠ k),
          List.getElem_set_ne (by omega : i.val ≠ k + 1)]
        rw [hlow k (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega),
            hlow (k + 1) hki1 (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
        exact hok.apart k (by omega)
      · by_cases hkeq1 : k + 1 = i.val
        · simp only [hupd_val, List.getElem_set_ne (by omega : i.val ≠ k),
            hkeq1, List.getElem_set_self]
          rw [hlow k (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
          exact hprev k (by omega) (by have := hok.le_len; omega)
        · by_cases hkeq : k = i.val
          · subst hkeq
            simp only [hupd_val, List.getElem_set_self,
              List.getElem_set_ne (by omega : i.val ≠ i.val + 1)]
            rw [hshift (i.val + 1) (by omega) (by omega) (by have := hok.le_len; omega)]
            simpa using hnext (by omega) (by have := hok.le_len; omega)
          · simp only [hupd_val, List.getElem_set_ne (by omega : i.val ≠ k),
              List.getElem_set_ne (by omega : i.val ≠ k + 1)]
            rw [hshift k (by omega) (by omega) (by have := hok.le_len; omega),
                hshift (k + 1) (by omega) (by omega) (by have := hok.le_len; omega)]
            have ha := hok.apart (k - 1) (by omega)
            have hk_eq : k - 1 + 1 = k := by omega
            simpa [hk_eq] using ha

private theorem merge_at_inv {rows rows1 : Slice assemble.Run} {len i left : Usize}
    {stop hi1 : U64} {r1 : assemble.Run} {back : assemble.Run → Slice assemble.Run} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (hi_lt : i.val < len.val)
    (hhi : stop.val ≤ hi)
    (hm : assemble.merge_from rows len i stop = ok ((hi1, left), rows1))
    (hmut : Slice.index_mut_usize rows1 i = ok (r1, back)) :
    (back { r1 with «end» := hi1 }).val.length = rows.val.length ∧
    SliceRunsOk (back { r1 with «end» := hi1 }).val left.val lo hi := by
  unfold Slice.index_mut_usize at hmut
  obtain ⟨x, hx, hmut⟩ := bind_ok_inv hmut
  obtain ⟨hi_r1, hx_get⟩ := slice_index_get rows1 i x hx
  have hx_eq : rows1.val[i.val]'hi_r1 = x := by
    have := List.getElem?_eq_getElem hi_r1
    rw [this] at hx_get; exact Option.some.inj hx_get
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  cases (TcpEffect.merge_from_effect rows len i stop ((hi1, left), rows1)).mp hm with
  | @mk ri hi0 hi1' j0 gone left' rows2 hri hhi0 hj0 hmloop hrem =>
    have hhi0v : hi0.val = max stop.val ri.«end».val := TcpEffect.max64_val hhi0
    have hj0v : j0.val = i.val + 1 := add_ok i 1#usize j0 hj0
    obtain ⟨hi_rlt, hri_get⟩ := slice_index_get rows i ri hri
    have hri_eq : rows.val[i.val]'hi_rlt = ri := by
      have := List.getElem?_eq_getElem hi_rlt
      rw [this] at hri_get; exact Option.some.inj hri_get
    have hbi := hok.bounds i.val hi_lt
    rw [hri_eq] at hbi
    have hhi0_le : hi0.val ≤ hi := by omega
    obtain ⟨hhi1_ge, hhi1_le, -, hgone_le, htail_gt⟩ :=
      merge_from_loop_ok hok hi_lt (hi0, 0#usize) (hi1, gone) hmloop
        (by omega) (Or.inl (by simp [hj0v])) hhi0_le
    dsimp only at hhi1_ge hhi1_le hgone_le htail_gt
    obtain ⟨hleft_eq, hlen1, hlow1, hhigh1⟩ := remove_ok hrem
    have hval2 : (Slice.set rows1 i { x with «end» := hi1 }).val =
        rows1.val.set i.val { x with «end» := hi1 } := Slice.set_val_eq _ _ _
    have hlen2 : (Slice.set rows1 i { x with «end» := hi1 }).val.length = rows.val.length := by
      simp [hval2, hlen1]
    have hx_orig : x = ri := by
      rw [← hx_eq, hlow1 i.val (by omega) hi_rlt hi_r1, hri_eq]
    refine ⟨hlen2, ⟨by have := hok.le_len; omega, ?_, ?_⟩⟩
    · intro k hk
      by_cases hki : k < i.val
      · simp only [hval2, List.getElem_set_ne (by omega : i.val ≠ k)]
        rw [hlow1 k (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
        exact hok.bounds k (by omega)
      · by_cases hkeq : k = i.val
        · subst hkeq
          simp only [hval2, List.getElem_set_self]
          rw [hx_orig]
          exact ⟨hbi.1, by omega, hhi1_le⟩
        · simp only [hval2, List.getElem_set_ne (by omega : i.val ≠ k)]
          rw [hhigh1 k (by omega) (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
          exact hok.bounds (k + gone.val) (by omega)
    · intro k hk
      by_cases hki1 : k + 1 < i.val
      · simp only [hval2, List.getElem_set_ne (by omega : i.val ≠ k),
          List.getElem_set_ne (by omega : i.val ≠ k + 1)]
        rw [hlow1 k (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega),
            hlow1 (k + 1) (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
        exact hok.apart k (by omega)
      · by_cases hkeq1 : k + 1 = i.val
        · simp only [hval2, List.getElem_set_ne (by omega : i.val ≠ k),
            hkeq1, List.getElem_set_self]
          rw [hlow1 k (by omega) (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
          have ha := hok.apart k (by omega)
          simp only [hkeq1, hri_eq, ← hx_orig] at ha
          exact ha
        · by_cases hkeq : k = i.val
          · subst hkeq
            simp only [hval2, List.getElem_set_self,
              List.getElem_set_ne (by omega : i.val ≠ i.val + 1)]
            rw [hhigh1 (i.val + 1) (by omega) (by omega)
                  (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
            exact htail_gt (i.val + 1 + gone.val) (Nat.le_refl _) (by omega)
          · simp only [hval2, List.getElem_set_ne (by omega : i.val ≠ k),
              List.getElem_set_ne (by omega : i.val ≠ k + 1)]
            rw [hhigh1 k (by omega) (by omega)
                  (by have := hok.le_len; omega) (by have := hok.le_len; omega),
                hhigh1 (k + 1) (by omega) (by omega)
                  (by have := hok.le_len; omega) (by have := hok.le_len; omega)]
            have ha := hok.apart (k + gone.val) (by omega)
            simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ha

theorem assemble_add_at_inv {rows rows' : Slice assemble.Run} {len left : Usize}
    {at_ : Option Usize} {start stop : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (h : assemble.add_at rows len start stop = ok ((at_, left), rows')) :
    rows'.val.length = rows.val.length ∧ SliceRunsOk rows'.val left.val lo hi := by
  cases (TcpEffect.add_at_effect rows len start stop ((at_, left), rows')).mp h with
  | empty => exact ⟨rfl, hok⟩
  | @append i _ hlt_ord hff hieq hins =>
    have hord : start.val < stop.val := by
      have : ¬ (stop.val ≤ start.val) := hlt_ord; omega
    obtain ⟨hi_le, hprev, -⟩ := first_from_ok hff
    subst hieq
    exact insert_inv hok hi_le hprev (fun hlt _ => by omega) hlo hord hhi hins
  | @before i r _ hlt_ord hff hine hr hstop_lt hins =>
    have hord : start.val < stop.val := by
      have : ¬ (stop.val ≤ start.val) := hlt_ord; omega
    obtain ⟨hi_le, hprev, -⟩ := first_from_ok hff
    have hi_lt : i.val < len.val := by
      have : i.val ≠ len.val := fun heq => hine (UScalar.eq_of_val_eq heq)
      omega
    obtain ⟨hi_rlt, hr_get⟩ := slice_index_get rows i r hr
    have hr_eq : rows.val[i.val]'hi_rlt = r := by
      have := List.getElem?_eq_getElem hi_rlt
      rw [this] at hr_get; exact Option.some.inj hr_get
    have hstop_ltv : stop.val < r.start.val := hstop_lt
    exact insert_inv hok hi_le hprev (fun _ hl => by rw [hr_eq]; exact hstop_ltv) hlo hord hhi hins
  | @extendLeft i left' r r1 r2 hi_out back1 back2 rows2 hlt_ord hff hine hr hstop_ge hstart_lt
      hmut1 hm hmut2 =>
    obtain ⟨hi_le, hprev, -⟩ := first_from_ok hff
    have hi_lt : i.val < len.val := by
      have : i.val ≠ len.val := fun heq => hine (UScalar.eq_of_val_eq heq)
      omega
    obtain ⟨hi_rlt, hr_get⟩ := slice_index_get rows i r hr
    have hr_eq : rows.val[i.val]'hi_rlt = r := by
      have := List.getElem?_eq_getElem hi_rlt
      rw [this] at hr_get; exact Option.some.inj hr_get
    have hstart_ltv : start.val < r.start.val := hstart_lt
    unfold Slice.index_mut_usize at hmut1
    obtain ⟨x, hx, hmut1⟩ := bind_ok_inv hmut1
    rw [hr] at hx
    obtain rfl := ok_inj hx
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut1)
    let rows1 := Slice.set rows i { r with start := start }
    have hval1 : rows1.val = rows.val.set i.val { r with start := start } :=
      Slice.set_val_eq _ _ _
    have hlen1 : rows1.val.length = rows.val.length := by simp [hval1]
    have hok1 : SliceRunsOk rows1.val len.val lo hi := by
      refine ⟨by rw [hlen1]; exact hok.le_len, ?_, ?_⟩
      · intro k hk
        by_cases hkeq : k = i.val
        · subst hkeq
          simp only [hval1, List.getElem_set_self]
          have hb := hok.bounds i.val hi_lt
          rw [hr_eq] at hb
          exact ⟨hlo, by omega, hb.2.2⟩
        · simp only [hval1, List.getElem_set_ne (by omega : i.val ≠ k)]
          exact hok.bounds k hk
      · intro k hk
        by_cases hkeq1 : k + 1 = i.val
        · simp only [hval1, List.getElem_set_ne (by omega : i.val ≠ k),
            hkeq1, List.getElem_set_self]
          exact hprev k (by omega) (by have := hok.le_len; omega)
        · by_cases hkeq : k = i.val
          · subst hkeq
            simp only [hval1, List.getElem_set_self,
              List.getElem_set_ne (by omega : i.val ≠ i.val + 1)]
            have ha := hok.apart i.val hk
            simpa [hr_eq] using ha
          · simp only [hval1, List.getElem_set_ne (by omega : i.val ≠ k),
              List.getElem_set_ne (by omega : i.val ≠ k + 1)]
            exact hok.apart k hk
    obtain ⟨hlen2, hok2⟩ := merge_at_inv hok1 hi_lt hhi hm hmut2
    exact ⟨hlen2.trans hlen1, hok2⟩
  | @merge i left' r r1 hi_out back1 rows1 _ hff hine _ _ _ hm hmut1 =>
    obtain ⟨hi_le, -, -⟩ := first_from_ok hff
    have hi_lt : i.val < len.val := by
      have : i.val ≠ len.val := fun heq => hine (UScalar.eq_of_val_eq heq)
      omega
    exact merge_at_inv hok hi_lt hhi hm hmut1

theorem runs_add_at_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (at_ : Option Usize)
    (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (h : assemble.Runs.add_at eR eM r start stop = ok (at_, r')) :
    RunsInv lw r' lo hi ∧
    (lw.view r'.rows).length = (lw.view r.rows).length := by
  obtain ⟨back0, hmut0, hback⟩ := lw.as_mut r.rows
  cases (TcpEffect.runs_add_at_effect eR eM r start stop (at_, r')).mp h with
  | @dropped _ s1 back left dropped hmut hadd _ _ =>
    rw [hmut0] at hmut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
    obtain ⟨hlen_eq, hok'⟩ := assemble_add_at_inv (runsInv_to_sliceRunsOk hinv) hlo hhi hadd
    have hlen_eq' : s1.length = (lw.view r.rows).length := by simpa [Slice.length] using hlen_eq
    have hv : lw.view (back0 s1) = s1 := hback s1 hlen_eq'
    exact ⟨sliceRunsOk_to_runsInv (by rw [hv]; exact hok'), by rw [hv]; exact hlen_eq'⟩
  | @kept _ s1 back _ left hmut hadd _ =>
    rw [hmut0] at hmut
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
    obtain ⟨hlen_eq, hok'⟩ := assemble_add_at_inv (runsInv_to_sliceRunsOk hinv) hlo hhi hadd
    have hlen_eq' : s1.length = (lw.view r.rows).length := by simpa [Slice.length] using hlen_eq
    have hv : lw.view (back0 s1) = s1 := hback s1 hlen_eq'
    exact ⟨sliceRunsOk_to_runsInv (by rw [hv]; exact hok'), by rw [hv]; exact hlen_eq'⟩

/-- `Runs::prune_below` at `ack`: every run it keeps starts above `ack`. -/
theorem runs_prune_below_inv_above {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (ack : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi)
    (h : assemble.Runs.prune_below eR eM r ack = ok r') :
    RunsInv lw r' (max lo (ack.val + 1)) hi ∧
    (lw.view r'.rows).length = (lw.view r.rows).length := by
  obtain ⟨left, cut, s1, hp, hlen, hv, -⟩ := runs_prune_below_result lw h
  have hok := runsInv_to_sliceRunsOk hinv
  obtain ⟨hlen_eq, hok'⟩ := assemble_prune_below_inv hok hp
  have habove := prune_below_kept_above hok hp
  have hlen_eq' : s1.length = (lw.view r.rows).length := by
    simpa [Slice.length] using hlen_eq
  refine ⟨?_, by rw [hv]; exact hlen_eq'⟩
  have hok_view : SliceRunsOk (lw.view r'.rows).val r'.len.val (max lo (ack.val + 1)) hi := by
    rw [hv, hlen]
    refine ⟨hok'.le_len, fun j hj => ?_, hok'.apart⟩
    have hb := hok'.bounds j hj
    have ha := habove j hj (Nat.lt_of_lt_of_le hj hok'.le_len)
    exact ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) hb.1, ha⟩, hb.2.1, hb.2.2⟩
  exact sliceRunsOk_to_runsInv (r := r') hok_view

#print axioms runs_prune_below_inv
#print axioms runs_prune_below_inv_above
end TcpLayerSackInv
