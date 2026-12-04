import TcpLayer.Lemmas.Scoreboard
import StorageLaws

/-! # SACK scoreboard `Runs<E>` invariant and preservation (`ingest_sack`, `prune_below`, `clear`)

Proves the SACK scoreboard invariant required by `TcpTopInv.rows` and
`TcpLayerSegmentOut.segment_out_rfc` / `TcpLayerSegmentFin.segment_fin_rfc` /
`TcpLayerSegmentFin.fin_after_close_rfc` (`hlost`):

* `RunsInv lw r lo hi`: `r.len ≤ capacity`, `Apart (boardOf (lw.view r.rows) r.len)`,
  and every run lies in `[lo, hi]`.
* `runs_clear_inv`: `assemble.Runs.clear` establishes `RunsInv` for any `lo, hi`.
* `runs_prune_below_inv`: `assemble.Runs.prune_below` preserves `RunsInv` while
  raising the lower bound to `ack.val`.
* `runs_add_inv`: `assemble.Runs.add` preserves `RunsInv` for any inserted range
  inside `[lo, hi]`.
* `ingest_sack_inv`: `arrive.Conn.ingest_sack` preserves `SackBoardInv`
  (`RunsInv lw c.sacked c.incarnation.send.una.val c.incarnation.send.max.val`).
* `hlost_of_sack_inv`: discharges the exact `hlost` hypothesis of
  `TcpLayerSegmentOut.plan_ok` / `segment_out_rfc` and
  `TcpLayerSegmentFin.segment_fin_rfc` / `fin_after_close_rfc` in one line.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSackInv

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok max64_val ok_of_spec)

/-! ## Board representation and index-level characterization of `Apart` -/

/-- The board of a run slice: its first `len` runs mapped to `(start.val, end.val)`.
Definitionally equal to `board⟦rows, len⟧` in `TcpLayerScoreboard`,
`TcpLayerSegmentOut`, and `TcpLayerSegmentFin`. -/
abbrev boardOf (rows : Slice assemble.Run) (len : Usize) : Board :=
  List.map
    (fun r : assemble.Run => (r.start.val, r.«end».val))
    (List.take len.val rows.val)

/-- Index-level well-formedness of the first `n` runs in `l` within `[lo, hi]`. -/
structure SliceRunsOk (l : List assemble.Run) (n lo hi : Nat) : Prop where
  le_len : n ≤ l.length
  bounds : ∀ i (h : i < n),
    let r := l[i]'(Nat.lt_of_lt_of_le h le_len)
    lo ≤ r.start.val ∧ r.start.val < r.«end».val ∧ r.«end».val ≤ hi
  apart : ∀ i (h : i + 1 < n),
    (l[i]'(Nat.lt_of_lt_of_le (by omega) le_len)).«end».val <
      (l[i + 1]'(Nat.lt_of_lt_of_le h le_len)).start.val

/-- Convert `SliceLawful` to `PoolProofs.Lawful` (used by `TcpLayerScoreboard`
and `TcpLayerSegmentOut`). -/
noncomputable def lawfulOfSlice {X T : Type}
    {r : core.convert.AsRef X (Slice T)} {m : core.convert.AsMut X (Slice T)}
    (h : Machines.Storage.SliceLawful r m) : PoolProofs.Lawful r m := by
  classical
  let view : X → Slice T := fun x => Classical.choose (h x)
  have hview_ref : ∀ x, r.as_ref x = ok (view x) :=
    fun x => (Classical.choose_spec (Classical.choose_spec (h x))).1
  refine
    { view := view
      as_ref := hview_ref
      as_mut := fun x =>
        ⟨Classical.choose (Classical.choose_spec (h x)),
         (Classical.choose_spec (Classical.choose_spec (h x))).2.1,
         fun s' hs' => by
           have h1 := (Classical.choose_spec (Classical.choose_spec (h x))).2.2 s' hs'
           have h2 := hview_ref (Classical.choose (Classical.choose_spec (h x)) s')
           exact ok_inj (h2.symm.trans h1)⟩ }

/-- Scoreboard invariant for a `Runs E` table on lawful storage `lw` within
`[lo, hi]`. -/
structure RunsInv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    (r : assemble.Runs E) (lo hi : Nat) : Prop where
  len_le : r.len.val ≤ (lw.view r.rows).length
  apart : Apart (boardOf (lw.view r.rows) r.len)
  within : ∀ x ∈ boardOf (lw.view r.rows) r.len, lo ≤ x.1 ∧ x.2 ≤ hi

/-! ## Equivalence between `SliceRunsOk` and `Apart` + `within` -/

private theorem apart_of_list_aux (l : List (Nat × Nat))
    (hpos : ∀ i (h : i < l.length), (l[i]'h).1 < (l[i]'h).2)
    (hgap : ∀ i (h : i + 1 < l.length), (l[i]'(by omega)).2 < (l[i + 1]'h).1) :
    Apart l := by
  match l with
  | [] => trivial
  | [a] => exact hpos 0 (by simp)
  | a :: b :: rest =>
    refine ⟨hpos 0 (by simp), hgap 0 (by simp), ?_⟩
    exact apart_of_list_aux (b :: rest)
      (fun i hi => hpos (i + 1) (by simpa using Nat.succ_lt_succ hi))
      (fun i hi => hgap (i + 1) (by simpa using Nat.succ_lt_succ hi))

private theorem list_of_apart_aux (l : List (Nat × Nat)) (hap : Apart l) :
    (∀ i (h : i < l.length), (l[i]'h).1 < (l[i]'h).2) ∧
    (∀ i (h : i + 1 < l.length), (l[i]'(by omega)).2 < (l[i + 1]'h).1) := by
  match l with
  | [] => exact ⟨fun _ h => by simp at h, fun _ h => by simp at h⟩
  | [a] =>
    refine ⟨fun i hi => ?_, fun i hi => by simp at hi⟩
    have : i = 0 := by simp at hi; omega
    subst this; exact hap
  | a :: b :: rest =>
    obtain ⟨h1, h2, hrest⟩ := hap
    obtain ⟨hp, hg⟩ := list_of_apart_aux (b :: rest) hrest
    refine ⟨fun i hi => ?_, fun i hi => ?_⟩
    · cases i with
      | zero => exact h1
      | succ k => exact hp k (by simpa using Nat.lt_of_succ_lt_succ hi)
    · cases i with
      | zero => exact h2
      | succ k => exact hg k (by simpa using Nat.lt_of_succ_lt_succ hi)

theorem sliceRunsOk_to_board {rows : Slice assemble.Run} {len : Usize} {lo hi : Nat}
    (h : SliceRunsOk rows.val len.val lo hi) :
    len.val ≤ rows.length ∧
    Apart (boardOf rows len) ∧
    ∀ x ∈ boardOf rows len, lo ≤ x.1 ∧ x.2 ≤ hi := by
  have htake_len : (boardOf rows len).length = len.val := by
    simp [boardOf, Nat.min_eq_left h.le_len]
  refine ⟨h.le_len, ?_, ?_⟩
  · apply apart_of_list_aux
    · intro i hi'
      have hi : i < len.val := by rwa [htake_len] at hi'
      simpa [boardOf, List.getElem_take] using (h.bounds i hi).2.1
    · intro i hi'
      have hi : i + 1 < len.val := by rwa [htake_len] at hi'
      simpa [boardOf, List.getElem_take] using h.apart i hi
  · intro x hx
    rw [List.mem_iff_getElem] at hx
    obtain ⟨i, hi', rfl⟩ := hx
    have hi : i < len.val := by rwa [htake_len] at hi'
    have hb := h.bounds i hi
    simpa [boardOf, List.getElem_take] using And.intro hb.1 hb.2.2

theorem board_to_sliceRunsOk {rows : Slice assemble.Run} {len : Usize} {lo hi : Nat}
    (hlen : len.val ≤ rows.length)
    (hap : Apart (boardOf rows len))
    (hwin : ∀ x ∈ boardOf rows len, lo ≤ x.1 ∧ x.2 ≤ hi) :
    SliceRunsOk rows.val len.val lo hi := by
  have htake_len : (boardOf rows len).length = len.val := by
    simp [boardOf, Nat.min_eq_left hlen]
  obtain ⟨hpos, hgap⟩ := list_of_apart_aux (boardOf rows len) hap
  refine ⟨hlen, ?_, ?_⟩
  · intro i hi
    have hi' : i < (boardOf rows len).length := by rwa [htake_len]
    have hp := hpos i hi'
    have hw := hwin ((boardOf rows len)[i]'hi') (List.getElem_mem hi')
    simp only [boardOf, List.getElem_map, List.getElem_take] at hp hw
    exact ⟨hw.1, hp, hw.2⟩
  · intro i hi
    have hi' : i + 1 < (boardOf rows len).length := by rwa [htake_len]
    have hg := hgap i hi'
    simpa [boardOf, List.getElem_map, List.getElem_take] using hg

theorem sliceRunsOk_lt_of_lt {l : List assemble.Run} {n lo hi : Nat}
    (h : SliceRunsOk l n lo hi) {i j : Nat} (hij : i < j) (hj : j < n) :
    (l[i]'(Nat.lt_of_lt_of_le (by omega) h.le_len)).«end».val <
      (l[j]'(Nat.lt_of_lt_of_le hj h.le_len)).start.val := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases hkeq : i = k
    · subst hkeq; exact h.apart i hj
    · have hik : i < k := by omega
      have h1 := ih hik (by omega)
      have h2 := (h.bounds k (by omega)).2.1
      have h3 := h.apart k hj
      omega

theorem runsInv_to_sliceRunsOk {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {lo hi : Nat}
    (h : RunsInv lw r lo hi) :
    SliceRunsOk (lw.view r.rows).val r.len.val lo hi :=
  board_to_sliceRunsOk h.len_le h.apart h.within

theorem sliceRunsOk_to_runsInv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {lo hi : Nat}
    (h : SliceRunsOk (lw.view r.rows).val r.len.val lo hi) :
    RunsInv lw r lo hi := by
  obtain ⟨h1, h2, h3⟩ := sliceRunsOk_to_board h
  exact ⟨h1, h2, h3⟩

/-- Monotonicity of `RunsInv` when `lo` shrinks or `hi` grows (e.g. `send.max`
advances on transmission). -/
theorem runsInv_mono {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {lo lo' hi hi' : Nat}
    (h : RunsInv lw r lo hi) (hlo : lo' ≤ lo) (hhi : hi ≤ hi') :
    RunsInv lw r lo' hi' :=
  ⟨h.len_le, h.apart, fun x hx =>
    let hb := h.within x hx
    ⟨by omega, by omega⟩⟩

/-! ## `assemble.Runs.clear` preserves `RunsInv` -/

theorem runs_clear_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (lo hi : Nat)
    (h : assemble.Runs.clear eR eM r = ok r') :
    RunsInv lw r' lo hi := by
  unfold assemble.Runs.clear at h
  obtain rfl := ok_inj h
  exact ⟨Nat.zero_le _, trivial, fun _ hx => by simp [boardOf] at hx⟩

/-! ## `assemble.Runs.prune_below` preserves `RunsInv` -/

private theorem slice_index_get {α : Type} (s : Slice α) (i : Usize) (v : α)
    (h : Slice.index_usize s i = ok v) :
    i.val < s.val.length ∧ s.val[i.val]? = some v := by
  obtain ⟨hi, rfl⟩ := TcpLayerScoreboard.slice_index_ok s i v h
  exact ⟨hi, List.getElem?_eq_getElem hi⟩

private theorem slice_update_ok {α : Type} (s s' : Slice α) (i : Usize) (v : α)
    (h : Slice.update s i v = ok s') :
    i.val < s.val.length ∧ s'.val = s.val.set i.val v ∧ s'.val.length = s.val.length := by
  unfold Slice.update at h
  change (match s.val[i.val]? with
    | none => fail Error.arrayOutOfBounds
    | some _ => ok (Slice.set s i v)) = ok s' at h
  by_cases hi : i.val < s.val.length
  · rw [List.getElem?_eq_getElem hi] at h
    obtain rfl := ok_inj h
    exact ⟨hi, Slice.set_val_eq s i v, by simp [Slice.set_val_eq]⟩
  · rw [List.getElem?_eq_none (by omega)] at h
    have := congrArg Result.match h
    simp at this

private theorem remove_loop_len {rows rows' : Slice assemble.Run} {len count k : Usize}
    (fuel : Nat) (hfuel : len.val - (k.val + count.val) ≤ fuel)
    (h : assemble.remove_loop rows len count k = ok rows') :
    rows'.val.length = rows.val.length ∧
    (∀ j, j < k.val → ∀ (hl : j < rows.val.length) (hl' : j < rows'.val.length),
      rows'.val[j]'hl' = rows.val[j]'hl) ∧
    (∀ j, k.val ≤ j → j + count.val < len.val → ∀ (hl' : j < rows'.val.length)
      (hl2 : j + count.val < rows.val.length),
      rows'.val[j]'hl' = rows.val[j + count.val]'hl2) := by
  induction fuel generalizing rows k with
  | zero =>
    unfold assemble.remove_loop at h
    obtain ⟨idx, hidx, h⟩ := bind_ok_inv h
    have hidxv := add_ok k count idx hidx
    have hge : ¬ (idx < len) := fun hlt => by
      have : idx.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
  | succ fuel ih =>
    unfold assemble.remove_loop at h
    obtain ⟨idx, hidx, h⟩ := bind_ok_inv h
    have hidxv := add_ok k count idx hidx
    split at h
    · rename_i hlt
      have hltv : idx.val < len.val := hlt
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨hidx_lt, hidx_get⟩ := slice_index_get rows idx r hr
      obtain ⟨s, hs, h⟩ := bind_ok_inv h
      obtain ⟨hk_lt, hs_val, hs_len⟩ := slice_update_ok rows s k r hs
      obtain ⟨k1, hk1, h⟩ := bind_ok_inv h
      have hk1v : k1.val = k.val + 1 := add_ok k 1#usize k1 hk1
      obtain ⟨hlen', hlow, hhigh⟩ := ih (rows := s) (k := k1) (by omega) h
      refine ⟨hlen'.trans hs_len, ?_, ?_⟩
      · intro j hj hl hl'
        have hj1 : j < k1.val := by omega
        have hl_s : j < s.val.length := by rw [hs_len]; exact hl
        rw [hlow j hj1 hl_s hl']
        simp only [hs_val, List.getElem_set_ne (by omega : k.val ≠ j)]
      · intro j hj hjlt hl' hl2
        by_cases hjk : j = k.val
        · subst hjk
          have hj1 : k.val < k1.val := by omega
          have hl_s : k.val < s.val.length := by rw [hs_len]; exact hk_lt
          rw [hlow k.val hj1 hl_s hl']
          simp only [hs_val, List.getElem_set_self]
          have : rows.val[idx.val]? = some (rows.val[idx.val]'hidx_lt) :=
            List.getElem?_eq_getElem hidx_lt
          rw [this] at hidx_get
          have hr_eq := Option.some.inj hidx_get
          rw [← hr_eq]
          congr 1
        · have hj1 : k1.val ≤ j := by omega
          have hl2_s : j + count.val < s.val.length := by rw [hs_len]; exact hl2
          rw [hhigh j hj1 hjlt hl' hl2_s]
          simp only [hs_val, List.getElem_set_ne (by omega : k.val ≠ j + count.val)]
    · rename_i hge
      have hgev : ¬ (idx.val < len.val) := hge
      obtain rfl := ok_inj h
      exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩

theorem remove_ok {rows rows' : Slice assemble.Run} {len i count left : Usize}
    (h : assemble.remove rows len i count = ok (left, rows')) :
    left.val = len.val - count.val ∧
    rows'.val.length = rows.val.length ∧
    (∀ j, j < i.val → ∀ (hl : j < rows.val.length) (hl' : j < rows'.val.length),
      rows'.val[j]'hl' = rows.val[j]'hl) ∧
    (∀ j, i.val ≤ j → j + count.val < len.val → ∀ (hl' : j < rows'.val.length)
      (hl2 : j + count.val < rows.val.length),
      rows'.val[j]'hl' = rows.val[j + count.val]'hl2) := by
  unfold assemble.remove at h
  split at h
  · rename_i hz
    have hzv : count.val = 0 := by simp [hz]
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨by omega, rfl, fun _ _ _ _ => rfl, fun j _ _ _ _ => ?_⟩
    simp [hzv]
  · obtain ⟨rows1, hloop, h⟩ := bind_ok_inv h
    obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨hlen', hlow, hhigh⟩ := remove_loop_len len.val (by omega) hloop
    exact ⟨(sub_ok len count len1 hlen1).2, hlen', hlow, hhigh⟩

/-- The loop of `assemble.prune_below`: it passes every run that starts at or
below `ack` and stops at the first that starts above it. Of the runs passed,
each ends at or below `ack`, or is the last one passed and its end is the
`cut` the loop answers. -/
theorem prune_below_loop_ok {rows : Slice assemble.Run} {len drop d : Usize} {ack cut c : U64}
    {lo hi : Nat} (hok : SliceRunsOk rows.val len.val lo hi)
    (fuel : Nat) (hfuel : len.val - drop.val ≤ fuel) (hd_le : drop.val ≤ len.val)
    (hprev : ∀ m, m < drop.val → ∀ (hl : m < rows.val.length),
      (rows.val[m]'hl).start.val ≤ ack.val ∧
      ((rows.val[m]'hl).«end».val ≤ ack.val ∨
        (m + 1 = drop.val ∧ (rows.val[m]'hl).«end» = cut)))
    (h : assemble.prune_below_loop rows len ack drop cut = ok (d, c)) :
    drop.val ≤ d.val ∧ d.val ≤ len.val ∧
    (∀ m, m < d.val → ∀ (hl : m < rows.val.length),
      (rows.val[m]'hl).start.val ≤ ack.val ∧
      ((rows.val[m]'hl).«end».val ≤ ack.val ∨
        (m + 1 = d.val ∧ (rows.val[m]'hl).«end» = c))) ∧
    (d.val < len.val → ∀ (hl : d.val < rows.val.length),
      ack.val < (rows.val[d.val]'hl).start.val) := by
  induction fuel generalizing drop cut with
  | zero =>
    unfold assemble.prune_below_loop at h
    have hge : ¬ (drop < len) := fun hlt => by
      have : drop.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact ⟨Nat.le_refl _, hd_le, hprev, fun hlt _ => by omega⟩
  | succ fuel ih =>
    unfold assemble.prune_below_loop at h
    split at h
    · rename_i hlt
      have hltv : drop.val < len.val := hlt
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨hd_rlt, hd_get⟩ := slice_index_get rows drop r hr
      have hr_eq : ∀ (hl : drop.val < rows.val.length), rows.val[drop.val]'hl = r := by
        intro hl
        have := List.getElem?_eq_getElem hl
        rw [this] at hd_get; exact Option.some.inj hd_get
      split at h
      · rename_i hle
        have hlev : r.start.val ≤ ack.val := hle
        obtain ⟨cut1, hcut1, h⟩ := bind_ok_inv h
        obtain ⟨d1, hd1, h⟩ := bind_ok_inv h
        have hd1v : d1.val = drop.val + 1 := add_ok drop 1#usize d1 hd1
        have hcase : r.«end».val ≤ ack.val ∨ r.«end» = cut1 := by
          split at hcut1
          · exact Or.inr (ok_inj hcut1)
          · rename_i hng
            have : ¬ (ack.val < r.«end».val) := hng
            exact Or.inl (by omega)
        have hprev' : ∀ m, m < d1.val → ∀ (hl : m < rows.val.length),
            (rows.val[m]'hl).start.val ≤ ack.val ∧
            ((rows.val[m]'hl).«end».val ≤ ack.val ∨
              (m + 1 = d1.val ∧ (rows.val[m]'hl).«end» = cut1)) := by
          intro m hm hl
          by_cases hmd : m < drop.val
          · obtain ⟨hs, -⟩ := hprev m hmd hl
            refine ⟨hs, Or.inl ?_⟩
            have hgap := sliceRunsOk_lt_of_lt hok (i := m) (j := drop.val) hmd hltv
            rw [hr_eq] at hgap
            exact Nat.le_of_lt (Nat.lt_of_lt_of_le hgap hlev)
          · have hmeq : m = drop.val := by omega
            subst hmeq
            rw [hr_eq hl]
            exact ⟨hlev, hcase.imp id (fun e => ⟨hd1v.symm, e⟩)⟩
        obtain ⟨h1, h2, h3, h4⟩ := ih (drop := d1) (cut := cut1) (by omega) (by omega) hprev' h
        exact ⟨by omega, h2, h3, h4⟩
      · rename_i hgt
        have hgtv : ack.val < r.start.val := by
          have : ¬ (r.start.val ≤ ack.val) := hgt; omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
        exact ⟨Nat.le_refl _, hd_le, hprev, fun _ hl => by rw [hr_eq hl]; exact hgtv⟩
    · rename_i hge
      have hgev : ¬ (drop.val < len.val) := hge
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      exact ⟨Nat.le_refl _, hd_le, hprev, fun hlt _ => by omega⟩

/-- `assemble.prune_below` keeps the length of the rows. -/
theorem prune_below_len {rows rows' : Slice assemble.Run} {len left : Usize} {ack cut : U64}
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) :
    rows'.val.length = rows.val.length := by
  unfold assemble.prune_below at h
  obtain ⟨⟨drop, c⟩, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨left1, rows1⟩, hrem, h⟩ := bind_ok_inv h
  obtain ⟨-, hlen1, -, -⟩ := remove_ok hrem
  have he := ok_inj h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  exact hlen1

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
  unfold assemble.prune_below at h
  obtain ⟨⟨drop, c⟩, hloop, h⟩ := bind_ok_inv h
  obtain ⟨-, hdrop_le, hdropped, hdrop_gt⟩ :=
    prune_below_loop_ok hok len.val (by simp) (Nat.zero_le _) (fun _ hm _ => by simp at hm) hloop
  obtain ⟨⟨left1, rows1⟩, hrem, h⟩ := bind_ok_inv h
  obtain ⟨hleft1, hlen1, -, hs1⟩ := remove_ok hrem
  have he := ok_inj h
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := he
  refine ⟨drop.val, hdrop_le, hleft1, hlen1, fun j hj hl' => ?_, fun m hm hl => ?_, hdrop_gt⟩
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
  unfold assemble.Runs.prune_below at h
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  rw [hmut, bind_ok] at h
  obtain ⟨⟨⟨left, cut⟩, s1⟩, hp, h⟩ := bind_ok_inv h
  have hlen_eq : s1.length = (lw.view r.rows).length := by
    simpa [Slice.length] using prune_below_len hp
  have hv : lw.view (back s1) = s1 := hback s1 hlen_eq
  refine ⟨left, cut, s1, hp, ?_⟩
  change (if cut > r.dropped then ok ({ rows := back s1, len := left, dropped := cut } :
      assemble.Runs E) else ok { rows := back s1, len := left, dropped := r.dropped }) = ok r' at h
  split at h
  · rename_i hgt
    have hgtv : r.dropped.val < cut.val := hgt
    obtain rfl := ok_inj h
    refine ⟨rfl, hv, ?_⟩
    show cut.val = max r.dropped.val cut.val
    rw [Nat.max_def]; split <;> omega
  · rename_i hng
    have hngv : ¬ (r.dropped.val < cut.val) := hng
    obtain rfl := ok_inj h
    refine ⟨rfl, hv, ?_⟩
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

/-! ## `assemble.add_at` and `assemble.Runs.add` preserve `RunsInv` -/

private theorem first_from_loop_ok {rows : Slice assemble.Run} {len : Usize} {at_ : U64}
    {i res : Usize} (fuel : Nat) (hfuel : len.val - i.val ≤ fuel) (hi_le : i.val ≤ len.val)
    (hprev : ∀ k, k < i.val → ∀ (hl : k < rows.val.length),
      (rows.val[k]'hl).«end».val < at_.val)
    (h : assemble.first_from_loop rows len at_ i = ok res) :
    i.val ≤ res.val ∧ res.val ≤ len.val ∧
    (∀ k, k < res.val → ∀ (hl : k < rows.val.length),
      (rows.val[k]'hl).«end».val < at_.val) ∧
    (res.val < len.val → ∀ (hl : res.val < rows.val.length),
      at_.val ≤ (rows.val[res.val]'hl).«end».val) := by
  induction fuel generalizing i with
  | zero =>
    unfold assemble.first_from_loop at h
    have hge : ¬ (i < len) := fun hlt => by
      have : i.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain rfl := ok_inj h
    have hieq : i.val = len.val := by
      have : ¬ (i.val < len.val) := hge; omega
    exact ⟨hi_le, Nat.le_refl _, fun k hk hl => hprev k (by omega) hl, fun hlt _ => by omega⟩
  | succ fuel ih =>
    unfold assemble.first_from_loop at h
    split at h
    · rename_i hlt
      have hltv : i.val < len.val := hlt
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨hi_rlt, hi_get⟩ := slice_index_get rows i r hr
      have hr_eq : rows.val[i.val]'hi_rlt = r := by
        have := List.getElem?_eq_getElem hi_rlt
        rw [this] at hi_get; exact Option.some.inj hi_get
      split at h
      · rename_i hge
        have hgev : at_.val ≤ r.«end».val := hge
        obtain rfl := ok_inj h
        exact ⟨Nat.le_refl _, hi_le, hprev, fun _ hl => by rw [hr_eq]; exact hgev⟩
      · rename_i hlt_at
        have hlt_atv : r.«end».val < at_.val := by
          have : ¬ (at_.val ≤ r.«end».val) := hlt_at; omega
        obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
        have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
        have hprev' : ∀ k, k < i1.val → ∀ (hl : k < rows.val.length),
            (rows.val[k]'hl).«end».val < at_.val := by
          intro k hk hl
          by_cases hki : k < i.val
          · exact hprev k hki hl
          · have hkeq : k = i.val := by omega
            subst hkeq; rw [hr_eq]; exact hlt_atv
        obtain ⟨h1, h2, h3, h4⟩ := ih (i := i1) (by omega) (by omega) hprev' h
        exact ⟨by omega, h2, h3, h4⟩
    · rename_i hge
      have hgev : ¬ (i.val < len.val) := hge
      obtain rfl := ok_inj h
      have hieq : i.val = len.val := by omega
      exact ⟨hi_le, Nat.le_refl _, fun k hk hl => hprev k (by omega) hl, fun hlt _ => by omega⟩

private theorem insert_loop_ok {rows rows' : Slice assemble.Run} {i j : Usize}
    (fuel : Nat) (hfuel : j.val - i.val ≤ fuel) (hij : i.val ≤ j.val)
    (hj_lt : j.val < rows.val.length)
    (h : assemble.insert_loop rows i j = ok rows') :
    rows'.val.length = rows.val.length ∧
    (∀ k, k < i.val → ∀ (hl : k < rows.val.length) (hl' : k < rows'.val.length),
      rows'.val[k]'hl' = rows.val[k]'hl) ∧
    (∀ k, i.val < k → ∀ (_hk2 : k ≤ j.val) (hl' : k < rows'.val.length),
      rows'.val[k]'hl' = rows.val[k - 1]'(by omega)) ∧
    (∀ k, j.val < k → ∀ (hl : k < rows.val.length) (hl' : k < rows'.val.length),
      rows'.val[k]'hl' = rows.val[k]'hl) := by
  induction fuel generalizing rows j with
  | zero =>
    unfold assemble.insert_loop at h
    have hle : ¬ (j > i) := fun hgt => by
      have : i.val < j.val := hgt; omega
    simp only [hle, ↓reduceIte] at h
    obtain rfl := ok_inj h
    exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => by omega, fun _ _ _ _ => rfl⟩
  | succ fuel ih =>
    unfold assemble.insert_loop at h
    split at h
    · rename_i hgt
      have hgtv : i.val < j.val := hgt
      obtain ⟨j1, hj1, h⟩ := bind_ok_inv h
      have hj1v : j1.val = j.val - 1 := (sub_ok j 1#usize j1 hj1).2
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨hj1_lt, hj1_get⟩ := slice_index_get rows j1 r hr
      have hr_eq : rows.val[j1.val]'hj1_lt = r := by
        have := List.getElem?_eq_getElem hj1_lt
        rw [this] at hj1_get; exact Option.some.inj hj1_get
      obtain ⟨s, hs, h⟩ := bind_ok_inv h
      obtain ⟨hj_rlt, hs_val, hs_len⟩ := slice_update_ok rows s j r hs
      obtain ⟨hlen', hlow, hshift, hhi⟩ :=
        ih (rows := s) (j := j1) (by omega) (by omega) (by omega) h
      refine ⟨hlen'.trans hs_len, ?_, ?_, ?_⟩
      · intro k hk hl hl'
        have hl_s : k < s.val.length := by rw [hs_len]; exact hl
        rw [hlow k hk hl_s hl']
        simp only [hs_val, List.getElem_set_ne (by omega : j.val ≠ k)]
      · intro k hk1 hk2 hl'
        by_cases hkj : k = j.val
        · subst hkj
          have hgtj : j1.val < j.val := by omega
          have hl_s : j.val < s.val.length := by rw [hs_len]; exact hj_lt
          rw [hhi j.val hgtj hl_s hl']
          simp only [hs_val, List.getElem_set_self]
          rw [← hr_eq]
          congr 1
        · have hk2' : k ≤ j1.val := by omega
          rw [hshift k hk1 hk2' hl']
          simp only [hs_val, List.getElem_set_ne (by omega : j.val ≠ k - 1)]
      · intro k hk hl hl'
        have hgtj : j1.val < k := by omega
        have hl_s : k < s.val.length := by rw [hs_len]; exact hl
        rw [hhi k hgtj hl_s hl']
        simp only [hs_val, List.getElem_set_ne (by omega : j.val ≠ k)]
    · rename_i hle
      have hlev : ¬ (i.val < j.val) := hle
      obtain rfl := ok_inj h
      exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => by omega, fun _ _ _ _ => rfl⟩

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
  unfold assemble.insert at h
  dsimp only at h
  split at h
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨rfl, hok⟩
  · rename_i hlt_cap
    have hlt_capv : len.val < rows.val.length := by
      have : ¬ ((Slice.len rows).val ≤ len.val) := hlt_cap
      rw [Slice.len_val] at this; simp only [Slice.length] at this; omega
    obtain ⟨rows1, hloop, h⟩ := bind_ok_inv h
    obtain ⟨rows2, hupd, h⟩ := bind_ok_inv h
    obtain ⟨len1, hlen1, h⟩ := bind_ok_inv h
    have hlen1v : len1.val = len.val + 1 := add_ok len 1#usize len1 hlen1
    obtain ⟨h1, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    obtain ⟨hlen_l, hlow, hshift, -⟩ := insert_loop_ok len.val (by omega) hi_le hlt_capv hloop
    obtain ⟨hi_rlt, hupd_val, hupd_len⟩ := slice_update_ok rows1 rows2 i { start := start, «end» := stop } hupd
    have hlen_eq : rows2.val.length = rows.val.length := hupd_len.trans hlen_l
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

private theorem merge_from_loop_ok {rows : Slice assemble.Run} {len : Usize}
    {hi0 hi1 : U64} {gone0 gone1 j : Usize} {i lo hi : Nat}
    (fuel : Nat) (hfuel : len.val - j.val ≤ fuel)
    (hok : SliceRunsOk rows.val len.val lo hi)
    (_hi_lt : i < len.val)
    (hj_le : j.val ≤ len.val)
    (hj_ge : i + 1 + gone0.val = j.val ∨ (i + 1 + gone0.val < j.val ∧
      ∀ k, i + 1 + gone0.val ≤ k → ∀ (hk2 : k < j.val),
        hi0.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val))
    (hhi0_le : hi0.val ≤ hi)
    (h : assemble.merge_from_loop rows len hi0 gone0 j = ok (hi1, gone1)) :
    hi0.val ≤ hi1.val ∧ hi1.val ≤ hi ∧
    gone0.val ≤ gone1.val ∧ i + 1 + gone1.val ≤ len.val ∧
    (∀ k, i + 1 + gone1.val ≤ k → ∀ (hk2 : k < len.val),
      hi1.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val) := by
  induction fuel generalizing hi0 gone0 j with
  | zero =>
    unfold assemble.merge_from_loop at h
    have hge : ¬ (j < len) := fun hlt => by
      have : j.val < len.val := hlt; omega
    simp only [hge, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
    refine ⟨Nat.le_refl _, hhi0_le, Nat.le_refl _, by omega, fun k hk1 hk2 => ?_⟩
    rcases hj_ge with heq | ⟨_, hall⟩
    · omega
    · exact hall k hk1 (by omega)
  | succ fuel ih =>
    unfold assemble.merge_from_loop at h
    split at h
    · rename_i hlt
      have hltv : j.val < len.val := hlt
      obtain ⟨run, hrun, h⟩ := bind_ok_inv h
      obtain ⟨hj_rlt, hj_get⟩ := slice_index_get rows j run hrun
      have hrun_eq : rows.val[j.val]'hj_rlt = run := by
        have := List.getElem?_eq_getElem hj_rlt
        rw [this] at hj_get; exact Option.some.inj hj_get
      obtain ⟨⟨hi_next, gone_next⟩, hstep, h⟩ := bind_ok_inv h
      obtain ⟨j1, hj1, h⟩ := bind_ok_inv h
      have hj1v : j1.val = j.val + 1 := add_ok j 1#usize j1 hj1
      by_cases hle : run.start <= hi0
      · simp only [hle, ↓reduceIte] at hstep
        have hlev : run.start.val ≤ hi0.val := hle
        have hj_eq : i + 1 + gone0.val = j.val := by
          rcases hj_ge with heq | ⟨hlt_g, hall⟩
          · exact heq
          · have hprev := hall (j.val - 1) (by omega) (by omega)
            have hlt_r := sliceRunsOk_lt_of_lt hok (i := j.val - 1) (j := j.val) (by omega) hltv
            have hb_prev := (hok.bounds (j.val - 1) (by omega)).2.1
            rw [hrun_eq] at hlt_r
            omega
        obtain ⟨hi2, hhi2, hstep⟩ := bind_ok_inv hstep
        obtain ⟨g2, hg2, hstep⟩ := bind_ok_inv hstep
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        have hg2v : g2.val = gone0.val + 1 := add_ok gone0 1#usize g2 hg2
        have hhi2_ge : hi0.val ≤ hi2.val ∧ hi2.val ≤ hi := by
          split at hhi2
          · obtain rfl := ok_inj hhi2
            have hb := hok.bounds j.val hltv
            rw [hrun_eq] at hb
            have hgt : hi0.val < run.«end».val := ‹_›
            exact ⟨by omega, hb.2.2⟩
          · obtain rfl := ok_inj hhi2
            exact ⟨Nat.le_refl _, hhi0_le⟩
        obtain ⟨a1, a2, a3, a4, a5⟩ :=
          ih (hi0 := hi2) (gone0 := g2) (j := j1) (by omega) (by omega) (Or.inl (by omega)) hhi2_ge.2 h
        exact ⟨by omega, a2, by omega, a4, a5⟩
      · simp only [hle, ↓reduceIte] at hstep
        have hgtv : hi0.val < run.start.val := by
          have : ¬ (run.start.val ≤ hi0.val) := hle; omega
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hstep)
        have hj_ge' : i + 1 + gone0.val < j1.val ∧
            ∀ k (hk1 : i + 1 + gone0.val ≤ k) (hk2 : k < j1.val),
              hi0.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val := by
          refine ⟨by rcases hj_ge with h1 | ⟨h1, _⟩ <;> omega, fun k hk1 hk2 => ?_⟩
          by_cases hkj : k = j.val
          · subst hkj; rw [hrun_eq]; exact hgtv
          · rcases hj_ge with heq | ⟨_, hall⟩
            · omega
            · exact hall k hk1 (by omega)
        exact ih (hi0 := hi0) (gone0 := gone0) (j := j1) (by omega) (by omega) (Or.inr hj_ge') hhi0_le h
    · rename_i hge
      have hgev : ¬ (j.val < len.val) := hge
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj h)
      refine ⟨Nat.le_refl _, hhi0_le, Nat.le_refl _, by rcases hj_ge with h1 | ⟨h1, _⟩ <;> omega,
        fun k hk1 hk2 => ?_⟩
      rcases hj_ge with heq | ⟨_, hall⟩
      · omega
      · exact hall k hk1 (by omega)

private theorem merge_at_inv {rows rows' : Slice assemble.Run} {len i left : Usize}
    {stop : U64} {lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (hi_lt : i.val < len.val)
    (hhi : stop.val ≤ hi)
    (hmerge :
      (do
        let ((hi1, left1), rows1) ← assemble.merge_from rows len i stop
        let (r1, back) ← Slice.index_mut_usize rows1 i
        let rows2 := back { r1 with «end» := hi1 }
        ok ((some i, left1), rows2)) = ok ((some i, left), rows')) :
    rows'.val.length = rows.val.length ∧ SliceRunsOk rows'.val left.val lo hi := by
  obtain ⟨⟨⟨hi1, left1⟩, rows1⟩, hm, h⟩ := bind_ok_inv hmerge
  obtain ⟨⟨r1, back⟩, hmut, h⟩ := bind_ok_inv h
  unfold Slice.index_mut_usize at hmut
  obtain ⟨x, hx, hmut⟩ := bind_ok_inv hmut
  obtain ⟨hi_r1, hx_get⟩ := slice_index_get rows1 i x hx
  have hx_eq : rows1.val[i.val]'hi_r1 = x := by
    have := List.getElem?_eq_getElem hi_r1
    rw [this] at hx_get; exact Option.some.inj hx_get
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
  obtain ⟨h1, rfl⟩ := Prod.mk.inj (ok_inj h)
  obtain ⟨-, rfl⟩ := Prod.mk.inj h1
  unfold assemble.merge_from at hm
  obtain ⟨ri, hri, hm⟩ := bind_ok_inv hm
  obtain ⟨hi_rlt, hri_get⟩ := slice_index_get rows i ri hri
  have hri_eq : rows.val[i.val]'hi_rlt = ri := by
    have := List.getElem?_eq_getElem hi_rlt
    rw [this] at hri_get; exact Option.some.inj hri_get
  obtain ⟨hi0, hhi0, hm⟩ := bind_ok_inv hm
  have hhi0v : hi0.val = max stop.val ri.«end».val := max64_val hhi0
  obtain ⟨j0, hj0, hm⟩ := bind_ok_inv hm
  have hj0v : j0.val = i.val + 1 := add_ok i 1#usize j0 hj0
  obtain ⟨⟨hi1', gone⟩, hmloop, hm⟩ := bind_ok_inv hm
  obtain ⟨i1, hi1_add, hm⟩ := bind_ok_inv hm
  have hi1_addv : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1_add
  obtain ⟨⟨left2, rows2⟩, hrem, hm⟩ := bind_ok_inv hm
  obtain ⟨h2, hrows_eq⟩ := Prod.mk.inj (ok_inj hm)
  obtain ⟨hhi1_eq, hleft_eq2⟩ := Prod.mk.inj h2
  subst hhi1_eq hleft_eq2 hrows_eq
  have hbi := hok.bounds i.val hi_lt
  rw [hri_eq] at hbi
  have hhi0_le : hi0.val ≤ hi := by omega
  obtain ⟨hhi1_ge, hhi1_le, -, hgone_le, htail_gt⟩ :=
    merge_from_loop_ok len.val (by omega) hok hi_lt (by omega) (Or.inl (by simp [hj0v])) hhi0_le hmloop
  obtain ⟨hleft_eq, hlen1, hlow1, hhigh1⟩ := remove_ok hrem
  have hval2 : (Slice.set rows2 i { x with «end» := hi1' }).val =
      rows2.val.set i.val { x with «end» := hi1' } := Slice.set_val_eq _ _ _
  have hlen2 : (Slice.set rows2 i { x with «end» := hi1' }).val.length = rows.val.length := by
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
  unfold assemble.add_at at h
  split at h
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj (ok_inj h)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨rfl, hok⟩
  · rename_i hlt_ord
    have hord : start.val < stop.val := by
      have : ¬ (stop.val ≤ start.val) := hlt_ord; omega
    obtain ⟨i, hff, h⟩ := bind_ok_inv h
    obtain ⟨-, hi_le, hprev, hge_i⟩ :=
      first_from_loop_ok len.val (by omega) (Nat.zero_le _) (fun _ hk _ => by simp at hk) hff
    split at h
    · rename_i hieq
      subst hieq
      exact insert_inv hok hi_le hprev (fun hlt _ => by omega) hlo hord hhi h
    · rename_i hine
      have hi_lt : i.val < len.val := by
        have : i.val ≠ len.val := fun heq => hine (UScalar.eq_of_val_eq heq)
        omega
      obtain ⟨r, hr, h⟩ := bind_ok_inv h
      obtain ⟨hi_rlt, hr_get⟩ := slice_index_get rows i r hr
      have hr_eq : rows.val[i.val]'hi_rlt = r := by
        have := List.getElem?_eq_getElem hi_rlt
        rw [this] at hr_get; exact Option.some.inj hr_get
      split at h
      · rename_i hstop_lt
        have hstop_ltv : stop.val < r.start.val := hstop_lt
        exact insert_inv hok hi_le hprev (fun _ hl => by rw [hr_eq]; exact hstop_ltv) hlo hord hhi h
      · rename_i hstop_ge
        have hstop_gev : r.start.val ≤ stop.val := by
          have : ¬ (stop.val < r.start.val) := hstop_ge; omega
        split at h
        · rename_i hstart_lt
          have hstart_ltv : start.val < r.start.val := hstart_lt
          obtain ⟨⟨r1, back⟩, hmut, h⟩ := bind_ok_inv h
          unfold Slice.index_mut_usize at hmut
          obtain ⟨x, hx, hmut⟩ := bind_ok_inv hmut
          rw [hr] at hx
          obtain rfl := ok_inj hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmut)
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
          have hat_eq : at_ = some i := by
            obtain ⟨_, _, h1⟩ := bind_ok_inv h
            obtain ⟨_, _, h2⟩ := bind_ok_inv h1
            exact (Prod.mk.inj (Prod.mk.inj (ok_inj h2)).1).1.symm
          subst hat_eq
          obtain ⟨hlen2, hok2⟩ := merge_at_inv hok1 hi_lt hhi h
          exact ⟨hlen2.trans hlen1, hok2⟩
        · have hat_eq : at_ = some i := by
            obtain ⟨_, _, h1⟩ := bind_ok_inv h
            obtain ⟨_, _, h2⟩ := bind_ok_inv h1
            exact (Prod.mk.inj (Prod.mk.inj (ok_inj h2)).1).1.symm
          subst hat_eq
          exact merge_at_inv hok hi_lt hhi h

theorem runs_add_at_result {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (r : assemble.Runs E) (start stop : U64)
    {rows updated : Slice assemble.Run} {back : Slice assemble.Run → E}
    {at_ : Option Usize} {len : Usize}
    (read : eM.as_mut r.rows = ok (rows, back))
    (added : assemble.add_at rows r.len start stop = ok ((at_, len), updated)) :
    let dropped := if core.option.Option.is_none at_ && decide (start < stop) then
      if r.dropped < stop then stop else r.dropped
    else r.dropped
    assemble.Runs.add_at eR eM r start stop =
      ok (at_, { r with rows := back updated, len, dropped }) := by
  unfold assemble.Runs.add_at
  simp only [read, added, bind_ok, uncurry_apply_pair]
  split
  · unfold seq.max64
    split <;> simp only [bind_ok]
  · rfl

theorem runs_add_at_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (at_ : Option Usize)
    (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (h : assemble.Runs.add_at eR eM r start stop = ok (at_, r')) :
    RunsInv lw r' lo hi ∧
    (lw.view r'.rows).length = (lw.view r.rows).length := by
  unfold assemble.Runs.add_at at h
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  rw [hmut, bind_ok] at h
  obtain ⟨⟨⟨nativeIndex, left⟩, s1⟩, hadd, h⟩ := bind_ok_inv h
  simp only [uncurry_apply_pair] at h
  obtain ⟨hlen_eq, hok'⟩ := assemble_add_at_inv (runsInv_to_sliceRunsOk hinv) hlo hhi hadd
  have hlen_eq' : s1.length = (lw.view r.rows).length := by
    simpa [Slice.length] using hlen_eq
  have hv : lw.view (back s1) = s1 := hback s1 hlen_eq'
  have hok_view : SliceRunsOk (lw.view (back s1)).val left.val lo hi := by
    rw [hv]; exact hok'
  have preserved (dropped : U64) :
      RunsInv lw { r with rows := back s1, len := left, dropped } lo hi ∧
      (lw.view (back s1)).length = (lw.view r.rows).length :=
    ⟨sliceRunsOk_to_runsInv hok_view, by rw [hv]; exact hlen_eq'⟩
  split at h
  · obtain ⟨dropped, _, h⟩ := bind_ok_inv h
    obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact preserved dropped
  · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
    exact preserved r.dropped

theorem runs_add_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (b : Bool)
    (start stop : U64) (lo hi : Nat)
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (h : assemble.Runs.add eR eM r start stop = ok (b, r')) :
    RunsInv lw r' lo hi ∧
    (lw.view r'.rows).length = (lw.view r.rows).length := by
  unfold assemble.Runs.add at h
  obtain ⟨⟨at_, result⟩, added, h⟩ := bind_ok_inv h
  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
  exact runs_add_at_inv lw r result at_ start stop lo hi hinv hlo hhi added

/-! ## `arrive.Conn.ingest_sack` preserves `SackBoardInv` -/

/-- Per-connection SACK scoreboard invariant (`c.sacked` on lawful storage `lw`,
discontiguous `Apart`, every run inside `[c.incarnation.send.una + 1, c.incarnation.send.max]`):
every run starts above SND.UNA, so SND.UNA itself is never SACKed (RFC 2883: a block at or
below the cumulative ACK reports duplicates; native `Runs::prune_below` drops every run
starting at or below the new SND.UNA, and `ingest_sack_blocks` records only blocks whose
left edge is above it). -/
abbrev SackBoardInv {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (c : conn.Conn B E) : Prop :=
  RunsInv lw c.sacked (c.incarnation.send.una.val + 1) c.incarnation.send.max.val

/-- The scoreboard invariant read with the weaker lower bound SND.UNA. -/
theorem SackBoardInv.runs {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E} (h : SackBoardInv lw c) :
    RunsInv lw c.sacked c.incarnation.send.una.val c.incarnation.send.max.val :=
  runsInv_mono h (Nat.le_succ _) (Nat.le_refl _)

/-- Every run of the board starts above SND.UNA. -/
theorem SackBoardInv.above {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E} (h : SackBoardInv lw c) :
    ∀ x ∈ boardOf (lw.view c.sacked.rows) c.sacked.len, c.incarnation.send.una.val < x.1 :=
  fun x hx => Nat.lt_of_succ_le (h.within x hx).1

/-- Frame: a step that keeps the scoreboard and SND.UNA and does not lower SND.MAX keeps
the invariant. -/
theorem SackBoardInv.frame {B B' E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E} {c' : conn.Conn B' E}
    (h : SackBoardInv lw c) (hs : c'.sacked = c.sacked)
    (hU : c'.incarnation.send.una = c.incarnation.send.una)
    (hM : c.incarnation.send.max.val ≤ c'.incarnation.send.max.val) : SackBoardInv lw c' := by
  unfold SackBoardInv
  rw [hs, hU]
  exact runsInv_mono h (Nat.le_refl _) hM

/-- An empty board holds the invariant at any SND.UNA and SND.MAX. -/
theorem SackBoardInv.of_len_zero {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {c : conn.Conn B E}
    (hcap : c.sacked.len.val ≤ (lw.view c.sacked.rows).length) (h0 : c.sacked.len.val = 0) :
    SackBoardInv lw c :=
  have hb : boardOf (lw.view c.sacked.rows) c.sacked.len = [] := by simp [boardOf, h0]
  ⟨hcap, by rw [hb]; trivial, fun _ hx => by rw [hb] at hx; cases hx⟩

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

private theorem ingest_sack_loop_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    (a : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (limit : Usize) (fuel : Nat) (s s' : conn.Sending) (r r' : assemble.Runs E)
    (inspectNew : Bool) (last : U64) (covered learned covered' learned' : Bool)
    (i : Usize) (hfuel : limit.val - i.val ≤ fuel)
    (hinv : RunsInv lw r (s.una.val + 1) s.max.val)
    (h : arrive.Conn.ingest_sack_blocks_loop eR eM s r a inspectNew limit last
      covered i learned = ok (s', r', covered', learned')) :
    s' = s ∧ RunsInv lw r' (s.una.val + 1) s.max.val ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  induction fuel generalizing r covered learned i with
  | zero =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    have hge : ¬ (i < limit) := fun hlt => by
      have : i.val < limit.val := hlt
      omega
    simp only [hge, ↓reduceIte] at h
    have hs := Prod.mk.inj (ok_inj h)
    have hr := (Prod.mk.inj hs.2).1
    rw [← hr]
    exact ⟨hs.1.symm, hinv, rfl⟩
  | succ fuel ih =>
    unfold arrive.Conn.ingest_sack_blocks_loop at h
    split at h
    · rename_i hlt
      have hltv : i.val < limit.val := hlt
      obtain ⟨blk, -, h⟩ := bind_ok_inv h
      obtain ⟨left, -, h⟩ := bind_ok_inv h
      obtain ⟨right, -, h⟩ := bind_ok_inv h
      obtain ⟨⟨next, seen, new⟩, hnext, h⟩ := bind_ok_inv h
      obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
      have hi1v : i1.val = i.val + 1 := add_ok i 1#usize i1 hi1
      have hnext_inv : RunsInv lw next (s.una.val + 1) s.max.val ∧
          (lw.view next.rows).length = (lw.view r.rows).length := by
        split at hnext
        · rename_i hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨⟨hgt, _⟩, hle_max⟩ := hcond
          have hgtv : s.una.val < left.val := hgt
          have hle_maxv : right.val ≤ s.max.val := hle_max
          obtain ⟨isNew, hisNew, hnext⟩ := bind_ok_inv hnext
          have hkeep : isNew.1 = r := by
            split at hisNew
            · split at hisNew
              · exact congrArg Prod.fst (ok_inj hisNew).symm
              · obtain ⟨m, -, hisNew⟩ := bind_ok_inv hisNew
                obtain ⟨⟨h0, h1⟩, -, hisNew⟩ := bind_ok_inv hisNew
                exact congrArg Prod.fst (ok_inj hisNew).symm
            · exact congrArg Prod.fst (ok_inj hisNew).symm
          obtain ⟨⟨added, nextRuns⟩, hadd, hnext⟩ := bind_ok_inv hnext
          rw [hkeep] at hadd
          have hrows : nextRuns = next := (Prod.mk.inj (ok_inj hnext)).1
          rw [← hrows]
          exact runs_add_inv lw r nextRuns added left right (s.una.val + 1) s.max.val
            hinv (by omega) hle_maxv hadd
        · have hrows : r = next := (Prod.mk.inj (ok_inj hnext)).1
          rw [← hrows]
          exact ⟨hinv, rfl⟩
      obtain ⟨hs, hnext', hcap⟩ :=
        ih (r := next) (covered := seen) (learned := new) (i := i1)
          (by omega) hnext_inv.1 h
      exact ⟨hs, hnext', hcap.trans hnext_inv.2⟩
    · have hs := Prod.mk.inj (ok_inj h)
      have hr := (Prod.mk.inj hs.2).1
      rw [← hr]
      exact ⟨hs.1.symm, hinv, rfl⟩

private theorem refresh_cold_mask_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E)
    (h : conn.Conn.refresh_cold_mask iR iM eR eM c = ok c') :
    c'.sacked = c.sacked ∧ c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = c.incarnation.state := by
  unfold conn.Conn.refresh_cold_mask at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨state, _⟩, selected, h⟩ := bind_ok_inv h
  have same : state = c.incarnation.state := by
    cases st : c.incarnation.state <;> rw [st] at selected <;>
      exact (Prod.mk.inj (ok_inj selected)).1.symm
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  cases (ok_inj h)
  exact ⟨rfl, rfl, rfl, same⟩

private theorem ep_round_check_preserves {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c c' : conn.Conn B E) (covered : Bool)
    (h : arrive.Conn.ep_round_check iR iM eR eM c covered = ok c') :
    c'.sacked = c.sacked ∧ c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = c.incarnation.state := by
  unfold arrive.Conn.ep_round_check at h
  cases hrp : c.incarnation.congestion.repair <;> simp only [hrp, bind_ok, uncurry_apply_pair] at h <;>
  split at h <;> obtain rfl := ok_inj h <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- `arrive.Conn.ingest_sack_blocks` preserves `SackBoardInv` (`RunsInv lw c.sacked
c.incarnation.send.una.val c.incarnation.send.max.val`) and leaves `send`, `recv`, `state`, and the
scoreboard backing capacity unchanged. -/
theorem ingest_sack_inv {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM)
    (c c' : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspectNew learned : Bool)
    (hinv : SackBoardInv lw c)
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspectNew =
      ok (learned, c')) :
    SackBoardInv lw c' ∧
    c'.incarnation.send = c.incarnation.send ∧ c'.incarnation.recv = c.incarnation.recv ∧ c'.incarnation.state = c.incarnation.state ∧
    (lw.view c'.sacked.rows).length = (lw.view c.sacked.rows).length := by
  unfold arrive.Conn.ingest_sack_blocks at h
  obtain ⟨cnt, -, h⟩ := bind_ok_inv h
  obtain ⟨limit, -, h⟩ := bind_ok_inv h
  obtain ⟨⟨s, r, covered, wasLearned⟩, hloop, h⟩ := bind_ok_inv h
  obtain ⟨rfl, hinv1, hcap⟩ :=
    ingest_sack_loop_inv lw sack limit limit.val c.incarnation.send s c.sacked r inspectNew
      c.incarnation.send_cold.ep_last_seq false false covered wasLearned
      0#usize (by simp) hinv hloop
  cases hc : c.incarnation.congestion.recovery <;> simp [hc] at h
  · obtain ⟨out, hout, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (ok_inj h)).2
    subst out
    obtain ⟨hr, hs, hrecv, hstate⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ hout
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1,
      hs, hrecv, hstate, by rw [show c'.sacked = r from hr]; exact hcap⟩
  · obtain ⟨round, hround, h⟩ := bind_ok_inv h
    obtain ⟨out, hout, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (ok_inj h)).2
    subst out
    obtain ⟨hr1, hs1, hrecv1, hstate1⟩ := ep_round_check_preserves iR iM eR eM _ _ covered hround
    obtain ⟨hr2, hs2, hrecv2, hstate2⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ hout
    have hr : c'.sacked = r := hr2.trans hr1
    have hs : c'.incarnation.send = c.incarnation.send := hs2.trans hs1
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1, hs, hrecv2.trans hrecv1, hstate2.trans hstate1,
      by rw [hr]; exact hcap⟩
  · obtain ⟨out, hout, h⟩ := bind_ok_inv h
    have hEq := (Prod.mk.inj (ok_inj h)).2
    subst out
    obtain ⟨hr, hs, hrecv, hstate⟩ := refresh_cold_mask_preserves iR iM eR eM _ _ hout
    exact ⟨by unfold SackBoardInv; rw [hr, hs]; exact hinv1,
      hs, hrecv, hstate, by rw [show c'.sacked = r from hr]; exact hcap⟩

/-! ## Direct 1-line bridge to `TcpLayerSegmentOut` / `TcpLayerSegmentFin` `hlost` -/

/-- Directly discharges the exact `hlost` hypothesis of
`TcpLayerSegmentOut.plan_ok`, `TcpLayerSegmentOut.segment_out_rfc`,
`TcpLayerSegmentFin.segment_fin_rfc`, and `TcpLayerSegmentFin.fin_after_close_rfc`
from `SackBoardInv`. -/
theorem hlost_of_sack_inv {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) {c : conn.Conn B E}
    (hinv : SackBoardInv lw c) :
    c.incarnation.resend = conn.Resend.Lost →
      ∃ lw' : PoolProofs.Lawful eR eM,
        Apart (boardOf (lw'.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ boardOf (lw'.view c.sacked.rows) c.sacked.len, r.2 ≤ c.incarnation.send.max.val :=
  fun _ => ⟨lw, hinv.apart, fun r hr => (hinv.within r hr).2⟩

#print axioms runs_clear_inv
#print axioms runs_prune_below_inv
#print axioms runs_prune_below_inv_above
#print axioms SackBoardInv.frame
#print axioms runs_add_inv
#print axioms ingest_sack_inv
#print axioms hlost_of_sack_inv

end TcpLayerSackInv

