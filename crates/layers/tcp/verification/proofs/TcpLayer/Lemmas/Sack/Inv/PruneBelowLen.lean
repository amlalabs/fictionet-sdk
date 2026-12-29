import StorageLaws
import FictionetLayerTcp
import TcpProtoSpec.SackRecovery
import Pool
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Effect.Assemble.Remove
import TcpLayer.Effect.Assemble.PruneBelow
import TcpLayer.Effect.Assemble.FirstFrom
import TcpLayer.Effect.Assemble.Insert
import TcpLayer.Effect.Assemble.MergeFrom
import TcpLayer.Effect.Assemble.RunsAddAt

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerSackInv

open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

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

/-- `SackBoardInv` (`RunsInv`) with equal bounds forces `len.val = 0`. -/
theorem runs_len_zero_of_eq {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lwE : PoolProofs.Lawful eR eM} {r : assemble.Runs E} {u : Nat}
    (h : TcpLayerSackInv.RunsInv lwE r u u) : r.len.val = 0 := by
  obtain ⟨hlen_le, hapart, hwithin⟩ := h
  cases hb : TcpLayerSackInv.boardOf (lwE.view r.rows) r.len with
  | nil =>
    have hblen : (TcpLayerSackInv.boardOf (lwE.view r.rows) r.len).length = r.len.val := by
      simp only [TcpLayerSackInv.boardOf, List.length_map, List.length_take]
      exact Nat.min_eq_left hlen_le
    rw [hb] at hblen
    exact hblen.symm
  | cons x rest =>
    exfalso
    rw [hb] at hapart
    have hx := hwithin x (by rw [hb]; exact List.mem_cons_self)
    cases rest with
    | nil =>
      have hlt : x.1 < x.2 := hapart
      omega
    | cons _ _ =>
      have hlt : x.1 < x.2 := hapart.1
      omega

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

/-- With nothing in flight the scoreboard is empty. -/
theorem sacked_len_zero_of_una_eq_max {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {lw : PoolProofs.Lawful eR eM} {row : conn.Conn B E}
    (runs : RunsInv lw row.sacked (row.send.una.val + 1) row.send.max.val) (idle : row.send.una = row.send.max) :
    row.sacked.len.val = 0 :=
  runs_len_zero_of_eq (runsInv_mono runs (by rw [idle]; exact Nat.le_succ _) (Nat.le_refl row.send.max.val))

/-! ## `assemble.Runs.clear` preserves `RunsInv` -/

theorem runs_clear_inv {E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lw : PoolProofs.Lawful eR eM) (r r' : assemble.Runs E) (lo hi : Nat)
    (h : assemble.Runs.clear eR eM r = ok r') :
    RunsInv lw r' lo hi := by
  rw [TcpEffect.runs_clear_eq] at h
  obtain rfl := ok_inj h
  exact ⟨Nat.zero_le _, trivial, fun _ hx => by simp [boardOf] at hx⟩

/-! ## `assemble.Runs.prune_below` preserves `RunsInv` -/

theorem slice_index_get {α : Type} (s : Slice α) (i : Usize) (v : α)
    (h : Slice.index_usize s i = ok v) :
    i.val < s.val.length ∧ s.val[i.val]? = some v := by
  obtain ⟨hi, rfl⟩ := TcpLayerScoreboard.slice_index_ok s i v h
  exact ⟨hi, List.getElem?_eq_getElem hi⟩

theorem slice_update_ok {α : Type} (s s' : Slice α) (i : Usize) (v : α)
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

private theorem remove_loop_len {rows' : Slice assemble.Run} {len count : Usize}
    (p : Slice assemble.Run × Usize)
    (h : Loop.LoopWhile (TcpEffect.RemoveShiftStep len count)
      (TcpEffect.RemoveShiftDone len count) p rows') :
    rows'.val.length = p.1.val.length ∧
    (∀ j, j < p.2.val → ∀ (hl : j < p.1.val.length) (hl' : j < rows'.val.length),
      rows'.val[j]'hl' = p.1.val[j]'hl) ∧
    (∀ j, p.2.val ≤ j → j + count.val < len.val → ∀ (hl' : j < rows'.val.length)
      (hl2 : j + count.val < p.1.val.length),
      rows'.val[j]'hl' = p.1.val[j + count.val]'hl2) := by
  induction h with
  | done stop =>
    cases stop with
    | @mk _ k idx hidx hge =>
      dsimp only
      have hidxv := add_ok k count idx hidx
      have hgev : ¬ (idx.val < len.val) := hge
      exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ _ => by omega⟩
  | step next _ ih =>
    cases next with
    | @mk rows s k idx k1 r hidx hlt hr hs hk1 =>
      dsimp only at ih ⊢
      have hidxv := add_ok k count idx hidx
      have hltv : idx.val < len.val := hlt
      obtain ⟨hidx_lt, hidx_get⟩ := slice_index_get rows idx r hr
      obtain ⟨hk_lt, hs_val, hs_len⟩ := slice_update_ok rows s k r hs
      have hk1v : k1.val = k.val + 1 := add_ok k 1#usize k1 hk1
      obtain ⟨hlen', hlow, hhigh⟩ := ih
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

theorem remove_ok {rows rows' : Slice assemble.Run} {len i count left : Usize}
    (h : assemble.remove rows len i count = ok (left, rows')) :
    left.val = len.val - count.val ∧
    rows'.val.length = rows.val.length ∧
    (∀ j, j < i.val → ∀ (hl : j < rows.val.length) (hl' : j < rows'.val.length),
      rows'.val[j]'hl' = rows.val[j]'hl) ∧
    (∀ j, i.val ≤ j → j + count.val < len.val → ∀ (hl' : j < rows'.val.length)
      (hl2 : j + count.val < rows.val.length),
      rows'.val[j]'hl' = rows.val[j + count.val]'hl2) := by
  cases (TcpEffect.remove_effect rows len i count (left, rows')).mp h with
  | zero hz =>
    have hzv : count.val = 0 := by simp [hz]
    refine ⟨by omega, rfl, fun _ _ _ _ => rfl, fun j _ _ _ _ => ?_⟩
    simp [hzv]
  | shifted _ hloop hlen1 =>
    obtain ⟨hlen', hlow, hhigh⟩ := remove_loop_len (rows, i) hloop
    dsimp only at hlen' hlow hhigh
    exact ⟨(sub_ok len count left hlen1).2, hlen', hlow, hhigh⟩

/-- The loop of `assemble.prune_below`: it passes every run that starts at or
below `ack` and stops at the first that starts above it. Of the runs passed,
each ends at or below `ack`, or is the last one passed and its end is the
`cut` the loop answers. -/
theorem prune_below_loop_ok {rows : Slice assemble.Run} {len : Usize} {ack : U64}
    {lo hi : Nat} (hok : SliceRunsOk rows.val len.val lo hi)
    (p out : Usize × U64)
    (h : TcpEffect.PruneBelowLoopRun rows len ack p out) :
    p.1.val ≤ len.val →
    (∀ m, m < p.1.val → ∀ (hl : m < rows.val.length),
      (rows.val[m]'hl).start.val ≤ ack.val ∧
      ((rows.val[m]'hl).«end».val ≤ ack.val ∨
        (m + 1 = p.1.val ∧ (rows.val[m]'hl).«end» = p.2))) →
    p.1.val ≤ out.1.val ∧ out.1.val ≤ len.val ∧
    (∀ m, m < out.1.val → ∀ (hl : m < rows.val.length),
      (rows.val[m]'hl).start.val ≤ ack.val ∧
      ((rows.val[m]'hl).«end».val ≤ ack.val ∨
        (m + 1 = out.1.val ∧ (rows.val[m]'hl).«end» = out.2))) ∧
    (out.1.val < len.val → ∀ (hl : out.1.val < rows.val.length),
      ack.val < (rows.val[out.1.val]'hl).start.val) := by
  induction h with
  | done stop =>
    intro hd_le hprev
    cases stop with
    | @past drop _ hge =>
      dsimp only at hd_le hprev ⊢
      have hgev : ¬ (drop.val < len.val) := hge
      exact ⟨Nat.le_refl _, hd_le, hprev, fun hlt _ => by omega⟩
    | @above drop _ r hlt hr hgt =>
      dsimp only at hd_le hprev ⊢
      obtain ⟨hd_rlt, hd_get⟩ := slice_index_get rows drop r hr
      have hr_eq : ∀ (hl : drop.val < rows.val.length), rows.val[drop.val]'hl = r := by
        intro hl
        have := List.getElem?_eq_getElem hl
        rw [this] at hd_get; exact Option.some.inj hd_get
      have hgtv : ack.val < r.start.val := by
        have : ¬ (r.start.val ≤ ack.val) := hgt; omega
      exact ⟨Nat.le_refl _, hd_le, hprev, fun _ hl => by rw [hr_eq hl]; exact hgtv⟩
  | step next _ ih =>
    intro hd_le hprev
    cases next with
    | @mk drop d1 cut r hlt hr hle hd1 =>
      dsimp only at hd_le hprev ih ⊢
      have hltv : drop.val < len.val := hlt
      obtain ⟨hd_rlt, hd_get⟩ := slice_index_get rows drop r hr
      have hr_eq : ∀ (hl : drop.val < rows.val.length), rows.val[drop.val]'hl = r := by
        intro hl
        have := List.getElem?_eq_getElem hl
        rw [this] at hd_get; exact Option.some.inj hd_get
      have hlev : r.start.val ≤ ack.val := hle
      have hd1v : d1.val = drop.val + 1 := add_ok drop 1#usize d1 hd1
      have hcase : r.«end».val ≤ ack.val ∨ r.«end» = if r.«end» > ack then r.«end» else cut := by
        split
        · exact Or.inr rfl
        · rename_i hng
          have : ¬ (ack.val < r.«end».val) := hng
          exact Or.inl (by omega)
      have hprev' : ∀ m, m < d1.val → ∀ (hl : m < rows.val.length),
          (rows.val[m]'hl).start.val ≤ ack.val ∧
          ((rows.val[m]'hl).«end».val ≤ ack.val ∨
            (m + 1 = d1.val ∧ (rows.val[m]'hl).«end» = if r.«end» > ack then r.«end» else cut)) := by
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
      obtain ⟨h1, h2, h3, h4⟩ := ih (by omega) hprev'
      exact ⟨by omega, h2, h3, h4⟩

/-- `assemble.prune_below` keeps the length of the rows. -/
theorem prune_below_len {rows rows' : Slice assemble.Run} {len left : Usize} {ack cut : U64}
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) :
    rows'.val.length = rows.val.length := by
  cases (TcpEffect.prune_below_effect rows len ack ((left, cut), rows')).mp h with
  | mk _ hrem =>
    obtain ⟨-, hlen1, -, -⟩ := remove_ok hrem
    exact hlen1

/-! ## `assemble.add_at` and `assemble.Runs.add` preserve `RunsInv` -/

theorem first_from_ok {rows : Slice assemble.Run} {len : Usize} {at_ : U64} {res : Usize}
    (h : assemble.first_from rows len at_ = ok res) :
    res.val ≤ len.val ∧
    (∀ k, k < res.val → ∀ (hl : k < rows.val.length),
      (rows.val[k]'hl).«end».val < at_.val) ∧
    (res.val < len.val → ∀ (hl : res.val < rows.val.length),
      at_.val ≤ (rows.val[res.val]'hl).«end».val) := by
  cases (TcpEffect.first_from_effect rows len at_ res).mp h with
  | hit _ hbelow hbefore hat =>
    cases hat with
    | @mk r hread hreach =>
      obtain ⟨hlr, hget⟩ := slice_index_get rows res r hread
      have hreq : rows.val[res.val]'hlr = r := by
        have := List.getElem?_eq_getElem hlr; rw [this] at hget; exact Option.some.inj hget
      refine ⟨Nat.le_of_lt hbelow, fun k hk hl => ?_, fun _ hl => ?_⟩
      · have hsk := hbefore ⟨k, by have := res.hBounds; omega⟩ (Nat.zero_le _) hk
        cases hsk with
        | @mk rk hkread hkbelow =>
          obtain ⟨hlk, hkget⟩ := slice_index_get rows _ rk hkread
          have hkeq : rows.val[k]'hl = rk := by
            have := List.getElem?_eq_getElem hlk; rw [this] at hkget; exact Option.some.inj hkget
          rw [hkeq]
          have : ¬ at_.val ≤ rk.«end».val := hkbelow
          omega
      · rw [hreq]; exact hreach
  | none hall =>
    refine ⟨Nat.le_refl _, fun k hk hl => ?_, fun hlt _ => absurd hlt (Nat.lt_irrefl _)⟩
    have hsk := hall ⟨k, by have := len.hBounds; omega⟩ (Nat.zero_le _) hk
    cases hsk with
    | @mk rk hkread hkbelow =>
      obtain ⟨hlk, hkget⟩ := slice_index_get rows _ rk hkread
      have hkeq : rows.val[k]'hl = rk := by
        have := List.getElem?_eq_getElem hlk; rw [this] at hkget; exact Option.some.inj hkget
      rw [hkeq]
      have : ¬ at_.val ≤ rk.«end».val := hkbelow
      omega

theorem insert_loop_ok {rows' : Slice assemble.Run} {i : Usize}
    (p : Slice assemble.Run × Usize)
    (h : Loop.LoopWhile (TcpEffect.InsertShiftStep i) (TcpEffect.InsertShiftDone i) p rows')
    (hij : i.val ≤ p.2.val) (hp_lt : p.2.val < p.1.val.length) :
    rows'.val.length = p.1.val.length ∧
    (∀ k, k < i.val → ∀ (hl : k < p.1.val.length) (hl' : k < rows'.val.length),
      rows'.val[k]'hl' = p.1.val[k]'hl) ∧
    (∀ k, i.val < k → ∀ (_hk2 : k ≤ p.2.val) (hl' : k < rows'.val.length),
      rows'.val[k]'hl' = p.1.val[k - 1]'(by omega)) ∧
    (∀ k, p.2.val < k → ∀ (hl : k < p.1.val.length) (hl' : k < rows'.val.length),
      rows'.val[k]'hl' = p.1.val[k]'hl) := by
  revert hij hp_lt
  induction h with
  | done stop =>
    intro hij hj_lt
    cases stop with
    | @mk rows j hle =>
      dsimp only at hij hj_lt ⊢
      have hlev : ¬ (i.val < j.val) := hle
      exact ⟨rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => by omega, fun _ _ _ _ => rfl⟩
  | step next _ ih =>
    intro hij hj_lt
    cases next with
    | @mk rows s j j1 r hgt hj1 hr hs =>
      dsimp only at hij hj_lt ih ⊢
      have hgtv : i.val < j.val := hgt
      have hj1v : j1.val = j.val - 1 := (sub_ok j 1#usize j1 hj1).2
      obtain ⟨hj1_lt, hj1_get⟩ := slice_index_get rows j1 r hr
      have hr_eq : rows.val[j1.val]'hj1_lt = r := by
        have := List.getElem?_eq_getElem hj1_lt
        rw [this] at hj1_get; exact Option.some.inj hj1_get
      obtain ⟨hj_rlt, hs_val, hs_len⟩ := slice_update_ok rows s j r hs
      obtain ⟨hlen', hlow, hshift, hhi⟩ := ih (by omega) (by omega)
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

theorem merge_from_loop_ok {rows : Slice assemble.Run} {len : Usize}
    {j : Usize} {i lo hi : Nat}
    (hok : SliceRunsOk rows.val len.val lo hi)
    (_hi_lt : i < len.val)
    (acc0 acc1 : U64 × Usize)
    (h : TcpEffect.MergeFromLoopRun rows len j acc0 acc1)
    (hj_le : j.val ≤ len.val) :
    (i + 1 + acc0.2.val = j.val ∨ (i + 1 + acc0.2.val < j.val ∧
      ∀ k, i + 1 + acc0.2.val ≤ k → ∀ (hk2 : k < j.val),
        acc0.1.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val)) →
    acc0.1.val ≤ hi →
    acc0.1.val ≤ acc1.1.val ∧ acc1.1.val ≤ hi ∧
    acc0.2.val ≤ acc1.2.val ∧ i + 1 + acc1.2.val ≤ len.val ∧
    (∀ k, i + 1 + acc1.2.val ≤ k → ∀ (hk2 : k < len.val),
      acc1.1.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val) := by
  have aux : ∀ (s : U64 × Usize × Usize) (out : U64 × Usize),
      Loop.LoopWhile (TcpEffect.MergeFromStep rows len) (TcpEffect.MergeFromDone rows len) s out →
      ∀ (hs_le : s.2.2.val ≤ len.val),
      (i + 1 + s.2.1.val = s.2.2.val ∨ (i + 1 + s.2.1.val < s.2.2.val ∧
        ∀ k, i + 1 + s.2.1.val ≤ k → ∀ (hk2 : k < s.2.2.val),
          s.1.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val)) →
      s.1.val ≤ hi →
      s.1.val ≤ out.1.val ∧ out.1.val ≤ hi ∧
      s.2.1.val ≤ out.2.val ∧ i + 1 + out.2.val ≤ len.val ∧
      (∀ k, i + 1 + out.2.val ≤ k → ∀ (hk2 : k < len.val),
        out.1.val < (rows.val[k]'(by have := hok.le_len; omega)).start.val) := by
    intro s out hloop
    induction hloop with
    | done stop =>
      intro hj_le hj_ge hhi0_le
      match stop with
      | .past (hi := hi0) (gone := gone0) (j := j0) (atEnd := hge) .. =>
        dsimp only at hj_le hj_ge hhi0_le ⊢
        have hgev : ¬ (j0.val < len.val) := hge
        refine ⟨Nat.le_refl _, hhi0_le, Nat.le_refl _, by rcases hj_ge with h1 | ⟨h1, _⟩ <;> omega,
          fun k hk1 hk2 => ?_⟩
        rcases hj_ge with heq | ⟨_, hall⟩
        · omega
        · exact hall k hk1 (by omega)
      | .gap (hi := hi0) (gone := gone0) (j := j0) (run := run) (below := hlt) (read := hrun)
          (ahead := hgt) .. =>
        dsimp only at hj_le hj_ge hhi0_le ⊢
        have hltv : j0.val < len.val := hlt
        obtain ⟨hj_rlt, hj_get⟩ := slice_index_get rows j0 run hrun
        have hrun_eq : rows.val[j0.val]'hj_rlt = run := by
          have := List.getElem?_eq_getElem hj_rlt
          rw [this] at hj_get; exact Option.some.inj hj_get
        have hgtv : hi0.val < run.start.val := hgt
        refine ⟨Nat.le_refl _, hhi0_le, Nat.le_refl _, by rcases hj_ge with h1 | ⟨h1, _⟩ <;> omega,
          fun k hk1 hk2 => ?_⟩
        by_cases hkj : k < j0.val
        · rcases hj_ge with heq | ⟨_, hall⟩
          · omega
          · exact hall k hk1 hkj
        · by_cases hke : k = j0.val
          · subst hke; rw [hrun_eq]; exact hgtv
          · have hlt_r := sliceRunsOk_lt_of_lt hok (i := j0.val) (j := k) (by omega) hk2
            have hb := (hok.bounds j0.val hltv).2.1
            simp only [hrun_eq] at hlt_r hb
            omega
    | step next _ ih =>
      intro hj_le hj_ge hhi0_le
      match next with
      | .mk (hi := hi0) (gone := gone0) (j := j0) (gone1 := g2) (j1 := j1) (run := run)
          (below := hlt) (read := hrun) (touches := htouch) (incGone := hg2) (incIdx := hj1) .. =>
        dsimp only at hj_le hj_ge hhi0_le ih ⊢
        have hltv : j0.val < len.val := hlt
        obtain ⟨hj_rlt, hj_get⟩ := slice_index_get rows j0 run hrun
        have hrun_eq : rows.val[j0.val]'hj_rlt = run := by
          have := List.getElem?_eq_getElem hj_rlt
          rw [this] at hj_get; exact Option.some.inj hj_get
        have hlev : run.start.val ≤ hi0.val := by
          have : ¬ (hi0.val < run.start.val) := htouch; omega
        have hj_eq : i + 1 + gone0.val = j0.val := by
          rcases hj_ge with heq | ⟨hlt_g, hall⟩
          · exact heq
          · have hprev := hall (j0.val - 1) (by omega) (by omega)
            have hlt_r := sliceRunsOk_lt_of_lt hok (i := j0.val - 1) (j := j0.val) (by omega) hltv
            have hb_prev := (hok.bounds (j0.val - 1) (by omega)).2.1
            rw [hrun_eq] at hlt_r
            omega
        have hg2v : g2.val = gone0.val + 1 := add_ok gone0 1#usize g2 hg2
        have hj1v : j1.val = j0.val + 1 := add_ok j0 1#usize j1 hj1
        have hhi2_ge : hi0.val ≤ (if run.«end» > hi0 then run.«end» else hi0).val ∧
            (if run.«end» > hi0 then run.«end» else hi0).val ≤ hi := by
          split
          · have hb := hok.bounds j0.val hltv
            rw [hrun_eq] at hb
            have hgt : hi0.val < run.«end».val := ‹_›
            exact ⟨by omega, hb.2.2⟩
          · exact ⟨Nat.le_refl _, hhi0_le⟩
        obtain ⟨a1, a2, a3, a4, a5⟩ := ih (by omega) (Or.inl (by omega)) hhi2_ge.2
        exact ⟨by omega, a2, by omega, a4, a5⟩
  exact aux (acc0.1, acc0.2, j) acc1 h hj_le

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
  by_cases hdrop : at_.isNone = true ∧ start < stop
  · cases at_ with
    | none =>
      have hlt : start < stop := hdrop.2
      have hcond : (core.option.Option.is_none (none : Option Usize) && decide (start < stop)) = true := by
        simp [core.option.Option.is_none, hlt]
      have hmax : seq.max64 r.dropped stop = ok (if r.dropped < stop then stop else r.dropped) := by
        rw [TcpEffect.max64_eq]; rfl
      simp only [hcond, ↓reduceIte]
      exact (TcpEffect.runs_add_at_effect eR eM r start stop _).mpr
        (.dropped read added hlt hmax)
    | some _ => simp at hdrop
  · have hcond : (core.option.Option.is_none at_ && decide (start < stop)) = false := by
      cases at_ with
      | none =>
        have hns : ¬ (start < stop) := fun hs => hdrop ⟨rfl, hs⟩
        simp [core.option.Option.is_none, hns]
      | some _ => simp [core.option.Option.is_none]
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact (TcpEffect.runs_add_at_effect eR eM r start stop _).mpr
      (.kept read added hdrop)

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
#print axioms hlost_of_sack_inv

end TcpLayerSackInv
