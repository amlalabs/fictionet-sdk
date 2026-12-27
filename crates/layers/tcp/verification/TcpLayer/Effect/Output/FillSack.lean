import CoreProofs.Lemmas.Loop.For
import FictionetLayerTcp.Groups.output_used_contains
import Library
import TcpLayer.Effect.Output.UsedContains
import FictionetLayerTcp.Groups.output_Conn_fill_sack_loop0

/-! # `Conn::fill_sack`, the one place proofs read it

`fill_sack` populates up to `max_blocks` SACK blocks from `self.early` into
`options.sack` and sets `options.sack_len`:

- When `max_blocks = 0`, `options` is returned unchanged.
- Otherwise, if `fillSackFirst self < self.early.len`, that run is placed in
  slot `0`; then `fill_sack_loop0` scans up to `min sack_recent_len 4` recent
  positions via `find_run_covering` (`FillSackRecentStep`); finally
  `fill_sack_loop1` scans `0 .. self.early.len` for any remaining runs not yet
  recorded in `used` (`FillSackRestStep`).

`fill_sack_effect` states a run as `FillSackRun`, using `Loop.LoopFold` via
`Loop.loopFold_iff` and `Loop.loopFoldOut_iff` for the two loops. This is the
only file that unfolds `output.Conn.fill_sack`, `output.Conn.fill_sack_loop0`,
and `output.Conn.fill_sack_loop1`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

section

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- First-slot candidate index for `fill_sack`: `early_last` when below
`self.early.len`, otherwise `0`. -/
def fillSackFirst (self : conn.Conn B E) : Usize :=
  if self.incarnation.recv_cold.early_last < self.early.len then
    self.incarnation.recv_cold.early_last
  else 0#usize

/-- Upper bound on the recent-SACK loop: `min rlen 4`. -/
def fillSackRecentLimit (rlen : Usize) : Usize :=
  if rlen < 4#usize then rlen else 4#usize

/-- Writing run `idx` from `rows` as a SACK block into slot `out` of
`options.sack` and recording `idx` in `used[out]`. -/
inductive FillSackPush (rows : Slice assemble.Run) (idx : Usize)
    (options : fictionet_proto_tcp.segment.Summary) (used : Std.Array Usize 4#usize)
    (out : Usize) :
    fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize → Prop
  | mk {run : assemble.Run} {left right : U32}
      {sack1 : Std.Array fictionet_proto_tcp.segment.SackBlock 4#usize}
      {used1 : Std.Array Usize 4#usize}
      (read_run : Slice.index_usize rows idx = ok run)
      (wire_start : seq.wire run.start = ok left)
      (wire_end : seq.wire run.end = ok right)
      (update_sack : Std.Array.update options.sack out
        ({ left := left, right := right } : fictionet_proto_tcp.segment.SackBlock) = ok sack1)
      (update_used : Std.Array.update used out idx = ok used1) :
      FillSackPush rows idx options used out ({ options with sack := sack1 }, used1)

/-- Initial slot of `fill_sack`: places `fillSackFirst self` at slot `0` when
below `self.early.len`, or starts empty at `0`. -/
inductive FillSackFirst (self : conn.Conn B E) (rows : Slice assemble.Run)
    (options : fictionet_proto_tcp.segment.Summary) :
    fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize → Prop
  | some {options1 : fictionet_proto_tcp.segment.Summary} {used1 : Std.Array Usize 4#usize}
      (in_bounds : (fillSackFirst self).val < self.early.len.val)
      (push : FillSackPush rows (fillSackFirst self) options
        (Std.Array.repeat 4#usize self.early.len) 0#usize (options1, used1)) :
      FillSackFirst self rows options (options1, used1, 1#usize)
  | none
      (out_of_bounds : self.early.len.val ≤ (fillSackFirst self).val) :
      FillSackFirst self rows options (options, Std.Array.repeat 4#usize self.early.len, 0#usize)

/-- One round `r` of the recent-SACK loop (`fill_sack_loop0`). -/
inductive FillSackRecentStep (a : Std.Array U64 4#usize) (max_blocks : Usize)
    (rows : Slice assemble.Run) (len : Usize) :
    Usize →
    fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize →
    fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize →
    Prop
  /-- Slot cap already reached: no more entries are inspected or added. -/
  | full {r : Usize} {options : fictionet_proto_tcp.segment.Summary}
      {used : Std.Array Usize 4#usize} {out : Usize}
      (cap_reached : max_blocks.val ≤ out.val) :
      FillSackRecentStep a max_blocks rows len r (options, used, out) (options, used, out)
  /-- Covered run is missing, already used, or the 4-block array cap is reached: keep state. -/
  | skip {r : Usize} {options : fictionet_proto_tcp.segment.Summary}
      {used : Std.Array Usize 4#usize} {out : Usize} {pos : U64} {j : Usize}
      (below_cap : out.val < max_blocks.val)
      (read_pos : Std.Array.index_usize a r = ok pos)
      (find : output.find_run_covering rows len pos = ok j)
      (skip_cond : ¬ (j.val < len.val ∧ usedContainsValue used out j = false ∧ out.val < 4)) :
      FillSackRecentStep a max_blocks rows len r (options, used, out) (options, used, out)
  /-- Covered run at `j` is fresh and fits: push its SACK block and advance `out`. -/
  | add {r : Usize} {options options1 : fictionet_proto_tcp.segment.Summary}
      {used used1 : Std.Array Usize 4#usize} {out out1 : Usize} {pos : U64} {j : Usize}
      (below_cap : out.val < max_blocks.val)
      (read_pos : Std.Array.index_usize a r = ok pos)
      (find : output.find_run_covering rows len pos = ok j)
      (in_bounds : j.val < len.val)
      (fresh : usedContainsValue used out j = false)
      (under_four : out.val < 4)
      (push : FillSackPush rows j options used out (options1, used1))
      (inc_out : out + 1#usize = ok out1) :
      FillSackRecentStep a max_blocks rows len r (options, used, out) (options1, used1, out1)

/-- One round `i` of the remaining-runs loop (`fill_sack_loop1`). -/
inductive FillSackRestStep (max_blocks : Usize) (rows : Slice assemble.Run) :
    Usize →
    fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize →
    fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize →
    Prop
  /-- Slot cap already reached: no more runs are inspected or added. -/
  | full {i : Usize} {options : fictionet_proto_tcp.segment.Summary}
      {used : Std.Array Usize 4#usize} {out : Usize}
      (cap_reached : max_blocks.val ≤ out.val) :
      FillSackRestStep max_blocks rows i (options, used, out) (options, used, out)
  /-- Run `i` is already used or the 4-block array cap is reached: keep state. -/
  | skip {i : Usize} {options : fictionet_proto_tcp.segment.Summary}
      {used : Std.Array Usize 4#usize} {out : Usize}
      (below_cap : out.val < max_blocks.val)
      (skip_cond : ¬ (usedContainsValue used out i = false ∧ out.val < 4)) :
      FillSackRestStep max_blocks rows i (options, used, out) (options, used, out)
  /-- Run `i` is fresh and fits: push its SACK block and advance `out`. -/
  | add {i : Usize} {options options1 : fictionet_proto_tcp.segment.Summary}
      {used used1 : Std.Array Usize 4#usize} {out out1 : Usize}
      (below_cap : out.val < max_blocks.val)
      (fresh : usedContainsValue used out i = false)
      (under_four : out.val < 4)
      (push : FillSackPush rows i options used out (options1, used1))
      (inc_out : out + 1#usize = ok out1) :
      FillSackRestStep max_blocks rows i (options, used, out) (options1, used1, out1)

/-- What a run of `Conn::fill_sack` answers. -/
inductive FillSackRun (self : conn.Conn B E) (options : fictionet_proto_tcp.segment.Summary)
    (max_blocks : Usize) : fictionet_proto_tcp.segment.Summary → Prop
  /-- Zero block cap: leaves `options` unchanged. -/
  | zero
      (cap_zero : max_blocks = 0#usize) :
      FillSackRun self options max_blocks options
  /-- Positive block cap: fills the first slot if present, scans recent SACK
  positions, fills remaining slots from held runs, and sets `sack_len`. -/
  | fill {rows : Slice assemble.Run}
      {options1 options2 options3 : fictionet_proto_tcp.segment.Summary}
      {used1 used2 used3 : Std.Array Usize 4#usize}
      {out1 out2 out3 : Usize}
      (cap_pos : max_blocks ≠ 0#usize)
      (rows_ok : eR.as_ref self.early.rows = ok rows)
      (first_run : FillSackFirst self rows options (options1, used1, out1))
      (recent_run : Loop.LoopFold
        (fillSackRecentLimit self.incarnation.recv_cold.sack_recent_len)
        (FillSackRecentStep self.incarnation.recv_cold.sack_recent max_blocks rows self.early.len)
        0#usize (options1, used1, out1) (options2, used2, out2))
      (rest_run : Loop.LoopFold self.early.len (FillSackRestStep max_blocks rows)
        0#usize (options2, used2, out2) (options3, used3, out3)) :
      FillSackRun self options max_blocks { options3 with sack_len := UScalar.cast .U8 out3 }

private theorem fillSackRecentLimit_lt_iff (r rlen : Usize) :
    r.val < (fillSackRecentLimit rlen).val ↔ r.val < rlen.val ∧ r.val < 4 := by
  have h4 : (4#usize).val = 4 := rfl
  unfold fillSackRecentLimit
  by_cases h : rlen < 4#usize
  · have hv : rlen.val < 4 := by
      rw [UScalar.lt_equiv, h4] at h
      exact h
    simp only [h, ↓reduceIte]
    omega
  · have hv : 4 ≤ rlen.val := by
      have : ¬ rlen.val < 4 := fun hlt => h ((UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hlt))
      omega
    simp only [h, ↓reduceIte, h4]
    omega

private theorem loop0_cond_true {j len out : Usize} {b : Bool}
    (hj : j.val < len.val) (hb : b = false) (hout : out.val < 4) :
    (((j < len) && (¬ b)) && (out < 4#usize)) = true := by
  have h4 : (4#usize).val = 4 := rfl
  have hj' : j < len := (UScalar.lt_equiv _ _).mpr hj
  have h4' : out < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hout)
  simp [hj', hb, h4']

private theorem loop0_cond_false {j len out : Usize} {b : Bool}
    (h : ¬ (j.val < len.val ∧ b = false ∧ out.val < 4)) :
    (((j < len) && (¬ b)) && (out < 4#usize)) = false := by
  have h4 : (4#usize).val = 4 := rfl
  rw [Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  by_cases hj : j.val < len.val
  · by_cases hb : b = false
    · right
      apply decide_eq_false
      intro hlt
      exact h ⟨hj, hb, by rw [UScalar.lt_equiv, h4] at hlt; exact hlt⟩
    · left; right; cases b <;> simp_all
  · left; left
    apply decide_eq_false
    intro hlt
    exact hj ((UScalar.lt_equiv _ _).mp hlt)

private theorem loop1_cond_true {out : Usize} {b : Bool}
    (hb : b = false) (hout : out.val < 4) :
    ((¬ b) && (out < 4#usize)) = true := by
  have h4 : (4#usize).val = 4 := rfl
  have h4' : out < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hout)
  simp [hb, h4']

private theorem loop1_cond_false {out : Usize} {b : Bool}
    (h : ¬ (b = false ∧ out.val < 4)) :
    ((¬ b) && (out < 4#usize)) = false := by
  have h4 : (4#usize).val = 4 := rfl
  rw [Bool.and_eq_false_iff]
  by_cases hb : b = false
  · right
    apply decide_eq_false
    intro hlt
    exact h ⟨hb, by rw [UScalar.lt_equiv, h4] at hlt; exact hlt⟩
  · left; cases b <;> simp_all

private theorem push_step_iff {α : Type} (rows : Slice assemble.Run) (idx : Usize)
    (options : fictionet_proto_tcp.segment.Summary) (used : Std.Array Usize 4#usize)
    (out : Usize)
    (k : fictionet_proto_tcp.segment.Summary → Std.Array Usize 4#usize → Result α)
    (res : α) :
    (do
      let run ← Slice.index_usize rows idx
      let i1 ← seq.wire run.start
      let i2 ← seq.wire run.end
      let a ← Std.Array.update options.sack out
        ({ left := i1, right := i2 } : fictionet_proto_tcp.segment.SackBlock)
      let a1 ← Std.Array.update used out idx
      k ({ options with sack := a }) a1) = ok res ↔
      ∃ options1 used1,
        FillSackPush rows idx options used out (options1, used1) ∧
        k options1 used1 = ok res := by
  constructor
  · intro h
    obtain ⟨run, hrun, h⟩ := Library.bind_ok_inv h
    obtain ⟨left, hleft, h⟩ := Library.bind_ok_inv h
    obtain ⟨right, hright, h⟩ := Library.bind_ok_inv h
    obtain ⟨sack1, hsack, h⟩ := Library.bind_ok_inv h
    obtain ⟨used1, hused, h⟩ := Library.bind_ok_inv h
    exact ⟨{ options with sack := sack1 }, used1, .mk hrun hleft hright hsack hused, h⟩
  · rintro ⟨options1, used1, push, hk⟩
    match push with
    | .mk (read_run := hrun) (wire_start := hleft) (wire_end := hright)
        (update_sack := hsack) (update_used := hused) =>
      rw [hrun, bind_ok, hleft, bind_ok, hright, bind_ok, hsack, bind_ok, hused, bind_ok]
      exact hk

private theorem push_inc_iff (rows : Slice assemble.Run) (idx : Usize)
    (options : fictionet_proto_tcp.segment.Summary) (used : Std.Array Usize 4#usize)
    (out : Usize)
    (res : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize) :
    (do
      let run ← Slice.index_usize rows idx
      let i1 ← seq.wire run.start
      let i2 ← seq.wire run.end
      let a ← Std.Array.update options.sack out
        ({ left := i1, right := i2 } : fictionet_proto_tcp.segment.SackBlock)
      let a1 ← Std.Array.update used out idx
      let out2 ← out + 1#usize
      ok ({ options with sack := a }, a1, out2)) = ok res ↔
      ∃ options1 used1 out1,
        FillSackPush rows idx options used out (options1, used1) ∧
        out + 1#usize = ok out1 ∧
        res = (options1, used1, out1) := by
  rw [push_step_iff rows idx options used out
    (fun options1 used1 => do let out2 ← out + 1#usize; ok (options1, used1, out2)) res]
  constructor
  · rintro ⟨options1, used1, hpush, h⟩
    obtain ⟨out1, hout1, hok⟩ := Library.bind_ok_inv h
    exact ⟨options1, used1, out1, hpush, hout1, (Library.ok_inj hok).symm⟩
  · rintro ⟨options1, used1, out1, hpush, hout1, rfl⟩
    refine ⟨options1, used1, hpush, ?_⟩
    rw [hout1, bind_ok]

private theorem fillSackFirst_step (self : conn.Conn B E) :
    (if self.incarnation.recv_cold.early_last < self.early.len
     then ok self.incarnation.recv_cold.early_last
     else ok 0#usize) = ok (fillSackFirst self) := by
  unfold fillSackFirst
  split <;> rfl

private theorem fillSackFirst_iff (self : conn.Conn B E)
    (rows : Slice assemble.Run) (options : fictionet_proto_tcp.segment.Summary)
    (res : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize) :
    (if fillSackFirst self < self.early.len then do
      let r ← Slice.index_usize rows (fillSackFirst self)
      let i ← seq.wire r.start
      let i1 ← seq.wire r.end
      let a ← Std.Array.update options.sack 0#usize
        ({ left := i, right := i1 } : fictionet_proto_tcp.segment.SackBlock)
      let a1 ← Std.Array.update (Std.Array.repeat 4#usize self.early.len) 0#usize
        (fillSackFirst self)
      ok ({ options with sack := a }, a1, 1#usize)
    else ok (options, Std.Array.repeat 4#usize self.early.len, 0#usize)) = ok res ↔
      FillSackFirst self rows options res := by
  by_cases hlt : (fillSackFirst self).val < self.early.len.val
  · have hlt' : fillSackFirst self < self.early.len := (UScalar.lt_equiv _ _).mpr hlt
    simp only [hlt', ↓reduceIte]
    rw [push_step_iff rows (fillSackFirst self) options
      (Std.Array.repeat 4#usize self.early.len) 0#usize
      (fun options1 used1 => ok (options1, used1, 1#usize)) res]
    constructor
    · rintro ⟨options1, used1, hpush, hok⟩
      obtain rfl := Library.ok_inj hok
      exact .some hlt hpush
    · intro hfirst
      match hfirst with
      | .some (push := hpush) .. => exact ⟨_, _, hpush, rfl⟩
      | .none (out_of_bounds := hge) => exact absurd hlt (by omega)
  · have hge : self.early.len.val ≤ (fillSackFirst self).val := by omega
    have hlt' : ¬ fillSackFirst self < self.early.len := fun h =>
      hlt ((UScalar.lt_equiv _ _).mp h)
    simp only [hlt', ↓reduceIte]
    constructor
    · intro hok
      obtain rfl := Library.ok_inj hok
      exact .none hge
    · intro hfirst
      match hfirst with
      | .some (in_bounds := hlt2) .. => exact absurd hlt2 hlt
      | .none .. => rfl

private abbrev fillSackLoop0 (a : Std.Array U64 4#usize) (max_blocks : Usize)
    (rows : Slice assemble.Run) (len rlen : Usize)
    (acc : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize)
    (r : Usize) :
    Result (fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize) :=
  let (options, used, out) := acc
  output.Conn.fill_sack_loop0 a options max_blocks rows len used out r rlen

private theorem fill_sack_loop0_cap (a : Std.Array U64 4#usize) (max_blocks : Usize)
    (rows : Slice assemble.Run) (len rlen idx : Usize)
    (options : fictionet_proto_tcp.segment.Summary) (used : Std.Array Usize 4#usize)
    (out : Usize) (hcap : max_blocks.val ≤ out.val) :
    output.Conn.fill_sack_loop0 a options max_blocks rows len used out idx rlen =
      ok (options, used, out) := by
  conv_lhs => unfold output.Conn.fill_sack_loop0
  have houtb : ¬ out < max_blocks := fun h => by
    have : out.val < max_blocks.val := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [houtb, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

private theorem fill_sack_loop0_iff (a : Std.Array U64 4#usize) (max_blocks : Usize)
    (rows : Slice assemble.Run) (len rlen start : Usize)
    (acc res : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize) :
    fillSackLoop0 a max_blocks rows len rlen acc start = ok res ↔
      Loop.LoopFold (fillSackRecentLimit rlen)
        (FillSackRecentStep a max_blocks rows len) start acc res := by
  refine Loop.loopFold_iff (fillSackLoop0 a max_blocks rows len rlen)
    (fillSackRecentLimit rlen) (FillSackRecentStep a max_blocks rows len) ?_ ?_ start acc res
  · intro acc i r past
    rcases acc with ⟨options, used, out⟩
    have hnot : ¬ (i.val < rlen.val ∧ i.val < 4) := by
      rwa [← fillSackRecentLimit_lt_iff]
    have h4 : (4#usize).val = 4 := rfl
    have hcond : (((i < rlen) && (i < 4#usize)) && (out < max_blocks)) = false := by
      rw [Bool.and_eq_false_iff]; left
      rw [Bool.and_eq_false_iff]
      by_cases hr : i.val < rlen.val
      · right
        apply decide_eq_false
        intro hlt
        exact hnot ⟨hr, by rw [UScalar.lt_equiv, h4] at hlt; exact hlt⟩
      · left
        apply decide_eq_false
        intro hlt
        exact hr ((UScalar.lt_equiv _ _).mp hlt)
    dsimp only [fillSackLoop0]
    conv_lhs => unfold output.Conn.fill_sack_loop0
    simp only [hcond, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro acc i i1 r below inc
    rcases acc with ⟨options, used, out⟩
    have h4 : (4#usize).val = 4 := rfl
    obtain ⟨hirlen, hi4⟩ := (fillSackRecentLimit_lt_iff i rlen).mp below
    have h1 : i < rlen := (UScalar.lt_equiv _ _).mpr hirlen
    have h2 : i < 4#usize := (UScalar.lt_equiv _ _).mpr (by rw [h4]; exact hi4)
    by_cases hout : out.val < max_blocks.val
    · have houtb : out < max_blocks := (UScalar.lt_equiv _ _).mpr hout
      dsimp only [fillSackLoop0]
      conv_lhs => unfold output.Conn.fill_sack_loop0
      simp only [h1, h2, houtb, decide_true, Bool.and_self, ↓reduceIte]
      constructor
      · intro h
        obtain ⟨pos, hpos, h⟩ := Library.bind_ok_inv h
        obtain ⟨j, hj, h⟩ := Library.bind_ok_inv h
        rw [used_contains_eq, bind_ok] at h
        obtain ⟨⟨options1, used1, out1⟩, hbranch, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair, inc, bind_ok] at h
        by_cases htake : j.val < len.val ∧ usedContainsValue used out j = false ∧ out.val < 4
        · obtain ⟨hjl, hfr, ho4⟩ := htake
          simp only [loop0_cond_true hjl hfr ho4, ↓reduceIte] at hbranch
          rw [push_inc_iff] at hbranch
          obtain ⟨options', used', out', hpush, hinc_out, heq⟩ := hbranch
          obtain ⟨rfl, heq'⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
          exact ⟨_, .add hout hpos hj hjl hfr ho4 hpush hinc_out, h⟩
        · simp only [loop0_cond_false htake, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbranch
          obtain ⟨rfl, hbranch'⟩ := Prod.mk.inj hbranch
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbranch'
          exact ⟨_, .skip hout hpos hj htake, h⟩
      · rintro ⟨acc', st, hrest⟩
        match st with
        | .full (cap_reached := hcap) => exact absurd hout (by omega)
        | .skip (read_pos := hpos) (find := hj) (skip_cond := hskip) .. =>
          rw [hpos, bind_ok, hj, bind_ok, used_contains_eq, bind_ok]
          simp only [loop0_cond_false hskip, Bool.false_eq_true, ↓reduceIte, bind_ok,
            uncurry_apply_pair, inc]
          exact hrest
        | .add (options1 := options1) (used1 := used1) (out1 := out1) (j := j)
            (read_pos := hpos) (find := hj) (in_bounds := hlt) (fresh := hfr)
            (under_four := ho4) (push := hpush) (inc_out := hinc_out) .. =>
          rw [hpos, bind_ok, hj, bind_ok, used_contains_eq, bind_ok]
          simp only [loop0_cond_true hlt hfr ho4, ↓reduceIte]
          have hbranch : (do
              let run ← Slice.index_usize rows j
              let i ← seq.wire run.start
              let i1 ← seq.wire run.end
              let a1 ← Std.Array.update options.sack out
                ({ left := i, right := i1 } : fictionet_proto_tcp.segment.SackBlock)
              let a2 ← Std.Array.update used out j
              let out2 ← out + 1#usize
              ok ({ options with sack := a1 }, a2, out2)) = ok (options1, used1, out1) :=
            (push_inc_iff rows j options used out (options1, used1, out1)).mpr
              ⟨options1, used1, out1, hpush, hinc_out, rfl⟩
          rw [hbranch, bind_ok]
          simp only [uncurry_apply_pair, inc, bind_ok]
          exact hrest
    · have hle : max_blocks.val ≤ out.val := by omega
      have houtb : ¬ out < max_blocks := fun h =>
        hout ((UScalar.lt_equiv _ _).mp h)
      dsimp only [fillSackLoop0]
      conv_lhs => unfold output.Conn.fill_sack_loop0
      simp only [h1, h2, decide_true, Bool.true_and, houtb, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      constructor
      · intro h
        obtain rfl := Library.ok_inj h
        exact ⟨(options, used, out), .full hle,
          fill_sack_loop0_cap a max_blocks rows len rlen i1 options used out hle⟩
      · rintro ⟨acc', st, hrest⟩
        match st with
        | .full .. =>
          dsimp only [fillSackLoop0] at hrest
          rw [fill_sack_loop0_cap a max_blocks rows len rlen i1 options used out hle] at hrest
          exact hrest
        | .skip (below_cap := hlt) .. => exact absurd hlt hout
        | .add (below_cap := hlt) .. => exact absurd hlt hout

abbrev fillSackLoop1 (max_blocks : Usize) (rows : Slice assemble.Run) (len : Usize)
    (acc : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize)
    (i : Usize) :
    Result (fictionet_proto_tcp.segment.Summary × Usize) :=
  let (options, used, out) := acc
  output.Conn.fill_sack_loop1 options max_blocks rows len used out i

abbrev fillSackLoop1Out
    (acc : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize) :
    fictionet_proto_tcp.segment.Summary × Usize :=
  let (options, _, out) := acc
  (options, out)

private theorem fill_sack_loop1_cap (max_blocks : Usize) (rows : Slice assemble.Run)
    (len idx : Usize) (options : fictionet_proto_tcp.segment.Summary)
    (used : Std.Array Usize 4#usize) (out : Usize) (hcap : max_blocks.val ≤ out.val) :
    output.Conn.fill_sack_loop1 options max_blocks rows len used out idx = ok (options, out) := by
  conv_lhs => unfold output.Conn.fill_sack_loop1
  have houtb : ¬ out < max_blocks := fun h => by
    have : out.val < max_blocks.val := (UScalar.lt_equiv _ _).mp h
    omega
  simp only [houtb, decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte]

/-- The last accumulator and answer of the remaining SACK rows. -/
inductive FillSackFinishRun (maxBlocks : Usize) (rows : Slice assemble.Run)
    (len start : Usize) (initial : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize)
    (answer : fictionet_proto_tcp.segment.Summary × Usize) : Prop
  | finished
      (last : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize)
      (run : Loop.LoopFold len (FillSackRestStep maxBlocks rows) start initial last)
      (answer_eq : answer = fillSackLoop1Out last) :
      FillSackFinishRun maxBlocks rows len start initial answer

theorem fill_sack_loop1_iff (max_blocks : Usize) (rows : Slice assemble.Run)
    (len start : Usize)
    (acc : fictionet_proto_tcp.segment.Summary × Std.Array Usize 4#usize × Usize)
    (res : fictionet_proto_tcp.segment.Summary × Usize) :
    fillSackLoop1 max_blocks rows len acc start = ok res ↔
      FillSackFinishRun max_blocks rows len start acc res := by
  suffices fold : fillSackLoop1 max_blocks rows len acc start = ok res ↔
      ∃ last, Loop.LoopFold len (FillSackRestStep max_blocks rows) start acc last ∧
        res = fillSackLoop1Out last by
    rw [fold]
    exact ⟨fun ⟨last, run, answerEq⟩ => .finished last run answerEq,
      fun ⟨last, run, answerEq⟩ => ⟨last, run, answerEq⟩⟩
  refine Loop.loopFoldOut_iff (fillSackLoop1 max_blocks rows len) len
    (FillSackRestStep max_blocks rows) fillSackLoop1Out ?_ ?_ start acc res
  · intro acc i r past
    rcases acc with ⟨options, used, out⟩
    have hi : ¬ i < len := fun h => past ((UScalar.lt_equiv _ _).mp h)
    dsimp only [fillSackLoop1, fillSackLoop1Out]
    conv_lhs => unfold output.Conn.fill_sack_loop1
    simp only [hi, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩
  · intro acc i i1 r below inc
    rcases acc with ⟨options, used, out⟩
    have hi : i < len := (UScalar.lt_equiv _ _).mpr below
    by_cases hout : out.val < max_blocks.val
    · have houtb : out < max_blocks := (UScalar.lt_equiv _ _).mpr hout
      dsimp only [fillSackLoop1]
      conv_lhs => unfold output.Conn.fill_sack_loop1
      simp only [hi, houtb, decide_true, Bool.and_self, ↓reduceIte]
      constructor
      · intro h
        rw [used_contains_eq, bind_ok] at h
        obtain ⟨⟨options1, used1, out1⟩, hbranch, h⟩ := Library.bind_ok_inv h
        simp only [uncurry_apply_pair, inc, bind_ok] at h
        by_cases htake : usedContainsValue used out i = false ∧ out.val < 4
        · obtain ⟨hfr, ho4⟩ := htake
          simp only [loop1_cond_true hfr ho4, ↓reduceIte] at hbranch
          rw [push_inc_iff] at hbranch
          obtain ⟨options', used', out', hpush, hinc_out, heq⟩ := hbranch
          obtain ⟨rfl, heq'⟩ := Prod.mk.inj heq
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq'
          exact ⟨_, .add hout hfr ho4 hpush hinc_out, h⟩
        · simp only [loop1_cond_false htake, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hbranch
          obtain ⟨rfl, hbranch'⟩ := Prod.mk.inj hbranch
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hbranch'
          exact ⟨_, .skip hout htake, h⟩
      · rintro ⟨acc', st, hrest⟩
        match st with
        | .full (cap_reached := hcap) => exact absurd hout (by omega)
        | .skip (skip_cond := hskip) .. =>
          rw [used_contains_eq, bind_ok]
          simp only [loop1_cond_false hskip, Bool.false_eq_true, ↓reduceIte, bind_ok,
            uncurry_apply_pair, inc]
          exact hrest
        | .add (options1 := options1) (used1 := used1) (out1 := out1)
            (fresh := hfr) (under_four := ho4) (push := hpush) (inc_out := hinc_out) .. =>
          rw [used_contains_eq, bind_ok]
          simp only [loop1_cond_true hfr ho4, ↓reduceIte]
          have hbranch : (do
              let r ← Slice.index_usize rows i
              let i1 ← seq.wire r.start
              let i2 ← seq.wire r.end
              let a ← Std.Array.update options.sack out
                ({ left := i1, right := i2 } : fictionet_proto_tcp.segment.SackBlock)
              let a1 ← Std.Array.update used out i
              let out2 ← out + 1#usize
              ok ({ options with sack := a }, a1, out2)) = ok (options1, used1, out1) :=
            (push_inc_iff rows i options used out (options1, used1, out1)).mpr
              ⟨options1, used1, out1, hpush, hinc_out, rfl⟩
          rw [hbranch, bind_ok]
          simp only [uncurry_apply_pair, inc, bind_ok]
          exact hrest
    · have hle : max_blocks.val ≤ out.val := by omega
      have houtb : ¬ out < max_blocks := fun h =>
        hout ((UScalar.lt_equiv _ _).mp h)
      dsimp only [fillSackLoop1]
      conv_lhs => unfold output.Conn.fill_sack_loop1
      simp only [hi, decide_true, Bool.true_and, houtb, decide_false, Bool.false_eq_true, ↓reduceIte]
      constructor
      · intro h
        obtain rfl := Library.ok_inj h
        exact ⟨(options, used, out), .full hle,
          fill_sack_loop1_cap max_blocks rows len i1 options used out hle⟩
      · rintro ⟨acc', st, hrest⟩
        match st with
        | .full .. =>
          dsimp only [fillSackLoop1] at hrest
          rw [fill_sack_loop1_cap max_blocks rows len i1 options used out hle] at hrest
          exact hrest
        | .skip (below_cap := hlt) .. => exact absurd hlt hout
        | .add (below_cap := hlt) .. => exact absurd hlt hout

theorem fill_sack_to_run {self : conn.Conn B E}
    {options res : fictionet_proto_tcp.segment.Summary} {max_blocks : Usize}
    (h : output.Conn.fill_sack iR iM eR eM self options max_blocks = ok res) :
    FillSackRun eR self options max_blocks res := by
  unfold output.Conn.fill_sack at h
  by_cases h0 : max_blocks = 0#usize
  · simp only [h0, ↓reduceIte, Result.ok.injEq] at h
    subst h
    exact .zero h0
  · simp only [h0, ↓reduceIte] at h
    obtain ⟨rows, hrows, h⟩ := Library.bind_ok_inv h
    rw [fillSackFirst_step self, bind_ok] at h
    obtain ⟨⟨options1, used1, out1⟩, hinit, h⟩ := Library.bind_ok_inv h
    rw [fillSackFirst_iff] at hinit
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨options2, used2, out2⟩, hloop0, h⟩ := Library.bind_ok_inv h
    have hrecent := (fill_sack_loop0_iff self.incarnation.recv_cold.sack_recent max_blocks rows
      self.early.len self.incarnation.recv_cold.sack_recent_len 0#usize
      (options1, used1, out1) (options2, used2, out2)).mp hloop0
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨options3, out3⟩, hloop1, h⟩ := Library.bind_ok_inv h
    obtain ⟨last, hrest, hproj⟩ := (fill_sack_loop1_iff max_blocks rows self.early.len 0#usize
      (options2, used2, out2) (options3, out3)).mp hloop1
    rcases last with ⟨options3', used3', out3'⟩
    dsimp only [fillSackLoop1Out] at hproj
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hproj
    simp only [uncurry_apply_pair, lift, bind_ok, Result.ok.injEq] at h
    subst h
    exact .fill h0 hrows hinit hrecent hrest

theorem fill_sack_of_run {self : conn.Conn B E}
    {options res : fictionet_proto_tcp.segment.Summary} {max_blocks : Usize}
    (run : FillSackRun eR self options max_blocks res) :
    output.Conn.fill_sack iR iM eR eM self options max_blocks = ok res := by
  unfold output.Conn.fill_sack
  match run with
  | .zero (cap_zero := cap_zero) =>
    simp only [cap_zero, ↓reduceIte]
  | .fill (rows := rows) (options1 := options1) (options2 := options2) (options3 := options3)
      (used1 := used1) (used2 := used2) (used3 := used3) (out1 := out1) (out2 := out2)
      (out3 := out3) (cap_pos := cap_pos) (rows_ok := rows_ok) (first_run := first_run)
      (recent_run := recent_run) (rest_run := rest_run) =>
    simp only [cap_pos, ↓reduceIte]
    rw [rows_ok, bind_ok]
    rw [fillSackFirst_step self, bind_ok]
    have hinit := (fillSackFirst_iff self rows options (options1, used1, out1)).mpr first_run
    rw [hinit, bind_ok]
    simp only [uncurry_apply_pair]
    have hloop0 := (fill_sack_loop0_iff self.incarnation.recv_cold.sack_recent max_blocks rows
      self.early.len self.incarnation.recv_cold.sack_recent_len 0#usize
      (options1, used1, out1) (options2, used2, out2)).mpr recent_run
    dsimp only [fillSackLoop0] at hloop0
    rw [hloop0, bind_ok]
    simp only [uncurry_apply_pair]
    have hloop1 := (fill_sack_loop1_iff max_blocks rows self.early.len 0#usize
      (options2, used2, out2) (options3, out3)).mpr ⟨(options3, used3, out3), rest_run, rfl⟩
    dsimp only [fillSackLoop1, fillSackLoop1Out] at hloop1
    rw [hloop1, bind_ok]
    simp only [uncurry_apply_pair, lift, bind_ok]

/-- The effect lemma of `Conn::fill_sack`, the only proof that unfolds it or its loops. -/
theorem fill_sack_effect (self : conn.Conn B E)
    (options : fictionet_proto_tcp.segment.Summary) (max_blocks : Usize)
    (res : fictionet_proto_tcp.segment.Summary) :
    output.Conn.fill_sack iR iM eR eM self options max_blocks = ok res ↔
      FillSackRun eR self options max_blocks res :=
  ⟨fill_sack_to_run iR iM eR eM, fill_sack_of_run iR iM eR eM⟩

end

end TcpEffect
