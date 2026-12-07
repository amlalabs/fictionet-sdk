import CoreProofs.Lemmas.Loop.Admissible
import CoreProofs.Lemmas.Loop.While
import FictionetLayerTcp.Groups.arrive_Conn_write_uncovered_loop
import Library

/-! # `Conn::write_uncovered`, the one place proofs read it

`Conn::write_uncovered self start_pos data` writes the octets of `data` at
`[start_pos, start_pos + data.len())` that are not already covered by an
existing run in `self.early`. It scans `self.early` from index `0` with
cursor `cur := start_pos` (`WriteUncoveredLoopRun` via `Loop.LoopWhile`),
skipping runs that end at or before `cur`, stopping early if a run starts at or
past `end_pos`, writing any uncovered gap `[cur, run.start)` into
`self.recv_buffer` at `cur - recv.next`, and advancing `cur` to `run.end`. If
`cur < end_pos` after the loop, it writes the trailing uncovered slice
`data[cur - start_pos..]` into `self.recv_buffer`.

`write_uncovered_effect` states a run as `WriteUncoveredRun`. This is the only
file that unfolds `arrive.Conn.write_uncovered` or
`arrive.Conn.write_uncovered_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Loop state carried by `arrive.Conn.write_uncovered_loop`. -/
structure WriteUncoveredState (B : Type) where
  r : ring.Ring B
  cur : U64
  i : Usize

/-- One continuing step of `arrive.Conn.write_uncovered_loop` over the early
runs in `t`. -/
inductive WriteUncoveredStep (t : E) (start_pos : U64) (data : Slice U8)
    (base end_pos : U64) (len : Usize) :
    WriteUncoveredState B → WriteUncoveredState B → Prop
  /-- The current early run ends at or before `cur`: skip it and advance `i`. -/
  | skip {r : ring.Ring B} {cur : U64} {i i1 : Usize}
      {s : Slice assemble.Run} {run : assemble.Run}
      (below : i < len)
      (more : cur < end_pos)
      (as_ref_ok : eR.as_ref t = ok s)
      (index_ok : Slice.index_usize s i = ok run)
      (covered : run.«end» ≤ cur)
      (next : i + 1#usize = ok i1) :
      WriteUncoveredStep t start_pos data base end_pos len ⟨r, cur, i⟩ ⟨r, cur, i1⟩
  /-- A gap `[cur, run.start)` precedes the current early run: write it and
  advance `cur` to `run.end`. -/
  | write {r r1 : ring.Ring B} {cur off_u64 from_u64 to_u64 : U64} {i i1 : Usize}
      {s : Slice assemble.Run} {run : assemble.Run} {slice : Slice U8}
      (below : i < len)
      (more : cur < end_pos)
      (as_ref_ok : eR.as_ref t = ok s)
      (index_ok : Slice.index_usize s i = ok run)
      (extends_past : cur < run.«end»)
      (before : run.start < end_pos)
      (gap : cur < run.start)
      (off_ok : cur - base = ok off_u64)
      (from_ok : cur - start_pos = ok from_u64)
      (to_ok : run.start - start_pos = ok to_u64)
      (slice_ok : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeUsizeSlice U8) data
        { start := UScalar.cast .Usize from_u64,
          «end» := UScalar.cast .Usize to_u64 } = ok slice)
      (write_ok : ring.Ring.write_at iR iM r (UScalar.cast .Usize off_u64) slice = ok r1)
      (next : i + 1#usize = ok i1) :
      WriteUncoveredStep t start_pos data base end_pos len ⟨r, cur, i⟩ ⟨r1, run.«end», i1⟩
  /-- The current early run covers `cur` and extends past it: advance `cur` to
  `run.end` without writing. -/
  | overlap {r : ring.Ring B} {cur : U64} {i i1 : Usize}
      {s : Slice assemble.Run} {run : assemble.Run}
      (below : i < len)
      (more : cur < end_pos)
      (as_ref_ok : eR.as_ref t = ok s)
      (index_ok : Slice.index_usize s i = ok run)
      (extends_past : cur < run.«end»)
      (before : run.start < end_pos)
      (no_gap : run.start ≤ cur)
      (next : i + 1#usize = ok i1) :
      WriteUncoveredStep t start_pos data base end_pos len ⟨r, cur, i⟩ ⟨r, run.«end», i1⟩

/-- Termination of `arrive.Conn.write_uncovered_loop`. -/
inductive WriteUncoveredDone (t : E) (end_pos : U64) (len : Usize) :
    WriteUncoveredState B → ring.Ring B × U64 → Prop
  /-- Either all early runs have been visited or `cur` has reached `end_pos`. -/
  | done {r : ring.Ring B} {cur : U64} {i : Usize}
      (stop : len ≤ i ∨ end_pos ≤ cur) :
      WriteUncoveredDone t end_pos len ⟨r, cur, i⟩ (r, cur)
  /-- The current early run starts at or past `end_pos`: stop early. -/
  | past_end {r : ring.Ring B} {cur : U64} {i : Usize}
      {s : Slice assemble.Run} {run : assemble.Run}
      (below : i < len)
      (more : cur < end_pos)
      (as_ref_ok : eR.as_ref t = ok s)
      (index_ok : Slice.index_usize s i = ok run)
      (extends_past : cur < run.«end»)
      (after : end_pos ≤ run.start) :
      WriteUncoveredDone t end_pos len ⟨r, cur, i⟩ (r, cur)

/-- A run of `arrive.Conn.write_uncovered_loop` from `st` to `out`. -/
abbrev WriteUncoveredLoopRun (t : E) (start_pos : U64) (data : Slice U8)
    (base end_pos : U64) (len : Usize)
    (st : WriteUncoveredState B) (out : ring.Ring B × U64) : Prop :=
  Loop.LoopWhile (WriteUncoveredStep iR iM eR t start_pos data base end_pos len)
    (WriteUncoveredDone eR t end_pos len) st out

/-- What a run of `arrive.Conn.write_uncovered` produces. -/
inductive WriteUncoveredRun (self : conn.Conn B E) (start_pos : U64) (data : Slice U8) :
    conn.Conn B E → Prop
  /-- After the loop, `cur < end_pos`: writes the trailing uncovered slice
  `data[cur - start_pos..]` at `cur - recv.next` and updates `recv_buffer`. -/
  | tail {end_pos cur off_u64 from_u64 : U64} {r r1 : ring.Ring B} {slice : Slice U8}
      (end_ok : start_pos + UScalar.cast .U64 (Slice.len data) = ok end_pos)
      (walk : WriteUncoveredLoopRun iR iM eR self.early.rows start_pos data
        self.incarnation.recv.next end_pos self.early.len
        ⟨self.recv_buffer, start_pos, 0#usize⟩ (r, cur))
      (more : cur < end_pos)
      (off_ok : cur - self.incarnation.recv.next = ok off_u64)
      (from_ok : cur - start_pos = ok from_u64)
      (slice_ok : core.slice.index.Slice.index
        (core.slice.index.SliceIndexRangeFromUsizeSlice U8) data
        { start := UScalar.cast .Usize from_u64 } = ok slice)
      (write_ok : ring.Ring.write_at iR iM r (UScalar.cast .Usize off_u64) slice = ok r1) :
      WriteUncoveredRun self start_pos data { self with recv_buffer := r1 }
  /-- After the loop, `end_pos ≤ cur`: all octets of `data` were already
  covered or written during the loop. -/
  | covered {end_pos cur : U64} {r : ring.Ring B}
      (end_ok : start_pos + UScalar.cast .U64 (Slice.len data) = ok end_pos)
      (walk : WriteUncoveredLoopRun iR iM eR self.early.rows start_pos data
        self.incarnation.recv.next end_pos self.early.len
        ⟨self.recv_buffer, start_pos, 0#usize⟩ (r, cur))
      (done : end_pos ≤ cur) :
      WriteUncoveredRun self start_pos data { self with recv_buffer := r }

private theorem write_uncovered_loop_iff (t : E) (start_pos : U64) (data : Slice U8)
    (base end_pos : U64) (len : Usize)
    (r : ring.Ring B) (cur : U64) (i : Usize) (out : ring.Ring B × U64) :
    arrive.Conn.write_uncovered_loop iR iM eR r t start_pos data base end_pos cur i len = ok out ↔
      WriteUncoveredLoopRun iR iM eR t start_pos data base end_pos len ⟨r, cur, i⟩ out := by
  constructor
  · revert r cur i out
    apply arrive.Conn.write_uncovered_loop.fixpoint_induct
      (motive := fun f => ∀ (r : ring.Ring B) (cur : U64) (i : Usize) (out : ring.Ring B × U64),
        f r cur i = ok out →
          WriteUncoveredLoopRun iR iM eR t start_pos data base end_pos len ⟨r, cur, i⟩ out)
    · exact Loop.answers_admissible3 (fun (r : ring.Ring B) (cur : U64) (i : Usize)
        (out : ring.Ring B × U64) =>
        WriteUncoveredLoopRun iR iM eR t start_pos data base end_pos len ⟨r, cur, i⟩ out)
    · intro f ih r cur i out h
      dsimp only at h
      by_cases hcond : ((i < len) && (cur < end_pos)) = true
      · simp only [hcond, ↓reduceIte] at h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        obtain ⟨below, more⟩ := hcond
        obtain ⟨s, as_ref_ok, h⟩ := Library.bind_ok_inv h
        obtain ⟨run, index_ok, h⟩ := Library.bind_ok_inv h
        by_cases covered : run.«end» ≤ cur
        · simp only [covered, ↓reduceIte] at h
          obtain ⟨i1, next, h⟩ := Library.bind_ok_inv h
          exact .step (.skip below more as_ref_ok index_ok covered next) (ih r cur i1 out h)
        · simp only [covered, ↓reduceIte] at h
          have extends_past : cur < run.«end» := Nat.lt_of_not_le covered
          by_cases after : end_pos ≤ run.start
          · simp only [ge_iff_le, after, ↓reduceIte] at h
            cases Library.ok_inj h
            exact .done (.past_end below more as_ref_ok index_ok extends_past after)
          · simp only [ge_iff_le, after, ↓reduceIte] at h
            have before : run.start < end_pos := Nat.lt_of_not_le after
            obtain ⟨r1, hr1, h⟩ := Library.bind_ok_inv h
            have adv : run.«end» > cur := gt_iff_lt.mpr extends_past
            simp only [adv, ↓reduceIte, bind_ok] at h
            obtain ⟨i1, next, h⟩ := Library.bind_ok_inv h
            by_cases gap : cur < run.start
            · simp only [gap, ↓reduceIte, lift, bind_ok] at hr1
              obtain ⟨off_u64, off_ok, hr1⟩ := Library.bind_ok_inv hr1
              obtain ⟨from_u64, from_ok, hr1⟩ := Library.bind_ok_inv hr1
              obtain ⟨to_u64, to_ok, hr1⟩ := Library.bind_ok_inv hr1
              obtain ⟨slice, slice_ok, hr1⟩ := Library.bind_ok_inv hr1
              exact .step (.write below more as_ref_ok index_ok extends_past before gap
                off_ok from_ok to_ok slice_ok hr1 next) (ih r1 run.«end» i1 out h)
            · simp only [gap, ↓reduceIte] at hr1
              cases Library.ok_inj hr1
              exact .step (.overlap below more as_ref_ok index_ok extends_past before
                (Nat.le_of_not_lt gap) next) (ih r run.«end» i1 out h)
      · simp only [hcond, Bool.false_eq_true, ↓reduceIte] at h
        cases Library.ok_inj h
        simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hcond
        refine .done (.done ?_)
        by_cases hlt_i : i < len
        · exact Or.inr (Nat.le_of_not_lt (hcond hlt_i))
        · exact Or.inl (Nat.le_of_not_lt hlt_i)
  · intro run
    have hloop : ∀ (st : WriteUncoveredState B) (out : ring.Ring B × U64),
        WriteUncoveredLoopRun iR iM eR t start_pos data base end_pos len st out →
        arrive.Conn.write_uncovered_loop iR iM eR st.r t start_pos data base end_pos st.cur st.i len =
          ok out := by
      intro st out hrun
      induction hrun with
      | done stop =>
        match stop with
        | .done (r := _) (cur := cur) (i := i) (stop := stop) =>
          unfold arrive.Conn.write_uncovered_loop
          have hfalse : ((i < len) && (cur < end_pos)) = false := by
            apply Bool.eq_false_iff.mpr
            intro h
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            obtain ⟨hi, hc⟩ := h
            rcases stop with hle | hle
            · exact Nat.not_lt_of_le hle hi
            · exact Nat.not_lt_of_le hle hc
          simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        | .past_end (r := _) (cur := cur) (i := i) (run := run) (below := below) (more := more)
            (as_ref_ok := as_ref_ok) (index_ok := index_ok) (extends_past := extends_past)
            (after := after) =>
          unfold arrive.Conn.write_uncovered_loop
          have hcond : ((i < len) && (cur < end_pos)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨below, more⟩
          have not_cov : ¬ (run.«end» ≤ cur) := Nat.not_le_of_gt extends_past
          have hge : run.start ≥ end_pos := ge_iff_le.mpr after
          simp only [hcond, ↓reduceIte, as_ref_ok, bind_ok, index_ok, not_cov, hge]
      | step next _ ih =>
        match next with
        | .skip (r := _) (cur := cur) (i := i) (run := run) (below := below) (more := more)
            (as_ref_ok := as_ref_ok) (index_ok := index_ok) (covered := covered) (next := next) =>
          unfold arrive.Conn.write_uncovered_loop
          have hcond : ((i < len) && (cur < end_pos)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨below, more⟩
          simp only [hcond, ↓reduceIte, as_ref_ok, bind_ok, index_ok, covered, next]
          exact ih
        | .write (r := _) (cur := cur) (i := i) (run := run) (below := below) (more := more)
            (as_ref_ok := as_ref_ok) (index_ok := index_ok) (extends_past := extends_past)
            (before := before) (gap := gap) (off_ok := off_ok) (from_ok := from_ok)
            (to_ok := to_ok) (slice_ok := slice_ok) (write_ok := write_ok) (next := next) =>
          unfold arrive.Conn.write_uncovered_loop
          have hcond : ((i < len) && (cur < end_pos)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨below, more⟩
          have not_cov : ¬ (run.«end» ≤ cur) := Nat.not_le_of_gt extends_past
          have not_ge : ¬ (run.start ≥ end_pos) := Nat.not_le_of_gt before
          have adv : run.«end» > cur := gt_iff_lt.mpr extends_past
          simp only [hcond, ↓reduceIte, as_ref_ok, bind_ok, index_ok, not_cov, not_ge, gap,
            off_ok, lift, from_ok, to_ok, slice_ok, write_ok, adv, next]
          exact ih
        | .overlap (r := _) (cur := cur) (i := i) (run := run) (below := below) (more := more)
            (as_ref_ok := as_ref_ok) (index_ok := index_ok) (extends_past := extends_past)
            (before := before) (no_gap := no_gap) (next := next) =>
          unfold arrive.Conn.write_uncovered_loop
          have hcond : ((i < len) && (cur < end_pos)) = true := by
            simp only [Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨below, more⟩
          have not_cov : ¬ (run.«end» ≤ cur) := Nat.not_le_of_gt extends_past
          have not_ge : ¬ (run.start ≥ end_pos) := Nat.not_le_of_gt before
          have not_gap : ¬ (cur < run.start) := Nat.not_lt_of_le no_gap
          have adv : run.«end» > cur := gt_iff_lt.mpr extends_past
          simp only [hcond, ↓reduceIte, as_ref_ok, bind_ok, index_ok, not_cov, not_ge, not_gap,
            adv, next]
          exact ih
    exact hloop ⟨r, cur, i⟩ out run

private theorem loop_complete {t : E} {start_pos : U64} {data : Slice U8}
    {base end_pos : U64} {len : Usize}
    {r : ring.Ring B} {cur : U64} {i : Usize} {out : ring.Ring B × U64}
    (walk : WriteUncoveredLoopRun iR iM eR t start_pos data base end_pos len ⟨r, cur, i⟩ out) :
    arrive.Conn.write_uncovered_loop iR iM eR r t start_pos data base end_pos cur i len =
      ok out :=
  (write_uncovered_loop_iff iR iM eR t start_pos data base end_pos len r cur i out).mpr walk

/-- Forward direction of `write_uncovered_effect`. -/
theorem write_uncovered_to_run {self out : conn.Conn B E} {start_pos : U64}
    {data : Slice U8}
    (h : arrive.Conn.write_uncovered iR iM eR eM self start_pos data = ok out) :
    WriteUncoveredRun iR iM eR self start_pos data out := by
  unfold arrive.Conn.write_uncovered at h
  simp only [lift, bind_ok] at h
  obtain ⟨end_pos, end_ok, h⟩ := Library.bind_ok_inv h
  obtain ⟨r, cur, loop, h⟩ := Library.bind_pair_ok_inv h
  have walk := (write_uncovered_loop_iff iR iM eR self.early.rows start_pos data
    self.incarnation.recv.next end_pos self.early.len
    self.recv_buffer start_pos 0#usize (r, cur)).mp loop
  by_cases more : cur < end_pos
  · simp only [more, ↓reduceIte] at h
    obtain ⟨off_u64, off_ok, h⟩ := Library.bind_ok_inv h
    obtain ⟨from_u64, from_ok, h⟩ := Library.bind_ok_inv h
    obtain ⟨slice, slice_ok, h⟩ := Library.bind_ok_inv h
    obtain ⟨r1, write_ok, h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj h
    exact .tail end_ok walk more off_ok from_ok slice_ok write_ok
  · simp only [more, ↓reduceIte] at h
    cases Library.ok_inj h
    exact .covered end_ok walk (Nat.le_of_not_lt more)

/-- Backward direction of `write_uncovered_effect`. -/
theorem write_uncovered_of_run {self out : conn.Conn B E} {start_pos : U64}
    {data : Slice U8}
    (run : WriteUncoveredRun iR iM eR self start_pos data out) :
    arrive.Conn.write_uncovered iR iM eR eM self start_pos data = ok out := by
  unfold arrive.Conn.write_uncovered
  match run with
  | .tail (end_ok := end_ok) (walk := walk) (more := more) (off_ok := off_ok)
      (from_ok := from_ok) (slice_ok := slice_ok) (write_ok := write_ok) =>
    have loop := loop_complete iR iM eR walk
    simp only [lift, bind_ok, end_ok, loop, uncurry_apply_pair, more, ↓reduceIte,
      off_ok, from_ok, slice_ok, write_ok]
  | .covered (end_pos := end_pos) (cur := cur) (end_ok := end_ok) (walk := walk) (done := done) =>
    have loop := loop_complete iR iM eR walk
    have not_more : ¬ (cur < end_pos) := Nat.not_lt_of_le done
    simp only [lift, bind_ok, end_ok, loop, uncurry_apply_pair, not_more, ↓reduceIte]

/-- `arrive.Conn.write_uncovered` succeeds with `out` iff `WriteUncoveredRun` holds. -/
theorem write_uncovered_effect (self : conn.Conn B E) (start_pos : U64)
    (data : Slice U8) (out : conn.Conn B E) :
    arrive.Conn.write_uncovered iR iM eR eM self start_pos data = ok out ↔
      WriteUncoveredRun iR iM eR self start_pos data out :=
  ⟨write_uncovered_to_run iR iM eR eM, write_uncovered_of_run iR iM eR eM⟩

/-- Every run of `arrive.Conn.write_uncovered` produces the same connection. -/
theorem WriteUncoveredRun.det {self out1 out2 : conn.Conn B E}
    {start_pos : U64} {data : Slice U8}
    (h1 : WriteUncoveredRun iR iM eR self start_pos data out1)
    (h2 : WriteUncoveredRun iR iM eR self start_pos data out2) :
    out1 = out2 := by
  match h1, h2 with
  | .tail (end_ok := he1) (walk := hw1) (off_ok := ho1) (from_ok := hf1)
      (slice_ok := hs1) (write_ok := hwr1) ..,
    .tail (end_ok := he2) (walk := hw2) (off_ok := ho2) (from_ok := hf2)
      (slice_ok := hs2) (write_ok := hwr2) .. =>
    cases Library.ok_inj (he1.symm.trans he2)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
      ((loop_complete iR iM eR hw1).symm.trans (loop_complete iR iM eR hw2))
    cases Library.ok_inj (ho1.symm.trans ho2)
    cases Library.ok_inj (hf1.symm.trans hf2)
    cases Library.ok_inj (hs1.symm.trans hs2)
    cases Library.ok_inj (hwr1.symm.trans hwr2)
    rfl
  | .tail (end_ok := he1) (walk := hw1) (more := hm1) ..,
    .covered (end_ok := he2) (walk := hw2) (done := hd2) =>
    cases Library.ok_inj (he1.symm.trans he2)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
      ((loop_complete iR iM eR hw1).symm.trans (loop_complete iR iM eR hw2))
    exact absurd hm1 (Nat.not_lt_of_le hd2)
  | .covered (end_ok := he1) (walk := hw1) (done := hd1),
    .tail (end_ok := he2) (walk := hw2) (more := hm2) .. =>
    cases Library.ok_inj (he1.symm.trans he2)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
      ((loop_complete iR iM eR hw1).symm.trans (loop_complete iR iM eR hw2))
    exact absurd hm2 (Nat.not_lt_of_le hd1)
  | .covered (end_ok := he1) (walk := hw1) ..,
    .covered (end_ok := he2) (walk := hw2) .. =>
    cases Library.ok_inj (he1.symm.trans he2)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj
      ((loop_complete iR iM eR hw1).symm.trans (loop_complete iR iM eR hw2))
    rfl

/-- A run of `arrive.Conn.write_uncovered` changes only `recv_buffer`. -/
theorem WriteUncoveredRun.frame {self out : conn.Conn B E} {start_pos : U64}
    {data : Slice U8}
    (run : WriteUncoveredRun iR iM eR self start_pos data out) :
    out = { self with recv_buffer := out.recv_buffer } := by
  cases run <;> rfl

end TcpEffect
