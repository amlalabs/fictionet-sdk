module

public import TcpLayer.Lemmas.Scoreboard.PipeAndHole
import all Aeneas.Std.Scalar.SaturatingOps
import TcpLayer.Effect.Assemble.HolePipe
import TcpLayer.Effect.Assemble.LostEdge
import TcpLayer.Effect.Assemble.Pipe
import TcpLayer.Effect.Assemble.FirstHole
import TcpLayer.Effect.Assemble.RunsLostEdge
import TcpLayer.Effect.Assemble.RunsPipe
import TcpLayer.Effect.Assemble.RunsFirstHole
import TcpLayer.Effect.Seq.Sub0

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec.SackRecovery

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

public section

namespace TcpLayerScoreboard

/-- The board of a table: its first `len` rows, each `(start, end)`. A
notation, so no statement mentions a definition of this package. -/
local notation "board⟦" rows ", " len "⟧" =>
  List.map
    (fun r : fictionet_layer_tcp.assemble.Run =>
      (UScalar.val (fictionet_layer_tcp.assemble.Run.start r),
        UScalar.val (fictionet_layer_tcp.assemble.Run.«end» r)))
    (List.take (UScalar.val len) (rows).val)


/-- When no ranges have been dropped, the native edge computes RFC 6675
section 4 `IsLost` on every octet that is not SACKed. -/
theorem lost_edge_rfc (rows : Slice assemble.Run) (len : Usize) (mss e : U64)
    (h : assemble.lost_edge rows len mss 0#u64 = ok e)
    (hap : Apart board⟦rows, len⟧) :
    ∀ s, sacked board⟦rows, len⟧ s = false →
      (s < e.val ↔ isLost board⟦rows, len⟧ mss.val s = true) := by
  intro s hs
  simpa only [show (0#u64 : U64).val = 0 from rfl, isLostKept_zero] using
    lost_edge_kept rows len mss 0#u64 e h hap s hs


/-- RFC 6675 section 4, `SetPipe`: what `assemble.pipe` answers for `una`,
`max`, the edge and `rxt`, on a table whose board is `Apart` with every run
inside `una ≤ start` and `stop ≤ max`, and with the edge as
`lost_edge_rfc` gives it, is the pipe `SetPipe ()` "MUST set": the sum,
over each octet from `una` up to `max` that is not SACKed, of one unless
it is lost and one more when it is below `rxt`. -/
theorem pipe_rfc (rows : Slice assemble.Run) (len : Usize) (mss una mx edge rxt p : U64)
    (h : assemble.pipe rows len una mx edge rxt = ok p)
    (hap : Apart board⟦rows, len⟧)
    (hin : ∀ r ∈ board⟦rows, len⟧, una.val ≤ r.1 ∧ r.2 ≤ mx.val)
    (hedge : ∀ s, sacked board⟦rows, len⟧ s = false →
      (s < edge.val ↔ isLost board⟦rows, len⟧ mss.val s = true)) :
    PipeOk board⟦rows, len⟧ mss.val una.val mx.val rxt.val p.val :=
  pipe_ok hap hin hedge
    (pipe_val rows len _ (board_length_le rows len) (board_get rows len) una mx edge rxt p h)


/-- RFC 6675 (the scoreboard read for a retransmission): on a table whose
board is `Apart`, `assemble.first_hole` asked from `from` up to `max`
answers `(from, from)` when `max ≤ from`; otherwise every octet from
`from` up to the start it answers is SACKed, and either no octet from the
start up to the end it answers is SACKed, the end at most `max`, or every
octet from `from` up to `max` is SACKed and it answers `(max, max)`. -/
theorem first_hole_rfc (rows : Slice assemble.Run) (len : Usize) (frm mx hs he : U64)
    (h : assemble.first_hole rows len frm mx = ok (hs, he))
    (hap : Apart board⟦rows, len⟧) :
    (mx.val ≤ frm.val ∧ hs.val = frm.val ∧ he.val = frm.val) ∨
    (frm.val < mx.val ∧ frm.val ≤ hs.val ∧
      (∀ s, frm.val ≤ s → s < hs.val → sacked board⟦rows, len⟧ s = true) ∧
      ((hs.val < he.val ∧ he.val ≤ mx.val ∧
          ∀ s, hs.val ≤ s → s < he.val → sacked board⟦rows, len⟧ s = false) ∨
        (hs.val = mx.val ∧ he.val = mx.val))) := by
  match (TcpEffect.first_hole_effect rows len frm mx (hs, he)).mp h with
  | .empty (ge := hge) =>
    have hgev : mx.val ≤ frm.val := hge
    exact Or.inl ⟨hgev, rfl, rfl⟩
  | .scan (lt := hlt) (loop := hloop) =>
    have hltv : frm.val < mx.val := by
      have : ¬ (mx.val ≤ frm.val) := hlt
      omega
    exact Or.inr ⟨hltv, first_hole_loop_spec rows len _ (board_length_le rows len)
      (board_get rows len) hap frm.val mx (frm, 0#usize) (hs, he) hloop (Nat.le_refl _) hltv
      (fun s h1 h2 => by dsimp only at h2; omega)
      (fun j _ hji => absurd hji (Nat.not_lt_zero _))⟩


/-- RFC 6675 section 4, `NextSeg` rule (1): on a table whose board is
`Apart` with every run ending at or before `max`, `assemble.first_hole`
asked from `max una rxt` up to the edge of `lost_edge_rfc` answers the
smallest octet that meets rule (1) ("(1.a) S2 is greater than HighRxt",
"(1.b) S2 is less than the highest octet covered by any received SACK",
"(1.c) IsLost (S2) returns true"), with an end up to which no octet is
SACKed; and an empty interval exactly when no octet meets the rule. -/
theorem next_lost_rfc (rows : Slice assemble.Run) (len : Usize)
    (mss una mx rxt frm edge hs he : U64)
    (hfrm : seq.max64 una rxt = ok frm)
    (h : assemble.first_hole rows len frm edge = ok (hs, he))
    (hap : Apart board⟦rows, len⟧)
    (hin : ∀ r ∈ board⟦rows, len⟧, r.2 ≤ mx.val)
    (hedge : ∀ s, sacked board⟦rows, len⟧ s = false →
      (s < edge.val ↔ isLost board⟦rows, len⟧ mss.val s = true)) :
    (hs.val < he.val →
      Rule1 board⟦rows, len⟧ mss.val una.val mx.val rxt.val hs.val ∧
      (∀ s, s < hs.val → ¬ Rule1 board⟦rows, len⟧ mss.val una.val mx.val rxt.val s) ∧
      (∀ s, hs.val ≤ s → s < he.val → sacked board⟦rows, len⟧ s = false)) ∧
    (¬ hs.val < he.val →
      ∀ s, ¬ Rule1 board⟦rows, len⟧ mss.val una.val mx.val rxt.val s) :=
  next_lost_pure (TcpEffect.max64_val hfrm) hin hedge (fun _ h => h)
    (first_hole_rfc rows len frm edge hs he h hap)

/-- The first native hole contains the first eligible octet under the
filtered loss criterion. An empty hole has no eligible octet. -/
theorem next_lost_kept (rows : Slice assemble.Run) (len : Usize)
    (mss dropped una mx rxt frm edge hs he : U64)
    (hfrm : seq.max64 una rxt = ok frm)
    (h : assemble.first_hole rows len frm edge = ok (hs, he))
    (hap : Apart board⟦rows, len⟧)
    (hin : ∀ r ∈ board⟦rows, len⟧, r.2 ≤ mx.val)
    (hedge : ∀ s, sacked board⟦rows, len⟧ s = false →
      (s < edge.val ↔ isLostKept board⟦rows, len⟧ dropped.val mss.val s = true)) :
    (hs.val < he.val →
      Rule1Kept board⟦rows, len⟧ dropped.val mss.val una.val mx.val rxt.val hs.val ∧
      (∀ s, s < hs.val → ¬ Rule1Kept board⟦rows, len⟧ dropped.val mss.val una.val mx.val rxt.val s) ∧
      (∀ s, hs.val ≤ s → s < he.val → sacked board⟦rows, len⟧ s = false)) ∧
    (¬ hs.val < he.val →
      ∀ s, ¬ Rule1Kept board⟦rows, len⟧ dropped.val mss.val una.val mx.val rxt.val s) :=
  next_lost_pure (TcpEffect.max64_val hfrm) hin hedge (fun _ h => isLostKept_sound h)
    (first_hole_rfc rows len frm edge hs he h hap)

/-! ## The methods of `Runs<E>` under the storage law -/

/-- `Runs::lost_edge` is `assemble.lost_edge` on the rows the storage
shows, for storage that keeps `PoolProofs.Lawful`. -/
theorem runs_lost_edge_eq {E : Type} (r : core.convert.AsRef E (Slice assemble.Run))
    (m : core.convert.AsMut E (Slice assemble.Run)) (lw : PoolProofs.Lawful r m)
    (t : assemble.Runs E) (mss : U64) :
    assemble.Runs.lost_edge r m t mss = assemble.lost_edge (lw.view t.rows) t.len mss t.dropped := by
  rw [TcpEffect.runs_lost_edge_eq, lw.as_ref, bind_ok]

/-- `Runs::pipe` is `assemble.pipe` on the rows the storage shows. -/
theorem runs_pipe_eq {E : Type} (r : core.convert.AsRef E (Slice assemble.Run))
    (m : core.convert.AsMut E (Slice assemble.Run)) (lw : PoolProofs.Lawful r m)
    (t : assemble.Runs E) (una mx edge rxt : U64) :
    assemble.Runs.pipe r m t una mx edge rxt =
      assemble.pipe (lw.view t.rows) t.len una mx edge rxt := by
  rw [TcpEffect.runs_pipe_eq, lw.as_ref, bind_ok]

/-- `Runs::first_hole` is `assemble.first_hole` on the rows the storage
shows. -/
theorem runs_first_hole_eq {E : Type} (r : core.convert.AsRef E (Slice assemble.Run))
    (m : core.convert.AsMut E (Slice assemble.Run)) (lw : PoolProofs.Lawful r m)
    (t : assemble.Runs E) (frm mx : U64) :
    assemble.Runs.first_hole r m t frm mx =
      assemble.first_hole (lw.view t.rows) t.len frm mx := by
  rw [TcpEffect.runs_first_hole_eq, lw.as_ref, bind_ok]

/-! ## Witnesses

A table of one run, `[12, 20)`, with `una = 10`, `max = 24`, SMSS 2 and
nothing sent again (`rxt = 10`). The 8 octets of the run are more than two
segments, so the octets 10 and 11 below it are lost and the edge is 12;
the octets 20 to 23 above it are not lost, so pipe is 4; the first lost
hole is `[10, 12)`. -/

section Witnesses

/-- The rows of the example table: one run, `[12, 20)`. -/
@[expose] def exRows : Slice assemble.Run :=
  Slice.from [{ start := 12#u64, «end» := 20#u64 }] (by
    have : 4294967295 ≤ Usize.max := by scalar_tac
    simp; omega)

theorem exRows_val : exRows.val = [{ start := 12#u64, «end» := 20#u64 }] := by
  simp [exRows]

theorem exRows_index :
    exRows.index_usize 0#usize = ok { start := 12#u64, «end» := 20#u64 } :=
  idx_lit _ _ _ (by simp [exRows_val])

/-- The board of the example table. -/
theorem witness_board : board⟦exRows, 1#usize⟧ = [(12, 20)] := by
  simp [exRows_val]

/-- The example's board is `Apart`. -/
theorem witness_apart : Apart board⟦exRows, 1#usize⟧ := by
  rw [witness_board]; decide

/-- The example's run lies in `una ≤ start` and `stop ≤ max`. -/
theorem witness_within :
    ∀ r ∈ board⟦exRows, 1#usize⟧, (10#u64 : U64).val ≤ r.1 ∧ r.2 ≤ (24#u64 : U64).val := by
  rw [witness_board]
  intro r hr
  rw [List.mem_singleton] at hr
  subst hr
  decide

/-- `assemble.lost_edge` on the example: the edge is 12. -/
theorem witness_lost_edge : assemble.lost_edge exRows 1#usize 2#u64 0#u64 = ok 12#u64 :=
  (TcpEffect.lost_edge_effect exRows 1#usize 2#u64 0#u64 12#u64).mpr <|
    .done (.byBytes (i := 1#usize) (i1 := 0#usize) (by decide)
      (sub_lit (x := 1#usize) (y := 1#usize) (z := 0#usize) (by simp))
      exRows_index
      (sub_lit (x := 20#u64) (y := 12#u64) (z := 8#u64) (by simp))
      (add_lit (x := 0#u64) (y := 8#u64) (z := 8#u64) (by simp))
      (.counted (by decide) (add_lit (x := 0#u64) (y := 1#u64) (z := 1#u64) (by simp)))
      (by decide)
      (mul_lit (x := 2#u64) (y := 2#u64) (z := 4#u64) (by simp))
      ⟨by decide, by decide⟩)

/-- `lost_edge_rfc` on the example: its hypotheses hold together. -/
theorem witness_lost_edge_rfc :
    ∀ s, sacked board⟦exRows, 1#usize⟧ s = false →
      (s < (12#u64 : U64).val ↔ isLost board⟦exRows, 1#usize⟧ (2#u64 : U64).val s = true) :=
  lost_edge_rfc exRows 1#usize 2#u64 12#u64 witness_lost_edge witness_apart

/-- `assemble.pipe` on the example: pipe is 4. -/
theorem witness_pipe :
    assemble.pipe exRows 1#usize 10#u64 24#u64 12#u64 10#u64 = ok 4#u64 := by
  have h1_max : seq.max64 10#u64 12#u64 = ok 12#u64 := by
    simp [TcpEffect.max64_eq, TcpEffect.greater]
  have h1_min : seq.min64 12#u64 10#u64 = ok 10#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have h2_max : seq.max64 20#u64 12#u64 = ok 20#u64 := by
    simp [TcpEffect.max64_eq, TcpEffect.greater]
  have h2_min : seq.min64 24#u64 10#u64 = ok 10#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  have h1 : assemble.hole_pipe 10#u64 12#u64 12#u64 10#u64 = ok 0#u64 :=
    (TcpEffect.hole_pipe_effect 10#u64 12#u64 12#u64 10#u64 0#u64).mpr <|
      .mk h1_max
        (by simp [TcpEffect.sub0_eq, sat_lit (x := 12#u64) (y := 12#u64) (z := 0#u64) (by simp)])
        h1_min
        (by simp [TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 10#u64) (z := 0#u64) (by simp)])
        (add_lit (x := 0#u64) (y := 0#u64) (z := 0#u64) (by simp))
  have h2 : assemble.hole_pipe 20#u64 24#u64 12#u64 10#u64 = ok 4#u64 :=
    (TcpEffect.hole_pipe_effect 20#u64 24#u64 12#u64 10#u64 4#u64).mpr <|
      .mk h2_max
        (by simp [TcpEffect.sub0_eq, sat_lit (x := 24#u64) (y := 20#u64) (z := 4#u64) (by simp)])
        h2_min
        (by simp [TcpEffect.sub0_eq, sat_lit (x := 10#u64) (y := 20#u64) (z := 0#u64) (by simp)])
        (add_lit (x := 4#u64) (y := 0#u64) (z := 4#u64) (by simp))
  exact (TcpEffect.pipe_effect exRows 1#usize 10#u64 24#u64 12#u64 10#u64 4#u64).mpr <|
    .mk (.step (i := 0#usize) (i1 := 1#usize) (by decide)
          (.mk exRows_index h1 (add_lit (x := 0#u64) (y := 0#u64) (z := 0#u64) (by simp)))
          (add_lit (x := 0#usize) (y := 1#usize) (z := 1#usize) (by simp))
          (.done (by decide)))
      h2 (add_lit (x := 0#u64) (y := 4#u64) (z := 4#u64) (by simp))

/-- `pipe_rfc` on the example: its hypotheses hold together, and the pipe
it gives is 4. -/
theorem witness_pipe_rfc :
    PipeOk board⟦exRows, 1#usize⟧ (2#u64 : U64).val (10#u64 : U64).val (24#u64 : U64).val
      (10#u64 : U64).val (4#u64 : U64).val :=
  pipe_rfc exRows 1#usize 2#u64 10#u64 24#u64 12#u64 10#u64 4#u64 witness_pipe witness_apart
    witness_within witness_lost_edge_rfc

/-- The spec's `SetPipe` on the example board, computed by itself. -/
example : PipeOk [(12, 20)] 2 10 24 10 4 := by decide

/-- `assemble.first_hole` on the example, from `max una rxt = 10` up to
the edge 12: the hole `[10, 12)`. -/
theorem witness_first_hole :
    assemble.first_hole exRows 1#usize 10#u64 12#u64 = ok (10#u64, 12#u64) := by
  have hmin : seq.min64 12#u64 12#u64 = ok 12#u64 := by
    simp [TcpEffect.min64_eq, TcpEffect.lesser]
  exact (TcpEffect.first_hole_effect exRows 1#usize 10#u64 12#u64 (10#u64, 12#u64)).mpr <|
    .scan (by decide)
      (.done (.gap (run := { start := 12#u64, «end» := 20#u64 })
        (by decide) exRows_index (by decide) (by decide) hmin))

theorem witness_max64 : seq.max64 10#u64 10#u64 = ok 10#u64 := by
  simp [TcpEffect.max64_eq, TcpEffect.greater]

/-- `next_lost_rfc` on the example: its hypotheses hold together, and
octet 10 meets rule (1). -/
theorem witness_next_lost_rfc :
    Rule1 board⟦exRows, 1#usize⟧ (2#u64 : U64).val (10#u64 : U64).val (24#u64 : U64).val
      (10#u64 : U64).val (10#u64 : U64).val :=
  ((next_lost_rfc exRows 1#usize 2#u64 10#u64 24#u64 10#u64 10#u64 12#u64 10#u64 12#u64
    witness_max64 witness_first_hole witness_apart (fun r hr => (witness_within r hr).2)
    witness_lost_edge_rfc).1 (by decide)).1

/-- `first_hole_rfc` on the example: its hypotheses hold together. -/
example := first_hole_rfc exRows 1#usize 10#u64 12#u64 10#u64 12#u64 witness_first_hole
  witness_apart

end Witnesses

end TcpLayerScoreboard

end
