import FictionetLayerTcp.Groups.assemble_Runs_add
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Effect.Arrive.EpRoundCheck
import TcpLayer.Effect.Output.SkipSacked
import TcpLayer.Effect.Seq.Max64
import FictionetLayerTcp.Groups.assemble_Runs_prune_below
import FictionetLayerTcp.Groups.arrive_Conn_ingest_sack_blocks_loop

/-! # `Conn::ingest_sack_blocks`, the one place proofs read it

`arrive.Conn.ingest_sack_blocks self sack sack_len inspect_new new_una` ingests up to
`min (sack_len as usize) 4` SACK blocks from `sack`, with `una` the larger of SND.UNA and `new_una`:

- First `assemble.Runs.prune_below` drops the runs that start at or below `una`.
- Each block `i` below `limit` lifts `block.left` and `block.right` from
  `self.incarnation.send.una`.
- Blocks outside `(una, SND.MAX]` or with `right ≤ left` are skipped.
- Valid blocks are added to `self.sacked` (`assemble.Runs.add`), update `covered`
  when `[left, right)` contains `ep_last_seq`, and, when `inspect_new` is set
  and `learned` is still `false`, check `first_hole` from
  `max64 left r.dropped` to `right` so `learned` becomes `true` when the block
  was added and had an unrecorded hole.
- After the loop, `ep_round_check` runs on `{ self with sacked := r }` with
  `covered` when `congestion.recovery = Recovery.Fast`,
  `output.Conn.skip_sacked` moves SND.NXT past the runs there, and
  `conn.Conn.refresh_cold_mask` updates the cold mask.

`ingest_sack_blocks_effect` states a run as `IngestSackBlocksRun`. This is the
only file that unfolds `arrive.Conn.ingest_sack_blocks` or names
`arrive.Conn.ingest_sack_blocks_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- Maximum number of SACK blocks `ingest_sack_blocks` reads from `sack`:
`min (sack_len as usize) 4`. -/
def ingestSackLimit (sack_len : U8) : Usize :=
  if UScalar.cast .Usize sack_len ≤ 4#usize then UScalar.cast .Usize sack_len else 4#usize

/-- `ingestSackLimit` never exceeds `4`. -/
theorem ingestSackLimit_le (sack_len : U8) : (ingestSackLimit sack_len).val ≤ 4 := by
  unfold ingestSackLimit
  split
  · rename_i h
    have h4 : (4#usize).val = 4 := rfl
    have hle : (UScalar.cast .Usize sack_len).val ≤ (4#usize).val := h
    omega
  · have h4 : (4#usize).val = 4 := rfl
    omega

/-- A segment carries at most four SACK blocks: all are read. -/
theorem ingestSackLimit_val {sack_len : U8} (four : sack_len.val ≤ 4) : (ingestSackLimit sack_len).val = sack_len.val := by
  have cast : (UScalar.cast .Usize sack_len).val = sack_len.val := UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by simp)
  unfold ingestSackLimit
  split
  · exact cast
  · rename_i more
    exact absurd (show (UScalar.cast .Usize sack_len).val ≤ 4 by omega) more

/-- Whether a SACK block `[left, right)` covers `last`. -/
def sackBlockCovers (left right last : U64) : Bool :=
  (left <= last) && (last < right)

/-- `sackBlockCovers` holds exactly when `left ≤ last` and `last < right`. -/
theorem sackBlockCovers_iff (left right last : U64) :
    sackBlockCovers left right last = true ↔ left ≤ last ∧ last < right := by
  simp [sackBlockCovers]

/-- The row passed to `output.Conn.skip_sacked` after ingesting SACK blocks:
in `Fast` recovery, `ep_round_check` runs on `{ self with sacked := r }` with
`covered`; otherwise `{ self with sacked := r }` is passed directly. -/
def ingestSackRound (self : conn.Conn B E) (r : assemble.Runs E) (covered : Bool) :
    conn.Conn B E :=
  match self.incarnation.congestion.recovery with
  | .Fast => epRoundCheck { self with sacked := r } covered
  | .None | .Timeout => { self with sacked := r }

/-- In `Fast` recovery, `ingestSackRound` runs `epRoundCheck` with `covered`. -/
theorem ingestSackRound_fast {self : conn.Conn B E} (r : assemble.Runs E) (covered : Bool)
    (hfast : self.incarnation.congestion.recovery = congestion.Recovery.Fast) :
    ingestSackRound self r covered = epRoundCheck { self with sacked := r } covered := by
  simp only [ingestSackRound, hfast]

/-- Outside `Fast` recovery, `ingestSackRound` keeps `{ self with sacked := r }`. -/
theorem ingestSackRound_not_fast {self : conn.Conn B E} (r : assemble.Runs E)
    (covered : Bool) (hnot : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast) :
    ingestSackRound self r covered = { self with sacked := r } := by
  unfold ingestSackRound
  cases hr : self.incarnation.congestion.recovery with
  | Fast => exact absurd hr hnot
  | None => rfl
  | Timeout => rfl

/-- `ingestSackRound` sets the scoreboard and, in fast recovery, may end the round: its count starts again at zero. -/
theorem ingestSackRound_shape (self : conn.Conn B E) (r : assemble.Runs E) (covered : Bool) :
    ∃ segments, (segments = self.incarnation.send_cold.ep_seg_sent ∨ segments = 0#u64) ∧
      ingestSackRound self r covered = { self with sacked := r, incarnation.send_cold.ep_seg_sent := segments } := by
  unfold ingestSackRound
  split
  · unfold epRoundCheck
    split
    · exact ⟨_, .inr rfl, rfl⟩
    · exact ⟨_, .inl rfl, rfl⟩
  · exact ⟨_, .inl rfl, rfl⟩
  · exact ⟨_, .inl rfl, rfl⟩

/-- One iteration of `arrive.Conn.ingest_sack_blocks_loop` at SACK block `i`,
updating `(r, covered, learned)`. -/
inductive IngestSackStep (sndUna sndMax : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (last una : U64) :
    Usize → assemble.Runs E × Bool × Bool → assemble.Runs E × Bool × Bool → Prop
  /-- Block `i` is outside `(una, sndMax]` or empty (`right ≤ left`): skipped. -/
  | skip {r : assemble.Runs E} {covered learned : Bool} {i : Usize}
      {block : fictionet_proto_tcp.segment.SackBlock} {left right : U64}
      (read_ok : Array.index_usize sack i = ok block)
      (lift_left : seq.lift_seq sndUna block.left = ok left)
      (lift_right : seq.lift_seq sndUna block.right = ok right)
      (out_of_range : ¬ (una < left ∧ left < right ∧ right ≤ sndMax)) :
      IngestSackStep sndUna sndMax sack inspect_new last una i (r, covered, learned) (r, covered, learned)
  /-- Block `i` is in `(una, sndMax]` with `left < right`, and `first_hole` is
  not checked (`inspect_new = false` or `learned = true`):
  adds `[left, right)` to `r`, updates `covered`, and keeps `learned`. -/
  | add_plain {r r' : assemble.Runs E} {covered learned added : Bool} {i : Usize}
      {block : fictionet_proto_tcp.segment.SackBlock} {left right : U64}
      (read_ok : Array.index_usize sack i = ok block)
      (lift_left : seq.lift_seq sndUna block.left = ok left)
      (lift_right : seq.lift_seq sndUna block.right = ok right)
      (above_una : una < left)
      (nonempty : left < right)
      (le_max : right ≤ sndMax)
      (no_inspect : inspect_new = false ∨ learned = true)
      (add_ok : assemble.Runs.add eR eM r left right = ok (added, r')) :
      IngestSackStep sndUna sndMax sack inspect_new last una i (r, covered, learned)
        (r', covered || sackBlockCovers left right last, learned)
  /-- Block `i` is in `(una, sndMax]` with `left < right`, `inspect_new = true`
  and `learned = false`: checks `first_hole` from
  `max64 left r.dropped` to `right`, adds `[left, right)` to `r`, updates
  `covered`, and sets `learned` when `holeStart < holeEnd`. -/
  | add_inspect {r r' : assemble.Runs E} {covered learned added : Bool} {i : Usize}
      {block : fictionet_proto_tcp.segment.SackBlock} {left right holeStart holeEnd : U64}
      (read_ok : Array.index_usize sack i = ok block)
      (lift_left : seq.lift_seq sndUna block.left = ok left)
      (lift_right : seq.lift_seq sndUna block.right = ok right)
      (above_una : una < left)
      (nonempty : left < right)
      (le_max : right ≤ sndMax)
      (do_inspect : inspect_new = true)
      (not_learned : learned = false)
      (hole_ok : assemble.Runs.first_hole eR eM r (greater left r.dropped) right =
        ok (holeStart, holeEnd))
      (add_ok : assemble.Runs.add eR eM r left right = ok (added, r')) :
      IngestSackStep sndUna sndMax sack inspect_new last una i (r, covered, learned)
        (r', covered || sackBlockCovers left right last, decide (holeStart < holeEnd))

/-- Each iteration of `arrive.Conn.ingest_sack_blocks_loop` is deterministic. -/
theorem IngestSackStep.det {sndUna sndMax : U64}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {inspect_new : Bool} {last una : U64} {i : Usize}
    {acc out1 out2 : assemble.Runs E × Bool × Bool}
    (h1 : IngestSackStep eR eM sndUna sndMax sack inspect_new last una i acc out1)
    (h2 : IngestSackStep eR eM sndUna sndMax sack inspect_new last una i acc out2) :
    out1 = out2 := by
  rcases acc with ⟨r, covered, learned⟩
  match h1 with
  | .skip (read_ok := hr1) (lift_left := hl1) (lift_right := hri1) (out_of_range := hoor1) =>
    match h2 with
    | .skip .. => rfl
    | .add_plain (read_ok := hr2) (lift_left := hl2) (lift_right := hri2)
        (above_una := ha2) (nonempty := hn2) (le_max := hm2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hri1.symm.trans hri2)
      exact absurd ⟨ha2, hn2, hm2⟩ hoor1
    | .add_inspect (read_ok := hr2) (lift_left := hl2) (lift_right := hri2)
        (above_una := ha2) (nonempty := hn2) (le_max := hm2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hri1.symm.trans hri2)
      exact absurd ⟨ha2, hn2, hm2⟩ hoor1
  | .add_plain (read_ok := hr1) (lift_left := hl1) (lift_right := hri1)
      (above_una := ha1) (nonempty := hn1) (le_max := hm1) (no_inspect := hno1)
      (add_ok := hadd1) =>
    match h2 with
    | .skip (read_ok := hr2) (lift_left := hl2) (lift_right := hri2) (out_of_range := hoor2) =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hri1.symm.trans hri2)
      exact absurd ⟨ha1, hn1, hm1⟩ hoor2
    | .add_plain (read_ok := hr2) (lift_left := hl2) (lift_right := hri2)
        (add_ok := hadd2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hri1.symm.trans hri2)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hadd1.symm.trans hadd2)
      rfl
    | .add_inspect (read_ok := hr2) (lift_left := hl2)
        (do_inspect := hinsp2) (not_learned := hnl2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      rcases hno1 with hfalse | htrue
      · cases hfalse.symm.trans hinsp2
      · cases htrue.symm.trans hnl2
  | .add_inspect (read_ok := hr1) (lift_left := hl1) (lift_right := hri1)
      (above_una := ha1) (nonempty := hn1) (le_max := hm1)
      (do_inspect := hinsp1) (not_learned := hnl1)
      (hole_ok := hhole1) (add_ok := hadd1) =>
    match h2 with
    | .skip (read_ok := hr2) (lift_left := hl2) (lift_right := hri2) (out_of_range := hoor2) =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hri1.symm.trans hri2)
      exact absurd ⟨ha1, hn1, hm1⟩ hoor2
    | .add_plain (read_ok := hr2) (lift_left := hl2) (no_inspect := hno2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      rcases hno2 with hfalse | htrue
      · cases hfalse.symm.trans hinsp1
      · cases htrue.symm.trans hnl1
    | .add_inspect (read_ok := hr2) (lift_left := hl2) (lift_right := hri2)
        (hole_ok := hhole2) (add_ok := hadd2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      cases Library.ok_inj (hri1.symm.trans hri2)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhole1.symm.trans hhole2)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hadd1.symm.trans hadd2)
      rfl

/-- What a run of `arrive.Conn.ingest_sack_blocks` answers: whether new SACK
information was learned and the resulting connection. -/
inductive IngestSackBlocksRun (self : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (inspect_new : Bool) (new_una : U64) : Bool × conn.Conn B E → Prop
  /-- Drops the runs that start at or below the new SND.UNA, folds `IngestSackStep` over `[0, ingestSackLimit sack_len)`, runs
  `ep_round_check` when in `Fast` recovery, moves SND.NXT past the runs there,
  and refreshes the cold mask. -/
  | run {pruned r : assemble.Runs E} {covered learned : Bool} {moved out : conn.Conn B E}
      (prune_ok : assemble.Runs.prune_below eR eM self.sacked (greater self.incarnation.send.una new_una) = ok pruned)
      (fold : Loop.LoopFold (ingestSackLimit sack_len)
        (IngestSackStep eR eM self.incarnation.send.una self.incarnation.send.max sack inspect_new
          self.incarnation.send_cold.ep_last_seq (greater self.incarnation.send.una new_una))
        0#usize (pruned, false, false) (r, covered, learned))
      (skip_ok : output.Conn.skip_sacked iR iM eR eM (ingestSackRound self r covered) = ok moved)
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM moved = ok out) :
      IngestSackBlocksRun self sack sack_len inspect_new new_una (learned, out)

private abbrev ingestLoop (sndUna sndMax : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (limit : Usize) (last una : U64)
    (acc : assemble.Runs E × Bool × Bool) (i : Usize) :
    Result (assemble.Runs E × Bool × Bool) :=
  let (r, covered, learned) := acc
  arrive.Conn.ingest_sack_blocks_loop eR eM sndUna sndMax r sack inspect_new limit last una covered i learned

private theorem ingest_loop_done (sndUna sndMax : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (limit : Usize) (last una : U64)
    (acc : assemble.Runs E × Bool × Bool) (i : Usize)
    (res : assemble.Runs E × Bool × Bool)
    (past : ¬ i.val < limit.val) :
    ingestLoop eR eM sndUna sndMax sack inspect_new limit last una acc i = ok res ↔ res = acc := by
  rcases acc with ⟨r, covered, learned⟩
  have hge : ¬ (i < limit) := past
  change arrive.Conn.ingest_sack_blocks_loop eR eM sndUna sndMax r sack inspect_new limit last una covered i
      learned = ok res ↔ res = (r, covered, learned)
  rw [arrive.Conn.ingest_sack_blocks_loop]
  simp only [hge, ↓reduceIte]
  exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩

private theorem ingest_loop_step (sndUna sndMax : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (limit : Usize) (last una : U64)
    (acc : assemble.Runs E × Bool × Bool) (i i1 : Usize)
    (res : assemble.Runs E × Bool × Bool)
    (below : i.val < limit.val) (inc : i + 1#usize = ok i1) :
    ingestLoop eR eM sndUna sndMax sack inspect_new limit last una acc i = ok res ↔
      ∃ acc', IngestSackStep eR eM sndUna sndMax sack inspect_new last una i acc acc' ∧
        ingestLoop eR eM sndUna sndMax sack inspect_new limit last una acc' i1 = ok res := by
  rcases acc with ⟨r, covered, learned⟩
  have hlt : i < limit := below
  conv_lhs =>
    change arrive.Conn.ingest_sack_blocks_loop eR eM sndUna sndMax r sack inspect_new limit last una covered i
        learned = ok res
    rw [arrive.Conn.ingest_sack_blocks_loop]
    simp only [hlt, ↓reduceIte]
  constructor
  · intro h
    obtain ⟨block, hread, h⟩ := Library.bind_ok_inv h
    obtain ⟨left, hl, h⟩ := Library.bind_ok_inv h
    obtain ⟨right, hri, h⟩ := Library.bind_ok_inv h
    obtain ⟨r1, covered1, learned1, hbody, h⟩ := Library.bind_triple_ok_inv h
    obtain ⟨i1', hinc', h⟩ := Library.bind_ok_inv h
    cases Library.ok_inj (inc.symm.trans hinc')
    by_cases hrange : una < left ∧ left < right ∧ right ≤ sndMax
    · obtain ⟨ha, hn, hm⟩ := hrange
      have hcond : (((left > una) && (left < right)) && (right <= sndMax)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨⟨ha, hn⟩, hm⟩
      simp only [hcond, ↓reduceIte] at hbody
      by_cases hinsp : (inspect_new && decide (¬ learned = true)) = true
      · simp only [hinsp, ↓reduceIte, max64_eq, bind_ok] at hbody
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true] at hinsp
        obtain ⟨hdi, hnl⟩ := hinsp
        obtain ⟨r2, learned2, hchk, hbody⟩ := Library.bind_pair_ok_inv hbody
        obtain ⟨holeStart, holeEnd, hhole, hchk⟩ := Library.bind_pair_ok_inv hchk
        obtain ⟨b, hb, hchk⟩ := Library.bind_ok_inv hchk
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hchk
        have hbeq : b = decide (holeStart < holeEnd) := by
          by_cases hlt : holeStart < holeEnd
          · simp only [hlt, ↓reduceIte] at hb
            rw [← Library.ok_inj hb, decide_eq_true hlt]
          · simp only [hlt, ↓reduceIte, hnl] at hb
            rw [← Library.ok_inj hb, decide_eq_false hlt]
        subst hbeq
        obtain ⟨added, r3, hadd, hbody⟩ := Library.bind_pair_ok_inv hbody
        obtain ⟨rfl, hc⟩ := Library.ok_pair_inj hbody
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        exact ⟨_, .add_inspect hread hl hri ha hn hm hdi hnl hhole hadd, h⟩
      · have hinspF : (inspect_new && decide (¬ learned = true)) = false :=
          Bool.eq_false_iff.mpr hinsp
        simp only [hinspF, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at hbody
        obtain ⟨added, r3, hadd, hbody⟩ := Library.bind_pair_ok_inv hbody
        obtain ⟨rfl, hc⟩ := Library.ok_pair_inj hbody
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        have hno : inspect_new = false ∨ learned = true := by
          cases inspect_new <;> cases learned <;> simp at hinspF ⊢
        exact ⟨_, .add_plain hread hl hri ha hn hm hno hadd, h⟩
    · have hcond : (((left > una) && (left < right)) && (right <= sndMax)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, and_assoc] at h
        exact hrange h
      simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hbody
      obtain ⟨rfl, hc⟩ := Library.ok_pair_inj hbody
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
      exact ⟨_, .skip hread hl hri hrange, h⟩
  · rintro ⟨acc', st, hrest⟩
    revert hrest
    match st with
    | .skip (left := left) (right := right) (read_ok := read_ok) (lift_left := lift_left)
        (lift_right := lift_right) (out_of_range := out_of_range) =>
      intro hrest
      have hcond : (((left > una) && (left < right)) && (right <= sndMax)) = false := by
        rw [Bool.eq_false_iff]
        intro h
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, and_assoc] at h
        exact out_of_range h
      simp only [read_ok, lift_left, lift_right, hcond, Bool.false_eq_true, ↓reduceIte,
        bind_ok, uncurry_apply_pair, inc]
      exact hrest
    | .add_plain (left := left) (right := right) (read_ok := read_ok) (lift_left := lift_left)
        (lift_right := lift_right) (above_una := above_una) (nonempty := nonempty)
        (le_max := le_max) (no_inspect := no_inspect) (add_ok := add_ok) =>
      intro hrest
      have hcond : (((left > una) && (left < right)) && (right <= sndMax)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨⟨above_una, nonempty⟩, le_max⟩
      have hinspF : (inspect_new && decide (¬ learned = true)) = false := by
        rcases no_inspect with hfalse | htrue
        · simp [hfalse]
        · simp [htrue]
      simp only [read_ok, lift_left, lift_right, hcond, hinspF, Bool.false_eq_true, ↓reduceIte,
        bind_ok, uncurry_apply_pair, add_ok, inc]
      exact hrest
    | .add_inspect (left := left) (right := right) (holeStart := holeStart) (holeEnd := holeEnd)
        (read_ok := read_ok) (lift_left := lift_left) (lift_right := lift_right)
        (above_una := above_una) (nonempty := nonempty) (le_max := le_max)
        (do_inspect := do_inspect) (not_learned := not_learned) (hole_ok := hole_ok) (add_ok := add_ok) =>
      intro hrest
      subst do_inspect
      subst not_learned
      have hcond : (((left > una) && (left < right)) && (right <= sndMax)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨⟨above_una, nonempty⟩, le_max⟩
      have hinspT : (true && decide (¬ false = true)) = true := rfl
      have hite : (if holeStart < holeEnd then ok true else ok false) = ok (decide (holeStart < holeEnd)) := by
        by_cases hlt : holeStart < holeEnd <;> simp [hlt]
      simp only [read_ok, lift_left, lift_right, hcond, hinspT, ↓reduceIte,
        max64_eq, bind_ok, hole_ok, hite, uncurry_apply_pair, add_ok, inc]
      exact hrest

private theorem ingest_sack_blocks_loop_iff (sndUna sndMax : U64)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (limit : Usize) (last una : U64)
    (i : Usize) (r : assemble.Runs E) (covered learned : Bool)
    (res : assemble.Runs E × Bool × Bool) :
    arrive.Conn.ingest_sack_blocks_loop eR eM sndUna sndMax r sack inspect_new limit last una covered i learned =
        ok res ↔
      Loop.LoopFold limit (IngestSackStep eR eM sndUna sndMax sack inspect_new last una)
        i (r, covered, learned) res := by
  refine (Loop.loopFoldOut_iff (ingestLoop eR eM sndUna sndMax sack inspect_new limit last una) limit
    (IngestSackStep eR eM sndUna sndMax sack inspect_new last una) id
    (ingest_loop_done eR eM sndUna sndMax sack inspect_new limit last una)
    (ingest_loop_step eR eM sndUna sndMax sack inspect_new limit last una)
    i (r, covered, learned) res).trans ⟨?_, fun fold => ⟨_, fold, rfl⟩⟩
  rintro ⟨_, fold, rfl⟩
  exact fold

private theorem ingestSackLimit_step (sack_len : U8) :
    (if UScalar.cast .Usize sack_len <= 4#usize then ok (UScalar.cast .Usize sack_len)
     else ok 4#usize) = ok (ingestSackLimit sack_len) := by
  unfold ingestSackLimit
  split <;> rfl

/-- The effect lemma of `Conn::ingest_sack_blocks`, the only proof that unfolds
`arrive.Conn.ingest_sack_blocks` or names `arrive.Conn.ingest_sack_blocks_loop`. -/
theorem ingest_sack_blocks_effect (self : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (sack_len : U8) (inspect_new : Bool) (new_una : U64) (out : Bool × conn.Conn B E) :
    arrive.Conn.ingest_sack_blocks iR iM eR eM self sack sack_len inspect_new new_una = ok out ↔
      IngestSackBlocksRun iR iM eR eM self sack sack_len inspect_new new_una out := by
  have body : arrive.Conn.ingest_sack_blocks iR iM eR eM self sack sack_len inspect_new new_una = (do
      let pruned ← assemble.Runs.prune_below eR eM self.sacked (greater self.incarnation.send.una new_una)
      let (r, covered, learned) ← arrive.Conn.ingest_sack_blocks_loop eR eM self.incarnation.send.una
        self.incarnation.send.max pruned sack inspect_new (ingestSackLimit sack_len)
        self.incarnation.send_cold.ep_last_seq (greater self.incarnation.send.una new_una) false 0#usize false
      let moved ← output.Conn.skip_sacked iR iM eR eM (ingestSackRound self r covered)
      let out ← conn.Conn.refresh_cold_mask iR iM eR eM moved
      ok (learned, out)) := by
    unfold arrive.Conn.ingest_sack_blocks ingestSackRound
    simp only [lift, bind_ok, ingestSackLimit_step, max64_eq]
    cases same : self.incarnation.congestion.recovery <;> simp [ep_round_check_eq] <;> rw [← same]
  rw [body]
  constructor
  · intro run
    obtain ⟨pruned, prune, run⟩ := Library.bind_ok_inv run
    obtain ⟨r, covered, learned, loop, run⟩ := Library.bind_triple_ok_inv run
    obtain ⟨moved, skip, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, refresh, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact .run prune ((ingest_sack_blocks_loop_iff ..).mp loop) skip refresh
  · rintro ⟨prune, fold, skip, refresh⟩
    simp only [prune, (ingest_sack_blocks_loop_iff ..).mpr fold, skip, refresh, bind_ok, uncurry_apply_pair]

variable {iR iM eR eM} in
/-- The blocks of a segment write the scoreboard, the count of the recovery round (kept, or zero), SND.NXT and the cold
mask, and nothing else of the row. -/
theorem ingest_sack_blocks_shape {self d : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {inspect_new learned : Bool} {new_una : U64}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM self sack sack_len inspect_new new_una = ok (learned, d)) :
    ∃ runs segments next, (segments = self.incarnation.send_cold.ep_seg_sent ∨ segments = 0#u64) ∧
      conn.Conn.refresh_cold_mask iR iM eR eM { self with
        sacked := runs, incarnation.send_cold.ep_seg_sent := segments, incarnation.send.next := next } = ok d := by
  obtain @⟨_, runs, covered, _, _, _, -, -, skip, refresh⟩ := (ingest_sack_blocks_effect iR iM eR eM ..).mp h
  obtain ⟨segments, round, shape⟩ := ingestSackRound_shape self runs covered
  obtain ⟨-⟩ := (skip_sacked_effect iR iM eR eM _ _).mp skip
  rw [shape] at refresh
  exact ⟨_, _, _, round, refresh⟩

/-- New information is learned only where it is looked for. -/
theorem ingest_sack_fold_inspect {sndUna sndMax last una : U64} {limit i : Usize}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {inspect_new : Bool}
    {before after : assemble.Runs E × Bool × Bool}
    (fold : Loop.LoopFold limit (IngestSackStep eR eM sndUna sndMax sack inspect_new last una) i before after)
    (learned : after.2.2 = true) : before.2.2 = true ∨ inspect_new = true := by
  induction fold with
  | done => exact .inl learned
  | step _ st _ _ ih =>
    cases st with
    | skip | add_plain => exact ih learned
    | add_inspect _ _ _ _ _ _ looked => exact .inr looked

variable {iR iM eR eM} in
theorem ingest_sack_blocks_learned_inspect {self d : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {inspect_new : Bool} {new_una : U64}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM self sack sack_len inspect_new new_una = ok (true, d)) :
    inspect_new = true := by
  obtain ⟨-, fold, -, -⟩ := (ingest_sack_blocks_effect iR iM eR eM ..).mp h
  exact (ingest_sack_fold_inspect eR eM fold rfl).resolve_left Bool.false_ne_true

/-- Every run of `arrive.Conn.ingest_sack_blocks` produces the same result. -/
theorem IngestSackBlocksRun.det {self : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8} {inspect_new : Bool} {new_una : U64} {out1 out2 : Bool × conn.Conn B E}
    (h1 : IngestSackBlocksRun iR iM eR eM self sack sack_len inspect_new new_una out1)
    (h2 : IngestSackBlocksRun iR iM eR eM self sack sack_len inspect_new new_una out2) :
    out1 = out2 :=
  Library.ok_inj
    (((ingest_sack_blocks_effect iR iM eR eM self sack sack_len inspect_new new_una out1).mpr h1).symm.trans
      ((ingest_sack_blocks_effect iR iM eR eM self sack sack_len inspect_new new_una out2).mpr h2))

end TcpEffect
