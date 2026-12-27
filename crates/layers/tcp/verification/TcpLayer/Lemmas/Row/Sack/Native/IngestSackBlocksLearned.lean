import TcpLayer.Effect.Arrive.IngestSackBlocks
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist

/-! # A block that carries new SACK information is learned

`ingest_sack_blocks` answers that it learned something when a block has an octet the scoreboard
does not hold. Only two things can hide such an octet: a run the scoreboard dropped past SND.UNA,
or a block of the same segment that starts at or below SND.UNA and is recorded across it. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopRowSackNative

open TcpLayerTopRowSack
open TcpLayerTopRowSackMerge (seqOff)

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The new octet was learned, or the scoreboard dropped or holds an octet that hides it. -/
def LearnedOrHidden (lwE : PoolProofs.Lawful eR eM) (una : Nat) (learned : Bool)
    (runs : assemble.Runs E) : Prop :=
  learned = true ∨ una < runs.dropped.val ∨ inBoard (boardOf (lwE.view runs.rows) runs.len) una

private theorem hole_of_absent (lwE : PoolProofs.Lawful eR eM) {runs : assemble.Runs E}
    {start stop low high : U64} {lo hi p : Nat} (ordered : RunsInv lwE runs lo hi)
    (search : assemble.Runs.first_hole eR eM runs start stop = ok (low, high))
    (from_start : start.val ≤ p) (below : p < stop.val)
    (absent : ¬ inBoard (boardOf (lwE.view runs.rows) runs.len) p) : low < high := by
  rw [TcpLayerScoreboard.runs_first_hole_eq eR eM lwE] at search
  rcases TcpLayerScoreboard.first_hole_rfc _ _ _ _ _ _ search ordered.apart with
    ⟨empty, _⟩ | ⟨_, _, filled, ⟨hole, _⟩ | ⟨atEnd, _⟩⟩
  · omega
  · exact hole
  · obtain ⟨run, member, within⟩ := List.any_eq_true.mp (filled p from_start (by omega))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at within
    exact absurd ⟨run, member, within⟩ absent

/-- One block: the scoreboard stays in order and what is learned or hidden stays so. An octet the
scoreboard does not hold stays outside unless the block contains it. -/
private theorem step_learned (lwE : PoolProofs.Lawful eR eM) {sending : conn.Sending}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {una last : U64} {i : Usize}
    {runs runs1 : assemble.Runs E} {covered covered1 learned learned1 : Bool}
    (step : TcpEffect.IngestSackStep eR eM sending sack true una last i
      (runs, covered, learned) (runs1, covered1, learned1))
    (ordered : RunsInv lwE runs (sending.una.val + 1) sending.max.val) :
    RunsInv lwE runs1 (sending.una.val + 1) sending.max.val ∧
      (LearnedOrHidden lwE una.val learned runs → LearnedOrHidden lwE una.val learned1 runs1) ∧
      ∀ p, una.val < p → ¬ inBoard (boardOf (lwE.view runs.rows) runs.len) p →
        LearnedOrHidden lwE una.val learned1 runs1 ∨
          (¬ inBoard (boardOf (lwE.view runs1.rows) runs1.len) p ∧
            ∀ block left right, Array.index_usize sack i = ok block →
              seq.lift_seq sending.una block.left = ok left →
              seq.lift_seq sending.una block.right = ok right →
              sending.una < left ∧ left < right ∧ right ≤ sending.max →
              ¬ (left.val ≤ p ∧ p < right.val)) := by
  have same {block block1 : fictionet_proto_tcp.segment.SackBlock} {left left1 right right1 : U64}
      (read : Array.index_usize sack i = ok block) (read1 : Array.index_usize sack i = ok block1)
      (liftL : seq.lift_seq sending.una block.left = ok left)
      (liftL1 : seq.lift_seq sending.una block1.left = ok left1)
      (liftR : seq.lift_seq sending.una block.right = ok right)
      (liftR1 : seq.lift_seq sending.una block1.right = ok right1) :
      left = left1 ∧ right = right1 := by
    cases Library.ok_inj (read.symm.trans read1)
    exact ⟨Library.ok_inj (liftL.symm.trans liftL1), Library.ok_inj (liftR.symm.trans liftR1)⟩
  cases step with
  | skip read liftL liftR outside =>
    refine ⟨ordered, id, fun p _ absent => .inr ⟨absent, fun _ _ _ read1 liftL1 liftR1 valid => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := same read read1 liftL liftL1 liftR liftR1
    exact absurd valid outside
  | @add_plain _ _ _ _ _ _ _ left right read liftL liftR above nonempty atMost plain add =>
    obtain ⟨_, _, added, ordered1, drop, kept, sub, placed⟩ :=
      runs_add_board lwE runs left right _ _ ordered above atMost
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (added.symm.trans add)
    refine ⟨ordered1, Or.imp_right (Or.imp (fun h => h.trans_le drop) (kept una.val)), fun p past absent => ?_⟩
    by_cases inside : left.val ≤ p ∧ p < right.val
    · refine .inl ?_
      rcases plain with impossible | already | low
      · cases impossible
      · exact .inl already
      · rcases placed with ⟨-, whole⟩ | whole
        · exact .inr (.inl (by omega))
        · exact .inr (.inr (whole una.val low (by omega)))
    · refine .inr ⟨fun now => (sub p now).elim absent inside, fun _ _ _ read1 liftL1 liftR1 _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := same read read1 liftL liftL1 liftR liftR1
      exact inside
  | @add_inspect _ _ _ _ _ _ _ left right low high read liftL liftR above nonempty atMost _ fresh
      aboveUna hole add =>
    obtain ⟨_, _, added, ordered1, drop, kept, sub, -⟩ :=
      runs_add_board lwE runs left right _ _ ordered above atMost
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (added.symm.trans add)
    refine ⟨ordered1, fun known => .inr ((known.resolve_left (by rw [fresh]; decide)).imp
      (fun h => h.trans_le drop) (kept una.val)), fun p past absent => ?_⟩
    by_cases inside : left.val ≤ p ∧ p < right.val
    · refine .inl ?_
      by_cases hidden : una.val < runs.dropped.val
      · exact .inr (.inl (hidden.trans_le drop))
      · have aboveUna : una.val < left.val := aboveUna
        exact .inl (decide_eq_true (hole_of_absent lwE ordered hole
          (by rw [TcpEffect.greater_val]; omega) inside.2 absent))
    · refine .inr ⟨fun now => (sub p now).elim absent inside, fun _ _ _ read1 liftL1 liftR1 _ => ?_⟩
      obtain ⟨rfl, rfl⟩ := same read read1 liftL liftL1 liftR liftR1
      exact inside

private theorem fold_learned (lwE : PoolProofs.Lawful eR eM) {sending : conn.Sending}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {una last : U64} {limit j : Usize}
    {block : fictionet_proto_tcp.segment.SackBlock} {left right : U64} {p : Nat}
    (read : Array.index_usize sack j = ok block)
    (liftL : seq.lift_seq sending.una block.left = ok left)
    (liftR : seq.lift_seq sending.una block.right = ok right)
    (valid : sending.una < left ∧ left < right ∧ right ≤ sending.max)
    (past : una.val < p) (inside : left.val ≤ p ∧ p < right.val) (within : j.val < limit.val)
    {i : Usize} {start last1 : assemble.Runs E × Bool × Bool}
    (fold : Loop.LoopFold limit (TcpEffect.IngestSackStep eR eM sending sack true una last) i start last1)
    (ordered : RunsInv lwE start.1 (sending.una.val + 1) sending.max.val)
    (ahead : LearnedOrHidden lwE una.val start.2.2 start.1 ∨
      (i.val ≤ j.val ∧ ¬ inBoard (boardOf (lwE.view start.1.rows) start.1.len) p)) :
    LearnedOrHidden lwE una.val last1.2.2 last1.1 := by
  induction fold with
  | done finished => exact ahead.resolve_right fun ⟨before, _⟩ => finished (before.trans_lt within)
  | @step i i1 _ _ _ _ step next _ ih =>
    obtain ⟨ordered1, keep, new⟩ := step_learned lwE step ordered
    refine ih ordered1 ?_
    rcases ahead with known | ⟨before, absent⟩
    · exact .inl (keep known)
    · refine (new p past absent).imp_right fun ⟨absent1, other⟩ => ⟨?_, absent1⟩
      have apart : i.val ≠ j.val := fun same => by
        cases UScalar.eq_of_val_eq same
        exact other _ _ _ read liftL liftR valid inside
      obtain ⟨_, next1, value⟩ := Loop.loopIndex_next i limit (by omega)
      cases Library.ok_inj (next.symm.trans next1)
      omega

private theorem fold_kept {sending : conn.Sending}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {inspect : Bool} {una last : U64}
    {limit i : Usize} {start last1 : assemble.Runs E × Bool × Bool}
    (fold : Loop.LoopFold limit (TcpEffect.IngestSackStep eR eM sending sack inspect una last) i
      start last1) :
    start.1.dropped.val ≤ last1.1.dropped.val ∧
      (last1.2.2 = true → start.2.2 = true ∨ inspect = true) := by
  induction fold with
  | done => exact ⟨Nat.le_refl _, .inl⟩
  | step _ step _ _ ih =>
    cases step with
    | skip => exact ih
    | add_plain _ _ _ _ _ _ _ add =>
      cases (TcpEffect.runs_add_effect eR eM _ _ _ _).mp add with
      | mk run => exact ⟨(runs_add_at_dropped _ _ _ run).1.trans ih.1, ih.2⟩
    | add_inspect _ _ _ _ _ _ on _ _ _ add =>
      cases (TcpEffect.runs_add_effect eR eM _ _ _ _).mp add with
      | mk run => exact ⟨(runs_add_at_dropped _ _ _ run).1.trans ih.1, fun _ => .inr on⟩

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

private theorem preRefresh_sacked (c : conn.Conn B E) (runs : assemble.Runs E) (covered : Bool) :
    (TcpEffect.ingestSackPreRefresh c runs covered).sacked = runs := by
  unfold TcpEffect.ingestSackPreRefresh TcpEffect.epRoundCheck
  split <;> [split <;> rfl; rfl; rfl]

/-- The dropped marker does not go down, and only an inspected option is learned from. -/
theorem ingest_sack_blocks_kept {c c1 : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {inspect : Bool}
    {una : U64} {learned : Bool}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect una =
      ok (learned, c1)) :
    c.sacked.dropped.val ≤ c1.sacked.dropped.val ∧ (learned = true → inspect = true) := by
  cases (TcpEffect.ingest_sack_blocks_effect iR iM eR eM c sack sack_len inspect una _).mp run with
  | @run runs covered _ _ fold refreshed =>
    obtain ⟨_, rfl⟩ := TcpLayerTier1.refresh_cold_mask_result iR iM eR eM _ _ refreshed
    change _ ≤ (TcpEffect.ingestSackPreRefresh c runs covered).sacked.dropped.val ∧ _
    rw [preRefresh_sacked]
    exact ⟨(fold_kept fold).1, fun known => ((fold_kept fold).2 known).resolve_left nofun⟩

/-- A valid block above the new SND.UNA with an octet the scoreboard did not hold is learned, or
afterwards the scoreboard dropped past that SND.UNA or holds a run across it. -/
theorem ingest_sack_blocks_learned (lwE : PoolProofs.Lawful eR eM) {c c1 : conn.Conn B E}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {una : U64}
    {learned : Bool}
    (run : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len true una = ok (learned, c1))
    (ordered : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (cycle : 4294967296 ≤ c.send.una.val) (limit : c.send.una.val < seq.LIMIT.val)
    (inOrder : c.send.una.val ≤ c.send.max.val)
    (span : c.send.max.val - c.send.una.val < 2147483648) {block : SackBlock} {p : Nat}
    (member : block ∈ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
      (specValid c.send.una.val c.send.max.val))
    (past : una.val < p) (low : c.send.una.val + seqOff c.send.una.val block.left ≤ p)
    (high : p < c.send.una.val + seqOff c.send.una.val block.right)
    (absent : ¬ inBoard (boardOf (lwE.view c.sacked.rows) c.sacked.len) p) :
    LearnedOrHidden lwE una.val learned c1.sacked := by
  obtain ⟨listed, valid⟩ := List.mem_filter.mp member
  obtain ⟨native, inOption, rfl⟩ := List.mem_map.mp listed
  obtain ⟨j, bound, rfl⟩ := List.mem_iff_getElem.mp inOption
  rw [List.getElem_take] at valid low high
  rw [List.length_take] at bound
  have four : sack.val.length = 4 := sack.property
  have base : c.send.una.val < 2 ^ 62 := by rw [seq.LIMIT_val] at limit; exact limit
  obtain ⟨left, liftL, leftVal⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sack.val[j].left base)
  obtain ⟨right, liftR, rightVal⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec c.send.una sack.val[j].right base)
  have ends := (block_valid cycle inOrder span sack.val[j].left sack.val[j].right).mpr valid
  obtain ⟨leftEnd, rightEnd⟩ := block_ends cycle _ _ ⟨ends.1, ends.2.1⟩
  rw [← leftVal, ← rightVal] at ends
  cases (TcpEffect.ingest_sack_blocks_effect iR iM eR eM c sack sack_len true una _).mp run with
  | @run runs covered _ _ fold refreshed =>
    obtain ⟨_, mask⟩ := TcpLayerTier1.refresh_cold_mask_eq iR iM eR eM
      (TcpEffect.ingestSackPreRefresh c runs covered)
    cases Library.ok_inj (mask.symm.trans refreshed)
    change LearnedOrHidden lwE una.val learned (TcpEffect.ingestSackPreRefresh c runs covered).sacked
    rw [preRefresh_sacked]
    obtain ⟨at_, index⟩ : ∃ at_ : Usize, at_.val = j :=
      ⟨Usize.ofNat j (by scalar_tac), by simp⟩
    refine fold_learned lwE (j := at_) (left := left) (right := right) (block := sack.val[j]) ?_
      liftL liftR ends past
      ⟨by rw [leftVal, leftEnd]; exact low, by rw [rightVal, rightEnd]; exact high⟩ ?_ fold ordered
      (.inr ⟨Nat.zero_le _, absent⟩)
    · obtain ⟨_, read⟩ := Loop.loopIndex_ok sack at_ (by rw [index]; change j < 4; omega)
      obtain ⟨_, rfl⟩ := Loop.loopIndex_get read
      simpa only [index] using read
    · rw [index]
      unfold TcpEffect.ingestSackLimit
      split <;> [rw [U8.cast_Usize_val_eq]; change j < 4] <;> omega

end TcpLayerTopRowSackNative
