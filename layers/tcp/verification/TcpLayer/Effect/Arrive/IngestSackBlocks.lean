import FictionetLayerTcp.Groups.assemble_Runs_add
import CoreProofs.Lemmas.Loop.For
import Library
import TcpLayer.Effect.Arrive.EpRoundCheck
import TcpLayer.Effect.Seq.Max64
import FictionetLayerTcp.Groups.arrive_Conn_ingest_sack_blocks_loop

/-! # `Conn::ingest_sack_blocks`, the one place proofs read it

`arrive.Conn.ingest_sack_blocks self sack sack_len inspect_new` ingests up to
`min (sack_len as usize) 4` SACK blocks from `sack`:

- Each block `i` below `limit` lifts `block.left` and `block.right` from
  `self.incarnation.send.una`.
- Blocks outside `(SND.UNA, SND.MAX]` or with `right ≤ left` are skipped.
- Valid blocks are added to `self.sacked` (`assemble.Runs.add`), update `covered`
  when `[left, right)` contains `ep_last_seq`, and, when `inspect_new` is set
  and `learned` is still `false`, check `first_hole` from
  `max64 left r.dropped` to `right` so `learned` becomes `true` when the block
  was added and had an unrecorded hole.
- After the loop, `ep_round_check` runs on `{ self with sacked := r }` with
  `covered` when `congestion.recovery = Recovery.Fast`, and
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

/-- Whether a SACK block `[left, right)` covers `last`. -/
def sackBlockCovers (left right last : U64) : Bool :=
  (left <= last) && (last < right)

/-- `sackBlockCovers` holds exactly when `left ≤ last` and `last < right`. -/
theorem sackBlockCovers_iff (left right last : U64) :
    sackBlockCovers left right last = true ↔ left ≤ last ∧ last < right := by
  simp [sackBlockCovers]

/-- The row passed to `conn.Conn.refresh_cold_mask` after ingesting SACK blocks:
in `Fast` recovery, `ep_round_check` runs on `{ self with sacked := r }` with
`covered`; otherwise `{ self with sacked := r }` is passed directly. -/
def ingestSackPreRefresh (self : conn.Conn B E) (r : assemble.Runs E) (covered : Bool) :
    conn.Conn B E :=
  match self.incarnation.congestion.recovery with
  | .Fast => epRoundCheck { self with sacked := r } covered
  | .None | .Timeout => { self with sacked := r }

/-- In `Fast` recovery, `ingestSackPreRefresh` runs `epRoundCheck` with `covered`. -/
theorem ingestSackPreRefresh_fast {self : conn.Conn B E} (r : assemble.Runs E) (covered : Bool)
    (hfast : self.incarnation.congestion.recovery = congestion.Recovery.Fast) :
    ingestSackPreRefresh self r covered = epRoundCheck { self with sacked := r } covered := by
  simp only [ingestSackPreRefresh, hfast]

/-- Outside `Fast` recovery, `ingestSackPreRefresh` keeps `{ self with sacked := r }`. -/
theorem ingestSackPreRefresh_not_fast {self : conn.Conn B E} (r : assemble.Runs E)
    (covered : Bool) (hnot : self.incarnation.congestion.recovery ≠ congestion.Recovery.Fast) :
    ingestSackPreRefresh self r covered = { self with sacked := r } := by
  unfold ingestSackPreRefresh
  cases hr : self.incarnation.congestion.recovery with
  | Fast => exact absurd hr hnot
  | None => rfl
  | Timeout => rfl

/-- One iteration of `arrive.Conn.ingest_sack_blocks_loop` at SACK block `i`,
updating `(r, covered, learned)`. -/
inductive IngestSackStep (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (new_una last : U64) :
    Usize → assemble.Runs E × Bool × Bool → assemble.Runs E × Bool × Bool → Prop
  /-- Block `i` is outside `(s.una, s.max]` or empty (`right ≤ left`): skipped. -/
  | skip {r : assemble.Runs E} {covered learned : Bool} {i : Usize}
      {block : fictionet_proto_tcp.segment.SackBlock} {left right : U64}
      (read_ok : Array.index_usize sack i = ok block)
      (lift_left : seq.lift_seq s.una block.left = ok left)
      (lift_right : seq.lift_seq s.una block.right = ok right)
      (out_of_range : ¬ (s.una < left ∧ left < right ∧ right ≤ s.max)) :
      IngestSackStep s sack inspect_new new_una last i (r, covered, learned) (r, covered, learned)
  /-- Block `i` is in `(s.una, s.max]` with `left < right`, and `first_hole` is
  not checked (`inspect_new = false`, `learned = true`, or `left ≤ new_una`):
  adds `[left, right)` to `r`, updates `covered`, and keeps `learned`. -/
  | add_plain {r r' : assemble.Runs E} {covered learned added : Bool} {i : Usize}
      {block : fictionet_proto_tcp.segment.SackBlock} {left right : U64}
      (read_ok : Array.index_usize sack i = ok block)
      (lift_left : seq.lift_seq s.una block.left = ok left)
      (lift_right : seq.lift_seq s.una block.right = ok right)
      (above_una : s.una < left)
      (nonempty : left < right)
      (le_max : right ≤ s.max)
      (no_inspect : inspect_new = false ∨ learned = true ∨ left ≤ new_una)
      (add_ok : assemble.Runs.add eR eM r left right = ok (added, r')) :
      IngestSackStep s sack inspect_new new_una last i (r, covered, learned)
        (r', covered || sackBlockCovers left right last, learned)
  /-- Block `i` is in `(s.una, s.max]` with `left < right`, `inspect_new = true`,
  `learned = false`, and `new_una < left`: checks `first_hole` from
  `max64 left r.dropped` to `right`, adds `[left, right)` to `r`, updates
  `covered`, and sets `learned` when `holeStart < holeEnd`. -/
  | add_inspect {r r' : assemble.Runs E} {covered learned added : Bool} {i : Usize}
      {block : fictionet_proto_tcp.segment.SackBlock} {left right holeStart holeEnd : U64}
      (read_ok : Array.index_usize sack i = ok block)
      (lift_left : seq.lift_seq s.una block.left = ok left)
      (lift_right : seq.lift_seq s.una block.right = ok right)
      (above_una : s.una < left)
      (nonempty : left < right)
      (le_max : right ≤ s.max)
      (do_inspect : inspect_new = true)
      (not_learned : learned = false)
      (above_new_una : new_una < left)
      (hole_ok : assemble.Runs.first_hole eR eM r (greater left r.dropped) right =
        ok (holeStart, holeEnd))
      (add_ok : assemble.Runs.add eR eM r left right = ok (added, r')) :
      IngestSackStep s sack inspect_new new_una last i (r, covered, learned)
        (r', covered || sackBlockCovers left right last, decide (holeStart < holeEnd))

/-- Each iteration of `arrive.Conn.ingest_sack_blocks_loop` is deterministic. -/
theorem IngestSackStep.det {s : conn.Sending}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {inspect_new : Bool} {new_una last : U64} {i : Usize}
    {acc out1 out2 : assemble.Runs E × Bool × Bool}
    (h1 : IngestSackStep eR eM s sack inspect_new new_una last i acc out1)
    (h2 : IngestSackStep eR eM s sack inspect_new new_una last i acc out2) :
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
        (do_inspect := hinsp2) (not_learned := hnl2) (above_new_una := han2) .. =>
      cases Library.ok_inj (hr1.symm.trans hr2)
      cases Library.ok_inj (hl1.symm.trans hl2)
      rcases hno1 with hfalse | htrue | hle
      · cases hfalse.symm.trans hinsp2
      · cases htrue.symm.trans hnl2
      · exact absurd han2 (Nat.not_lt_of_le hle)
  | .add_inspect (read_ok := hr1) (lift_left := hl1) (lift_right := hri1)
      (above_una := ha1) (nonempty := hn1) (le_max := hm1)
      (do_inspect := hinsp1) (not_learned := hnl1) (above_new_una := han1)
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
      rcases hno2 with hfalse | htrue | hle
      · cases hfalse.symm.trans hinsp1
      · cases htrue.symm.trans hnl1
      · exact absurd han1 (Nat.not_lt_of_le hle)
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
  /-- Folds `IngestSackStep` over `[0, ingestSackLimit sack_len)`, runs
  `ep_round_check` when in `Fast` recovery, and refreshes the cold mask. -/
  | run {r : assemble.Runs E} {covered learned : Bool} {out : conn.Conn B E}
      (fold : Loop.LoopFold (ingestSackLimit sack_len)
        (IngestSackStep eR eM self.incarnation.send sack inspect_new new_una
          self.incarnation.send_cold.ep_last_seq)
        0#usize (self.sacked, false, false) (r, covered, learned))
      (refresh_ok : conn.Conn.refresh_cold_mask iR iM eR eM
        (ingestSackPreRefresh self r covered) = ok out) :
      IngestSackBlocksRun self sack sack_len inspect_new new_una (learned, out)

private abbrev ingestLoop (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (new_una : U64) (limit : Usize) (last : U64)
    (acc : assemble.Runs E × Bool × Bool) (i : Usize) :
    Result (conn.Sending × assemble.Runs E × Bool × Bool) :=
  let (r, covered, learned) := acc
  arrive.Conn.ingest_sack_blocks_loop eR eM s r sack inspect_new new_una limit last covered i learned

private theorem ingest_loop_done (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (new_una : U64) (limit : Usize) (last : U64)
    (acc : assemble.Runs E × Bool × Bool) (i : Usize)
    (res : conn.Sending × assemble.Runs E × Bool × Bool)
    (past : ¬ i.val < limit.val) :
    ingestLoop eR eM s sack inspect_new new_una limit last acc i = ok res ↔ res = (s, acc) := by
  rcases acc with ⟨r, covered, learned⟩
  have hge : ¬ (i < limit) := past
  change arrive.Conn.ingest_sack_blocks_loop eR eM s r sack inspect_new new_una limit last covered i
      learned = ok res ↔ res = (s, r, covered, learned)
  rw [arrive.Conn.ingest_sack_blocks_loop]
  simp only [hge, ↓reduceIte]
  exact ⟨fun h => (Library.ok_inj h).symm, fun h => by rw [h]⟩

private theorem ingest_loop_step (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (new_una : U64) (limit : Usize) (last : U64)
    (acc : assemble.Runs E × Bool × Bool) (i i1 : Usize)
    (res : conn.Sending × assemble.Runs E × Bool × Bool)
    (below : i.val < limit.val) (inc : i + 1#usize = ok i1) :
    ingestLoop eR eM s sack inspect_new new_una limit last acc i = ok res ↔
      ∃ acc', IngestSackStep eR eM s sack inspect_new new_una last i acc acc' ∧
        ingestLoop eR eM s sack inspect_new new_una limit last acc' i1 = ok res := by
  rcases acc with ⟨r, covered, learned⟩
  have hlt : i < limit := below
  conv_lhs =>
    change arrive.Conn.ingest_sack_blocks_loop eR eM s r sack inspect_new new_una limit last covered i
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
    by_cases hrange : s.una < left ∧ left < right ∧ right ≤ s.max
    · obtain ⟨ha, hn, hm⟩ := hrange
      have hcond : (((left > s.una) && (left < right)) && (right <= s.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨⟨ha, hn⟩, hm⟩
      simp only [hcond, ↓reduceIte] at hbody
      by_cases hinsp : ((inspect_new && decide (¬ learned = true)) && decide (left > new_una)) = true
      · simp only [hinsp, ↓reduceIte, max64_eq, bind_ok] at hbody
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true, gt_iff_lt] at hinsp
        obtain ⟨⟨hdi, hnl⟩, han⟩ := hinsp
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
        exact ⟨_, .add_inspect hread hl hri ha hn hm hdi hnl han hhole hadd, h⟩
      · have hinspF : ((inspect_new && decide (¬ learned = true)) && decide (left > new_una)) = false :=
          Bool.eq_false_iff.mpr hinsp
        simp only [hinspF, Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair] at hbody
        obtain ⟨added, r3, hadd, hbody⟩ := Library.bind_pair_ok_inv hbody
        obtain ⟨rfl, hc⟩ := Library.ok_pair_inj hbody
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hc
        have hno : inspect_new = false ∨ learned = true ∨ left ≤ new_una := by
          cases inspect_new
          · exact Or.inl rfl
          · cases learned
            · right; right
              simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true,
                Bool.true_and, decide_eq_false_iff_not, gt_iff_lt] at hinspF
              exact Nat.le_of_not_lt hinspF
            · exact Or.inr (Or.inl rfl)
        exact ⟨_, .add_plain hread hl hri ha hn hm hno hadd, h⟩
    · have hcond : (((left > s.una) && (left < right)) && (right <= s.max)) = false := by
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
      have hcond : (((left > s.una) && (left < right)) && (right <= s.max)) = false := by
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
      have hcond : (((left > s.una) && (left < right)) && (right <= s.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨⟨above_una, nonempty⟩, le_max⟩
      have hinspF : ((inspect_new && decide (¬ learned = true)) && decide (left > new_una)) = false := by
        rcases no_inspect with hfalse | htrue | hle
        · simp [hfalse]
        · simp [htrue]
        · simp [Nat.not_lt_of_le hle]
      simp only [read_ok, lift_left, lift_right, hcond, hinspF, Bool.false_eq_true, ↓reduceIte,
        bind_ok, uncurry_apply_pair, add_ok, inc]
      exact hrest
    | .add_inspect (left := left) (right := right) (holeStart := holeStart) (holeEnd := holeEnd)
        (read_ok := read_ok) (lift_left := lift_left) (lift_right := lift_right)
        (above_una := above_una) (nonempty := nonempty) (le_max := le_max)
        (do_inspect := do_inspect) (not_learned := not_learned)
        (above_new_una := above_new_una) (hole_ok := hole_ok) (add_ok := add_ok) =>
      intro hrest
      subst do_inspect
      subst not_learned
      have hcond : (((left > s.una) && (left < right)) && (right <= s.max)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt]
        exact ⟨⟨above_una, nonempty⟩, le_max⟩
      have hinspT : ((true && decide (¬ false = true)) && decide (left > new_una)) = true := by
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.and_true, Bool.true_and,
          decide_eq_true_eq, gt_iff_lt]
        exact above_new_una
      have hite : (if holeStart < holeEnd then ok true else ok false) = ok (decide (holeStart < holeEnd)) := by
        by_cases hlt : holeStart < holeEnd <;> simp [hlt]
      simp only [read_ok, lift_left, lift_right, hcond, hinspT, ↓reduceIte,
        max64_eq, bind_ok, hole_ok, hite, uncurry_apply_pair, add_ok, inc]
      exact hrest

private theorem ingest_sack_blocks_loop_iff (s : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize)
    (inspect_new : Bool) (new_una : U64) (limit : Usize) (last : U64)
    (i : Usize) (r : assemble.Runs E) (covered learned : Bool)
    (res : conn.Sending × assemble.Runs E × Bool × Bool) :
    arrive.Conn.ingest_sack_blocks_loop eR eM s r sack inspect_new new_una limit last covered i learned =
        ok res ↔
      ∃ lastAcc,
        Loop.LoopFold limit (IngestSackStep eR eM s sack inspect_new new_una last)
          i (r, covered, learned) lastAcc ∧
        res = (s, lastAcc) :=
  Loop.loopFoldOut_iff (ingestLoop eR eM s sack inspect_new new_una limit last) limit
    (IngestSackStep eR eM s sack inspect_new new_una last) (Prod.mk s)
    (ingest_loop_done eR eM s sack inspect_new new_una limit last)
    (ingest_loop_step eR eM s sack inspect_new new_una limit last)
    i (r, covered, learned) res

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
  constructor
  · intro h
    unfold arrive.Conn.ingest_sack_blocks at h
    simp only [lift, bind_ok, ingestSackLimit_step] at h
    obtain ⟨⟨s, r, covered, learned⟩, hloop, h⟩ := Library.bind_ok_inv h
    rw [ingest_sack_blocks_loop_iff] at hloop
    obtain ⟨⟨r', covered', learned'⟩, fold, hs_eq⟩ := hloop
    obtain ⟨rfl, hrest1⟩ := Prod.mk.inj hs_eq
    obtain ⟨rfl, hrest2⟩ := Prod.mk.inj hrest1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hrest2
    cases hrec : self.incarnation.congestion.recovery with
    | None =>
      have hsacked :
          { self with
            incarnation :=
              { self.incarnation with
                send := self.incarnation.send,
                congestion :=
                  { self.incarnation.congestion with recovery := congestion.Recovery.None } },
            sacked := r } = { self with sacked := r } := by
        rw [← hrec]
      simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hsacked] at h
      obtain ⟨self2, hrefresh, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      have hpre : ingestSackPreRefresh self r covered = { self with sacked := r } :=
        ingestSackPreRefresh_not_fast r covered (by simp [hrec])
      rw [← hpre] at hrefresh
      exact .run fold hrefresh
    | Fast =>
      have hsacked :
          { self with
            incarnation :=
              { self.incarnation with
                send := self.incarnation.send,
                congestion :=
                  { self.incarnation.congestion with recovery := congestion.Recovery.Fast } },
            sacked := r } = { self with sacked := r } := by
        rw [← hrec]
      simp only [hrec, bind_ok, uncurry_apply_pair, ↓reduceIte, hsacked, ep_round_check_eq] at h
      obtain ⟨self2, hrefresh, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      have hpre : ingestSackPreRefresh self r covered = epRoundCheck { self with sacked := r } covered :=
        ingestSackPreRefresh_fast r covered hrec
      rw [← hpre] at hrefresh
      exact .run fold hrefresh
    | Timeout =>
      have hsacked :
          { self with
            incarnation :=
              { self.incarnation with
                send := self.incarnation.send,
                congestion :=
                  { self.incarnation.congestion with recovery := congestion.Recovery.Timeout } },
            sacked := r } = { self with sacked := r } := by
        rw [← hrec]
      simp only [hrec, bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hsacked] at h
      obtain ⟨self2, hrefresh, h⟩ := Library.bind_ok_inv h
      cases Library.ok_inj h
      have hpre : ingestSackPreRefresh self r covered = { self with sacked := r } :=
        ingestSackPreRefresh_not_fast r covered (by simp [hrec])
      rw [← hpre] at hrefresh
      exact .run fold hrefresh
  · intro h
    cases h with
    | @run r covered learned outConn fold refresh_ok =>
      unfold arrive.Conn.ingest_sack_blocks
      simp only [lift, bind_ok, ingestSackLimit_step]
      have hloop :
          arrive.Conn.ingest_sack_blocks_loop eR eM self.incarnation.send self.sacked sack
              inspect_new new_una (ingestSackLimit sack_len) self.incarnation.send_cold.ep_last_seq
              false 0#usize false =
            ok (self.incarnation.send, r, covered, learned) :=
        (ingest_sack_blocks_loop_iff eR eM self.incarnation.send sack inspect_new new_una
          (ingestSackLimit sack_len) self.incarnation.send_cold.ep_last_seq 0#usize
          self.sacked false false (self.incarnation.send, r, covered, learned)).mpr
          ⟨(r, covered, learned), fold, rfl⟩
      rw [hloop, bind_ok]
      cases hrec : self.incarnation.congestion.recovery with
      | None =>
        have hsacked :
            { self with
              incarnation :=
                { self.incarnation with
                  send := self.incarnation.send,
                  congestion :=
                    { self.incarnation.congestion with recovery := congestion.Recovery.None } },
              sacked := r } = { self with sacked := r } := by
          rw [← hrec]
        have hpre : ingestSackPreRefresh self r covered = { self with sacked := r } :=
          ingestSackPreRefresh_not_fast r covered (by simp [hrec])
        rw [hpre] at refresh_ok
        simp only [uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte, hsacked,
          refresh_ok]
      | Fast =>
        have hsacked :
            { self with
              incarnation :=
                { self.incarnation with
                  send := self.incarnation.send,
                  congestion :=
                    { self.incarnation.congestion with recovery := congestion.Recovery.Fast } },
              sacked := r } = { self with sacked := r } := by
          rw [← hrec]
        have hpre : ingestSackPreRefresh self r covered =
            epRoundCheck { self with sacked := r } covered :=
          ingestSackPreRefresh_fast r covered hrec
        rw [hpre] at refresh_ok
        simp only [uncurry_apply_pair, bind_ok, ↓reduceIte, hsacked, ep_round_check_eq,
          refresh_ok]
      | Timeout =>
        have hsacked :
            { self with
              incarnation :=
                { self.incarnation with
                  send := self.incarnation.send,
                  congestion :=
                    { self.incarnation.congestion with recovery := congestion.Recovery.Timeout } },
              sacked := r } = { self with sacked := r } := by
          rw [← hrec]
        have hpre : ingestSackPreRefresh self r covered = { self with sacked := r } :=
          ingestSackPreRefresh_not_fast r covered (by simp [hrec])
        rw [hpre] at refresh_ok
        simp only [uncurry_apply_pair, bind_ok, Bool.false_eq_true, ↓reduceIte, hsacked,
          refresh_ok]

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
