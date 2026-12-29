import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import AddressOctets
import Pool
import TcpProtoSpec.SackRecovery
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Scoreboard.FirstHoleTotal
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Data.Runs.Mem.RunsAddAtMemSpec
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Inv.RunsAddAtInv
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Assemble.RunsAddAt
import TcpLayer.Effect.Assemble.RunsAdd

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopRowSackNative

open TcpLayerTopRowSack

variable {E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
  {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- A member of a board is one of its first `len` runs. -/
theorem mem_boardOf_iff {rows : Slice assemble.Run} {len : Usize}
    (hlen : len.val ≤ rows.val.length) (q : Nat × Nat) :
    q ∈ boardOf rows len ↔ ∃ (i : Nat) (hi : i < len.val),
      q = ((rows.val[i]'(Nat.lt_of_lt_of_le hi hlen)).start.val,
        (rows.val[i]'(Nat.lt_of_lt_of_le hi hlen)).«end».val) := by
  unfold boardOf
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [List.length_map, List.length_take, Nat.min_eq_left hlen] at hi
    exact ⟨i, hi, by simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i, by simp [Nat.min_eq_left hlen, hi], by simp⟩

/-- **Prune, slice level.** The runs `prune_below` leaves are the runs it was
given that start above `ack`; a run it drops ends at or below `ack` or at the
`cut` it answers. -/
theorem assemble_prune_below_board {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack cut : U64} {lo hi : Nat}
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) :
    (∀ q ∈ boardOf rows' left, ack.val < q.1 ∧ q ∈ boardOf rows len) ∧
    (∀ q ∈ boardOf rows len, ack.val < q.1 → q ∈ boardOf rows' left) ∧
    (∀ q ∈ boardOf rows len, q.1 ≤ ack.val → q.2 ≤ ack.val ∨ q.2 = cut.val) := by
  have hlen' := (TcpLayerSackInv.assemble_prune_below_inv hok h).2.le_len
  have hle := hok.le_len
  have habove := TcpLayerSackInv.prune_below_kept_above hok h
  obtain ⟨drop, hdrop_le, hleft, -, hkeep, hdropped, hgt⟩ := TcpLayerSackInv.prune_below_shape hok h
  refine ⟨fun q hq => ?_, fun q hq hq1 => ?_, fun q hq hq1 => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_boardOf_iff hlen' q).mp hq
    refine ⟨habove j hj _, ?_⟩
    exact (mem_boardOf_iff hle _).mpr ⟨j + drop, by omega, by rw [hkeep j (by omega)]⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_boardOf_iff hle q).mp hq
    have hdi : drop ≤ i := by
      by_contra hlt
      have := (hdropped i (by omega) (by omega)).1
      dsimp only at hq1
      omega
    obtain ⟨j, rfl⟩ : ∃ j, i = j + drop := ⟨i - drop, by omega⟩
    exact (mem_boardOf_iff hlen' _).mpr ⟨j, by omega, by rw [hkeep j (by omega)]⟩
  · obtain ⟨i, hi, rfl⟩ := (mem_boardOf_iff hle q).mp hq
    dsimp only at hq1 ⊢
    by_cases hdi : i < drop
    · obtain ⟨-, he⟩ := hdropped i hdi (by omega)
      exact he.imp id (fun e => by rw [e])
    · exfalso
      have h0 := hgt (by omega) (by omega)
      by_cases hid : i = drop
      · subst hid; omega
      · have hlt := TcpLayerSackInv.sliceRunsOk_lt_of_lt hok (i := drop) (j := i) (by omega) hi
        have hb := (hok.bounds drop (by omega)).2.1
        omega

/-- **Prune.** `prune_below` does not lower the dropped marker, it leaves the runs that start above `ack`, and each old
run is kept, or ends at or below `ack`, or ends at or below the new dropped marker. -/
theorem runs_prune_below_board (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {ack : U64} {lo hi : Nat}
    (hinv : RunsInv lw r lo hi)
    (hpr : assemble.Runs.prune_below eR eM r ack = ok r') :
    r.dropped.val ≤ r'.dropped.val ∧
      (∀ q, q ∈ boardOf (lw.view r'.rows) r'.len ↔ q ∈ boardOf (lw.view r.rows) r.len ∧ ack.val < q.1) ∧
      (∀ q ∈ boardOf (lw.view r.rows) r.len, q ∈ boardOf (lw.view r'.rows) r'.len ∨
        q.2 ≤ ack.val ∨ q.2 ≤ r'.dropped.val) := by
  obtain ⟨left, cut, s1, hp, hlen, hv, hdr⟩ := TcpLayerSackInv.runs_prune_below_result lw hpr
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  obtain ⟨keep, old, hcut⟩ := assemble_prune_below_board hok hp
  rw [hv, hlen, hdr]
  refine ⟨Nat.le_max_left _ _, fun q => ⟨fun hq => (keep q hq).symm, fun hq => old q hq.1 hq.2⟩, fun q hq => ?_⟩
  by_cases hq1 : ack.val < q.1
  · exact Or.inl (old q hq hq1)
  · rcases hcut q hq (by omega) with hc | hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (by rw [hc]; exact Nat.le_max_right _ _))

/-- A block `add_at` refuses: every place is taken, and a gap lies between the block and each run. -/
theorem add_at_refused {rows rows' : Slice assemble.Run} {len left : Usize} {start stop : U64} {lo hi : Nat}
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi) (lt : start.val < stop.val)
    (run : assemble.add_at rows len start stop = ok ((none, left), rows')) :
    rows.length ≤ (boardOf rows len).length ∧ ∀ q ∈ boardOf rows len, Far (start.val, stop.val) q := by
  have full {i : Usize} (inserted : assemble.insert rows len i start stop = ok ((none, left), rows')) :
      rows.length ≤ (boardOf rows len).length := by
    cases (TcpEffect.insert_effect rows len i start stop _).mp inserted with
    | full atCap =>
      have cap : rows.val.length ≤ len.val := atCap
      rw [boardOf, List.length_map, List.length_take]
      exact Nat.le_min.mpr ⟨cap, Nat.le_refl _⟩
  cases (TcpEffect.add_at_effect rows len start stop _).mp run with
  | empty ge => exact absurd lt (Nat.not_lt.mpr ge)
  | @append i _ _ first atEnd inserted =>
    subst atEnd
    refine ⟨full inserted, fun q member => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (mem_boardOf_iff hok.le_len q).mp member
    exact .inr ((TcpLayerSackInv.first_from_ok first).2.1 j hj _)
  | @before i r _ _ first beforeEnd read disjoint inserted =>
    refine ⟨full inserted, fun q member => ?_⟩
    obtain ⟨j, hj, rfl⟩ := (mem_boardOf_iff hok.le_len q).mp member
    obtain ⟨bound, below, -⟩ := TcpLayerSackInv.first_from_ok first
    obtain ⟨hi, at_⟩ := TcpLayerSackInv.slice_index_get rows i r read
    have at_ := (List.getElem?_eq_some_iff.mp at_).2
    by_cases before : j < i.val
    · exact .inr (below j before _)
    · have later := TcpLayerTopDataRunsMem.sliceRunsOk_start_mono hok (Nat.not_lt.mp before) hj
      rw [at_] at later
      exact .inl (Nat.lt_of_lt_of_le disjoint later)

open TcpLayerTopRowSackMerge (seqOff seqOff_eq)
open TcpProtoSpec.SackRecovery (Apart)

/-! ## The SACK history against one board

`HistOk` is the SACK history clause of `RowSackCong` read against one board: `histOk_add` carries it across one
recorded block and `histOk_prune` across a move of SND.UNA. The code tests a block on its lifted edges, the text on the
wire edges (`specValid`); with less than half a cycle in flight the two agree, and a block that passes lies at
`SND.UNA + seqOff` of its edges (`block_valid`). -/

/-- The spec's test of one SACK block against SND.UNA `U` and SND.NXT `M`
(`sackHistStep`, RFC 2018 section 4, RFC 6675 section 4). -/
def specValid (U M : Nat) (b : SackBlock) : Bool :=
  lt32 (UInt32.ofNat U) b.left && lt32 b.left b.right && lt32 (UInt32.ofNat U) b.right &&
    le32 b.right (UInt32.ofNat M)

/-- The SACK history clause of `RowSackCong` against SND.UNA `U`, SND.MAX `M`,
the dropped marker `D` and the board `b`, whose runs are `runs`, the ones the text counts. -/
structure HistOk (U M D : Nat) (b : List (Nat × Nat)) (H runs : List SackBlock) : Prop where
  right : ∀ blk ∈ H, 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U
  above : ∀ q ∈ b, U < q.1 → ∀ p, q.1 ≤ p → p < q.2 →
    ∃ blk ∈ H, q.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
      p < U + seqOff U blk.right
  hist : ∀ blk ∈ H, 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
    (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
      ∃ q ∈ b, q.1 ≤ p ∧ p < q.2) ∨ U + seqOff U blk.right ≤ D
  crossed : CrossedSackCovered U D H
  counted : RunsAre runs b

/-- A valid block's edges, read from SND.UNA. -/
theorem specValid_off {U M : Nat} {b : SackBlock} (valid : specValid U M b = true) (le : U ≤ M)
    (span : M - U < 2147483648) :
    0 < seqOff U b.left ∧ seqOff U b.left < seqOff U b.right ∧ seqOff U b.right ≤ M - U := by
  simp only [specValid, seqOff, Bool.and_eq_true, TcpProtoSpec.SendStream.lt32_iff,
    TcpProtoSpec.SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at valid ⊢
  have := b.left.toNat_lt
  have := b.right.toNat_lt
  simp only [Nat.reducePow] at *
  omega

/-- A wire position read from SND.UNA and written back. -/
theorem ofNat_off (U : Nat) (v : UInt32) : UInt32.ofNat (U + seqOff U v) = v := by
  refine UInt32.toNat_inj.mp ?_
  have := v.toBitVec.isLt
  rw [TcpLayerArrive.ofNat32, seqOff_eq]
  simp only [Nat.reducePow] at *
  change v.toNat < _ at this
  omega

/-- A block valid against a later SND.UNA `V` is valid against `U` and lies at the same place. -/
theorem specValid_back {U V M : Nat} {b : SackBlock} (valid : specValid V M b = true) (le : U ≤ V) (inside : V ≤ M)
    (span : M - U < 2147483648) :
    specValid U M b = true ∧ U + seqOff U b.left = V + seqOff V b.left ∧
      U + seqOff U b.right = V + seqOff V b.right := by
  simp only [specValid, seqOff, Bool.and_eq_true, TcpProtoSpec.SendStream.lt32_iff,
    TcpProtoSpec.SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32] at valid ⊢
  have := b.left.toNat_lt
  have := b.right.toNat_lt
  simp only [Nat.reducePow] at *
  omega

/-- The octet `p` lies in the block `b`, its edges read from SND.UNA `U`. -/
def InBlock (U : Nat) (b : SackBlock) (p : Nat) : Prop :=
  U + seqOff U b.left ≤ p ∧ p < U + seqOff U b.right

/-- The native test of a block against SND.UNA `una`, on its edges lifted from an earlier SND.UNA `base`, is the
text's test, for a send state with less than half a cycle in flight; a block that passes lies at `una + seqOff` of its
edges. -/
theorem block_valid {base una mx left right : U64} {block : fictionet_proto_tcp.segment.SackBlock}
    (lift_left : seq.lift_seq base block.left = ok left) (lift_right : seq.lift_seq base block.right = ok right)
    (low : 4294967296 ≤ base.val) (limit : base.val < seq.LIMIT.val) (le : base.val ≤ una.val)
    (inside : una.val ≤ mx.val) (span : mx.val - base.val < 2147483648) :
    ((una < left ∧ left < right ∧ right ≤ mx) ↔ specValid una.val mx.val (TcpSegmentRfc.blk block) = true) ∧
    (specValid una.val mx.val (TcpSegmentRfc.blk block) = true →
      left.val = una.val + seqOff una.val (TcpSegmentRfc.blk block).left ∧
        right.val = una.val + seqOff una.val (TcpSegmentRfc.blk block).right) := by
  have lift {w : U32} {l : U64} (run : seq.lift_seq base w = ok l) :
      l.val = TcpLayerAcceptable.lifted base.val w.val := by
    obtain ⟨_, run', value⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec base w (by rw [seq.LIMIT_val] at limit; omega))
    rw [TcpLayerArrive.ok_inj (run.symm.trans run'), value]
  have hl : block.left.val < 4294967296 := block.left.hBounds
  have hr : block.right.val < 4294967296 := block.right.hBounds
  have atLeft := lift lift_left
  have atRight := lift lift_right
  show ((una.val < left.val ∧ left.val < right.val ∧ right.val ≤ mx.val) ↔ _) ∧ _
  simp only [TcpSegmentRfc.blk, specValid, seqOff, Bool.and_eq_true, TcpProtoSpec.SendStream.lt32_iff,
    TcpProtoSpec.SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at atLeft atRight
  simp only [Nat.reducePow] at atLeft atRight ⊢
  constructor <;> split_ifs at atLeft atRight <;> omega

/-- The clause across one recorded block `[l, e)` with `U < l < e <= M`: the
board after holds the old board, holds nothing outside it and the block, and
either places the whole block or is the old board with the dropped marker at or
past `e`; then its `places` places are taken and no run overlaps or touches the block. -/
theorem histOk_add {U M D D' l e places : Nat} {b b' : List (Nat × Nat)} {H runs : List SackBlock}
    {blk : SackBlock}
    (hok : HistOk U M D b H runs) (hap : Apart b) (inside : ∀ q ∈ b, U ≤ q.1 ∧ q.2 ≤ M) (span : M - U < 2147483648)
    (hap' : Apart b') (room : b'.length ≤ places)
    (hUl : U < l) (hle : l < e) (heM : e ≤ M)
    (hl : U + seqOff U blk.left = l) (he : U + seqOff U blk.right = e)
    (hD : D ≤ D')
    (hold : ∀ p, inBoard b p → inBoard b' p)
    (hcov : ∀ p, inBoard b' p → inBoard b p ∨ (l ≤ p ∧ p < e))
    (hplaced : (b' = b ∧ e ≤ D' ∧ places ≤ b.length ∧ ∀ q ∈ b, Far (l, e) q) ∨
      (∀ p, l ≤ p → p < e → inBoard b' p)) :
    HistOk U M D' b' (H ++ [blk]) (sackRunsAdd places runs blk) := by
  have hmem : ∀ x ∈ H ++ [blk], x ∈ H ∨ x = blk := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (List.mem_singleton.mp hx)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine right_after_add (U := U) (M := M) (l := l) (e := e) (H := H) ?_ hok.right
    intro x hx
    rcases hmem x hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨hUl, hle, heM, hl, he⟩
  · rcases hplaced with ⟨rfl, -, -⟩ | hon
    · intro q hq hU p h1 h2
      obtain ⟨x, hx, k⟩ := hok.above q hq hU p h1 h2
      exact ⟨x, List.mem_append_left _ hx, k⟩
    · exact above_after_add hap' hcov hold (fun _ => hon)
        (fun x hx => List.mem_append_left _ hx)
        (fun _ => ⟨blk, List.mem_append_right _ (List.mem_singleton_self _), hl, he⟩)
        hok.above
  · refine hist_after_add (l := l) (e := e) hold hD ?_ ?_ hok.hist
    · intro x hx
      rcases hmem x hx with hx | rfl
      · exact Or.inl hx
      · exact Or.inr ⟨hl, he⟩
    · rcases hplaced with ⟨-, hd, -⟩ | hon
      · exact Or.inr hd
      · exact Or.inl hon
  · intro prior member crossed
    rcases hmem prior member with old | rfl
    · exact (hok.crossed prior old crossed).trans hD
    · exact (crossed ⟨by omega, by omega⟩).elim
  · rw [← show wireRun (l, e) = blk by rw [wireRun, ← hl, ← he, ofNat_off, ofNat_off]]
    refine hok.counted.add span hap hap' inside ⟨hUl.le, hle, heM⟩ ?_
    exact hplaced.symm.imp (fun placed => ⟨fun p => ⟨hcov p, (·.elim (hold p) fun at_ => placed p at_.1 at_.2)⟩, room⟩)
      fun ⟨same, _, refused⟩ => ⟨same, refused⟩

/-- What `Runs::add_at` does to the dropped marker: it only rises, and a
non-empty block that finds no place moves it to the block's end. -/
theorem runs_add_at_dropped (r : assemble.Runs E)
    (start stop : U64) {at_ : Option Usize} {r' : assemble.Runs E}
    (run : assemble.Runs.add_at eR eM r start stop = ok (at_, r')) :
    r.dropped.val ≤ r'.dropped.val ∧
      (at_ = none → start.val < stop.val → stop.val ≤ r'.dropped.val) := by
  cases (TcpEffect.runs_add_at_effect eR eM r start stop (at_, r')).mp run with
  | @dropped _ _ _ _ _ _ _ _ hmax =>
    have hmv := TcpEffect.max64_val hmax
    dsimp only
    exact ⟨by omega, fun _ _ => by omega⟩
  | @kept _ _ _ _ _ _ _ hnd =>
    refine ⟨Nat.le_refl _, fun hnone hlt => ?_⟩
    subst hnone
    exact absurd ⟨rfl, hlt⟩ hnd

/-- `Runs::add` on the board: the old board is kept, nothing outside it and
the block is added, and the block is placed whole or not at all: then the
dropped marker reaches its end, every place is taken and no run overlaps or
touches it. -/
theorem runs_add_board (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (start stop : U64) (lo hi : Nat) (hinv : RunsInv lw r lo hi)
    (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi) :
    ∃ b r', assemble.Runs.add eR eM r start stop = ok (b, r') ∧ RunsInv lw r' lo hi ∧
      r.dropped.val ≤ r'.dropped.val ∧
      (∀ p, inBoard (boardOf (lw.view r.rows) r.len) p →
        inBoard (boardOf (lw.view r'.rows) r'.len) p) ∧
      (∀ p, inBoard (boardOf (lw.view r'.rows) r'.len) p →
        inBoard (boardOf (lw.view r.rows) r.len) p ∨ (start.val ≤ p ∧ p < stop.val)) ∧
      ((boardOf (lw.view r'.rows) r'.len = boardOf (lw.view r.rows) r.len ∧
          stop.val ≤ r'.dropped.val ∧ (lw.view r.rows).length ≤ (boardOf (lw.view r.rows) r.len).length ∧
          ∀ q ∈ boardOf (lw.view r.rows) r.len, Far (start.val, stop.val) q) ∨
        (∀ p, start.val ≤ p → p < stop.val → inBoard (boardOf (lw.view r'.rows) r'.len) p)) ∧
      (lw.view r'.rows).length = (lw.view r.rows).length := by
  obtain ⟨at_, r', run, inv, size, hnone, hsome⟩ :=
    TcpLayerTopDataRunsMem.runs_add_at_mem_spec lw r start stop lo hi hinv hlo hhi
  obtain ⟨hD, hD'⟩ := runs_add_at_dropped r start stop run
  refine ⟨at_.isSome, r', (TcpEffect.runs_add_effect eR eM r start stop (at_.isSome, r')).mpr (.mk run),
    inv, hD, ?_, ?_, ?_, size⟩
  · intro p hp
    rcases Option.eq_none_or_eq_some at_ with hat | ⟨idx, hat⟩
    · rw [hnone hat]; exact hp
    · exact (hsome idx hat p).2 (Or.inl hp)
  · intro p hp
    rcases Option.eq_none_or_eq_some at_ with hat | ⟨idx, hat⟩
    · rw [hnone hat] at hp; exact Or.inl hp
    · exact (hsome idx hat p).1 hp
  · rcases Option.eq_none_or_eq_some at_ with hat | ⟨idx, hat⟩
    · by_cases hlt : start.val < stop.val
      · refine Or.inl ⟨hnone hat, hD' hat hlt, ?_⟩
        subst hat
        obtain ⟨back, hmut, -⟩ := lw.as_mut r.rows
        cases (TcpEffect.runs_add_at_effect eR eM r start stop _).mp run with
        | dropped read added | kept read added =>
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hmut.symm.trans read))
          exact add_at_refused (TcpLayerSackInv.runsInv_to_sliceRunsOk hinv) hlt added
      · exact Or.inr (fun p h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) hlt)
    · exact Or.inr (fun p h1 h2 => (hsome idx hat p).2 (Or.inr ⟨h1, h2⟩))

/-- An octet inside a block ending in `(U, M]`, read from the offsets, is inside
it read with `le32` / `lt32` (`BoardCovered`). -/
theorem covered_of_off {U M p : Nat} (blk : SackBlock)
    (h1 : U + seqOff U blk.left ≤ p) (h2 : p < U + seqOff U blk.right)
    (hspan : M - U < 2147483648) (hr : seqOff U blk.right ≤ M - U) :
    le32 blk.left (UInt32.ofNat p) = true ∧ lt32 (UInt32.ofNat p) blk.right = true := by
  have hp : seqOff U (UInt32.ofNat p) = p - U :=
    TcpLayerTopRowSackMerge.seqOff_ofNat (by omega) (by omega)
  exact ⟨(TcpLayerTopRowSackMerge.le32_seqOff_iff U blk.left (UInt32.ofNat p)
      (by omega) (by omega)).mpr (by omega),
    (TcpLayerTopRowSackMerge.lt32_seqOff_iff U (UInt32.ofNat p) blk.right
      (by omega) (by omega)).mpr (by omega)⟩

/-- An octet `p` in `[U, M)` before the right edge (`lt32`) of a block ending in
`(U, M]` lies below `U` plus that edge's offset. -/
theorem lt_off_of_lt32 {U M p : Nat} (v : UInt32) (hUp : U ≤ p) (hpM : p < M)
    (hspan : M - U < 2147483648) (hr : seqOff U v ≤ M - U)
    (h : lt32 (UInt32.ofNat p) v = true) : p < U + seqOff U v := by
  have hp : seqOff U (UInt32.ofNat p) = p - U :=
    TcpLayerTopRowSackMerge.seqOff_ofNat hUp (by omega)
  have := (TcpLayerTopRowSackMerge.lt32_seqOff_iff U (UInt32.ofNat p) v
    (by omega) (by omega)).mp h
  omega

/-- The octets of runs above SND.UNA lie in reported blocks, read on the wire. -/
theorem HistOk.covered {U M D : Nat} {b : List (Nat × Nat)} {H runs : List SackBlock} (hist : HistOk U M D b H runs)
    (span : M - U < 2147483648) (above : ∀ q ∈ b, U < q.1) :
    ∀ q ∈ b, ∀ p, q.1 ≤ p → p < q.2 →
      ∃ blk ∈ H, le32 blk.left (UInt32.ofNat p) = true ∧ lt32 (UInt32.ofNat p) blk.right = true := by
  intro q member p low high
  obtain ⟨blk, inHistory, -, start, stop⟩ := hist.above q member (above q member) p low high
  exact ⟨blk, inHistory, covered_of_off blk start stop span (hist.right blk inHistory).2⟩

/-- An octet above the dropped marker that the board does not hold lies in no reported block. -/
theorem HistOk.uncovered {U M D p : Nat} {b : List (Nat × Nat)} {H runs : List SackBlock} (hist : HistOk U M D b H runs)
    (span : M - U < 2147483648) (low : U ≤ p) (high : p < M) (marker : D ≤ p) (absent : ¬ inBoard b p) :
    ∀ blk ∈ H, ¬ (le32 blk.left (UInt32.ofNat p) = true ∧ lt32 (UInt32.ofNat p) blk.right = true) := by
  rintro blk member ⟨start, stop⟩
  have right := (hist.right blk member).2
  have before := lt_off_of_lt32 blk.right low high span right stop
  by_cases normal : 0 < seqOff U blk.left ∧ seqOff U blk.left < seqOff U blk.right
  · have at_ : seqOff U (UInt32.ofNat p) = p - U := TcpLayerTopRowSackMerge.seqOff_ofNat low (by omega)
    have from_ := (TcpLayerTopRowSackMerge.le32_seqOff_iff U blk.left _ (by omega) (by omega)).mp start
    rcases hist.hist blk member normal.1 normal.2 with held | trimmed
    · exact absent (held p (by omega) before)
    · omega
  · have := hist.crossed blk member normal
    omega

/-- An ACK that leaves SND.UNA where it is drops no block of the history: each ends past it. -/
theorem HistOk.kept {U M D : Nat} {b : List (Nat × Nat)} {H runs : List SackBlock} (hist : HistOk U M D b H runs)
    (span : M - U < 2147483648) : H.filter (fun b => lt32 (UInt32.ofNat U) b.right) = H :=
  List.filter_eq_self.mpr fun b member =>
    (TcpLayerTopRowSackMerge.lt32_base_iff U b.right).mpr ((hist.right b member).imp_right (Nat.lt_of_le_of_lt · span))

/-- **Prune, board level.** `Runs::prune_below` at `ack` (with SND.UNA `U ≤ ack`): the runs it
leaves meet the run invariant from `ack` and are old runs; the dropped marker does not fall,
and each old run is kept, or ends at or below `ack`, or ends at or below the new dropped
marker. -/
theorem runs_prune_board (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E} {ack : U64}
    {U M : Nat} (hinv : RunsInv lw r U M) (hUa : U ≤ ack.val + 1)
    (h : assemble.Runs.prune_below eR eM r ack = ok r') :
    RunsInv lw r' (ack.val + 1) M ∧ r.dropped.val ≤ r'.dropped.val ∧
    (∀ q, q ∈ boardOf (lw.view r'.rows) r'.len ↔ q ∈ boardOf (lw.view r.rows) r.len ∧ ack.val < q.1) ∧
    (∀ q ∈ boardOf (lw.view r.rows) r.len, q ∈ boardOf (lw.view r'.rows) r'.len ∨
      q.2 ≤ ack.val ∨ q.2 ≤ r'.dropped.val) := by
  have hinv' := (TcpLayerSackInv.runs_prune_below_inv_above lw r r' ack U M hinv h).1
  rw [Nat.max_eq_right hUa] at hinv'
  obtain ⟨hD, hkeep, hfate⟩ := runs_prune_below_board lw hinv h
  exact ⟨hinv', hD, hkeep, hfate⟩

/-- **`HistOk` from the old SND.UNA `U` to the new one `U'`** (`U ≤ U' ≤ M`): the history with
the blocks ending at or below `U'` dropped against the pruned board (`kept`, `hfate`, as
`runs_prune_board` gives them), with the dropped marker `D'` the prune leaves. -/
theorem histOk_prune {U U' M D D' : Nat} {b b' : List (Nat × Nat)} {H runs : List SackBlock}
    (hUU : U ≤ U') (hU'M : U' ≤ M) (hspan : M - U < 2147483648)
    (hok : HistOk U M D b H runs) (inside : ∀ q ∈ b, U ≤ q.1 ∧ q.2 ≤ M)
    (hap : Apart b) (hap' : Apart b') (hD : D ≤ D') (kept : ∀ q, q ∈ b' ↔ q ∈ b ∧ U' < q.1)
    (hfate : ∀ q ∈ b, q ∈ b' ∨ q.2 ≤ U' ∨ q.2 ≤ D') :
    HistOk U' M D' b'
      (H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right))
      (runs.filter fun run => lt32 (UInt32.ofNat U') run.left) := by
  have hsub : ∀ blk ∈ H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right),
      blk ∈ H ∧ U' < U + seqOff U blk.right := by
    intro blk hb
    obtain ⟨hb, hlt⟩ := List.mem_filter.mp hb
    refine ⟨hb, ?_⟩
    have hr := hok.right blk hb
    rw [TcpLayerTopRowSackMerge.lt32_base_iff] at hlt
    by_contra hle
    have hv : blk.right.toNat < 4294967296 := blk.right.toBitVec.isLt
    have e1 := seqOff_eq U' blk.right
    have e2 := seqOff_eq U blk.right
    omega
  have hH' : ∀ blk ∈ H, U' < U + seqOff U blk.right →
      blk ∈ H.filter (fun blk => lt32 (UInt32.ofNat U') blk.right) := by
    intro blk hb hpast
    refine List.mem_filter.mpr ⟨hb, ?_⟩
    rw [TcpLayerTopRowSackMerge.lt32_base_iff, TcpLayerTopRowSackMerge.seqOff_rebase blk.right hUU (by omega)]
    have := hok.right blk hb
    omega
  exact ⟨right_after_prune hUU hU'M hsub hok.right,
    above_after_prune hUU (fun q member _ => ((kept q).mp member).1) hH' hok.above,
    hist_after_prune hUU hU'M hspan hap hD hfate hsub hok.right
      hok.hist,
    crossedSackCovered_after_prune hUU hap hD (fun q member => ((kept q).mp member).2) hfate hsub
      hok.crossed hok.hist,
    hok.counted.prune hspan hap hap' inside ⟨hUU, hU'M⟩ kept⟩

end TcpLayerTopRowSackNative
