import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Data.Runs.Mem
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec
/-! # Native producers of the SACK scoreboard coverage (`RowSackCong`)

The scoreboard changes in two ways on an arrival (RFC 6675 section 5): a
SACK block is recorded (`assemble.Runs.add_at`), and the runs at or below the
new SND.UNA are dropped or trimmed (`assemble.Runs.prune_below`).

`boardCovered_add_at`: every octet of the board after `add_at` is in the old
board or in the added block (`runs_add_at_mem_spec`), so the board stays
within the SACK history once the added block is in it. A block that finds no
place leaves the board as it was (the native `dropped` marker moves instead).

`boardCovered_prune_below`: the board after `prune_below` is within the old
board (whole runs dropped, the first kept run trimmed from below), so the
coverage is kept.
-/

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

/-- **Ingest.** Recording `start..stop` keeps the board within a history that
holds the old board and the block. -/
theorem boardCovered_add_at (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {start stop : U64} {lo hi : Nat} {at_ : Option Usize} {a : Agreed} {tr : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (hadd : assemble.Runs.add_at eR eM r start stop = ok (at_, r'))
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) a tr)
    (block : ∀ p, start.val ≤ p → p < stop.val →
      ∃ b ∈ sackedBlocksSinceRto a tr, le32 b.left (UInt32.ofNat p) = true ∧
        lt32 (UInt32.ofNat p) b.right = true) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) a tr := by
  obtain ⟨at1, r1, hadd1, -, -, same, grown⟩ :=
    TcpLayerTopDataRunsMem.runs_add_at_mem_spec lw r start stop lo hi hinv hlo hhi
  rw [hadd] at hadd1
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hadd1)
  rw [e2]
  cases hat : at1 with
  | none => rw [same hat]; exact old
  | some idx =>
    intro q hq p lo' hi'
    rcases (grown idx hat p).1 ⟨q, hq, lo', hi'⟩ with ⟨q0, hq0, l0, h0⟩ | ⟨l1, h1⟩
    · exact old q0 hq0 p l0 h0
    · exact block p l1 h1

/-- **Ingest**, against a later history: the old board is covered by the old
history, the later history keeps the old covering blocks, and it holds the
block. -/
theorem boardCovered_add_at_append (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {start stop : U64} {lo hi : Nat} {at_ : Option Usize} {a a' : Agreed}
    {tr tr' : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (hadd : assemble.Runs.add_at eR eM r start stop = ok (at_, r'))
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) a tr)
    (sub : ∀ b ∈ sackedBlocksSinceRto a tr, b ∈ sackedBlocksSinceRto a' tr')
    (block : ∀ p, start.val ≤ p → p < stop.val →
      ∃ b ∈ sackedBlocksSinceRto a' tr', le32 b.left (UInt32.ofNat p) = true ∧
        lt32 (UInt32.ofNat p) b.right = true) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) a' tr' :=
  boardCovered_add_at lw hinv hlo hhi hadd (old.mono sub) block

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

/-- **Prune, slice level.** Every octet of the runs `prune_below` leaves is in
a run it was given. -/
theorem assemble_prune_below_sub {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack cut : U64} {lo hi : Nat}
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok ((left, cut), rows')) (p : Nat) :
    inBoard (boardOf rows' left) p → inBoard (boardOf rows len) p := by
  rintro ⟨q, hq, h1, h2⟩
  exact ⟨q, ((assemble_prune_below_board hok h).1 q hq).2, h1, h2⟩

/-- **Prune.** `prune_below` does not lower the dropped marker; the board it
leaves is within the old one; a run of it starting above `ack` is a run of the
old board; and each old run is kept, or ends at or below `ack`, or ends at or
below the new dropped marker. -/
theorem runs_prune_below_board (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {ack : U64} {lo hi : Nat}
    (hinv : RunsInv lw r lo hi)
    (hpr : assemble.Runs.prune_below eR eM r ack = ok r') :
    r.dropped.val ≤ r'.dropped.val ∧
      (∀ p, inBoard (boardOf (lw.view r'.rows) r'.len) p →
        inBoard (boardOf (lw.view r.rows) r.len) p) ∧
      (∀ q ∈ boardOf (lw.view r'.rows) r'.len, ack.val < q.1 →
        q ∈ boardOf (lw.view r.rows) r.len) ∧
      (∀ q ∈ boardOf (lw.view r.rows) r.len, q ∈ boardOf (lw.view r'.rows) r'.len ∨
        q.2 ≤ ack.val ∨ q.2 ≤ r'.dropped.val) := by
  obtain ⟨left, cut, s1, hp, hlen, hv, hdr⟩ := TcpLayerSackInv.runs_prune_below_result lw hpr
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  obtain ⟨keep, old, hcut⟩ := assemble_prune_below_board hok hp
  rw [hv, hlen, hdr]
  refine ⟨Nat.le_max_left _ _, fun p hin => assemble_prune_below_sub hok hp p hin,
    fun q hq _ => (keep q hq).2, fun q hq => ?_⟩
  by_cases hq1 : ack.val < q.1
  · exact Or.inl (old q hq hq1)
  · rcases hcut q hq (by omega) with hc | hc
    · exact Or.inr (Or.inl hc)
    · exact Or.inr (Or.inr (by rw [hc]; exact Nat.le_max_right _ _))

/-- **Prune.** The board `prune_below` leaves is within the old one, so it
stays within the SACK history. -/
theorem boardCovered_prune_below (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {ack : U64} {lo hi : Nat} {a : Agreed} {tr : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi)
    (hpr : assemble.Runs.prune_below eR eM r ack = ok r')
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) a tr) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) a tr :=
  BoardCovered.of_sub old fun q hq p l0 h0 =>
    (runs_prune_below_board lw hinv hpr).2.1 p ⟨q, hq, l0, h0⟩

/-! ## The SACK history across the ingest loop

`ingest_sack_blocks` records the blocks of the arrival's SACK option that pass
its test (`SND.UNA < left < right <= SND.MAX` on the lifted edges); the spec
adds the blocks of the option valid against the send state (`sackHistStep`,
`specValid`). For a send state with less than half a cycle in flight the two
tests agree block by block (`block_valid`), and a block that passes lies at
`SND.UNA + seqOff` of its edges (`block_ends`). `HistOk` is the SACK history
clause of `RowSackCong` read against one board; `histOk_add` carries it across
one recorded block, `ingest_loop_hist` across the loop, and
`ingest_sack_blocks_hist` across the native step. -/

open TcpLayerTopRowSackMerge (seqOff seqOff_eq)
open TcpProtoSpec.SackRecovery (Apart)

/-- The spec's test of one SACK block against SND.UNA `U` and SND.NXT `M`
(`sackHistStep`, RFC 2018 section 4, RFC 6675 section 4). -/
def specValid (U M : Nat) (b : SackBlock) : Bool :=
  lt32 (UInt32.ofNat U) b.left && lt32 b.left b.right && lt32 (UInt32.ofNat U) b.right &&
    le32 b.right (UInt32.ofNat M)

/-- The SACK history clause of `RowSackCong` against SND.UNA `U`, SND.MAX `M`,
the dropped marker `D` and the board `b`. -/
structure HistOk (U M D : Nat) (b : List (Nat × Nat)) (H : List SackBlock) : Prop where
  right : ∀ blk ∈ H, 0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U
  above : ∀ q ∈ b, U < q.1 → ∀ p, q.1 ≤ p → p < q.2 →
    ∃ blk ∈ H, q.1 ≤ U + seqOff U blk.left ∧ U + seqOff U blk.left ≤ p ∧
      p < U + seqOff U blk.right
  hist : ∀ blk ∈ H, 0 < seqOff U blk.left → seqOff U blk.left < seqOff U blk.right →
    (∀ p, U + seqOff U blk.left ≤ p → p < U + seqOff U blk.right →
      ∃ q ∈ b, q.1 ≤ p ∧ p < q.2) ∨ U + seqOff U blk.right ≤ D
  crossed : CrossedSackCovered U D H

/-- The native block test on the lifted edges is the spec's test, for a send
state with less than half a cycle in flight. -/
theorem block_valid {U M : Nat} (hU : 4294967296 ≤ U) (hUM : U ≤ M)
    (hspan : M - U < 2147483648) (wl wr : U32) :
    (U < TcpLayerAcceptable.lifted U wl.val ∧
      TcpLayerAcceptable.lifted U wl.val < TcpLayerAcceptable.lifted U wr.val ∧
      TcpLayerAcceptable.lifted U wr.val ≤ M) ↔
      specValid U M ⟨UInt32.ofNat wl.val, UInt32.ofNat wr.val⟩ = true := by
  have hl : wl.val < 4294967296 := wl.hBounds
  have hr : wr.val < 4294967296 := wr.hBounds
  simp only [specValid, Bool.and_eq_true, TcpProtoSpec.SendStream.lt32_iff,
    TcpProtoSpec.SendStream.le32_iff, UInt32.toNat_sub, TcpLayerArrive.ofNat32]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
  simp only [Nat.reducePow]
  split_ifs <;> omega

/-- A block passing the native test lies at `U + seqOff` of its edges. -/
theorem block_ends {U : Nat} (hU : 4294967296 ≤ U) (wl wr : U32)
    (h : U < TcpLayerAcceptable.lifted U wl.val ∧
      TcpLayerAcceptable.lifted U wl.val < TcpLayerAcceptable.lifted U wr.val) :
    TcpLayerAcceptable.lifted U wl.val = U + seqOff U (UInt32.ofNat wl.val) ∧
      TcpLayerAcceptable.lifted U wr.val = U + seqOff U (UInt32.ofNat wr.val) := by
  have hl : wl.val < 4294967296 := wl.hBounds
  have hr : wr.val < 4294967296 := wr.hBounds
  simp only [seqOff, UInt32.toNat_sub, TcpLayerArrive.ofNat32]
  unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist at h ⊢
  simp only [Nat.reducePow] at h ⊢
  split_ifs at h ⊢ <;> omega

/-- The clause across one recorded block `[l, e)` with `U < l < e <= M`: the
board after holds the old board, holds nothing outside it and the block, and
either places the whole block or is the old board with the dropped marker at or
past `e`. -/
theorem histOk_add {U M D D' l e : Nat} {b b' : List (Nat × Nat)} {H : List SackBlock}
    {blk : SackBlock}
    (hok : HistOk U M D b H) (hap' : Apart b')
    (hUl : U < l) (hle : l < e) (heM : e ≤ M)
    (hl : U + seqOff U blk.left = l) (he : U + seqOff U blk.right = e)
    (hD : D ≤ D')
    (hold : ∀ p, inBoard b p → inBoard b' p)
    (hcov : ∀ p, inBoard b' p → inBoard b p ∨ (l ≤ p ∧ p < e))
    (hplaced : (b' = b ∧ e ≤ D') ∨ (∀ p, l ≤ p → p < e → inBoard b' p)) :
    HistOk U M D' b' (H ++ [blk]) := by
  have hmem : ∀ x ∈ H ++ [blk], x ∈ H ∨ x = blk := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact Or.inl hx
    · exact Or.inr (List.mem_singleton.mp hx)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine right_after_add (U := U) (M := M) (l := l) (e := e) (H := H) ?_ hok.right
    intro x hx
    rcases hmem x hx with hx | rfl
    · exact Or.inl hx
    · exact Or.inr ⟨hUl, hle, heM, hl, he⟩
  · rcases hplaced with ⟨rfl, -⟩ | hon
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
    · rcases hplaced with ⟨-, hd⟩ | hon
      · exact Or.inr hd
      · exact Or.inl hon
  · intro prior member crossed
    rcases hmem prior member with old | rfl
    · exact (hok.crossed prior old crossed).trans hD
    · exact (crossed ⟨by omega, by omega⟩).elim

/-- What `Runs::add_at` does to the dropped marker: it only rises, and a
non-empty block that finds no place moves it to the block's end. -/
theorem runs_add_at_dropped (lw : PoolProofs.Lawful eR eM) (r : assemble.Runs E)
    (start stop : U64) {at_ : Option Usize} {r' : assemble.Runs E}
    (run : assemble.Runs.add_at eR eM r start stop = ok (at_, r')) :
    r.dropped.val ≤ r'.dropped.val ∧
      (at_ = none → start.val < stop.val → stop.val ≤ r'.dropped.val) := by
  obtain ⟨back, hmut, -⟩ := lw.as_mut r.rows
  have h0 := run
  unfold assemble.Runs.add_at at h0
  simp only [hmut, bind_ok, uncurry_apply_pair] at h0
  obtain ⟨⟨⟨at1, len1⟩, s1⟩, hadd, -⟩ := TcpLayerArrive.bind_ok_inv h0
  have hres := TcpLayerSackInv.runs_add_at_result (eR := eR) r start stop hmut hadd
  dsimp only at hres
  rw [hres] at run
  obtain ⟨e1, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  subst e1
  subst e2
  refine ⟨?_, fun hnone hlt => ?_⟩
  · dsimp only
    split
    · split
      · rename_i _ hd
        exact Nat.le_of_lt hd
      · exact Nat.le_refl _
    · exact Nat.le_refl _
  · subst hnone
    have hlt' : start < stop := hlt
    have hcond : (core.option.Option.is_none (none : Option Usize) && decide (start < stop)) =
        true := by
      simp [core.option.Option.is_none, hlt']
    dsimp only
    simp only [hcond, ↓reduceIte]
    split
    · exact Nat.le_refl _
    · rename_i hd
      exact Nat.le_of_not_lt hd

/-- `Runs::add` on the board: the old board is kept, nothing outside it and
the block is added, and the block is placed whole or not at all (then the
dropped marker reaches its end). -/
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
          stop.val ≤ r'.dropped.val) ∨
        (∀ p, start.val ≤ p → p < stop.val → inBoard (boardOf (lw.view r'.rows) r'.len) p)) := by
  obtain ⟨at_, r', run, inv, -, hnone, hsome⟩ :=
    TcpLayerTopDataRunsMem.runs_add_at_mem_spec lw r start stop lo hi hinv hlo hhi
  obtain ⟨hD, hD'⟩ := runs_add_at_dropped lw r start stop run
  refine ⟨core.option.Option.is_some at_, r', ?_, inv, hD, ?_, ?_, ?_⟩
  · unfold assemble.Runs.add
    simp only [run, bind_ok, uncurry_apply_pair]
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
      · exact Or.inl ⟨hnone hat, hD' hat hlt⟩
      · exact Or.inr (fun p h1 h2 => absurd (Nat.lt_of_le_of_lt h1 h2) hlt)
    · exact Or.inr (fun p h1 h2 => (hsome idx hat p).2 (Or.inr ⟨h1, h2⟩))

/-- **The ingest loop.** From block `j` on, the loop records exactly the
blocks the spec finds valid, and the SACK history clause holds of the board it
leaves against the history with those blocks appended; every octet of that
board is on the board it was given or in one of those blocks. -/
theorem ingest_loop_hist (lwE : PoolProofs.Lawful eR eM) (sending : conn.Sending)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (inspect : Bool)
    (limit : Usize) (last : U64) (hlimit : limit.val ≤ 4)
    (hU : 4294967296 ≤ sending.una.val) (hulim : sending.una.val < seq.LIMIT.val)
    (hUM : sending.una.val ≤ sending.max.val)
    (hspan : sending.max.val - sending.una.val < 2147483648) :
    ∀ k (j : Usize) (runs : assemble.Runs E) (covered learned : Bool) (H : List SackBlock),
      limit.val - j.val = k → j.val ≤ limit.val →
      RunsInv lwE runs (sending.una.val + 1) sending.max.val →
      HistOk sending.una.val sending.max.val runs.dropped.val
        (boardOf (lwE.view runs.rows) runs.len) H →
      ∃ runs' covered' learned',
        arrive.Conn.ingest_sack_blocks_loop eR eM sending runs sack inspect limit
            last covered j learned = ok (sending, runs', covered', learned') ∧
        RunsInv lwE runs' (sending.una.val + 1) sending.max.val ∧
        HistOk sending.una.val sending.max.val runs'.dropped.val
          (boardOf (lwE.view runs'.rows) runs'.len)
          (H ++ (((sack.val.take limit.val).drop j.val).map TcpSegmentRfc.blk).filter
            (specValid sending.una.val sending.max.val)) ∧
        (∀ p, inBoard (boardOf (lwE.view runs'.rows) runs'.len) p →
          inBoard (boardOf (lwE.view runs.rows) runs.len) p ∨
            ∃ blk ∈ (((sack.val.take limit.val).drop j.val).map TcpSegmentRfc.blk).filter
                (specValid sending.una.val sending.max.val),
              sending.una.val + seqOff sending.una.val blk.left ≤ p ∧
                p < sending.una.val + seqOff sending.una.val blk.right) ∧
        (learned' = true → learned = true ∨
          ∃ blk ∈ (((sack.val.take limit.val).drop j.val).map TcpSegmentRfc.blk).filter
              (specValid sending.una.val sending.max.val),
            ∃ p, runs.dropped.val ≤ p ∧ sending.una.val + seqOff sending.una.val blk.left ≤ p ∧
              p < sending.una.val + seqOff sending.una.val blk.right ∧
              ¬ inBoard (boardOf (lwE.view runs.rows) runs.len) p) := by
  intro k
  induction k with
  | zero =>
    intro j runs covered learned H hk hj hruns hok
    have hnot : ¬ (j < limit) := by change ¬ (j.val < limit.val); omega
    have hnil : (sack.val.take limit.val).drop j.val = [] := by
      apply List.drop_eq_nil_of_le
      simp only [List.length_take]
      omega
    rw [arrive.Conn.ingest_sack_blocks_loop]
    refine ⟨runs, covered, learned, by simp only [hnot, ↓reduceIte], hruns, ?_,
      fun p hp => Or.inl hp, fun yes => Or.inl yes⟩
    rw [hnil]
    simpa using hok
  | succ k ih =>
    intro j runs covered learned H hk hj hruns hok
    have hjval : j.val < limit.val := by omega
    have hlt : j < limit := hjval
    have hlen4 : sack.val.length = 4 := sack.property
    have hindex : j.val < sack.val.length := by omega
    have hblock : Array.index_usize sack j = ok sack.val[j.val] := by
      unfold Array.index_usize
      simp [List.getElem?_eq_getElem hindex]
    obtain ⟨left, hleft, hleftv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec sending.una sack.val[j.val].left (by
        have : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
        omega))
    obtain ⟨right, hright, hrightv⟩ := TcpLayerAcceptable.ok_of_spec
      (TcpLayerAcceptable.lift_seq_spec sending.una sack.val[j.val].right (by
        have : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; rfl
        omega))
    have hone : (1#usize).val = 1 := rfl
    obtain ⟨j', hnext, hnextv⟩ :=
      TcpLayerAcceptable.ok_of_spec (UScalar.add_spec (x := j) (y := 1#usize) (by
        have : 4 ≤ UScalar.max UScalarTy.Usize := by
          rw [UScalar.max_def]
          rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h]
        omega))
    have hj' : j'.val = j.val + 1 := by rw [hnextv, hone]
    -- the spec's blocks from `j` on: block `j`, then those from `j + 1`
    have hdrop : (sack.val.take limit.val).drop j.val =
        sack.val[j.val] :: (sack.val.take limit.val).drop j'.val := by
      have hlt' : j.val < (sack.val.take limit.val).length := by
        simp only [List.length_take]; omega
      rw [List.drop_eq_getElem_cons hlt', List.getElem_take, hj']
    -- the native test is the spec's
    have hvalid_iff :
        (((left > sending.una) && (left < right)) && (right <= sending.max)) = true ↔
          specValid sending.una.val sending.max.val (TcpSegmentRfc.blk sack.val[j.val]) = true := by
      unfold TcpSegmentRfc.blk
      rw [← block_valid hU hUM hspan sack.val[j.val].left sack.val[j.val].right, ← hleftv,
        ← hrightv]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨⟨a, b⟩, c⟩
        exact ⟨a, b, c⟩
      · rintro ⟨a, b, c⟩
        exact ⟨⟨a, b⟩, c⟩
    rw [arrive.Conn.ingest_sack_blocks_loop]
    simp only [hlt, ↓reduceIte, hblock, bind_ok, hleft, hright]
    by_cases valid : ((left > sending.una) && (left < right)) && (right <= sending.max)
    · have bounds := valid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at bounds
      have hlo : sending.una.val + 1 ≤ left.val := bounds.1.1
      have hhi : right.val ≤ sending.max.val := bounds.2
      have hUl : sending.una.val < left.val := bounds.1.1
      have hle : left.val < right.val := bounds.1.2
      obtain ⟨added, next, hadd, hnextinv, hdrop', hold, hcov, hplaced⟩ :=
        runs_add_board lwE runs left right _ _ hruns hlo hhi
      have hends := block_ends hU sack.val[j.val].left sack.val[j.val].right
        ⟨by rw [← hleftv]; exact hUl, by rw [← hleftv, ← hrightv]; exact hle⟩
      have hok' : HistOk sending.una.val sending.max.val next.dropped.val
          (boardOf (lwE.view next.rows) next.len) (H ++ [TcpSegmentRfc.blk sack.val[j.val]]) := by
        refine histOk_add hok hnextinv.apart hUl hle hhi ?_ ?_ hdrop' hold hcov ?_
        · show sending.una.val + seqOff sending.una.val (UInt32.ofNat sack.val[j.val].left.val) =
            left.val
          rw [hleftv]; exact hends.1.symm
        · show sending.una.val + seqOff sending.una.val (UInt32.ofNat sack.val[j.val].right.val) =
            right.val
          rw [hrightv]; exact hends.2.symm
        · rcases hplaced with ⟨hb, hd⟩ | hon
          · exact Or.inl ⟨hb, hd⟩
          · exact Or.inr hon
      have hnew : ∃ isNew : Bool,
          (if inspect then if learned then ok (runs, false) else do
            let i1 ← seq.max64 left runs.dropped
            let (lo, hi) ← assemble.Runs.first_hole eR eM runs i1 right
            ok (runs, lo < hi)
          else ok (runs, false)) = ok (runs, isNew) ∧
          (isNew = true → ∃ p, runs.dropped.val ≤ p ∧ left.val ≤ p ∧ p < right.val ∧
            ¬ inBoard (boardOf (lwE.view runs.rows) runs.len) p) := by
        cases inspect <;> cases learned <;> try exact ⟨false, rfl, fun e => by cases e⟩
        obtain ⟨m, hm, mVal⟩ := TcpLayerTopCloseArriveAckSpec.seq_max64_spec left runs.dropped
        obtain ⟨lo, hi, hhole⟩ :=
          TcpLayerTopCloseArriveAckSpec.runs_first_hole_total eR eM lwE runs m right hruns.1
        refine ⟨decide (lo < hi), by simp only [↓reduceIte, Bool.false_eq_true,
          hm, hhole, bind_ok, uncurry_apply_pair], fun new => ?_⟩
        have nonempty : lo.val < hi.val := of_decide_eq_true new
        rw [TcpLayerScoreboard.runs_first_hole_eq eR eM lwE] at hhole
        rcases TcpLayerScoreboard.first_hole_rfc _ _ _ _ _ _ hhole hruns.apart with
          ⟨_, loEq, hiEq⟩ | ⟨_, fromLe, _, ⟨_, toLe, hole⟩ | ⟨loEq, hiEq⟩⟩
        · omega
        · refine ⟨lo.val, by omega, by omega, by omega, ?_⟩
          rintro ⟨q, member, low, high⟩
          have absent := hole lo.val (Nat.le_refl _) nonempty
          unfold TcpProtoSpec.SackRecovery.sacked at absent
          have present : ((boardOf (lwE.view runs.rows) runs.len).any
              (fun r => decide (r.1 ≤ lo.val) && decide (lo.val < r.2))) = true :=
            List.any_eq_true.mpr ⟨q, member, by simp [low, high]⟩
          rw [present] at absent
          cases absent
        · omega
      obtain ⟨isNew, hisNew, hole⟩ := hnew
      obtain ⟨runs', covered', learned', hrec, hruns', hok'', hcov'', found⟩ :=
        ih j' next (covered || ((left <= last) && (last < right)))
          (learned || (added && isNew)) _ (by omega) (by omega) hnextinv hok'
      have hspec := hvalid_iff.mp valid
      refine ⟨runs', covered', learned', ?_, hruns', ?_, ?_, ?_⟩
      · simp only [valid, ↓reduceIte, hisNew, bind_ok, hadd, uncurry_apply_pair, hnext, hrec]
      · rw [hdrop, List.map_cons, List.filter_cons_of_pos hspec]
        simpa only [List.append_assoc, List.singleton_append] using hok''
      · rw [hdrop, List.map_cons, List.filter_cons_of_pos hspec]
        intro p hp
        rcases hcov'' p hp with hn | ⟨blk, hb, b1, b2⟩
        · rcases hcov p hn with ho | ⟨l1, l2⟩
          · exact Or.inl ho
          · refine Or.inr ⟨TcpSegmentRfc.blk sack.val[j.val], List.mem_cons_self, ?_, ?_⟩
            · show sending.una.val +
                  seqOff sending.una.val (UInt32.ofNat sack.val[j.val].left.val) ≤ p
              rw [← hends.1, ← hleftv]; exact l1
            · show p < sending.una.val +
                  seqOff sending.una.val (UInt32.ofNat sack.val[j.val].right.val)
              rw [← hends.2, ← hrightv]; exact l2
        · exact Or.inr ⟨blk, List.mem_cons_of_mem _ hb, b1, b2⟩
      · rw [hdrop, List.map_cons, List.filter_cons_of_pos hspec]
        intro yes
        rcases found yes with earlier | ⟨blk, member, p, drop, low, high, absent⟩
        · simp only [Bool.or_eq_true, Bool.and_eq_true] at earlier
          rcases earlier with already | ⟨_, new⟩
          · exact Or.inl already
          · obtain ⟨p, drop, low, high, absent⟩ := hole new
            refine Or.inr ⟨TcpSegmentRfc.blk sack.val[j.val], List.mem_cons_self,
              p, drop, ?_, ?_, absent⟩
            · show sending.una.val + seqOff sending.una.val (UInt32.ofNat sack.val[j.val].left.val) ≤ p
              rw [← hends.1, ← hleftv]
              exact low
            · show p < sending.una.val + seqOff sending.una.val (UInt32.ofNat sack.val[j.val].right.val)
              rw [← hends.2, ← hrightv]
              exact high
        · exact Or.inr ⟨blk, List.mem_cons_of_mem _ member, p, by omega, low, high,
            fun present => absent (hold p present)⟩
    · obtain ⟨runs', covered', learned', hrec, hruns', hok'', hcov'', found⟩ :=
        ih j' runs covered learned H (by omega) (by omega) hruns hok
      refine ⟨runs', covered', learned', by simp only [valid, Bool.false_eq_true,
          ↓reduceIte, bind_ok, uncurry_apply_pair, hnext, hrec], hruns', ?_, ?_, ?_⟩
      all_goals
        have hspec : ¬ specValid sending.una.val sending.max.val
            (TcpSegmentRfc.blk sack.val[j.val]) = true := fun h => valid (hvalid_iff.mpr h)
        rw [hdrop, List.map_cons, List.filter_cons_of_neg hspec]
      · exact hok''
      · exact hcov''
      · exact found

variable {B : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))

/-- **The native ingest step.** `ingest_sack_blocks` on a row whose scoreboard
meets the SACK history clause against `H` leaves the send state, a scoreboard
in order, and the clause against `H` followed by the spec-valid blocks of the
first `sack_len` (at most 4) blocks of the option; every octet of the new
scoreboard is on the old one or in one of those blocks. -/
theorem ingest_sack_blocks_hist (lwE : PoolProofs.Lawful eR eM) (c c' : conn.Conn B E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8)
    (inspect : Bool) {learned : Bool}
    (h : arrive.Conn.ingest_sack_blocks iR iM eR eM c sack sack_len inspect = ok (learned, c'))
    (hlen : sack_len.val ≤ 4)
    (hinv : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hU : 4294967296 ≤ c.send.una.val) (hulim : c.send.una.val < seq.LIMIT.val)
    (hUM : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648) {H : List SackBlock}
    (hok : HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len) H) :
    c'.send = c.send ∧
      RunsInv lwE c'.sacked (c.send.una.val + 1) c.send.max.val ∧
      HistOk c.send.una.val c.send.max.val c'.sacked.dropped.val
        (boardOf (lwE.view c'.sacked.rows) c'.sacked.len)
        (H ++ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
          (specValid c.send.una.val c.send.max.val)) ∧
      (∀ p, inBoard (boardOf (lwE.view c'.sacked.rows) c'.sacked.len) p →
        inBoard (boardOf (lwE.view c.sacked.rows) c.sacked.len) p ∨
          ∃ blk ∈ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
              (specValid c.send.una.val c.send.max.val),
            c.send.una.val + seqOff c.send.una.val blk.left ≤ p ∧
              p < c.send.una.val + seqOff c.send.una.val blk.right) ∧
      (learned = true → ∃ blk ∈ ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
          (specValid c.send.una.val c.send.max.val),
        ∃ p, c.sacked.dropped.val ≤ p ∧ c.send.una.val + seqOff c.send.una.val blk.left ≤ p ∧
          p < c.send.una.val + seqOff c.send.una.val blk.right ∧
          ¬ inBoard (boardOf (lwE.view c.sacked.rows) c.sacked.len) p) := by
  have hfour : (4#usize).val = 4 := rfl
  have hcv : (UScalar.cast UScalarTy.Usize sack_len).val = sack_len.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    have hb : sack_len.val < 256 := sack_len.hBounds
    rcases System.Platform.numBits_eq with hn | hn <;>
      simp only [UScalarTy.numBits, hn, Nat.reducePow] <;> omega
  unfold arrive.Conn.ingest_sack_blocks at h
  simp only [lift, bind_ok] at h
  obtain ⟨limit, hlimitRes, h⟩ := TcpLayerArrive.bind_ok_inv h
  have hlimv : limit.val = sack_len.val := by
    split at hlimitRes
    · rw [← TcpLayerArrive.ok_inj hlimitRes]; exact hcv
    · rename_i hgt
      exfalso
      apply hgt
      show (UScalar.cast UScalarTy.Usize sack_len).val ≤ (4#usize).val
      rw [hcv, hfour]
      exact hlen
  have h0 : (0#usize).val = 0 := rfl
  obtain ⟨runs', covered', learned', hloop', hruns', hok', hcov', found⟩ :=
    ingest_loop_hist lwE c.incarnation.send sack inspect limit
      c.incarnation.send_cold.ep_last_seq (by omega) hU hulim hUM hspan
      limit.val 0#usize c.sacked false false H (by rw [h0]; simp) (Nat.zero_le _) hinv hok
  rw [hloop', bind_ok] at h
  simp only [uncurry_apply_pair] at h
  obtain ⟨⟨r1, b⟩, -, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨self1, hself1, h⟩ := TcpLayerArrive.bind_ok_inv h
  have hs1 : self1.sacked = runs' ∧ self1.send = c.send := by
    split at hself1
    · obtain ⟨segs, hseg⟩ :=
        TcpLayerTopCloseArriveAckSpec.ep_round_check_total iR iM eR eM _ covered'
      rw [hseg] at hself1
      rw [← TcpLayerArrive.ok_inj hself1]
      exact ⟨rfl, rfl⟩
    · rw [← TcpLayerArrive.ok_inj hself1]
      exact ⟨rfl, rfl⟩
  obtain ⟨mask, hmask, -, -⟩ := TcpLayerTopCloseArriveSpec.refresh_cold_mask_spec iR iM eR eM self1
  rw [hmask, bind_ok] at h
  obtain ⟨learnedEq, hc'⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
  subst hc'
  refine ⟨hs1.2, ?_, ?_, ?_, ?_⟩
  · show RunsInv lwE self1.sacked _ _
    rw [hs1.1]; exact hruns'
  · show HistOk _ _ self1.sacked.dropped.val (boardOf (lwE.view self1.sacked.rows) self1.sacked.len) _
    rw [hs1.1, ← hlimv]
    simpa only [h0, List.drop_zero] using hok'
  · show ∀ p, inBoard (boardOf (lwE.view self1.sacked.rows) self1.sacked.len) p → _
    rw [hs1.1, ← hlimv]
    simpa only [h0, List.drop_zero] using hcov'
  · intro yes
    rcases found (learnedEq.trans yes) with impossible | witness
    · cases impossible
    · rw [← hlimv]
      simpa only [h0, List.drop_zero] using witness

/-- An incoming block with a hole above the dropped marker cannot be contained
in any reported block. The marker also accounts for blocks crossed by SND.UNA. -/
theorem sack_hole_is_new {una maxSeq dropped : Nat} {board : List (Nat × Nat)}
    {a : Agreed} {tr : List (Entry Msg)} {block : SackBlock} {p : Nat}
    (span : maxSeq - una < 2147483648)
    (history : HistOk una maxSeq dropped board (sackedBlocksSinceRto a tr))
    (valid : specValid una maxSeq block = true)
    (start : una + seqOff una block.left ≤ p) (stop : p < una + seqOff una block.right)
    (aboveMarker : dropped ≤ p) (absent : ¬ inBoard board p) :
    ((sackedBlocksSinceRto a tr).any (fun prior => SackBlock.within block prior)) = false := by
  apply List.any_eq_false.mpr
  intro prior member
  cases contained : SackBlock.within block prior
  · decide
  · obtain ⟨_, bound⟩ := history.right prior member
    have priorRight : seqOff una prior.right < 2147483648 := Nat.lt_of_le_of_lt bound span
    have blockRight : seqOff una block.right < 2147483648 := by
      simp only [specValid, Bool.and_eq_true] at valid
      exact (TcpLayerTopRowSackMerge.lt32_base_iff una block.right).mp valid.1.2 |>.2
    obtain ⟨right, left⟩ := sackWithin_offsets una block prior (by omega) blockRight priorRight
      (sackedBlocksSinceRto_narrow a tr prior member) contained
    by_cases normal : 0 < seqOff una prior.left ∧ seqOff una prior.left < seqOff una prior.right
    · rcases history.hist prior member normal.1 normal.2 with present | trimmed
      · exact (absent (present p (by have := left normal.2; omega) (by omega))).elim
      · omega
    · have := history.crossed prior member normal
      omega

/-- **The spec's history across a processed ACK at SND.UNA.** With SND.UNA
unchanged, every block of the history ends in `(SND.UNA, SND.MAX]`, so the
final filter of `sackHistStep` keeps all of them; the history gains the blocks
of the arrival's SACK options valid against the send state, when SACK is
agreed. -/
theorem sackedBlocks_snoc_same_ack (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {U M : Nat} (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (huna : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna' : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U)
    (hspan : M - U < 2147483648)
    (hright : ∀ blk ∈ sackedBlocksSinceRto a tr,
      0 < seqOff U blk.right ∧ seqOff U blk.right ≤ M - U) :
    sackedBlocksSinceRto a (tr ++ [.received x m]) =
      sackedBlocksSinceRto a tr ++
        (if sackAgreed (proj tr) then x.seg.sackValues.flatten.filter (specValid U M) else []) := by
  rw [sackedBlocksSinceRto_snoc]
  simp only [sackHistStep, hact, hack, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [huna', huna, hnxt]
  rw [List.filter_eq_self.mpr]
  · rfl
  · intro b hb
    rcases List.mem_append.mp hb with hb | hb
    · obtain ⟨h1, h2⟩ := hright b hb
      rw [TcpProtoSpec.SendStream.lt32_iff]
      exact ⟨h1, Nat.lt_of_le_of_lt h2 hspan⟩
    · split at hb
      · have hv := (List.mem_filter.mp hb).2
        simp only [Bool.and_eq_true] at hv
        exact hv.1.2
      · cases hb

/-- **The spec's history across a processed ACK.** The history gains the blocks
of the arrival's SACK options valid against the send state before it, when SACK
is agreed, and keeps the blocks ending past the new SND.UNA `U'`
(`sackHistStep`, RFC 6675 section 4). -/
theorem sackedBlocks_snoc_ack (a : Agreed) (tr : List (Entry Msg)) (x : Rx) (m : RecvMore)
    {U M U' : Nat} (hact : x.d.action = .process) (hack : x.seg.header.flags.ack = true)
    (huna : (sndState a (proj tr)).una = UInt32.ofNat U)
    (hnxt : (sndState a (proj tr)).nxt = UInt32.ofNat M)
    (huna' : (sndState a (proj tr ++ [.received x])).una = UInt32.ofNat U') :
    sackedBlocksSinceRto a (tr ++ [.received x m]) =
      (sackedBlocksSinceRto a tr ++
        (if sackAgreed (proj tr) then x.seg.sackValues.flatten.filter (specValid U M) else [])).filter
        (fun b => lt32 (UInt32.ofNat U') b.right) := by
  rw [sackedBlocksSinceRto_snoc]
  simp only [sackHistStep, hact, hack, beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [huna', huna, hnxt]
  rfl

/-- The final filter of `sackHistStep` at a new SND.UNA `U'` in `[U, M]`, on a
block ending in `(U, M]`: the block ends past `U'`. -/
theorem lt32_right_iff {U U' M : Nat} (hUU : U ≤ U') (hU'M : U' ≤ M)
    (hspan : M - U < 2147483648) (v : UInt32)
    (hr : 0 < seqOff U v ∧ seqOff U v ≤ M - U) :
    lt32 (UInt32.ofNat U') v = true ↔ U' < U + seqOff U v := by
  rw [TcpLayerTopRowSackMerge.lt32_base_iff]
  have hv : v.toNat < 4294967296 := v.toBitVec.isLt
  rw [seqOff_eq U' v]
  rw [seqOff_eq U v] at hr ⊢
  omega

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

/-- The SACK history clause across the ACK check's SACK step: the scoreboard
it leaves (`same_ack_congestion`: kept when no block is read, or the row of
`ingest_sack_blocks`) holds the clause against the history with `added`
appended, where `added` is the spec-valid blocks read when SACK is on, and
nothing when no block is read. -/
theorem sack_step_hist (lwE : PoolProofs.Lawful eR eM) (c : conn.Conn B E) (r : assemble.Runs E)
    (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sack_len : U8) (mw : U64)
    (hr : ((¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) ∧ r = c.sacked) ∨
      (c.agreed.sack = conn.Sack.On ∧ ∃ (inspect learned : Bool) (c1 : conn.Conn B E),
        arrive.Conn.ingest_sack_blocks iR iM eR eM
          ({ c with incarnation.send := { c.send with max_window := mw }, recovery_exit := none } : conn.Conn B E)
          sack sack_len inspect = ok (learned, c1) ∧ r = c1.sacked))
    (hlen : sack_len.val ≤ 4)
    (hinv : RunsInv lwE c.sacked (c.send.una.val + 1) c.send.max.val)
    (hU : 4294967296 ≤ c.send.una.val) (hulim : c.send.una.val < seq.LIMIT.val)
    (hUM : c.send.una.val ≤ c.send.max.val)
    (hspan : c.send.max.val - c.send.una.val < 2147483648) {H added : List SackBlock}
    (hok : HistOk c.send.una.val c.send.max.val c.sacked.dropped.val
      (boardOf (lwE.view c.sacked.rows) c.sacked.len) H)
    (hadd : c.agreed.sack = conn.Sack.On →
      ((sack.val.take sack_len.val).map TcpSegmentRfc.blk).filter
        (specValid c.send.una.val c.send.max.val) = added)
    (hnone : (¬ (sack_len > 0#u8) ∨ c.agreed.sack = conn.Sack.Off) → added = []) :
    RunsInv lwE r (c.send.una.val + 1) c.send.max.val ∧
      HistOk c.send.una.val c.send.max.val r.dropped.val (boardOf (lwE.view r.rows) r.len)
        (H ++ added) := by
  rcases hr with ⟨why, rfl⟩ | ⟨on, inspect, learned, c1, hing, rfl⟩
  · rw [hnone why, List.append_nil]
    exact ⟨hinv, hok⟩
  · obtain ⟨-, hinv', hok', -⟩ :=
      ingest_sack_blocks_hist iR iM lwE _ c1 sack sack_len inspect hing hlen hinv hU hulim hUM hspan hok
    rw [← hadd on]
    exact ⟨hinv', hok'⟩

end TcpLayerTopRowSackNative

#print axioms TcpLayerTopRowSackNative.boardCovered_add_at
#print axioms TcpLayerTopRowSackNative.boardCovered_add_at_append
#print axioms TcpLayerTopRowSackNative.mem_boardOf_iff
#print axioms TcpLayerTopRowSackNative.assemble_prune_below_board
#print axioms TcpLayerTopRowSackNative.assemble_prune_below_sub
#print axioms TcpLayerTopRowSackNative.runs_prune_below_board
#print axioms TcpLayerTopRowSackNative.boardCovered_prune_below
#print axioms TcpLayerTopRowSackNative.block_valid
#print axioms TcpLayerTopRowSackNative.block_ends
#print axioms TcpLayerTopRowSackNative.histOk_add
#print axioms TcpLayerTopRowSackNative.runs_add_board
#print axioms TcpLayerTopRowSackNative.ingest_loop_hist
#print axioms TcpLayerTopRowSackNative.ingest_sack_blocks_hist
#print axioms TcpLayerTopRowSackNative.sackedBlocks_snoc_same_ack
#print axioms TcpLayerTopRowSackNative.sack_step_hist
#print axioms TcpLayerTopRowSackNative.sackedBlocks_snoc_ack
#print axioms TcpLayerTopRowSackNative.lt32_right_iff
#print axioms TcpLayerTopRowSackNative.covered_of_off
#print axioms TcpLayerTopRowSackNative.lt_off_of_lt32
