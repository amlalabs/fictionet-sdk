import TcpLayerTopRowSack
import TcpLayerTopDataRunsMem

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
    {start stop : U64} {lo hi : Nat} {at_ : Option Usize} {tr : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (hadd : assemble.Runs.add_at eR eM r start stop = ok (at_, r'))
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) tr)
    (block : ∀ p, start.val ≤ p → p < stop.val →
      ∃ b ∈ sackedBlocksSinceRto tr, le32 b.left (UInt32.ofNat p) = true ∧
        lt32 (UInt32.ofNat p) b.right = true) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) tr := by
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

/-- **Ingest**, against a grown history: the old board is covered by the old
history, the history only grows (no timeout in between), and the new history
holds the block. -/
theorem boardCovered_add_at_append (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {start stop : U64} {lo hi : Nat} {at_ : Option Usize} {tr es : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi) (hlo : lo ≤ start.val) (hhi : stop.val ≤ hi)
    (hadd : assemble.Runs.add_at eR eM r start stop = ok (at_, r'))
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) tr)
    (quiet : ∀ e ∈ es, ∀ t, e ≠ .timerExpired t)
    (block : ∀ p, start.val ≤ p → p < stop.val →
      ∃ b ∈ sackedBlocksSinceRto (tr ++ es), le32 b.left (UInt32.ofNat p) = true ∧
        lt32 (UInt32.ofNat p) b.right = true) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) (tr ++ es) := by
  obtain ⟨extra, hx⟩ := sackedBlocks_append tr es quiet
  exact boardCovered_add_at lw hinv hlo hhi hadd
    (old.mono (fun b hb => by rw [hx]; exact List.mem_append_left _ hb)) block

/-- **Prune, slice level.** Every octet of the runs `prune_below` leaves is in
a run it was given: whole runs are dropped, the first kept run only loses
octets below `ack`. -/
theorem assemble_prune_below_sub {rows rows' : Slice assemble.Run} {len left : Usize}
    {ack : U64} {lo hi : Nat}
    (hok : TcpLayerSackInv.SliceRunsOk rows.val len.val lo hi)
    (h : assemble.prune_below rows len ack = ok (left, rows')) (p : Nat) :
    inBoard (boardOf rows' left) p → inBoard (boardOf rows len) p := by
  have hlen' := (TcpLayerSackInv.assemble_prune_below_inv hok h).2.le_len
  have hle := hok.le_len
  intro hin
  rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hlen'] at hin
  rw [TcpLayerTopDataRunsMem.inBoard_iff_slice_idx hle]
  obtain ⟨j, hj, h1, h2⟩ := hin
  unfold assemble.prune_below at h
  obtain ⟨drop, hloop, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨-, hdrop_le, -, -⟩ :=
    TcpLayerSackInv.prune_below_loop_ok len.val (by simp) (Nat.zero_le _)
      (fun _ hm _ => by simp at hm) hloop
  obtain ⟨⟨left1, rows1⟩, hrem, h⟩ := TcpLayerArrive.bind_ok_inv h
  obtain ⟨hleft1, hlen1, -, hs1⟩ := TcpLayerSackInv.remove_ok hrem
  -- a kept run of `rows1` is a run of `rows`, shifted by `drop`
  have shifted : ∀ k (hk : k < left1.val) (hl1 : k < rows1.val.length),
      rows1.val[k]'hl1 = rows.val[k + drop.val]'(by omega) := fun k hk hl1 =>
    hs1 k (Nat.zero_le _) (by omega) hl1 (by omega)
  change (if left1 > 0#usize then _ else _) = _ at h
  split at h
  · rename_i hpos
    have hposv : 0 < left1.val := hpos
    obtain ⟨r, hr, h⟩ := TcpLayerArrive.bind_ok_inv h
    obtain ⟨h0_lt, hr_eq⟩ := TcpLayerScoreboard.slice_index_ok rows1 0#usize r hr
    split at h
    · rename_i hlt0
      have hlt0v : r.start.val < ack.val := hlt0
      obtain ⟨⟨r1, back⟩, hmut, h⟩ := TcpLayerArrive.bind_ok_inv h
      unfold Slice.index_mut_usize at hmut
      obtain ⟨x, hx, hmut⟩ := TcpLayerArrive.bind_ok_inv hmut
      rw [hr] at hx
      obtain rfl := TcpLayerArrive.ok_inj hx
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hmut)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
      have hval : (Slice.set rows1 0#usize { r with start := ack }).val =
          rows1.val.set 0 { r with start := ack } := Slice.set_val_eq _ _ _
      have hj' : j < rows1.val.length := by omega
      refine ⟨j + drop.val, by omega, ?_⟩
      by_cases hj0 : j = 0
      · subst hj0
        have e0 := shifted 0 hposv h0_lt
        simp only [hval, List.getElem_set_self] at h1 h2
        have hr0 : r = rows1.val[0]'h0_lt := hr_eq
        rw [hr0, e0] at hlt0v h2
        exact ⟨by omega, h2⟩
      · simp only [hval, List.getElem_set_ne (by omega : 0 ≠ j)] at h1 h2
        rw [shifted j hj hj'] at h1 h2
        exact ⟨h1, h2⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
      refine ⟨j + drop.val, by omega, ?_⟩
      rw [shifted j hj (by omega)] at h1 h2
      exact ⟨h1, h2⟩
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj h)
    refine ⟨j + drop.val, by omega, ?_⟩
    rw [shifted j hj (by omega)] at h1 h2
    exact ⟨h1, h2⟩

/-- **Prune.** The board `prune_below` leaves is within the old one, so it
stays within the SACK history. -/
theorem boardCovered_prune_below (lw : PoolProofs.Lawful eR eM) {r r' : assemble.Runs E}
    {ack : U64} {lo hi : Nat} {tr : List (Entry Msg)}
    (hinv : RunsInv lw r lo hi)
    (hpr : assemble.Runs.prune_below eR eM r ack = ok r')
    (old : BoardCovered (boardOf (lw.view r.rows) r.len) tr) :
    BoardCovered (boardOf (lw.view r'.rows) r'.len) tr := by
  unfold assemble.Runs.prune_below at hpr
  obtain ⟨back, hmut, hback⟩ := lw.as_mut r.rows
  rw [hmut, bind_ok] at hpr
  obtain ⟨⟨left, s1⟩, hp, hpr⟩ := TcpLayerArrive.bind_ok_inv hpr
  obtain rfl := TcpLayerArrive.ok_inj hpr
  have hok := TcpLayerSackInv.runsInv_to_sliceRunsOk hinv
  obtain ⟨hlen_eq, -⟩ := TcpLayerSackInv.assemble_prune_below_inv hok hp
  have hlen_eq' : s1.length = (lw.view r.rows).length := by
    simpa [Slice.length] using hlen_eq
  have hv : lw.view (back s1) = s1 := hback s1 hlen_eq'
  refine BoardCovered.of_sub old ?_
  intro q hq p l0 h0
  have hin : inBoard (boardOf (lw.view (back s1)) left) p := ⟨q, hq, l0, h0⟩
  rw [hv] at hin
  exact assemble_prune_below_sub hok hp p hin

end TcpLayerTopRowSackNative

#print axioms TcpLayerTopRowSackNative.boardCovered_add_at
#print axioms TcpLayerTopRowSackNative.boardCovered_add_at_append
#print axioms TcpLayerTopRowSackNative.assemble_prune_below_sub
#print axioms TcpLayerTopRowSackNative.boardCovered_prune_below
