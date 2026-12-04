import FictionetLayerTcp
import Pool
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin

/-! # TcpLayerTopDataRunsMem: the runs after `hold_early` evicts the highest

When the add finds no room, `hold_early` evicts the highest early run (the last
row) before adding again. The runs left are runs held before, and a FIN's backing
run stays unless it is the evicted one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataRunsMem

open TcpLayerArrive (ok_inj)
open TcpLayerAcceptable (ok_of_spec)
open TcpLayerSackInv (boardOf)

/-- Dropping the last of the runs `r'` (which hold what `c.early` held) leaves
runs held before, and keeps the backing run of the FIN unless the dropped run
`removed` ends at the FIN. -/
theorem arrive_hold_early_bytes_spec_evicted {B E : Type}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (lwE : PoolProofs.Lawful eR eM)
    (c c1 : conn.Conn B E) (r' : assemble.Runs E) (removed : assemble.Run) (last : Usize)
    (sameEarly : c1.early = c.early)
    (sameBoard : boardOf (lwE.view r'.rows) r'.len = boardOf (lwE.view c1.early.rows) c1.early.len)
    (fits : r'.len.val ≤ (lwE.view r'.rows).length)
    (lastVal : last.val + 1 = r'.len.val)
    (read : Slice.index_usize (lwE.view r'.rows) last = ok removed)
    (sameFin : c1.recv_cold.early_fin = c.recv_cold.early_fin) :
    (∀ p, inBoard (boardOf (lwE.view r'.rows) last) p →
      inBoard (boardOf (lwE.view c.early.rows) c.early.len) p) ∧
    (∀ held ∈ boardOf (lwE.view c.early.rows) c.early.len, held.2 = c.recv_cold.early_fin.val →
      removed.«end» ≠ c1.recv_cold.early_fin → held ∈ boardOf (lwE.view r'.rows) last) := by
  constructor
  · rintro p ⟨run0, member, atLeast, below⟩
    rw [← sameEarly, ← sameBoard]
    refine ⟨run0, ?_, atLeast, below⟩
    simp only [boardOf, List.mem_map] at member ⊢
    rcases member with ⟨x, inPrefix, rfl⟩
    refine ⟨x, ?_, rfl⟩
    rw [List.mem_iff_getElem] at inPrefix ⊢
    rcases inPrefix with ⟨j, inRange, rfl⟩
    simp only [List.length_take] at inRange
    refine ⟨j, by simp only [List.length_take]; omega, ?_⟩
    simp only [List.getElem_take]
  · intro held member atFin kept
    rw [← sameEarly, ← sameBoard] at member
    simp only [boardOf, List.mem_map] at member ⊢
    obtain ⟨x, inPrefix, rfl⟩ := member
    refine ⟨x, ?_, rfl⟩
    rw [List.mem_iff_getElem] at inPrefix ⊢
    obtain ⟨j, inRange, rfl⟩ := inPrefix
    simp only [List.length_take] at inRange
    by_cases isLast : j = last.val
    · exfalso
      apply kept
      obtain ⟨rem, remRead, remVal⟩ := ok_of_spec (Slice.index_usize_spec (lwE.view r'.rows) last
        (by omega))
      rw [read] at remRead
      obtain rfl := ok_inj remRead
      apply UScalar.eq_of_val_eq
      rw [remVal]
      simp only [List.getElem_take] at atFin
      rw [sameFin, ← atFin]
      simp only [isLast]
    · exact ⟨j, by simp only [List.length_take]; omega, by simp only [List.getElem_take]⟩

end TcpLayerTopDataRunsMem
