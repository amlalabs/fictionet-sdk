import FictionetLayerTcp.Groups.Tcp_owed_at
import TcpLayer.Effect.Tcp.PlaceAfter
import TcpLayer.Inv.TopInv.OwedRing

/-! # `Tcp::owed_at`, the one place proofs read it

The owed reply `nth` from the first. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv (OwedRing owedAt ChosenReply)

set_option autoImplicit false

namespace TcpEffect

variable {M Bf Rn Rw Ow : Type}

/-- It reads the queue's storage and first place alone. -/
theorem Tcp.owed_at_congr (mem : memory.Memory M Bf Rn Rw Ow) {a b : Tcp M Bf Rn Rw Ow}
    (owed : a.owed = b.owed) (start : a.owed_start = b.owed_start) (nth : Usize) :
    fictionet_layer_tcp.Tcp.owed_at mem a nth = fictionet_layer_tcp.Tcp.owed_at mem b nth := by
  unfold fictionet_layer_tcp.Tcp.owed_at
  rw [owed, start]

variable {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow}

theorem Tcp.owed_at_spec (ring : OwedRing lw s) {nth : Usize}
    (below : nth.val < s.owed_len.val) :
    ∃ reply, fictionet_layer_tcp.Tcp.owed_at mem s nth = ok reply ∧
      owedAt lw s nth.val = some reply := by
  have size : (Slice.len (lw.view s.owed)).val = (lw.view s.owed).length := Slice.len_val _
  obtain ⟨place, placed, placeVal⟩ := place_after_spec (start := s.owed_start) (nth := nth)
    (size := Slice.len (lw.view s.owed))
    (size ▸ ring.start_lt) (by have := ring.len_le; omega)
  rw [size] at placeVal
  have inside : place.val < (lw.view s.owed).length :=
    placeVal ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt ring.start_lt)
  obtain ⟨reply, read, same⟩ := Library.ok_of_spec (Slice.index_usize_spec _ place inside)
  refine ⟨reply, ?_, ?_⟩
  · unfold fictionet_layer_tcp.Tcp.owed_at
    simp only [lw.as_ref, placed, read, bind_ok]
  · rw [owedAt, TcpLayerTopInv.ringAt, ← placeVal, List.getElem?_eq_getElem inside, same]

theorem Tcp.owedAt_of_owed_at (ring : OwedRing lw s) {nth : Usize}
    (below : nth.val < s.owed_len.val) {reply : Owed}
    (read : fictionet_layer_tcp.Tcp.owed_at mem s nth = ok reply) :
    owedAt lw s nth.val = some reply := by
  obtain ⟨_, same, here⟩ := Tcp.owed_at_spec ring below
  rwa [Library.ok_inj (read.symm.trans same)]

/-- It reads the chosen reply. -/
theorem Tcp.owed_at_chosen (ring : OwedRing lw s) {reply : Owed} (chosen : ChosenReply lw s reply) :
    fictionet_layer_tcp.Tcp.owed_at mem s (chosenOwed s) = ok reply := by
  obtain ⟨_, run, here⟩ := Tcp.owed_at_spec ring chosen.below
  rwa [Option.some.inj (here.symm.trans chosen.read)] at run

end TcpEffect
