import Pool
import TcpLayer.Top.CallForm.NetworkAddrs
import TcpLayer.Effect.Tcp.ChosenOwed

/-! # The queue of owed replies, a ring in the host's storage

`owedAt` reads the queue in the order the replies came to be owed, and
`ChosenReply` says which of them `prepare` offers. -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst} {s : Tcp M Bf Rn Rw Ow}

/-- The reply `nth` after the place `start` of the ring `places`. -/
def ringAt (places : Slice Owed) (start nth : Nat) : Option Owed :=
  places.val[(start + nth) % places.length]?

/-- Two replies of a ring stand in one place only if they are one. -/
theorem ring_place_inj {start size i j : Nat} (hi : i < size) (hj : j < size)
    (same : (start + i) % size = (start + j) % size) : i = j := by
  have := Nat.ModEq.add_left_cancel' start (show start + i ≡ start + j [MOD size] from same)
  exact this.eq_of_lt_of_lt hi hj

/-- The owed reply `nth` from the first. -/
noncomputable def owedAt (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s : Tcp M Bf Rn Rw Ow) (nth : Nat) :
    Option Owed :=
  ringAt (lw.view s.owed) s.owed_start.val nth

/-- The queue lies in its storage. -/
structure OwedRing (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s : Tcp M Bf Rn Rw Ow) : Prop where
  start_lt : s.owed_start.val < (lw.view s.owed).length
  len_le : s.owed_len.val ≤ (lw.view s.owed).length

/-- The path a reply takes: its two addresses and its type of service. -/
def pathOf (reply : Owed) : fictionet_proto_tcp.segment.Network × U8 := (reply.ends.network, reply.tos)

/-- `reply` is the first owed reply that was not deferred, and no earlier one
takes its path. -/
structure ChosenReply (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
    mem.coreconvertAsMutSelf_OwedSliceOwedInst) (s : Tcp M Bf Rn Rw Ow) (reply : Owed) :
    Prop where
  below : (TcpEffect.chosenOwed s).val < s.owed_len.val
  read : owedAt lw s (TcpEffect.chosenOwed s).val = some reply
  alone : ∀ earlier < (TcpEffect.chosenOwed s).val, ∀ other, owedAt lw s earlier = some other →
    pathOf other ≠ pathOf reply

/-- A place below the ring's size holds a reply. -/
theorem OwedRing.some (ring : OwedRing lw s)
    (nth : Nat) : ∃ reply, owedAt lw s nth = .some reply :=
  ⟨_, List.getElem?_eq_getElem (Nat.mod_lt _ (Nat.zero_lt_of_lt ring.start_lt))⟩

/-- While none was deferred the first reply is chosen. -/
theorem ChosenReply.first (clear : s.deferred_mask &&& DEFERRED_OWED = 0#u8)
    (some_ : 0 < s.owed_len.val) {reply : Owed} (read : owedAt lw s 0 = Option.some reply) :
    ChosenReply lw s reply := by
  have zero : (TcpEffect.chosenOwed s).val = 0 := by rw [TcpEffect.chosenOwed_first clear]; rfl
  exact ⟨zero ▸ some_, zero ▸ read, by rw [zero]; exact fun _ lt => absurd lt (Nat.not_lt_zero _)⟩

end TcpLayerTopInv
