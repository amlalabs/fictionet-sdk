import StackProofs.Effect.AddUdp
import StackProofs.Top.Glue.PollOwnedUdpNativeAdd
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor
import StackProofs.Lemmas.StandardMessages

open Aeneas Aeneas.Std Result fictionet_stack
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

/-- Two successful public calls with distinct UDP handles and the actual
entry readback identifying each returned socket. -/
structure StandardOwnedUdpPair
    (ss s₁ s₂ : AppVecSockets) (a b : sockets.UdpHandle) : Prop where
  first : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss =
    ok (.Ok a, s₁)
  second : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ =
    ok (.Ok b, s₂)
  firstRow : a.row = 0#u32
  secondRow : b.row = 1#u32
  distinct : a ≠ b
  count : s₂.udp.count = 2#usize
  native : s₂.udp.udp = ss.udp.udp
  entries : s₂.udp.entries.slice.val =
    [{ sockets.UdpEntry.EMPTY with tag := a.tag, generation := 1#u32, state := .Named },
     { sockets.UdpEntry.EMPTY with tag := b.tag, generation := 1#u32, state := .Named }]
  idle : OwnedSocketIdle s₂

/-- Two actual `add_udp` calls from the standard owned setup return handles
for its two named entries. -/
theorem standard_owned_add_udp_pair {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {mtu : U32} {ss : AppVecSockets}
    (start : StandardOwnedSocketStart id tcpKey udpKey mtu ss) :
    ∃ (a b : sockets.UdpHandle) (s₁ s₂ : AppVecSockets), StandardOwnedUdpPair ss s₁ s₂ a b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, count, _, rows, _, initial, _, _, _, idle⟩ := start
  obtain ⟨u₁, u₂, a, b, adds⟩ := owned_udp_two_adds ss.udp rows count initial
  obtain ⟨entries₂, rfl⟩ : ∃ e, u₂ = { ss.udp with entries := e, count := 2#usize } := ⟨_, adds.secondFields⟩
  let s₁ : AppVecSockets := { ss with udp := u₁ }
  have distinct : a ≠ b := fun equal => by
    have row := congrArg sockets.UdpHandle.row equal
    rw [adds.firstRow, adds.secondRow] at row
    exact (by decide : (0#u32 : U32) ≠ 1#u32) row
  exact ⟨a, b, s₁, _, ⟨socketSet_add_udp_of_add (StackEffect.udp_add_of_free rows adds.first),
    socketSet_add_udp_of_add (before := s₁)
      (StackEffect.udp_add_of_free (show sockets.udp.UdpSockets.rows _ u₁ = _ by rw [adds.firstFields]; exact rows)
        adds.second),
    adds.firstRow, adds.secondRow, distinct, rfl, rfl, adds.secondEntries,
    ⟨idle.tcpDeferred, idle.tcpReports, idle.udpDeferred, idle.udpError, idle.generation, idle.tcpIdle, idle.tcpFacade⟩⟩⟩

theorem StandardOwnedUdpPair.minted {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) : a.tag ≠ 0#u64 ∧ b.tag ≠ 0#u64 := by
  obtain ⟨_, _, first⟩ := StackEffect.add_udp_new (vecUdpEntriesLawful .Off) pair.first
  obtain ⟨_, _, second⟩ := StackEffect.add_udp_new (vecUdpEntriesLawful .Off) pair.second
  exact ⟨first.tag, second.tag⟩


/-- The public indexed lookup recovers each returned handle, and the
lookup used by UDP socket calls resolves each handle to its own row. -/
theorem standard_owned_udp_pair_lookup {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) :
    sockets.SocketSet.udp_at vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₂ 0#usize = ok (some a) ∧
    sockets.SocketSet.udp_at vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₂ 1#usize = ok (some b) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂.udp a = ok (.Ok 0#usize) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) s₂.udp b = ok (.Ok 1#usize) := by
  obtain ⟨first, second, firstRow, secondRow⟩ :=
    owned_udp_pair_lookup s₂.udp a b pair.firstRow pair.secondRow pair.entries
  exact ⟨first, second, firstRow, secondRow⟩

#print axioms StandardOwnedUdpPair
#print axioms standard_owned_add_udp_pair
#print axioms StandardOwnedUdpPair.minted
#print axioms standard_owned_udp_pair_lookup

end StackGlue.Poll
