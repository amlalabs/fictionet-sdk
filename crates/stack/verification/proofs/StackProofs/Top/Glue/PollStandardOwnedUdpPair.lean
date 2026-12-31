import FictionetStack.Groups.sockets_udp_UdpSockets_handle_at
import StackProofs.Effect.AddUdp
import StackProofs.Effect.Sockets.UdpAddFirst
import StackProofs.Lemmas.SampleUdpBuffers
import StackProofs.Top.Glue.PollStandardOwnedSocketConstructor

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev udpMemory := vecUdpSocketsMemory .Off
private abbrev Row := Socket (alloc.vec.Vec Meta) (alloc.vec.Vec U8)
private abbrev OwnedUdp := sockets.udp.UdpSockets Unit (alloc.vec.Vec sockets.UdpEntry)
  (alloc.vec.Vec Meta) (alloc.vec.Vec U8) (alloc.vec.Vec Row) UdpAddresses

/-- Two successful public calls with distinct UDP handles and the actual
entry readback identifying each returned socket. -/
structure StandardOwnedUdpPair
    (ss s₁ s₂ : AppVecSockets) (a b : sockets.UdpHandle) : Prop where
  first : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) ss sampleUdpBuffers =
    ok (.Ok a, s₁)
  second : sockets.SocketSet.add_udp vecTcpSocketsMemory (vecUdpSocketsMemory .Off) s₁ sampleUdpBuffers =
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
  obtain ⟨row, initial, -, -, -, -, -, metas, payload, -, -, same_, -⟩ := standard_owned_udp_initial_rows start
  obtain ⟨_, _, _, _, _, _, _, _, made, _, count, _, rows, _, unused, _, _, _, idle⟩ := start
  obtain ⟨_, tagged⟩ := tag_of_exists ss.udp.set 1#u32
  have sized (i : Usize) (inside : i.val < 2) : Udp.queue_sizes udpMemory.fictionet_layer_udpmemoryMemoryInst ss.udp.udp i =
      ok (some ⟨sampleUdpBuffers.datagrams, sampleUdpBuffers.bytes⟩) := by
    have read : udpMemory.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        ss.udp.udp.rows i = ok (some row) := by
      refine (SameVec.vec_row _ _).trans ?_
      obtain zero | one : i.val = 0 ∨ i.val = 1 := by omega
      · rw [zero, initial]; rfl
      · rw [one, initial]; rfl
    have metas : Slice.len row.tx.meta.slice = sampleUdpBuffers.datagrams := UScalar.eq_of_val_eq metas
    have payload : Slice.len row.tx.payload.slice = sampleUdpBuffers.bytes := UScalar.eq_of_val_eq payload
    exact UdpLayerSim.queue_sizes_iff.mpr ⟨row, read, by
      rw [same_, ← metas, ← payload]; exact UdpLayerSim.sizes_of_reads rfl rfl⟩
  obtain ⟨e₁, e₂, _, entries, first, second⟩ := StackEffect.add_udp_pair (tcp := vecTcpSocketsMemory) (udp := udpMemory)
    (buffers := sampleUdpBuffers) (wrap := alloc.vec.Vec.mk) (vecUdpStorageLaws .Off) rfl (fun _ => rfl) (fun _ => rfl)
    sampleUdpBuffers_fit (socket_set_new_fields made).udpLeaving rows sized rfl unused count tagged
  exact ⟨_, _, _, _, ⟨first, second, rfl, rfl, fun same_ => absurd (congrArg sockets.UdpHandle.row same_)
    (by decide : (0#u32 : U32) ≠ 1#u32), rfl, rfl, entries,
    ⟨idle.tcpDeferred, idle.tcpReports, idle.udpDeferred, idle.udpError, idle.generation, idle.tcpIdle, idle.tcpFacade,
      idle.udpLeaving⟩⟩⟩

theorem StandardOwnedUdpPair.minted {ss s₁ s₂ : AppVecSockets} {a b : sockets.UdpHandle}
    (pair : StandardOwnedUdpPair ss s₁ s₂ a b) : a.tag ≠ 0#u64 ∧ b.tag ≠ 0#u64 := by
  obtain ⟨_, _, first⟩ := StackEffect.add_udp_new (vecUdpEntriesLawful .Off) pair.first
  obtain ⟨_, _, second⟩ := StackEffect.add_udp_new (vecUdpEntriesLawful .Off) pair.second
  exact ⟨first.tag, second.tag⟩

private theorem cast_row (n : Usize) (row : U32) (small : n.val < 2 ^ 32) (same : n.val = row.val) :
    (UScalar.cast .U32 n : U32) = row := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, ← same]
  exact Nat.mod_eq_of_lt small

private theorem lookup_at (us : OwnedUdp) (n : Usize) (h : sockets.UdpHandle)
    (small : n = 0#usize ∨ n = 1#usize) (row : (UScalar.cast .U32 n : U32) = h.row)
    (read : us.entries.slice.val[n.val]? = some (StackEffect.newUdpEntry 1#u32 h.tag)) :
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) us n = ok (some h) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us h = ok (.Ok n) := by
  have entries : udpMemory.coreconvertAsRefSelf_EntriesSliceUdpEntryInst.as_ref us.entries =
      ok us.entries.slice := rfl
  have get : core.slice.Slice.get (core.slice.index.SliceIndexUsizeSlice sockets.UdpEntry)
      us.entries.slice n = ok (some (StackEffect.newUdpEntry 1#u32 h.tag)) := by
    change ok us.entries.slice.val[n.val]? = _
    rw [read]
  have reverse : (UScalar.cast .Usize h.row : Usize) = n := by
    apply UScalar.eq_of_val_eq
    rw [U32.cast_Usize_val_eq, ← row, UScalar.cast_val_eq]
    rcases small with rfl | rfl <;> decide
  have number : sockets.row_u32 n = ok (some (UScalar.cast .U32 n)) := by
    unfold sockets.row_u32
    simp [lift]
    rcases small with rfl | rfl <;> decide
  have named : (StackEffect.newUdpEntry 1#u32 h.tag).state = .Named := rfl
  have tag : (StackEffect.newUdpEntry 1#u32 h.tag).tag = h.tag := rfl
  constructor
  · unfold sockets.udp.UdpSockets.handle_at
    simp only [entries, get, number, named, tag, row, Std.bind_ok]
  · unfold sockets.udp.UdpSockets.row_of
    have cast : (lift (UScalar.cast .Usize h.row) : Result Usize) = ok n := by rw [reverse]; simp [lift]
    simp only [cast, entries, get, tag, Std.bind_ok, ↓reduceIte]

/-- The handles naming two such rows are found, each at its own row. -/
theorem owned_udp_pair_lookup (us : OwnedUdp) (a b : sockets.UdpHandle)
    (firstRow : a.row = 0#u32) (secondRow : b.row = 1#u32)
    (entries : us.entries.slice.val = [StackEffect.newUdpEntry 1#u32 a.tag, StackEffect.newUdpEntry 1#u32 b.tag]) :
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) us 0#usize = ok (some a) ∧
    sockets.udp.UdpSockets.handle_at (vecUdpSocketsMemory .Off) us 1#usize = ok (some b) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us a = ok (.Ok 0#usize) ∧
    sockets.udp.UdpSockets.row_of (vecUdpSocketsMemory .Off) us b = ok (.Ok 1#usize) := by
  obtain ⟨handleA, rowA⟩ := lookup_at us 0#usize a (Or.inl rfl)
    (by rw [firstRow]; exact cast_row 0#usize 0#u32 (by decide) rfl) (by rw [entries]; rfl)
  obtain ⟨handleB, rowB⟩ := lookup_at us 1#usize b (Or.inr rfl)
    (by rw [secondRow]; exact cast_row 1#usize 1#u32 (by decide) rfl) (by rw [entries]; rfl)
  exact ⟨handleA, handleB, rowA, rowB⟩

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
