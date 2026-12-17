import StackProofs.Top.Glue.PollPublicUdpLifecycleAddScan
import StackProofs.Top.Glue.PollRowsReadInjective

/-! # The UDP rows across a public `add`

The allocation scan clears the deferral of each empty row it frees and writes
nothing else in the UDP state. With no empty row deferred, it writes nothing. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
local notation "UdpSocks" => sockets.udp.UdpSockets UM UE U P Rows Addr

/-- No row is empty and still deferred. -/
def UdpNoEmptyDeferred (udp : sockets.UdpMemory UM UE U P Rows Addr) (u : Udp UM U P Rows Addr) : Prop :=
  ∀ i sock, (udpRowsOf udp).row u.rows i = ok (some sock) → sock.tx.len = 0#usize → sock.deferred = false

private theorem reclaim_keeps_udp
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (injective : RowsReadInjective (udpRowsOf udp)) {before after : UdpSocks} {slot : Usize}
    (clean : UdpNoEmptyDeferred udp before.udp)
    (run : sockets.udp.UdpSockets.free_if_settled udp before slot = ok after) : after.udp = before.udp := by
  unfold sockets.udp.UdpSockets.free_if_settled at run
  obtain ⟨leaving, _, run⟩ := Library.bind_ok_inv run
  cases leaving with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      rw [← Library.ok_inj run]
  | true =>
      simp only [↓reduceIte] at run
      obtain ⟨queued, length, run⟩ := Library.bind_ok_inv run
      split at run
      · rw [← Library.ok_inj run]
      · next idle =>
        obtain ⟨row, back, read, mutRead⟩ := rows.1 before.udp.rows slot
        rw [mutRead, Std.bind_ok] at run
        obtain ⟨written, wrote, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
        have kept : written = before.udp.rows := by
          cases row with
          | none =>
              obtain rfl := Library.ok_inj wrote
              exact rows.2.2.2 _ _ _ mutRead
          | some sock =>
              obtain rfl := Library.ok_inj wrote
              have empty : sock.tx.len = 0#usize := by
                unfold sockets.udp.UdpSockets.tx_len at length
                rw [read, Std.bind_ok] at length
                have seen := Library.ok_inj length
                exact le_antisymm (le_of_not_gt (seen ▸ idle)) (by scalar_tac)
              have settled := clean slot sock read empty
              have unchanged : { sock with deferred := false } = sock := by
                cases sock
                cases settled
                rfl
              rw [unchanged]
              exact injective.writeSame rows mutRead
        rw [← Library.ok_inj run, kept]

/-- The public add returns the UDP state it was given, full or not, with
Leaving rows in the table or not, when no empty row is deferred. -/
theorem udpSockets_add_keeps_udp
    {udp : sockets.UdpMemory UM UE U P Rows Addr} (rows : RowsLawful (udpRowsOf udp))
    (injective : RowsReadInjective (udpRowsOf udp))
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    {capacity : Usize} {before after : UdpSocks} {answer : core.result.Result sockets.UdpHandle sockets.Full}
    (table : UdpSocketOccupiedTable udp before capacity) (clean : UdpNoEmptyDeferred udp before.udp)
    (run : sockets.udp.UdpSockets.add udp before = ok (answer, after)) : after.udp = before.udp := by
  have walk := (udpSockets_add_native_exact rows entriesLaw table run).1
  clear table run
  generalize 0#usize = start at walk
  induction walk with
  | end_ _ => rfl
  | passed _ _ reclaim _ fields _ ih =>
      have first := reclaim_keeps_udp rows injective clean reclaim
      have next := congrArg sockets.udp.UdpSockets.udp fields
      exact (ih (by rw [next, first]; exact clean)).trans (next.trans first)
  | unrepresentable _ _ reclaim _ mint _ ih =>
      have first := reclaim_keeps_udp rows injective clean reclaim
      have next := congrArg sockets.udp.UdpSockets.udp mint.fields
      exact (ih (by rw [next, first]; exact clean)).trans (next.trans first)
  | returned _ reclaim _ mint =>
      have first := reclaim_keeps_udp rows injective clean reclaim
      have last := congrArg sockets.udp.UdpSockets.udp mint.fields
      exact last.trans first

#print axioms udpSockets_add_keeps_udp

end StackGlue.Poll
