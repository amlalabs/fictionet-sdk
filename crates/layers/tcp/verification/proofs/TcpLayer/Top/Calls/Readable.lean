import StorageLaws
import TcpLayer.Effect.Stream.Named
import TcpLayer.Effect.Stream.Readable
import TcpLayer.Effect.Stream.ReadyOf
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # What `Tcp::readable` reads of a live row

A nonempty pair of readable slices comes from a live row owning the name, and its combined
length is the receive ring's unread length. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpName)
open TcpLayerTopInv (RingWf)

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s : Tcp M Bf Rn Rw Ow}

/-- A `readable` call that returned at least one octet came from a live row owning the name. -/
theorem readable_nonempty_live
    {nm : TcpName} {first second : Slice U8}
    (runs : stream.Tcp.readable mem s nm = ok (first, second))
    (nonempty : 0 < first.length + second.length) :
    ∃ conn,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some conn) ∧
      conn.generation = nm.generation ∧ conn.orphaned = false := by
  cases (TcpEffect.readable_effect mem s nm (first, second)).mp runs with
  | missing => simp at nonempty
  | live hNamed _ =>
    cases (TcpEffect.named_effect mem s nm _).mp hNamed with
    | live rowRead owner => exact ⟨_, rowRead, owner.1, owner.2⟩

/-- For a live row with a well-formed receive ring, the two slices `readable` returns hold
every unread octet of the ring. -/
theorem readable_total_len
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    {nm : TcpName} {conn : conn.Conn Bf Rn} {first second : Slice U8}
    (rowRead : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some conn))
    (owner : conn.generation = nm.generation ∧ conn.orphaned = false)
    (ring : RingWf lw conn.recv_buffer)
    (runs : stream.Tcp.readable mem s nm = ok (first, second)) :
    first.length + second.length = conn.recv_buffer.len.val := by
  obtain ⟨a, b, hFront, hBytes⟩ := TcpLayerTopDataRing.ring_front_spec lw conn.recv_buffer ring
  have hReadable : stream.Tcp.readable mem s nm = ok (a, b) := by
    refine (TcpEffect.readable_effect _ _ _ _).mpr (.live (row := conn) ?_ ?_)
    · exact (TcpEffect.named_effect _ _ _ _).mpr (.live rowRead owner)
    · rw [TcpEffect.ready_of_eq]
      exact hFront
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (runs.symm.trans hReadable)
  have sumLen : first.length + second.length =
      (TcpLayerTopDataRing.ringBytes lw conn.recv_buffer).length := by
    rw [← hBytes, List.length_append]
  rw [sumLen]
  by_cases cap : 0 < (lw.view conn.recv_buffer.storage).length
  · exact TcpLayerTopDataRing.ringSlice_length _ _ _ cap
  · have empty := ring.sized.2.2.2 (ring.stored ▸ Nat.eq_zero_of_not_pos cap)
    simp [TcpLayerTopDataRing.ringBytes, TcpLayerTopDataRing.ringSlice, empty.2]

end TcpTop
