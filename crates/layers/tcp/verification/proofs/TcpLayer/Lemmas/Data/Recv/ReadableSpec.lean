import FictionetLayerTcp
import StorageLaws
import Library
import TcpLayer.Effect.Stream.Named
import TcpLayer.Effect.Stream.Readable
import TcpLayer.Effect.Stream.ReadyOf
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # The octets a receiver reads in place (`Tcp::readable`)

`Tcp::readable(name)` hands a receiver the ready octets of the connection
`name` names, in place: the two runs of its receive ring, also once the
connection is CLOSED. When `name` names no connection (no row, another
generation, or a released row) the two runs are empty.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {M Bf Rn Rw Ow : Type}

/-- `Tcp::readable`: the two runs are the octets the named row's receive ring
holds, in every state, and empty when the name names no row. -/
theorem tcp_readable_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (nm : fictionet_interface_streams.tcp.TcpName)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      TcpEffect.ownsName row nm.generation → RingWf (bufLaw laws) row.recv_buffer) :
    ∃ a b, stream.Tcp.readable mem s nm = ok (a, b) ∧
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none →
        a.val ++ b.val = []) ∧
      ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        (TcpEffect.ownsName row nm.generation →
          a.val ++ b.val = ringBytes (bufLaw laws) row.recv_buffer) ∧
        (¬ TcpEffect.ownsName row nm.generation → a.val ++ b.val = []) := by
  obtain ⟨o, _, hrow, _⟩ := laws.rows.1 s.rows nm.row
  have hempty : stream.Tcp.named mem s nm = ok none →
      stream.Tcp.readable mem s nm =
        ok (Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)) := by
    intro hn
    exact (TcpEffect.readable_effect mem s nm _).mpr (.missing (named := hn))
  have hnil : (Array.to_slice (Std.Array.empty U8)).val ++ (Array.to_slice (Std.Array.empty U8)).val
      = ([] : List U8) := rfl
  cases o with
  | none =>
    have hn : stream.Tcp.named mem s nm = ok none := by
      exact (TcpEffect.named_effect mem s nm none).mpr (.missing (lookup := hrow))
    refine ⟨_, _, hempty hn, fun _ => hnil, fun row hr => ?_⟩
    rw [hrow] at hr; cases Library.ok_inj hr
  | some row =>
    have hrow_eq : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
        r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (Library.ok_inj hr)).symm
    by_cases owned : TcpEffect.ownsName row nm.generation
    · have hn : stream.Tcp.named mem s nm = ok (some row) :=
        (TcpEffect.named_effect mem s nm (some row)).mpr (.live (lookup := hrow) (current := owned))
      obtain ⟨a, b, hfront, hab⟩ := ring_front_spec (bufLaw laws) row.recv_buffer (hwf row hrow owned)
      refine ⟨a, b, ?_, ?_, ?_⟩
      · apply (TcpEffect.readable_effect mem s nm (a, b)).mpr (.live (named := hn) (ready := ?_))
        rw [TcpEffect.ready_of_eq]
        exact hfront
      · intro h; rw [hrow] at h; cases Library.ok_inj h
      · intro r hr
        obtain rfl := hrow_eq r hr
        exact ⟨fun _ => hab, fun stale => absurd owned stale⟩
    · have hn : stream.Tcp.named mem s nm = ok none :=
        (TcpEffect.named_effect mem s nm none).mpr (.stale (lookup := hrow) (expired := owned))
      refine ⟨_, _, hempty hn, ?_, ?_⟩
      · intro h; rw [hrow] at h; cases Library.ok_inj h
      · intro r hr
        obtain rfl := hrow_eq r hr
        exact ⟨fun current => absurd current owned, fun _ => hnil⟩

end TcpLayerTopDataRecv
