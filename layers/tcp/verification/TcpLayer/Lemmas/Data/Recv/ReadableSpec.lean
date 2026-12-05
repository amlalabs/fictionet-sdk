import FictionetLayerTcp
import StorageLaws
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Data.Ring.RingFrontSpec

/-! # The octets a receiver reads in place (`Tcp::readable`)

`Tcp::readable(name)` hands a receiver the ready octets of the connection
`name` names, in place: the two runs of its receive ring. When `name` names no
live connection (no row, another generation, or a CLOSED row) the two runs are
empty. `tcp_readable_spec` says so: for a live row the two runs in order are
the octets the receive ring holds; otherwise they are empty.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv TcpLayerTopDataRing

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {M Bf Rn Rw Ow : Type}

private theorem okInj {α : Type} {x y : α} (h : (Result.ok x : Result α) = Result.ok y) : x = y := by
  have := congrArg Result.match h
  simpa using this

/-- `Tcp::readable`: the two runs are the octets the named live row's receive
ring holds, and empty when the name names no live row. -/
theorem tcp_readable_spec
    (mem : memory.Memory M Bf Rn Rw Ow) (laws : TcpStorageLaws mem)
    (s : Tcp M Bf Rn Rw Ow) (nm : fictionet_interface_streams.tcp.TcpName)
    (hwf : ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
      RingWf (bufLaw laws) row.recv_buffer) :
    ∃ a b, stream.Tcp.readable mem s nm = ok (a, b) ∧
      (mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok none →
        a.val ++ b.val = []) ∧
      ∀ row, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some row) →
        (row.generation = nm.generation → row.incarnation.state ≠ .Closed →
          a.val ++ b.val = ringBytes (bufLaw laws) row.recv_buffer) ∧
        (row.generation ≠ nm.generation ∨ row.incarnation.state = .Closed →
          a.val ++ b.val = []) := by
  obtain ⟨o, _, hrow, _⟩ := laws.rows.1 s.rows nm.row
  have hempty : stream.Tcp.named mem s nm = ok none →
      stream.Tcp.readable mem s nm =
        ok (Array.to_slice (Std.Array.empty U8), Array.to_slice (Std.Array.empty U8)) := by
    intro hn
    unfold stream.Tcp.readable
    rw [hn, bind_ok]
    simp only [lift, bind_ok]
  have hnil : (Array.to_slice (Std.Array.empty U8)).val ++ (Array.to_slice (Std.Array.empty U8)).val
      = ([] : List U8) := rfl
  cases o with
  | none =>
    have hn : stream.Tcp.named mem s nm = ok none := by
      unfold stream.Tcp.named
      rw [hrow, bind_ok]
    refine ⟨_, _, hempty hn, fun _ => hnil, fun row hr => ?_⟩
    rw [hrow] at hr; cases okInj hr
  | some row =>
    have hrow_eq : ∀ r, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows nm.row = ok (some r) →
        r = row := by
      intro r hr; rw [hrow] at hr; exact (Option.some.inj (okInj hr)).symm
    by_cases hlive : row.generation = nm.generation ∧ row.incarnation.state ≠ .Closed
    · have hn : stream.Tcp.named mem s nm = ok (some row) := by
        unfold stream.Tcp.named
        rw [hrow, bind_ok]
        obtain ⟨hg, hcl⟩ := hlive
        cases hst : row.incarnation.state <;> first | exact absurd hst hcl | simp [hst, hg]
      obtain ⟨a, b, hfront, hab⟩ := ring_front_spec (bufLaw laws) row.recv_buffer (hwf row hrow)
      refine ⟨a, b, ?_, ?_, ?_⟩
      · unfold stream.Tcp.readable
        rw [hn, bind_ok]
        exact hfront
      · intro h; rw [hrow] at h; cases okInj h
      · intro r hr
        obtain rfl := hrow_eq r hr
        exact ⟨fun _ _ => hab, fun h => by
          rcases h with h | h
          · exact absurd hlive.1 h
          · exact absurd h hlive.2⟩
    · have hn : stream.Tcp.named mem s nm = ok none := by
        unfold stream.Tcp.named
        rw [hrow, bind_ok]
        by_cases hg : row.generation = nm.generation
        · have hcl : row.incarnation.state = .Closed :=
            Classical.not_not.mp (fun h => hlive ⟨hg, h⟩)
          simp [hcl]
        · cases hst : row.incarnation.state <;> simp [hst, hg]
      refine ⟨_, _, hempty hn, ?_, ?_⟩
      · intro h; rw [hrow] at h; cases okInj h
      intro r hr
      obtain rfl := hrow_eq r hr
      exact ⟨fun hg hcl => absurd ⟨hg, hcl⟩ hlive, fun _ => hnil⟩

end TcpLayerTopDataRecv
