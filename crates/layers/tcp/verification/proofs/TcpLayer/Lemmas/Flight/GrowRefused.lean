import TcpLayer.Effect.Tcp.GrowSent
import TcpLayer.Inv.TopInv.TaggedList

/-! # A memory that refuses a larger table of sent packets

The connection keeps the table it has, and the host stays as it is. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines.Storage
open TcpEffect TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerFlight

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

/-- **A refusal changes nothing**: `Tcp::grow_sent` asks for at most one table, of the size
`more_runs` gives for the row that `chosen` names. When the memory refuses that size, whatever it says to others, or
when nothing is asked, the host stays with every row, and every row's table of sent packets, as it was. -/
theorem grow_sent_refused (laws : TcpStorageLaws mem) {s after : Tcp M Bf Rn Rw Ow} {chosen : Prepared}
    (refuses : ∀ at_ row runs, chosen = .Row at_ →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some row) →
      (do
        let bytes ← ring.Ring.capacity mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst row.send_buffer
        let most ← flight.flight_runs_for bytes
        flight.Flight.more_runs mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst row.flight most) = ok (some runs) →
      ∃ rows, mem.more_sent s.rows runs = ok (none, rows))
    (run : Tcp.grow_sent mem s chosen = ok after) :
    after = { s with rows := after.rows } ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst after.rows s.rows := by
  rcases Tcp.grow_sent_cases mem run with rfl | ⟨at_, named, run⟩
  · exact ⟨rfl, .refl _ _⟩
  rw [Tcp.move_sent_eq] at run
  obtain ⟨_ | row, found, run⟩ := Library.bind_ok_inv run
  · obtain rfl := Library.ok_inj run; exact ⟨rfl, .refl _ _⟩
  obtain ⟨_, bytes, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, most, run⟩ := Library.bind_ok_inv run
  obtain ⟨_ | runs, size, run⟩ := Library.bind_ok_inv run
  · obtain rfl := Library.ok_inj run; exact ⟨rfl, .refl _ _⟩
  obtain ⟨_, refused⟩ := refuses at_ row runs named found (by simp only [bytes, most, size, bind_ok])
  obtain ⟨_, _, asked, same⟩ := laws.more s.rows runs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj (asked.symm.trans refused))
  simp only [refused, bind_ok, uncurry_apply_pair] at run
  obtain rfl := Library.ok_inj run
  exact ⟨rfl, same⟩

end TcpLayerFlight
