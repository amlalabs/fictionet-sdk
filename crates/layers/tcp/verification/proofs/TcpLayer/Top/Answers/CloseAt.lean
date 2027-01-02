import StorageLaws
import TcpLayer.Effect.Stream.CloseAt
import TcpLayer.Lemmas.Close.Spec.AbortAtSpec

/-! # What `close_at` and `abort_at` do at the row of their place

At a CLOSED row there is no connection to close. At any other it is the CLOSE of the host's calls on the name the place
holds (RFC 9293 3.10.4), and `abort_at` is the ABORT (3.10.5). -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open fictionet_interface_streams.tcp (TcpError TcpHostAnswer)

set_option autoImplicit false

namespace TcpLayerAnswers

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s s' : Tcp M Bf Rn Rw Ow} {now : U64}
  {place : Usize} {row : conn.Conn Bf Rn} {said : Option (core.result.Result Unit TcpError)}

private theorem row_lent
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows place = ok (some row)) :
    ∃ back, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut (TcpLayerStepClock.stepped s now).rows place =
      ok (some row, back) := by
  obtain ⟨_, back, seen, lent⟩ := rows.1 s.rows place
  obtain rfl := Library.ok_inj (seen.symm.trans holds)
  exact ⟨back, by rw [TcpLayerStepClock.stepped_eq]; exact lent⟩

theorem close_at_closed_answer
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows place = ok (some row))
    (closed : row.incarnation.state = .Closed) (run : stream.Tcp.close_at mem s now place = ok (said, s')) :
    said = some (.Err .ConnectionDoesNotExist) := by
  obtain ⟨_, lent⟩ := row_lent (now := now) rows holds
  exact (Library.ok_pair_inj (run.symm.trans (TcpEffect.close_at_gone _ _ _ _ lent (.inl closed)))).1

theorem close_at_open
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows place = ok (some row))
    (open_ : row.incarnation.state ≠ .Closed) (run : stream.Tcp.close_at mem s now place = ok (said, s')) :
    Tcp.host_call mem s now (.Close ⟨place, row.generation⟩) = ok (TcpEffect.closeSaid said, s') := by
  obtain ⟨_, lent⟩ := row_lent (now := now) rows holds
  rw [TcpEffect.close_at_seated _ _ _ _ lent fun is => absurd is open_, run, bind_ok, uncurry_apply_pair]

theorem abort_at_open {aborted : Option Bool}
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (holds : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows place = ok (some row))
    (open_ : row.incarnation.state ≠ .Closed) (run : stream.Tcp.abort_at mem s now place = ok (aborted, s')) :
    Tcp.host_call mem s now (.Abort ⟨place, row.generation⟩) = ok (TcpEffect.abortSaid aborted, s') := by
  obtain ⟨_, lent⟩ := row_lent (now := now) rows holds
  rw [TcpEffect.abort_at_seated _ _ _ _ lent fun is => absurd is open_, run, bind_ok, uncurry_apply_pair]

end TcpLayerAnswers
