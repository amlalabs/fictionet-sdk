import StackProofs.Top.Glue.PollPublicUdpCheckedBindNative
import UdpLayer.Lemmas.Sim.BindFrame

/-! A checked bind cannot alter the row of an existing send reservation. -/

open Aeneas Aeneas.Std Result fictionet_stack fictionet_layer_udp
open UdpLayerSim

set_option autoImplicit false

namespace StackGlue.Poll

variable {UM UE U P Rows Addr : Type}
variable {udp : sockets.UdpMemory UM UE U P Rows Addr}

private abbrev bindRows (udp : sockets.UdpMemory UM UE U P Rows Addr) :=
  udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst

local notation "RowsOf" => bindRows udp
local notation "Socks" => sockets.udp.UdpSockets UM UE U P Rows Addr

theorem public_udp_checked_bind_keeps_bound_rows
    (rows : RowsOk RowsOf) {before after : Socks} {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError}
    (ran : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    after.entries = before.entries ∧
      after.udp.send_error = before.udp.send_error ∧
      after.udp.send_error_at = before.udp.send_error_at ∧
      ∀ i row, (RowsOf).row before.udp.rows i = ok (some row) → row.port ≠ 0#u16 →
        (RowsOf).row after.udp.rows i = ok (some row) := by
  cases udpSockets_checked_bind_of_run ran with
  | invalidHandle _ _ | missingRow _ _ _ | occupiedRow _ _ _ _ _ =>
      exact ⟨rfl, rfl, rfl, fun _ _ read _ => read⟩
  | checked slot old _ next _ read free layer =>
      have keeps := bind_at_frame rows layer
      refine ⟨rfl, ?_, ?_, fun i row found bound => ?_⟩
      · rw [keeps.fields]
      · rw [keeps.fields]
      · have other : i ≠ slot := by
          intro here
          subst i
          have same := Option.some.inj (Library.ok_inj (found.symm.trans read))
          exact bound (same.symm ▸ free)
        exact (keeps.others i other).trans found

#print axioms public_udp_checked_bind_keeps_bound_rows

end StackGlue.Poll
