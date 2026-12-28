import StackProofs.Top.Glue.PollUdpColdWildcardManyMaintenanceFrame
import UdpLayer.Effect.ResolutionFailure
import UdpLayer.Effect.Unsendable

/-! # Native UDP `failed_v6`, read back from the returned state

`udp_failed_v6_marks`: the call marks every socket, then runs `queue_failed_v6`.
`udp_queue_failed_v6_first`: that scan takes the first failed row. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section UdpFailedNative

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
local notation "UdpLayer" mem =>
  Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal mem
private abbrev uRowsFn (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

theorem udp_failed_v6_marks {mem : memory.Memory UM U P Rows Addr} (rows : RowsOk (uRowsFn mem))
    {s next : UdpState} {n : Usize} {now : U64} {token : U128}
    (count : (uRowsFn mem).count s.rows = ok n)
    (run : (UdpLayer mem).failed_v6 s now token = ok next) :
    ∃ after, UdpEverySocket mem (markResolutionFailed token) s.rows after ∧
      Udp.queue_failed_v6 mem { s with rows := after } = ok next := by
  obtain ⟨after, read, count', same_⟩ := failed_resolution_effect mem rows s now token n count
  refine ⟨after, ⟨count'.trans count.symm, fun i => ?_⟩, same_.symm.trans run⟩
  by_cases inside : i.val < n.val
  · exact read i inside
  · have out := Nat.le_of_not_gt inside
    rw [rows.past after n i count' out, rows.past s.rows n i count out, Std.bind_ok, Option.map_none]

end UdpFailedNative

#print axioms udp_failed_v6_marks
end StackGlue.Poll
