import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNoSendNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressState
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressNative
import StackProofs.Top.Glue.PollUdpColdWildcardManyArriveBody
import StackProofs.Top.Glue.PollUdpColdWildcardManyEgressUnsentNative
import UdpLayer.Effect.ResolutionWaiting

/-! # A chosen row that waits for an IPv6 lookup

Native `waiting_for_v6` and then `deferred` leave the state `deferred` alone
leaves, but for the lookup state of the chosen row. If the first entry of that
row is a cold wildcard, neither `ColdWildcardManyRel` nor
`ColdWildcardManyOwingState` holds of the result, whatever is tracked: both ask a
wildcard at the front of its row to wait for nothing, and an ordinary packet to
have a source. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section ColdWildcardManyNoSendWait

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr
private abbrev uRowsNw (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- Native `deferred` returns on any table with `n` rows. -/
theorem udp_deferred_returns {mem : memory.Memory UM U P Rows Addr}
    (laws : RowsOk (uRowsNw mem)) {n : Usize} {s : UdpState} {now : U64}
    (count : (uRowsNw mem).count s.rows = ok n) :
    ∃ s', udpDeferred mem s now = ok s' := by
  unfold udpDeferred Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
    Udp.deferred_chosen
  obtain ⟨o, back, _, hMut⟩ := laws.law.agree s.rows s.chosen
  simp only [count, Std.bind_ok, hMut]
  split
  · cases o <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

end ColdWildcardManyNoSendWait

#print axioms udp_deferred_returns
end StackGlue.Poll
