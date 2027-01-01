import Admission.Run
import Library
import StackProofs.Top.Glue.LowerDrain
import StackProofs.Top.Glue.PollLowerStep
import StackProofs.Top.Driven.IfaceChain
import FictionetStack.Groups.tx_UdpIpStep
import FictionetStack.Groups.tx_Stack_defer_tcp_eth
import FictionetStack.Groups.tx_Stack_prepare_udp_unresolved_eth
import FictionetStack.Groups.tx_UdpEthStep
import FictionetStack.Groups.tx_UdpIpStep_Insts_CoreCloneClone_clone
import FictionetStack.Groups.tx_transport_refusal
import FictionetStack.Groups.tx_UdpEthStep_Insts_CoreCloneClone_clone
import StackProofs.Effect.Tx.PrepareUdpIp
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Effect.Tx.PrepareUdpEth
import FictionetStack.Groups.tx_Stack_prepare_udp_eth
import FictionetStack.Groups.tx_Stack_prepare_tcp_eth
import StackProofs.Top.Glue.PollEgressState

/-! Matching a lower-only drain to its actual ordered joined calls. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open StackDriven.Prepare (chainPrepare ifaceEmit)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

variable {im : IpMemory}
variable {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- A concrete point of the lower drain and its joined counterpart. -/
structure EgressPoint (lm : _root_.Link.Calls.LinkMemory) (im : IpMemory) (D TM UM TE UE B G C O U P Rows Addr : Type) where
  concrete : EgressState lm im D TM UM TE UE B G C O U P Rows Addr
  control : Control
  joined : Joined lm im TM UM B G C O U P Rows Addr

/-- The lower step can send, stop, or be denied by the device. The
scheduler's defensive Retry branch is unreachable from lower_step. -/
theorem lower_step_not_retry (driver : device.Device D) (now : fictionet_core.Time)
    (s next : stackOn! lm im) (dev nextDev : D)
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (.Retry, next, nextDev)) :
    False := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, _, answer⟩ := Library.bind_ok_inv step
  cases plan with
  | none =>
    have impossible := congrArg Prod.fst (Library.ok_inj answer)
    cases impossible
  | some plan =>
    change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver mid now dev plan = _ at answer
    unfold iface.egress.InterfaceOf.lower_send at answer
    obtain ⟨len, _, answer⟩ := Library.bind_ok_inv answer
    obtain ⟨⟨lent, back⟩, _, answer⟩ := Library.bind_ok_inv answer
    cases lent with
    | none =>
      have impossible := congrArg Prod.fst (Library.ok_inj answer)
      cases impossible
    | some buf =>
      obtain ⟨⟨final, bytes⟩, _, answer⟩ := Library.bind_ok_inv answer
      obtain ⟨sent, _, answer⟩ := Library.bind_ok_inv answer
      have impossible := congrArg Prod.fst (Library.ok_inj answer)
      cases impossible

#print axioms lower_step_not_retry
end StackGlue.Poll
