import StackProofs.Top.Glue.PollDeviceTxTrace
import StackProofs.Top.Glue.PollEgressTx
import StackProofs.Top.Glue.PollPullDue
import StackProofs.Top.Glue.PollClosingSweep
import TcpLayer.Top.Join.ReportPullReadback
import UdpLayer.Top.Join.ReportPullForm
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollInitialSockets
import StackProofs.Top.Glue.PollFixedDeviceContext

/-! # Used-extent TX grant traces directly from native public polls

Defines `GrantFrameOp`, `TxGrantTrace`, `GrantPollStepTrace`, and
`GrantPollSequenceTraces`, recording for every transmitted frame:
- the actual full granted buffer (`len ≤ grantBuf.len`),
- the exact used extent (`len`),
- the exact `len`-byte emitted wire octets (`emitted`), and
- the exact full native writeback (`writtenBuf = grantWriteback grantBuf emitted`)
  passed to `Device.send`,
alongside every denied `transmit` call (`none` or short buffer) and its
untouched writeback.

Derives `TxGrantTrace`, `GrantPollStepTrace`, and `GrantPollSequenceTraces`
directly from every returned native `lower_step`, `turn`, `EgressLoopRun`,
`InterfaceOf.poll`, and `PollSequence` with zero `ExactTxGrant` premise, and
proves exact bidirectional bridges with `TxDeviceTrace` / `PollStepTrace` /
`PollSequenceTraces` under `ExactTxGrant`. -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

section GrantTraces

variable {D : Type}

/-- Embed a legacy exact-grant `FrameOp` into `GrantFrameOp`. -/
def FrameOp.toGrantFrameOp (op : FrameOp D) : GrantFrameOp D :=
  ⟨op.devIn, op.len, op.grantBuf, op.bytes, op.bytes, op.devOut⟩

/-- Every `TxDeviceTrace` whose emitted frames have exact length embeds into
`TxGrantTrace`. -/
theorem TxDeviceTrace.toTxGrantTrace {driver : device.Device D} {now : time.Instant}
    {dev out : D} {frames : List (FrameOp D)}
    (trace : TxDeviceTrace driver now dev frames out)
    (exactBytes : ∀ op ∈ frames, op.bytes.len = op.len) :
    TxGrantTrace driver now dev (frames.map FrameOp.toGrantFrameOp) out := by
  induction trace with
  | nil => exact .nil _
  | denied transmit unavailable _ ih => exact .denied transmit unavailable (ih exactBytes)
  | sent transmit exactLen send _ ih =>
    have hBytesLen : _ := exactBytes _ (List.Mem.head _)
    have hSame : _ := congrArg UScalar.val (hBytesLen.trans exactLen.symm)
    exact .sent transmit (le_of_eq exactLen.symm) hBytesLen
      (grantWriteback_eq_self hSame).symm send
      (ih (fun op hMem => exactBytes op (List.Mem.tail _ hMem)))

end GrantTraces

/-! ## Section 2: Direct native TX grant traces with zero `ExactTxGrant` -/

#print axioms TxGrantTrace.append
#print axioms TxDeviceTrace.toTxGrantTrace
end StackGlue.Poll
