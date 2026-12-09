import UdpLayer.Step.Driven.SendError
import UdpLayer.Top.CallForm

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpLayerTop
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerDriven

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- **Bridge U1.** From a state related by `udp_meets_rfc`'s relation (`CallRel`), a pull with a
SEND error owed hands it up and leaves no error owed, nothing else changed: the stack's
`drain_udp_pulls` ends after that one pull. -/
theorem udp_pull_send_error_clears {c : Cfg} {facts : Udp.Host.Facts} {n : Usize}
    {s : Udp X M P R AD} {l : List (Udp.Host.Ev Msg)}
    {h : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)} {q : Udp.Host.Run}
    (hrel : CallRel mem c facts n s l h q) (now : U64)
    {f : fictionet_interface_datagrams.SendRefusal} (hse : s.send_error = some f) :
    ∃ s', (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now = ok (.Up (.IpResult (some s.send_error_at) (.Refused f)), s') ∧
      s'.send_error = none ∧ s' = { s with send_error := none } :=
  ⟨_, pull_send_error_clears mem hrel.sim now hse, rfl, rfl⟩

end UdpLayerDriven
