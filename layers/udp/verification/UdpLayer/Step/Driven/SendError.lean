import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagram_54d542bc0ea547ed
import UdpLayer.Inv.Sim

/-! # Pulling an ordinary owed UDP SEND refusal

Under the UDP simulation, an owed IP SEND refusal is reported to the socket
and cleared by the generated pull. The size-revalidation marker has its own
pull branch.
-/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim
open Machines Machines.Calls

set_option autoImplicit false

namespace UdpLayerDriven

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- The UDP simulation excludes the special size-revalidation marker for an
ordinary owed IP SEND refusal. -/
theorem owed_send_error_ordinary {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n)
    {why : fictionet_interface_datagrams.SendRefusal} (owed : s.send_error = some why) :
    s.send_error_at ≠ UNFIT := by
  rcases hs.config.send_error with empty | ordinary
  · rw [owed] at empty
    cases empty
  · exact ordinary

/-- A pull with a SEND error `f` owed hands it up for its socket and leaves the state with no
error owed, nothing else changed. -/
theorem pull_send_error_clears {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'}
    {n : Usize} (hs : Sim mem c s q ups n) (now : U64) {f : fictionet_interface_datagrams.SendRefusal}
    (hse : s.send_error = some f) :
    (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        mem).pull s now =
      ok (.Up (.IpResult (some s.send_error_at) (.Refused f)), { s with send_error := none }) := by
  have hU := owed_send_error_ordinary mem hs hse
  simp [Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull,
    hse, hU]

end UdpLayerDriven

#print axioms UdpLayerDriven.pull_send_error_clears
