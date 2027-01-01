import IpLayer.Top.Form.Rfc
import RfcFormIpReading
import RfcRefines

/-! # What IP's log says of a packet that stayed inside the host -/

open Aeneas Aeneas.Std Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- Among `events` IP sent the host itself `packet` at the time `clock`, for the unit of `request` with these octets: one
datagram, whole. Toward IPv6 the request has no options. -/
def WentInside (events : List IpLayerTop.IpNativeRoutedEv) (clock : U64)
    (request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) (octets packet : List U8) : Prop :=
  ∃ hop ev taken, .inHost (callTime clock) ev taken ∈ events ∧
    let frame : StackBoundary.Frame := ⟨hop, RfcFormIpReading.ipWire packet, request.tos.val⟩
    let send := RfcFormIpReading.ipSendOf request (RfcFormIpReading.ipWire octets)
    ((∃ datagram, ev = .send4 (callTime clock) 0 send (.sent hop [datagram]) [frame] .sent) ∨
      request.options.len = 0#u8 ∧ ev = .send6 (callTime clock) send [frame] .sent)

theorem WentInside.mono {events more : List IpLayerTop.IpNativeRoutedEv} {clock : U64}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} {octets packet : List U8}
    (went : WentInside events clock request octets packet) (within : events ⊆ more) :
    WentInside more clock request octets packet := by
  obtain ⟨hop, ev, taken, among, is⟩ := went
  exact ⟨hop, ev, taken, within among, is⟩

end StackGlue.Poll
