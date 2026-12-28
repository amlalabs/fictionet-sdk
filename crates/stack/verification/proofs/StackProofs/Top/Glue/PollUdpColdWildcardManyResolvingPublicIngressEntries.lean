import StackProofs.Top.Glue.PollEntryFailedV6
import StackProofs.Top.Glue.PollUdpArriveTxFrame
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalShadow
import StackProofs.Top.Glue.PollUdpColdWildcardArrivalNative
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietHead
import StackProofs.Top.Glue.PollUdpColdWildcardPullQuietTracked
import StackProofs.Top.Glue.PollReceiveUpperEffects

/-! # The error native code keeps in a UDP socket's entry

`note_error` is the only write to an entry while a frame is received, a lookup failure is reported or
UDP's reports are pulled. It writes for an ICMP error UDP hands up, and for each refusal of a socket's
datagram UDP hands up. It keeps the last error, and only for a named socket. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- The note the socket layer takes from what UDP hands up for an arrival. -/
def udpArrivalNotes : UdpEffect.TakeArrival → List UdpNote
  | .Up (.Icmp slot _ error) => [(slot, .Icmp error.message)]
  | _ => []

/-- The notes of the arrivals in a UDP history, in order. -/
def udpHistoryNotes (history : List UdpPullHistoryItem) : List UdpNote :=
  history.flatMap fun
    | .up (.record report) => udpArrivalNotes (.Up report)
    | _ => []

theorem udpHistoryNotes_append (first second : List UdpPullHistoryItem) :
    udpHistoryNotes (first ++ second) = udpHistoryNotes first ++ udpHistoryNotes second := List.flatMap_append

theorem udpHistoryNotes_arrival (record : Bl) (result : UdpEffect.TakeArrival) :
    udpHistoryNotes (.below record :: answer result) = udpArrivalNotes result := by
  cases result <;> simp [udpHistoryNotes, answer, udpArrivalNotes]

end StackGlue.Poll
