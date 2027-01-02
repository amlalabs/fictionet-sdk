import IpLayer.Top.Form.Rfc
import LayerIpAcceptance.Runs.Arrive6

/-! # What the host may do with a packet that arrives

`Whole.Step` lets a host be silent about an IPv6 packet with no reason given. `Arrived` does not. The reasons for silence about an IPv6
packet are those of `LayerIpAcceptance.Runs.Arrive6`, which the test of an IPv6 packet that arrives is judged by.

* An AH or ESP header, whole or malformed, is a Next Header the host does not recognize (RFC 8200 4):
  the packet is not dropped in silence, and it is not a malformed one. `Explained` asks why no message
  is owed, if none is.
* A packet to an interface-local group from another node (RFC 4291 2.7), and one that breaks the
  limits on padding (RFC 8504 5.3) are dropped.
* An Echo Request to a group is answered (RFC 4443 4.2).

No function of the stack is named here. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

/-- The rule's event inside an event of IP's record, if it is one. -/
def wholeEvent : IpNativeRoutedEv → Option Whole.Ev
  | .evolved (.normal ev) | .evolved (.routed ev ..) | .evolved (.taken ev ..) | .evolved (.routedWrap4 ev ..)
  | .evolved (.routedWrap6 ev ..) | .evolved (.configuredReconfig6 ev ..) | .inHost _ ev _ => some ev
  | _ => none

/-- The request that the memory refused, where the event is the loss of a message (`Whole.Lost`). -/
def refusalOf (e : IpNativeRoutedEv) : Option Machines.Storage.Refusal :=
  (wholeEvent e).bind Whole.Ev.refusal

/-- The address an event counts as the host's though the host only takes it in. -/
def takenIn : IpNativeRoutedEv → TakenAddress
  | .evolved (.taken _ _ address ..) | .inHost _ _ address => address
  | _ => {}

/-- The event is about a datagram that crosses no link. -/
def insideOnly : IpNativeRoutedEv → Bool
  | .inHost .. => true
  | _ => false

/-- The host `cfg` as the event sees it: nothing lies between the ends of a datagram that crosses no link (`insideHost`). -/
def seenBy (e : IpNativeRoutedEv) (cfg : HostConfig) : HostConfig := if insideOnly e then insideHost cfg else cfg

/-- The path of the answer to the IPv6 packet `p`. -/
def answerTo6 (p : List UInt8) : PathKey := ⟨true, destination6 p, source6 p, 0⟩

/-- The path of the answer to `p` has a first hop. -/
def Answerable6 (st : IpEvolvedState) (cfg : HostConfig) (p : List UInt8) : Prop :=
  ∃ hop, OrderedFirstHopWithStatic cfg st.routes4 st.routes6 st.q.paths st.q.aged (answerTo6 p) hop

/-- What the event says of the packet that arrived, or of the reassembly that came to its end, holds
of it, and silence has its reason. The clock is that of the last step of the record. -/
def Arrived (c₀ : fictionet_layer_ip.Config) (st : IpEvolvedState) (e : IpNativeRoutedEv) : Prop :=
  let cfg := seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))
  let told := fun p => Told6 cfg st.q (Answerable6 st cfg p)
  match wholeEvent e with
  | some (.recv6 p _ .none) => Silent6 cfg st.q p
  | some (.completeReasm6 k full _ .none) => Silent6 cfg (released st.q k) full
  | some (.completeReasmFrag6 now k p group position field) => told p (.completeReasmFrag6 now k p group position field)
  | some (.icmp6 now p group out act owe) => told p (.icmp6 now p group out act owe)
  | some (.completeReasmIcmp6 now k p group out act owe) => told p (.completeReasmIcmp6 now k p group out act owe)
  | some ev => told [] ev
  | none => True

end StackAccept
