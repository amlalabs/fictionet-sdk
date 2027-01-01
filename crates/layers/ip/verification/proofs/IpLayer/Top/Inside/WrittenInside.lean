import IpLayer.Top.Inside.Native4
import IpLayer.Top.Inside.OnlyErrors
import IpLayer.Top.Settings.TakenFrom

/-! # What IP wrote for the host itself -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {st : IpEvolvedState} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {rq : IpSend U32 Unit} {now : U64}

/-- A whole datagram of the transport that asked for `request`, with nothing between the IP header and its own. -/
def PlainFor (request : IpSend U32 Unit) (bytes : List UInt8) : Prop :=
  (Simple4 bytes ∧ v4Protocol bytes = request.protocol.val ∧ source4 bytes = addrOf request.source ∧
      destination4 bytes = addrOf request.destination) ∨
    Simple6 bytes request.protocol.val ∧ source6 bytes = addrOf request.source ∧ destination6 bytes = addrOf request.destination

theorem PlainFor.udp {bytes : List UInt8} (plain : PlainFor rq bytes) (udp : rq.protocol.val = 17) : PlainUdp bytes :=
  plain.imp (fun is => ⟨is.1, is.2.1.trans udp⟩) fun is => udp ▸ is.1

/-- `ev` sends the datagram of `payload` that `request` asks for, whole, as the octets `packet`. -/
def SendsWhole (now : Nat) (request : IpSend U32 Unit) (payload packet : List UInt8) (ev : Whole.Ev) : Prop :=
  let frame : StackBoundary.Frame := ⟨addrOf request.destination, packet, request.tos.val⟩
  (∃ dg, ev = .send4 now 0 (sendOf request payload) (.sent frame.nextHop [dg]) [frame] .sent) ∨
    ev = .send6 now (sendOf request payload) [frame] .sent

/-- IP wrote the datagram that `request` asks for at `now` into `out`, after a header of `header` octets, for the host itself,
and the rules send it by `ev`. -/
structure WrittenInside {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (c₀ : Config) (h : Hosted) (st : IpEvolvedState) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (request : IpSend U32 Unit)
    (now : U64) (header : Nat) (out : Slice U8) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (out' : Slice U8) (ev : Whole.Ev)
    (q : Whole.State) : Prop where
  run : Host.wrap_inside mem s.host now request out = ok (host, out')
  length : out'.length = out.length
  payload : out'.val.drop header = out.val.drop header
  clock : host.now = s.host.now
  redirect : redirOf host = redirOf s.host
  event : SendsWhole s.host.now.val request (wire (out.val.drop header)) (wire out'.val) ev
  plain : PlainFor request (wire out'.val)
  step : IpNativeRoutedStep c₀ st (.inHost s.host.now.val ev (st.takenFrom c₀ s.host.now request)) { st with q }
  ids : RoutedIds c₀ st (hostIds s.host) (.inHost s.host.now.val ev (st.takenFrom c₀ s.host.now request))
    { st with q } (hostIds host)
  left : RoutedAt mem c₀ h { s with host } { st with q }
  kept : q = { st.q with sent4 := q.sent4, sent6 := q.sent6 }

end IpLayerTop
