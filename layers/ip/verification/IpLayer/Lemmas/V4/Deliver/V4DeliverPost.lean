import IpLayer.Lemmas.FrontFitting
import IpLayer.Lemmas.V4.Base.Quoted

/-! # IP layer proofs: V4 Deliver result

This file: `V4DeliverSettled`, `V4DeliverPost`, what `v4_deliver_spec` states. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV4

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- The owed frames `v4.deliver` settles first (`ds`, each an `outTooBig` at `t`, leaving the
state `q0`), the host `h1` after it, and what the delivery of the datagram `p` then does. -/
structure V4DeliverSettled
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb)
    (ds : List StackBoundary.Frame) (q0 : Whole.State) : Prop where
  runs : Machines.Rfc.Runs (· = q) (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices)
        (ds.map (Whole.Ev.outTooBig t)) q0
  q0_eq : q0 = { q with owed := q0.owed }
  now_ticked : ds ≠ [] → h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val
  host : ∃ h1 : Host M A4 A6 R4 R6 Sl Re Ms Mb,
      IpInv mem c e4 e6 g4 g6 { s with host := h1 } q0 ∧ h1.limit.last = s.host.limit.last ∧
      (ds = [] → h1 = s.host) ∧ (ds ≠ [] → h1.now.val = max (min now.val (U64.max - 1)) s.host.now.val)
  outcome : (∃ e q',
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q0 e q' ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below e = [.input (.ipv4 (wire p.val) (castOf link))] ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above e = [] ∧
      (match a with
       | .Done => (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = []
       | .Up u => ∃ u', (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up e = [u'] ∧ ReadUp4 u u' ∧
           (∀ pr d, u = .Upward (.Transport pr d) → 0 < d.packet.length ∧ byteAt (wire d.packet.val) 0 / 16 = 4)
       | _ => False) ∧
      (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down e = [] ∧
      (((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = none ∧ h'.now = s.host.now) ∨
       ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time e = some t ∧
         h'.now.val = max (min now.val (U64.max - 1)) s.host.now.val)) ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' } q' ∧
      h'.limit.last = s.host.limit.last ∧
      q'.sent4 = q.sent4 ∧
      q'.errors6 = q.errors6) ∨
   (a = .Done ∧ h'.limit.last = s.host.limit.last ∧ v4Protocol (wire p.val) = 1 ∧
     q.owed.dropWhile (IpLayerFrontFitting.outgrown (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths) ≠ [] ∧
     IpInv mem c e4 e6 g4 g6 { s with host := h' } q0 ∧
     (ds = [] → h' = s.host))

/-- What `v4.deliver` does with a whole IPv4 datagram `p`: its run to the arrival `a` and host
`h'`, never a refusal or a hold, and the settled frames and outcome. -/
structure V4DeliverPost
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb) (q : Whole.State)
    (now : U64) (t : Nat) (link : fictionet_interface_packets.LinkCast) (p : Slice U8)
    (h : fictionet_proto_ip.ipv4.Header) (cast : v4.Cast4)
    (a : fictionet_core.layer.Arrival
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      fictionet_interface_packets.Taken)
    (h' : Host M A4 A6 R4 R6 Sl Re Ms Mb) : Prop where
  run : v4.deliver mem s.host now h { cast := cast, link := link } p = ok (a, h')
  not_refused : match (generalizing := false) a with | .Refused _ | .Held => False | _ => True
  settle : ∃ (ds : List StackBoundary.Frame) (q0 : Whole.State),
    V4DeliverSettled mem c e4 e6 g4 g6 s q now t link p a h' ds q0

end IpLayerV4
