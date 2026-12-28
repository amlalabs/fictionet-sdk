import StackProofs.Top.Glue.PollAnyIpSender4Native

/-! What the header of a send answers and what its wrap does, on `IpNativeEvolvedInv` at any
device MTU from 68, with any static routes and with `any_ip` on or off. A source the host only
takes in counts as its own for the send (`sendHost`, `SenderHop4`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerV6 IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact refusal cause for `Host.header_for = ok (.Never f)` against live
addresses, PMTU caches, and nonempty static routes `r4`/`r6`. -/
def NativeHeaderRefusal
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit) (f : fictionet_interface_datagrams.SendRefusal) : Prop :=
  match rq.destination with
  | .V4 da =>
    let dst32 := core.num.U32.from_be_bytes da
    let refusalFloor := q.paths.floorHeld (sendKey (sendOf rq []))
    (f = .Arguments ∧ ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ dg, Ipv4Built (hostOf c e4 e6 g4 g6) 0 (sendOf rq pay) dg (floorHeld := refusalFloor)) ∨
    (f = .NoRoute ∧ ∃ sa, rq.source = .V4 sa ∧
      SenderHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) s.host.now (core.num.U32.from_be_bytes sa) dst32 rq.tos none) ∨
    (∃ most4 : U32, f = .TooLarge most4 ∧ most4.val < rq.payload.val ∧
      q.pmtu4.limit c.mtu.val dst32.bv = most4.val + 20 ∧
      ∃ sa nh, rq.source = .V4 sa ∧
        SenderHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) s.host.now (core.num.U32.from_be_bytes sa) dst32 rq.tos (some nh))
  | .V6 da =>
    let dst128 := core.num.U128.from_be_bytes da
    (f = .Arguments ∧ ∀ pay : List UInt8, pay.length = rq.payload.val →
      ¬ ∃ fr, Ipv6Built (hostOf c e4 e6 g4 g6) (sendOf rq pay) fr) ∨
    (f = .NoRoute ∧ ConfiguredHop6 c e6 r6 s.host.now dst128 none) ∨
    (∃ most6 : U32, f = .TooLarge most6 ∧ most6.val < rq.payload.val ∧
      ∃ sa nh, rq.source = .V6 sa ∧
        ConfiguredHop6 c e6 r6 s.host.now dst128 (some nh) ∧
        most6.val + 40 = min 65575 (min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
          (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
            ⟨true, wire sa.val, natBytes 16 dst128.val, rq.tos.val⟩)))

/-- State-level `header` / `wrap` / `headerRefusal` / `Later` / `Never`
specification on `IpNativeEvolvedInv` across the entire `68..65535` device MTU
range and arbitrary live static routes `r4`/`r6`. -/
structure IpNativeHeaderPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Host.header_for (ipMem R MB) s.host rq = ok o
  layer_header_eq : (ipLayer R MB).header s rq = ok (o, s)
  now : ∀ hd, o = .Now hd →
    hd.len.val ≤ c.mtu.val ∧ hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧
    hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    hd.requested.tos = rq.tos ∧
    (match rq.destination with
     | .V4 da =>
       ∃ sa nh, rq.source = .V4 sa ∧ hd.len = 20#usize ∧
         hd.requested.next_hop = .V4 (core.num.U32.to_be_bytes nh) ∧
         SenderHop4 c e4 r4 s.host.redirect4_router (redirOf s.host) s.host.now
           (core.num.U32.from_be_bytes sa) (core.num.U32.from_be_bytes da) rq.tos (some nh)
     | .V6 da =>
       ∃ sa nh, rq.source = .V6 sa ∧ hd.len = 40#usize ∧
         hd.requested.next_hop = .V6 (core.num.U128.to_be_bytes nh) ∧
         ConfiguredHop6 c e6 r6 s.host.now (core.num.U128.from_be_bytes da) (some nh)) ∧
    (∀ (now : U64) (out : Slice U8),
      (match rq.destination with
       | .V4 _ => True
       | .V6 _ => r6 ≠ [] → s.host.now.val ≤ Machines.callTime now) →
      out.length = hd.len.val + rq.payload.val →
      ∃ s' out' q',
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        s'.host.now.val = max (Machines.callTime now) s.host.now.val ∧
        s'.host.icmp.count = s.host.icmp.count ∧
        s'.reasm = s.reasm ∧ q'.reasm = q.reasm ∧ q'.owed = q.owed ∧
        (match rq.destination with
         | .V4 _ =>
           ∃ dg, ∃ floorHeld : Bool,
             Ipv4Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) 0 (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld) ∧
             Ipv4Encodes dg (wire out'.val) ∧
             dg.header.totalLength.toNat = out'.length ∧
             SentCounted4 (EndpointsProofs.foldKey c.ipv4_id_key) q'.sent4 ∧
             q'.sent4 = q.sent4 ++ [(s'.host.now.val, (hostOf c e4 e6 g4 g6).mdl, dg)]
         | .V6 da =>
           ∃ sa, rq.source = .V6 sa ∧
             Ipv6Built (sendHost c e4 e6 g4 g6 r4 r6 s.host.now rq) (sendOf rq (wire (out.val.drop 40)))
               ⟨addrOf hd.requested.next_hop, wire out'.val, rq.tos.val⟩ ∧
             out'.length ≤ min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6
               (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6))
                 ⟨true, wire sa.val, natBytes 16 (core.num.U128.from_be_bytes da).val, rq.tos.val⟩) ∧
             Last6Fresh r6 s' ∧
             q'.sent6 = q.sent6 ++ [(source6 (wire out'.val), destination6 (wire out'.val))]) ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (f : fictionet_interface_datagrams.SendRefusal) (selected : Bool),
      ∃ g, Machines.Calls.headerRefusal (ipLayer R MB) s hd.len selected f = ok g ∧
        sendRefusalOf g = sendRefusalOf f)
  later : o = .Later →
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → NativeHeaderRefusal c e4 e6 r4 r6 g4 g6 s q rq f

/-- Exact `Whole.Step` header/wrap/refusal/Later/Never specification on
`IpNativeEvolvedInv` across the full `68..65535` link MTU range when the
request's address family has no active static routes. -/
structure IpNativeHeaderRfcPost
    (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6)
    (g4 : List U32) (g6 : List U128)
    (s : StackDriven.IpState R MB) (q : Whole.State)
    (rq : IpSend U32 Unit)
    (o : layer.Sending (Frame U32) fictionet_interface_datagrams.SendRefusal) : Prop where
  header_eq : Host.header_for (ipMem R MB) s.host rq = ok o
  now : ∀ hd, o = .Now hd →
    hd.len.val ≤ c.mtu.val ∧ hd.least.val = 0 ∧ hd.requested.bytes.val = hd.len.val + rq.payload.val ∧
    (∀ (now : U64) (t : Nat) (out : Slice U8),
      t = max (Machines.callTime now) s.host.now.val →
      out.length = hd.requested.bytes.val →
      ∃ s' out' e q',
        (ipLayer R MB).wrap s now rq out = ok (s', out') ∧
        out'.length = out.length ∧
        out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
        CountedIds4 c (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) q e q' ∧ ¬ e.Reconfig ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.send (sendOf rq (wire (out.val.drop hd.len.val)))] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.frame ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = some t ∧
        s'.host.now.val = t ∧
        q'.reasm = q.reasm ∧ q'.aged = q.aged ∧
        IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s' q') ∧
    (∀ (_t : Nat) (why : fictionet_interface_datagrams.SendRefusal),
      ∃ e, CountedIds4 c (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) q e q ∧ ¬ e.Reconfig ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [.unsent (sendRefusalOf why)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
          [.request (RfcFormIpReading.ipRequestOf rq)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf why)] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e =
          [.request (addrOf hd.requested.next_hop) hd.requested.bytes.val hd.requested.tos.val] ∧
        (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none)
  later : o = .Later →
    let m := ipTakes R MB
    ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max
  never : ∀ f, o = .Never f → ∀ (_t : Nat),
    ∃ e, CountedIds4 c (Whole.Step (hostOf c e4 e6 g4 g6) ipChoices) q e q ∧ ¬ e.Reconfig ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).below e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).above e =
        [.request (RfcFormIpReading.ipRequestOf rq)] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).up e = [.refused (sendRefusalOf f)] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).down e = [] ∧
      (Whole.wholeAnyIds4 (.fixed (hostOf c e4 e6 g4 g6)) ipChoices).time e = none

end StackGlue.Poll
