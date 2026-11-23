import UdpLayerSim

/-! # The UDP layer in the call form

The top theorem of `layers/udp` (`udp_meets_rfc`): the translated UDP layer
(`FictionetLayerUdp`) meets `rfc/udp` (`Udp.Host.form`) in the call form
(`Machines.Calls.MeetsRfc`), from any valid empty initial state `s₀`, for
every lawful storage instance (`AsRef`/`AsMut`, `Rows`).

* `pads_nothing`: UDP's header answers no least length beyond its own, in
  every state (`Calls.PadsNothing`), which the joins need of every layer
  above the link. UDP takes no unit from above through the trait (its
  request is core's `NoUnit`, which has no value), so it never answers a
  header at all.
* `udp_meets_rfc`: `Machines.Calls.MeetsRfc` against `Udp.Host.form` with
  bound `65535`, stated solely over `rfc/udp`, `core/verification` (including
  `rfc-form`), the generated translations, Aeneas's library, and Lean core
  (via scoped notations that leave no package-local constant behind).

Honest named gaps in `Api.admits` and the reading:
* Outbound IP options (`SendRequest.options`): `IpSend<u32, ()>` carries no
  options, so `Api.admits` requires `req.options.length = 0`.
* `Query::Advise` (`ADVISE_DELIVPROB`, RFC 1122 3.4 / 4.1.4): not wired down
  to IP, so `Api.admits` excludes `Query.Advise`.
* Configured resources (`Api.admits`): `Bind` needs a free socket row,
  `Receive` needs an output buffer at least as long as the oldest queued
  entry on that socket, and `Send` needs some socket's send queue to have
  room. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpLayerSim UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerTop

/-- UDP pads nothing behind it: no request reaches its `header`. -/
theorem pads_nothing {X M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P)) (Pr : Udp X M P R → Prop) :
    PadsNothing
      (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
        ⟨refM, mutM, refP, mutP, rowsI⟩) Pr :=
  fun _ rq _ _ _ => nomatch rq

#print axioms pads_nothing

/-! ## Statement notations

Every map between the layer's translated items and `rfc/udp`'s is written
through these scoped notations so the expanded type of `udp_meets_rfc` names
no constant from `layers/udp/verification/`. -/

set_option quotPrecheck false in
scoped notation:max "addrOctsN " a:max =>
  (match (generalizing := false) a with
    | fictionet_core.addresses.Address.V4 x => octs x.val
    | fictionet_core.addresses.Address.V6 x => octs x.val : List UInt8)

set_option quotPrecheck false in
scoped notation:max "toAddrN " a:max =>
  (match (generalizing := false) a with
    | fictionet_core.addresses.Address.V4 x => Udp.Host.Address.v4 (octs x.val) (by simp)
    | fictionet_core.addresses.Address.V6 x => Udp.Host.Address.v6 (octs x.val) (by simp) :
    Udp.Host.Address)

set_option quotPrecheck false in
scoped notation:max "remN " r:max =>
  (Option.map (fun x : fictionet_core.addresses.Address × U16 => (toAddrN x.1, x.2.val)) r)

set_option quotPrecheck false in
scoped notation:max "portRecN " p:max =>
  ({ address := Option.map (fun a => toAddrN a) (fictionet_interface_datagrams_with_ports.ReceivePort.address p),
     port := (fictionet_interface_datagrams_with_ports.ReceivePort.port p).val,
     remote := remN (fictionet_interface_datagrams_with_ports.ReceivePort.remote p) } :
    Udp.Host.ReceivePort)

set_option quotPrecheck false in
scoped notation:max "nullPortN" =>
  ({ address := none, port := 0, remote := none } : Udp.Host.ReceivePort)

set_option quotPrecheck false in
scoped notation:max "handlePortN " ups:max hd:max =>
  (List.foldl (fun (acc : Udp.Host.ReceivePort)
      (t : Told (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
          fictionet_interface_datagrams.IcmpMessage)
        (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
          fictionet_interface_datagrams.IcmpMessage) × Slice U8)
        fictionet_interface_datagrams.SendRefusal) =>
    match t with
    | .answer (some (.Bound (.Bound p) (some h')), _) => if h' = hd then portRecN p else acc
    | .answer (some (.Closed h'), _) => if h' = hd then nullPortN else acc
    | _ => acc) nullPortN ups)

set_option quotPrecheck false in
scoped notation:max "ipPairN " s:max d:max =>
  (match (generalizing := false) s, d with
    | fictionet_core.addresses.Address.V4 x, fictionet_core.addresses.Address.V4 y =>
        Udp.IpAddrs.v4 (octs x.val) (octs y.val) (by simp) (by simp)
    | fictionet_core.addresses.Address.V6 x, fictionet_core.addresses.Address.V6 y =>
        Udp.IpAddrs.v6 (octs x.val) (octs y.val) (by simp) (by simp)
    | _, _ => Udp.IpAddrs.v4 [0, 0, 0, 0] [0, 0, 0, 0] rfl rfl)

set_option quotPrecheck false in
scoped notation:max "arrivalN " dg:max =>
  (let v6 : Bool := decide (((fictionet_interface_datagrams.Datagram.packet dg).val.headD 0#u8).val / 16 = 6)
   let src : Udp.Bytes :=
     if v6 then
       if 24 ≤ (fictionet_interface_datagrams.Datagram.packet dg).length then
         octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop 8).take 16)
       else List.replicate 16 0
     else
       if 16 ≤ (fictionet_interface_datagrams.Datagram.packet dg).length then
         octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop 12).take 4)
       else List.replicate 4 0
   let dst : Udp.Bytes :=
     if v6 then
       if 40 ≤ (fictionet_interface_datagrams.Datagram.packet dg).length then
         octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop 24).take 16)
       else List.replicate 16 0
     else
       if 20 ≤ (fictionet_interface_datagrams.Datagram.packet dg).length then
         octs (((fictionet_interface_datagrams.Datagram.packet dg).val.drop 16).take 4)
       else List.replicate 4 0
   let isGrp4 : Bool :=
     fictionet_interface_datagrams.Datagram.directed_broadcast dg ||
       decide (dst = [255, 255, 255, 255]) ||
       (decide (224 ≤ (dst.headD 0).toNat) && decide ((dst.headD 0).toNat < 240))
   let sd : Option Udp.Bytes :=
     if v6 then some dst
     else if isGrp4 then
       match fictionet_interface_datagrams.Datagram.specific dg with
       | .Destination => some dst
       | .Own4 a => some (octs a.val)
       | .Unknown => none
     else some dst
   let bytes : Udp.Bytes :=
     if (fictionet_interface_datagrams.Datagram.start dg).val ≤
          (fictionet_interface_datagrams.Datagram.end dg).val ∧
        (fictionet_interface_datagrams.Datagram.end dg).val ≤
          (fictionet_interface_datagrams.Datagram.packet dg).length then
       octs ((fictionet_interface_datagrams.Datagram.packet dg).val.slice
         (fictionet_interface_datagrams.Datagram.start dg).val
         (fictionet_interface_datagrams.Datagram.end dg).val)
     else []
   ({ source := src
      destination := dst
      specificDestination := sd
      bytes := bytes
      options := optionsOf dg
      tos := 0
      replyAllowed := fictionet_interface_datagrams.Datagram.reply_allowed dg
      directedBroadcast := fictionet_interface_datagrams.Datagram.directed_broadcast dg
      interfaceAddresses := match sd with | some s => [s] | none => []
      link := match fictionet_interface_datagrams.Datagram.link dg with
        | .Unicast => .unicast
        | .Multicast => .multicast
        | .Broadcast => .broadcast
      sourceDirectedBroadcast := fictionet_interface_datagrams.Datagram.source_directed_broadcast dg
      fromOutside := fictionet_interface_datagrams.Datagram.from_outside dg
      sourceAnycast := fictionet_interface_datagrams.Datagram.source_anycast dg } : Udp.Host.Arrival))

set_option quotPrecheck false in
scoped notation:max "icmpN " e:max =>
  ({ control :=
      { ipv6 := match (fictionet_interface_datagrams.Control.source
            (fictionet_interface_datagrams.TransportError.control e)) with
          | .V4 _ => false | .V6 _ => true
        source := addrOctsN (fictionet_interface_datagrams.Control.source
          (fictionet_interface_datagrams.TransportError.control e))
        destination := addrOctsN (fictionet_interface_datagrams.Control.destination
          (fictionet_interface_datagrams.TransportError.control e))
        hopLimit := (fictionet_interface_datagrams.Control.hop_limit
          (fictionet_interface_datagrams.TransportError.control e)).val
        fragmentHeader := fictionet_interface_datagrams.Control.fragment_header
          (fictionet_interface_datagrams.TransportError.control e)
        header := octs (fictionet_interface_datagrams.Control.header
          (fictionet_interface_datagrams.TransportError.control e)).val
        specDest := Option.map (fun a => addrOctsN a)
          (fictionet_interface_datagrams.Control.spec_dest
            (fictionet_interface_datagrams.TransportError.control e))
        bytes := octs (fictionet_interface_datagrams.Control.bytes
          (fictionet_interface_datagrams.TransportError.control e)).val }
     protocol := (fictionet_interface_datagrams.TransportError.protocol e).val
     originalHeader := octs (fictionet_interface_datagrams.TransportError.original_header e).val
     quoted := octs (fictionet_interface_datagrams.TransportError.quoted e).val
     message := fictionet_interface_datagrams.TransportError.message e } :
    Udp.Host.IcmpError fictionet_interface_datagrams.IcmpMessage)

set_option quotPrecheck false in
scoped notation:max "erroredN " e:max =>
  (let hdrAt : Nat := if fictionet_interface_datagrams.Errored.start e = 0#u32 then 8 else 0
   let v6 : Bool := decide (((fictionet_interface_datagrams.Errored.packet e).val.getD hdrAt 0#u8).val / 16 = 6)
   let src : Udp.Bytes :=
     if v6 then
       if hdrAt + 24 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octs (((fictionet_interface_datagrams.Errored.packet e).val.drop (hdrAt + 8)).take 16)
       else List.replicate 16 0
     else
       if hdrAt + 16 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octs (((fictionet_interface_datagrams.Errored.packet e).val.drop (hdrAt + 12)).take 4)
       else List.replicate 4 0
   let dst : Udp.Bytes :=
     if fictionet_interface_datagrams.Errored.start e = 0#u32 then src
     else if v6 then
       if 40 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octs (((fictionet_interface_datagrams.Errored.packet e).val.drop 24).take 16)
       else List.replicate 16 0
     else
       if 20 ≤ (fictionet_interface_datagrams.Errored.packet e).length then
         octs (((fictionet_interface_datagrams.Errored.packet e).val.drop 16).take 4)
       else List.replicate 4 0
   let sd : Option Udp.Bytes :=
     match fictionet_interface_datagrams.Errored.specific e with
     | .Destination => some dst
     | .Own4 a => some (octs a.val)
     | .Unknown => none
   let hdr : Udp.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val ≤
         (fictionet_interface_datagrams.Errored.packet e).length then
       octs ((fictionet_interface_datagrams.Errored.packet e).val.slice 0
         (fictionet_interface_datagrams.Errored.start e).val)
     else []
   let bytes : Udp.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val ≤
          (fictionet_interface_datagrams.Errored.end e).val ∧
        (fictionet_interface_datagrams.Errored.end e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octs ((fictionet_interface_datagrams.Errored.packet e).val.slice
         (fictionet_interface_datagrams.Errored.start e).val
         (fictionet_interface_datagrams.Errored.end e).val)
     else []
   let orig : Udp.Bytes :=
     if (fictionet_interface_datagrams.Errored.start e).val + 8 ≤
          (fictionet_interface_datagrams.Errored.upper e).val ∧
        (fictionet_interface_datagrams.Errored.upper e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octs ((fictionet_interface_datagrams.Errored.packet e).val.slice
         ((fictionet_interface_datagrams.Errored.start e).val + 8)
         (fictionet_interface_datagrams.Errored.upper e).val)
     else []
   let quoted : Udp.Bytes :=
     if (fictionet_interface_datagrams.Errored.upper e).val ≤
          (fictionet_interface_datagrams.Errored.end e).val ∧
        (fictionet_interface_datagrams.Errored.end e).val ≤
          (fictionet_interface_datagrams.Errored.packet e).length then
       octs ((fictionet_interface_datagrams.Errored.packet e).val.slice
         (fictionet_interface_datagrams.Errored.upper e).val
         (fictionet_interface_datagrams.Errored.end e).val)
     else []
   let msg : fictionet_interface_datagrams.IcmpMessage :=
     { kind := (fictionet_interface_datagrams.Errored.packet e).val.getD
         (fictionet_interface_datagrams.Errored.start e).val 0#u8
       code := (fictionet_interface_datagrams.Errored.packet e).val.getD
         ((fictionet_interface_datagrams.Errored.start e).val + 1) 0#u8
       rest := Std.Array.make 4#usize [
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 4) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 5) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 6) 0#u8,
         (fictionet_interface_datagrams.Errored.packet e).val.getD
           ((fictionet_interface_datagrams.Errored.start e).val + 7) 0#u8 ] }
   ({ control :=
        { ipv6 := v6
          source := src
          destination := dst
          hopLimit := (fictionet_interface_datagrams.Errored.hop_limit e).val
          fragmentHeader := fictionet_interface_datagrams.Errored.fragment_header e
          header := hdr
          specDest := sd
          bytes := bytes }
      protocol := (fictionet_interface_datagrams.Errored.protocol e).val
      originalHeader := orig
      quoted := quoted
      message := msg } : Udp.Host.IcmpError fictionet_interface_datagrams.IcmpMessage))

set_option quotPrecheck false in
scoped notation:max "pathNoticeN " pn:max =>
  ({ source := toAddrN (fictionet_interface_datagrams.PathNotice.source pn)
     destination := toAddrN (fictionet_interface_datagrams.PathNotice.destination pn)
     tos := (fictionet_interface_datagrams.PathNotice.tos pn).val
     mtu := (fictionet_interface_datagrams.PathNotice.mtu pn).val } : Udp.Host.PathNotice)

set_option quotPrecheck false in
scoped notation:max "hostAddrsN " s0:max =>
  ((if (Udp.source4 s0) = 0#u32 then []
    else [toAddrN (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes (Udp.source4 s0)))]) ++
   (if (Udp.source6 s0) = 0#u128 then []
    else [toAddrN (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes (Udp.source6 s0)))]))

set_option quotPrecheck false in
scoped notation:max "udpFactsN " s0:max cap:max ef:max draw:max =>
  ({ settings := { receiveBuffer := some cap }
     hostAddresses := hostAddrsN s0
     sendTunnelPorts := Udp.noTunnelPorts
     localFragmentation := false
     pathScope := .perFamilyMin
     sendFacts := fun _ req =>
       { hostAddresses := hostAddrsN s0
         initialization := false
         thisNetworkSource := fun _ => false
         ownsSourcePort := true
         chosenSource :=
           if req.destination.isV4 then
             if (Udp.source4 s0) = 0#u32 then none
             else some (toAddrN (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes (Udp.source4 s0))))
           else
             if (Udp.source6 s0) = 0#u128 then none
             else some (toAddrN (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes (Udp.source6 s0))))
         mmsS := if req.destination.isV4 then (Udp.size4_max s0).val else (Udp.size6_max s0).val
         localFragmentation := false
         pathScope := .perFamilyMin }
     host :=
       { addresses := hostAddrsN s0
         services :=
           { getSrcAddr := fun remote _ =>
               if remote.isV4 then
                 if (Udp.source4 s0) = 0#u32 then none
                 else some (toAddrN (fictionet_core.addresses.Address.V4 (core.num.U32.to_be_bytes (Udp.source4 s0))))
               else
                 if (Udp.source6 s0) = 0#u128 then none
                 else some (toAddrN (fictionet_core.addresses.Address.V6 (core.num.U128.to_be_bytes (Udp.source6 s0))))
             getMaxSizes := fun _ remote _ =>
               if remote.isV4 then (65515, (Udp.size4_max s0).val)
               else (65535, (Udp.size6_max s0).val)
             pathScope := .perFamilyMin } }
     ephemeral := ef
     ephemeralDraw := draw } : Udp.Host.Facts)

set_option quotPrecheck false in
scoped notation:max "ipRefusalN " f:max =>
  (match (generalizing := false) f with
    | fictionet_interface_datagrams.SendRefusal.Arguments => StackBoundary.SendRefusal.arguments
    | fictionet_interface_datagrams.SendRefusal.NoRoute => StackBoundary.SendRefusal.noRoute
    | fictionet_interface_datagrams.SendRefusal.TooLarge => StackBoundary.SendRefusal.tooLarge
    | fictionet_interface_datagrams.SendRefusal.LocalNetwork => StackBoundary.SendRefusal.localNetwork)

set_option quotPrecheck false in
scoped notation:max "udpRefusalN " r:max =>
  (match (generalizing := false) r with
    | fictionet_interface_datagrams_with_ports.SendRefusal.DoesNotFit => Udp.Host.SendRefusal.doesNotFit
    | fictionet_interface_datagrams_with_ports.SendRefusal.SourceNotLocal => Udp.Host.SendRefusal.sourceNotLocal
    | fictionet_interface_datagrams_with_ports.SendRefusal.NoSourceAddress => Udp.Host.SendRefusal.noSourceAddress
    | fictionet_interface_datagrams_with_ports.SendRefusal.FamilyMismatch => Udp.Host.SendRefusal.familyMismatch
    | fictionet_interface_datagrams_with_ports.SendRefusal.PortNotSenders => Udp.Host.SendRefusal.portNotSenders)

set_option quotPrecheck false in
scoped notation:max "udpApiN " refM:max mutM:max refP:max mutP:max rowsI:max =>
  ({ call := fun s now qy => do
       let (x, s', out') ← Udp.call ⟨refM, mutM, refP, mutP, rowsI⟩ s now qy.1 qy.2
       ok ((x, out'), s')
     admits := fun s qy =>
       match qy.1 with
       | .Bind _ => ∃ n i sock, fictionet_core.layer.Rows.count rowsI s.rows = ok n ∧
           i.val < n.val ∧ fictionet_core.layer.Rows.row rowsI s.rows i = ok (some sock) ∧
           sock.port = 0#u16
       | .Close _ => True
       | .Receive hd => ∀ sock m,
           fictionet_core.layer.Rows.row rowsI s.rows hd = ok (some sock) →
           Queue.front refM mutM refP mutP sock.rx = ok (some m) → m.len.val ≤ qy.2.length
       | .Send req => req.options.length = 0 ∧
           ∃ n i sock at0, fictionet_core.layer.Rows.count rowsI s.rows = ok n ∧
             i.val < n.val ∧ fictionet_core.layer.Rows.row rowsI s.rows i = ok (some sock) ∧
             Queue.place refM mutM refP mutP sock.tx (Slice.len req.data) = ok (some at0)
       | .Query q => ∀ p l r t, q ≠ .Advise p l r t } :
    Api (Udp _ _ _ _)
      (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8)
      (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
        fictionet_interface_datagrams.IcmpMessage) × Slice U8))

set_option quotPrecheck false in
scoped notation:max "udpReadingN" =>
  ({ below := fun _ b =>
       match b with
       | .never f => Udp.Host.FromIp.sendError (ipRefusalN f)
       | .record (.Upward (.Transport _ dg)) => .arrival (arrivalN dg)
       | .record (.Upward (.Error _ e)) => .icmp (erroredN e)
       | .record (.PathMtu _ pn) => .pathMtu (pathNoticeN pn)
       | .record (.ProbeDue _ pn) => .probeDue (pathNoticeN pn)
     above := fun ups w =>
       match w with
       | .call (.Bind r, _) =>
           Udp.Host.Call.bind ⟨Option.map (fun a => toAddrN a) r.address, r.port.val, remN r.remote⟩
       | .call (.Close hd, _) => .close (handlePortN ups hd)
       | .call (.Send r, _) =>
           .send
             { srcPort := r.src_port.val
               source := Option.map (fun a => toAddrN a) r.source
               destination := toAddrN r.destination
               dstPort := r.dst_port.val
               data := octs r.data.val
               options := octs r.options.val
               ttl := Option.map (fun t : U8 => (⟨t.bv⟩ : UInt8)) r.ttl
               tos := Option.map (fun t : U8 => (⟨t.bv⟩ : UInt8)) r.tos
               dontFragment := r.dont_fragment
               checksumOff := r.checksum_off }
       | .call (.Query (.SrcAddr r t), _) => .query (.srcAddr (toAddrN r) ⟨t.bv⟩)
       | .call (.Query (.MaxSizes l r t), _) => .query (.maxSizes (toAddrN l) (toAddrN r) ⟨t.bv⟩)
       | .call (.Query (.Advise p l r t), _) => .query (.advise p (toAddrN l) (toAddrN r) ⟨t.bv⟩)
       | .call (.Receive hd, _) => .receive (handlePortN ups hd)
       | .unit rq _ => nomatch rq
       | .request rq => nomatch rq
       | .refusal _ => .close nullPortN
     up := fun t u =>
       match t with
       | .record (.Icmp _ rp e) => u = .result (.icmp (.passedUp (portRecN rp) (icmpN e)))
       | .record (.PathMtu n) => u = .result (.path (.notified (pathNoticeN n)))
       | .record (.IpResult _ (.Refused f)) =>
           u = .result (.sendError (.passedUp (ipRefusalN f)))
       | .record (.Sent (.Refused r)) =>
           u = .result (.send (.refused (udpRefusalN r)))
       | .answer (some (.Bound (.Bound p) _), _) => u = .result (.bind (.bound (portRecN p)))
       | .answer (some (.Bound (.Refused r) _), _) =>
           u = .result (.bind (.refused (match r with
             | .PortRange => .portRange
             | .PortZero => .portZero
             | .NotLocal => .notLocal
             | .FamilyMismatch => .familyMismatch
             | .InUse => .inUse
             | .NoEphemeralPort => .noEphemeralPort)))
       | .answer (some (.Closed _), _) => u = .result .closed
       | .answer (some (.Sent (.Sent o rep)), _) => ∃ req,
           u = .taken req (Option.map (fun a => toAddrN a) rep) ∧
           toAddrN o.destination = req.destination ∧ o.tos.val = Udp.Host.sendTos req.tos ∧
           Option.map (fun x : U8 => x.val) o.hop_limit = Option.map UInt8.toNat req.ttl ∧
           o.dont_fragment = req.dontFragment
       | .answer (some (.Sent (.Refused r)), _) => u = .result (.send (.refused (udpRefusalN r)))
       | .answer (some (.Reply (.SrcAddr l)), _) =>
           u = .result (.reply (.srcAddr (Option.map (fun a => toAddrN a) l)))
       | .answer (some (.Reply (.MaxSizes r s)), _) =>
           u = .result (.reply (.maxSizes r.val s.val))
       | .answer (some (.Reply (.Advise p l r t)), _) =>
           u = .result (.reply (.advise p (toAddrN l) (toAddrN r) ⟨t.bv⟩))
       | .answer (some (.Received _ none), _) => u = .result (.received none)
       | .answer (some (.Received _ (some hl)), out) =>
           u = .result (.received (some
             { port := portRecN hl.port
               datagram :=
                 { srcPort := Option.map (fun x : U16 => x.val) hl.datagram.src_port
                   dstPort := hl.datagram.dst_port.val
                   data := octs (out.val.take hl.datagram.data.val)
                   addrs := ipPairN hl.datagram.addrs.src hl.datagram.addrs.dst
                   checksummed := hl.datagram.checksummed
                   specificDestination := Option.map (fun a => addrOctsN a)
                     hl.datagram.specific_destination }
               options := octs ((out.val.drop hl.datagram.data.val).take hl.options.val)
               tos := Option.map (fun t : U8 => (⟨t.bv⟩ : UInt8)) hl.tos }))
       | _ => False
     down := fun d o =>
       match d, o with
       | .unit rq octets, .send s =>
           s.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
           s.source = addrOctsN rq.source ∧
           s.destination = addrOctsN rq.destination ∧
           s.protocol = rq.protocol.val ∧
           s.tos = rq.tos.val ∧
           s.hopLimit = Option.map (fun x : U8 => x.val) rq.hop_limit ∧
           s.dontFragment = rq.dont_fragment ∧
           s.receiverLimit = none ∧
           s.options = [] ∧
           s.payload = octs octets ∧
           rq.payload.val = octets.length
       | .request rq, .send s =>
           s.ipv6 = (match rq.destination with | .V4 _ => false | .V6 _ => true) ∧
           s.source = addrOctsN rq.source ∧
           s.destination = addrOctsN rq.destination ∧
           s.protocol = rq.protocol.val ∧
           s.tos = rq.tos.val ∧
           s.hopLimit = Option.map (fun x : U8 => x.val) rq.hop_limit ∧
           s.dontFragment = rq.dont_fragment ∧
           s.receiverLimit = none ∧
           s.options = [] ∧
           rq.payload.val = s.payload.length
       | .refusal pu, .portUnreachable a => a = arrivalN pu.datagram
       | _, _ => False } :
    Reading (Udp.Host.FromIp fictionet_interface_datagrams.IcmpMessage)
      (Udp.Host.Up fictionet_interface_datagrams.IcmpMessage)
      Udp.Host.Call Udp.Host.ToIp
      (Took (fictionet_interface_datagrams.Up
          (fictionet_interface_datagrams.Datagram (Slice U8))
          (fictionet_interface_datagrams.Errored (Slice U8)))
        fictionet_interface_datagrams.SendRefusal)
      (Told (fictionet_interface_datagrams_with_ports.FromUdp Usize (Slice U8)
          fictionet_interface_datagrams.IcmpMessage)
        (Option (fictionet_interface_datagrams_with_ports.FromUdp Usize Usize
          fictionet_interface_datagrams.IcmpMessage) × Slice U8)
        fictionet_interface_datagrams.SendRefusal)
      (Asked fictionet_core.layer.NoUnit fictionet_interface_datagrams_with_ports.RecvError
        (fictionet_interface_datagrams_with_ports.ToUdp Usize (Slice U8) × Slice U8))
      (Item (fictionet_interface_datagrams.IpSend U32 Unit)
        (fictionet_interface_datagrams.PortUnreachable
          (fictionet_interface_datagrams.Datagram (Slice U8)))))

set_option quotPrecheck false in
scoped notation:max "rowsOkN " r:max =>
  ((∀ t i, ∃ o back, fictionet_core.layer.Rows.row r t i = ok o ∧
      fictionet_core.layer.Rows.row_mut r t i = ok (o, back)) ∧
   (∀ t i s back, fictionet_core.layer.Rows.row_mut r t i = ok (some s, back) → ∀ s',
      fictionet_core.layer.Rows.count r (back (some s')) = fictionet_core.layer.Rows.count r t ∧
      ∀ j, fictionet_core.layer.Rows.row r (back (some s')) j =
        if j = i then ok (some s') else fictionet_core.layer.Rows.row r t j)) ∧
  (∀ t n i, fictionet_core.layer.Rows.count r t = ok n → n.val ≤ i.val →
      fictionet_core.layer.Rows.row r t i = ok none) ∧
  (∀ t i back, fictionet_core.layer.Rows.row_mut r t i = ok (none, back) → back none = t)

set_option quotPrecheck false in
scoped notation:max "udpBackN" =>
  (fun (pu : fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8)))
       (b : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))) =>
    ∃ proto, b = fictionet_interface_datagrams.Up.Upward
      (fictionet_interface_datagrams.Upward.Transport proto pu.datagram))

/-! ## Proof helpers -/

private theorem addrOctsN_eq (a : fictionet_core.addresses.Address) :
    (addrOctsN a) = addrOcts a := by cases a <;> rfl

private theorem toAddrN_eq (a : fictionet_core.addresses.Address) :
    (toAddrN a) = toAddress a := by cases a <;> rfl

private theorem remN_eq (r : Option (fictionet_core.addresses.Address × U16)) :
    (remN r) = remoteOf r := by rcases r with _ | ⟨_ | _, _⟩ <;> rfl

private theorem portRecN_eq (p : fictionet_interface_datagrams_with_ports.ReceivePort) :
    (portRecN p) = portOfRec p := by
  rcases p with ⟨_ | ⟨_⟩ | ⟨_⟩, _, _ | ⟨_ | _, _⟩⟩ <;> rfl

private theorem handlePortN_eq (ups : List Up') (hd : Usize) :
    (handlePortN ups hd) = handlePort ups hd := by
  unfold handlePort
  rfl

private theorem icmpN_eq (e : fictionet_interface_datagrams.TransportError (Slice U8) Msg) :
    (icmpN e) = icmpOf e := by
  rcases e with ⟨⟨s, d, hl, fh, hdr, sd, bs⟩, pr, oh, q, m⟩
  cases s <;> cases d <;> (rcases sd with _ | ⟨_⟩ | ⟨_⟩ <;> rfl)

private theorem erroredN_eq (e : fictionet_interface_datagrams.Errored (Slice U8)) :
    (erroredN e) = erroredOf e := rfl

private theorem arrivalN_eq (dg : fictionet_interface_datagrams.Datagram (Slice U8)) :
    (arrivalN dg) = arrivalOf dg := rfl

private theorem pathNoticeN_eq (pn : fictionet_interface_datagrams.PathNotice) :
    (pathNoticeN pn) = pathNoticeOf pn := by
  rcases pn with ⟨_ | _, _ | _, _, _⟩ <;> rfl

private theorem ipRefusalN_eq (f : Nr) : (ipRefusalN f) = ipSendRefusalOf f := by cases f <;> rfl

private theorem udpRefusalN_eq (r : fictionet_interface_datagrams_with_ports.SendRefusal) :
    (udpRefusalN r) = udpSendRefusalOf r := by cases r <;> rfl

private theorem belowN_eq (b : Took Bl Nr) :
    (udpReadingN).below [] b = belowOf b := by
  cases b with
  | never f => exact congrArg Udp.Host.FromIp.sendError (ipRefusalN_eq f)
  | record r =>
    cases r with
    | Upward u =>
      cases u with
      | Transport _ dg => exact congrArg Udp.Host.FromIp.arrival (arrivalN_eq dg)
      | Error _ e => exact congrArg Udp.Host.FromIp.icmp (erroredN_eq e)
    | PathMtu _ pn => exact congrArg Udp.Host.FromIp.pathMtu (pathNoticeN_eq pn)
    | ProbeDue _ pn => exact congrArg Udp.Host.FromIp.probeDue (pathNoticeN_eq pn)

private theorem belowN_eq' (ds : List (Item Rd Rf)) (b : Took Bl Nr) :
    (udpReadingN).below ds b = belowOf b := belowN_eq b

private theorem aboveN_call_eq (ups : List Up') (qy : Qy) :
    (udpReadingN).above ups (.call qy) = callOf ups qy := by
  rcases qy with ⟨c, out⟩
  cases c with
  | Bind r =>
    rcases r with ⟨_ | ⟨_⟩ | ⟨_⟩, _, _ | ⟨_ | _, _⟩⟩ <;> rfl
  | Close hd =>
    exact congrArg Udp.Host.Call.close (handlePortN_eq ups hd)
  | Receive hd =>
    exact congrArg Udp.Host.Call.receive (handlePortN_eq ups hd)
  | Send r =>
    rcases r with ⟨sp, _ | ⟨_⟩ | ⟨_⟩, _ | _, dp, dt, opt, ttl, tos, df, co⟩ <;> rfl
  | Query q =>
    cases q with
    | SrcAddr r t => cases r <;> rfl
    | MaxSizes l r t => cases l <;> cases r <;> rfl
    | Advise p l r t => cases l <;> cases r <;> rfl

private theorem ipPairN_eq (s d : fictionet_core.addresses.Address) :
    (ipPairN s d) = ipPair s d := by cases s <;> cases d <;> rfl

private theorem upRelN_eq (t : Up') (u : Udp.Host.Up Msg) :
    (udpReadingN).up t u ↔ upRel t u := by
  cases t with
  | record x =>
    cases x with
    | Icmp _ rp e => simp only [upRel, portRecN_eq, icmpN_eq]
    | PathMtu n => simp only [upRel, pathNoticeN_eq]
    | IpResult _ sr =>
      cases sr with
      | Sent => simp [upRel]
      | Refused f => cases f <;> simp [upRel, ipSendRefusalOf]
    | Sent so =>
      cases so with
      | Sent _ _ => simp [upRel]
      | Refused r => simp only [upRel, udpRefusalN_eq]
    | _ => simp [upRel]
  | never _ => simp [upRel]
  | answer a =>
    rcases a with ⟨_ | x, out⟩
    · simp [upRel, answerUp]
    · cases x with
      | Bound o h =>
        cases o with
        | Bound p => simp only [upRel, answerUp, outcomeOf, portRecN_eq]
        | Refused r => cases r <;> simp [upRel, answerUp, outcomeOf]
      | Closed _ => simp [upRel, answerUp]
      | Sent so =>
        cases so with
        | Sent o rep =>
          simp only [upRel, answerUp]
          cases o.destination <;> (rcases rep with _ | ⟨_⟩ | ⟨_⟩ <;> rfl)
        | Refused r => simp only [upRel, answerUp, udpRefusalN_eq]
      | Reply r =>
        cases r with
        | SrcAddr l => rcases l with _ | ⟨_⟩ | ⟨_⟩ <;> simp [upRel, answerUp, replyOf, toAddress]
        | MaxSizes _ _ => simp [upRel, answerUp, replyOf]
        | Advise _ l r _ => cases l <;> cases r <;> simp [upRel, answerUp, replyOf, toAddress]
      | Received _ hl =>
        cases hl with
        | none => simp [upRel, answerUp]
        | some h =>
          simp only [upRel, answerUp, heldOf, portRecN_eq, ipPairN_eq]
          rcases h.datagram.specific_destination with _ | ⟨_⟩ | ⟨_⟩ <;> rfl
      | Icmp _ _ _ => simp [upRel, answerUp]
      | PathMtu _ => simp [upRel, answerUp]
      | IpResult _ _ => simp [upRel, answerUp]

private theorem downRelN_eq (d : Item Rd Rf) (o : Udp.Host.ToIp) :
    (udpReadingN).down d o ↔ downRel d o := by
  cases d with
  | unit rq oct =>
    cases o with
    | send s =>
      simp only [downRel]
      cases rq.source <;> cases rq.destination <;> rfl
    | _ => simp [downRel]
  | request rq =>
    cases o with
    | send s =>
      simp only [downRel]
      cases rq.source <;> cases rq.destination <;> rfl
    | _ => simp [downRel]
  | refusal pu =>
    cases o with
    | portUnreachable a => simp only [downRel, arrivalN_eq]
    | _ => simp [downRel]

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

private theorem kept_step {facts : Udp.Host.Facts}
    {rd : Reading (Udp.Host.FromIp Msg) (Udp.Host.Up Msg) Udp.Host.Call Udp.Host.ToIp
      (Took Bl Nr) Up' (Asked fictionet_core.layer.NoUnit Ur Qy) (Item Rd Rf)}
    {l es : List (Udp.Host.Ev Msg)} {q q' : Udp.Host.Run}
    {h xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr)}
    (hr : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
      (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q)
    (k : Kept (Udp.Host.form Msg facts) rd l h)
    (hsteps : RunSteps facts q es q')
    (hb : es.flatMap Udp.Host.Ev.below = tookBelow rd h xs)
    (ha : es.flatMap Udp.Host.Ev.above = tookAbove rd h xs)
    (hu : List.Forall₂ rd.up (ups xs) (es.flatMap Udp.Host.Ev.up))
    (hd : List.Forall₂ rd.down (downs xs) (es.flatMap Udp.Host.Ev.down)) :
    Kept (Udp.Host.form Msg facts) rd (l ++ es) (h ++ xs) where
  allowed := ⟨q', runs_of_runSteps hr hsteps⟩
  below := by
    have kb : l.flatMap Udp.Host.Ev.below = tookBelow rd [] h := k.below
    show (l ++ es).flatMap Udp.Host.Ev.below = tookBelow rd [] (h ++ xs)
    rw [List.flatMap_append, kb, tookBelow_append, List.nil_append, hb]
  above := by
    have ka : l.flatMap Udp.Host.Ev.above = tookAbove rd [] h := k.above
    show (l ++ es).flatMap Udp.Host.Ev.above = tookAbove rd [] (h ++ xs)
    rw [List.flatMap_append, ka, tookAbove_append, List.nil_append, ha]
  up := by
    show List.Forall₂ rd.up (ups (h ++ xs)) ((l ++ es).flatMap Udp.Host.Ev.up)
    rw [ups_append, List.flatMap_append]
    exact forall₂_append k.up hu
  down := by
    show List.Forall₂ rd.down (downs (h ++ xs)) ((l ++ es).flatMap Udp.Host.Ev.down)
    rw [downs_append, List.flatMap_append]
    exact forall₂_append k.down hd

private theorem factsN_eq {X M P R : Type} (s₀ : Udp X M P R) (cap : Nat) (ef : Udp.Ephemeral.Facts)
    (draw : List Udp.Host.ReceivePort → Udp.Host.BindRequest → Udp.Ephemeral.Draw) :
    let c : Cfg := ⟨s₀.source4, s₀.source6, s₀.size4_max, s₀.size6_max, cap⟩
    (udpFactsN s₀ cap ef draw).settings = { receiveBuffer := some cap } ∧
    (udpFactsN s₀ cap ef draw).hostAddresses = hostAddressesOf c ∧
    (udpFactsN s₀ cap ef draw).sendTunnelPorts = Udp.noTunnelPorts ∧
    (udpFactsN s₀ cap ef draw).localFragmentation = false ∧
    (udpFactsN s₀ cap ef draw).pathScope = .perFamilyMin ∧
    (udpFactsN s₀ cap ef draw).sendFacts = sendFactsOf c ∧
    (udpFactsN s₀ cap ef draw).host = hostViewOf c ∧
    (udpFactsN s₀ cap ef draw).ephemeral = ef ∧
    (udpFactsN s₀ cap ef draw).ephemeralDraw = draw :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem sim_init {X M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (hM : Lawful refM mutM) (hP : Lawful refP mutP)
    (s₀ : Udp X M P R) (n : Usize) (cap : Nat) (hn : rowsI.count s₀.rows = ok n)
    (hse₀ : s₀.send_error = none)
    (hsocks : ∀ i sock, i.val < n.val → rowsI.row s₀.rows i = ok (some sock) →
      sock.port = 0#u16 ∧
      sock.rx.start = 0#usize ∧ sock.rx.len = 0#usize ∧ sock.rx.tail = 0#usize ∧
      sock.tx.start = 0#usize ∧ sock.tx.len = 0#usize ∧ sock.tx.tail = 0#usize ∧
      (∀ met pay, refM.as_ref sock.rx.meta = ok met → refP.as_ref sock.rx.payload = ok pay →
        0 < met.length ∧ cap ≤ pay.length ∧ pay.length + pay.length ≤ Usize.max ∧
        met.length + met.length ≤ Usize.max) ∧
      (∀ met pay, refM.as_ref sock.tx.meta = ok met → refP.as_ref sock.tx.payload = ok pay →
        0 < met.length ∧ pay.length + pay.length ≤ Usize.max ∧
        met.length + met.length ≤ Usize.max)) :
    Sim refM refP rowsI ⟨s₀.source4, s₀.source6, s₀.size4_max, s₀.size6_max, cap⟩
      s₀ { host := { ports := [] }, sending := [], errors := [] } [] n := by
  refine ⟨⟨rfl, rfl, rfl, rfl⟩, hn, ?_, List.nodup_nil, ?_, (fun _ h => by cases h),
    (by simp [hse₀]), (by simp), ?_, (fun _ _ => rfl)⟩
  · intro p
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro i sock hi hsi hp0
    exact absurd (hsocks i sock hi hsi).1 hp0
  · intro i _ si _ hi _ hsi _ hpi
    exact absurd (hsocks i si hi hsi).1 hpi
  · refine ⟨fun _ => [], fun i sock hi hsi => ?_, fun _ _ _ => ⟨rfl, rfl⟩, by simp⟩
    obtain ⟨hp0, hrs, hrl, hrt, hts, htl, htt, hrxq, htxq⟩ := hsocks i sock hi hsi
    obtain ⟨metR, -, hmetR, -⟩ := hM sock.rx.meta
    obtain ⟨payR, -, hpayR, -⟩ := hP sock.rx.payload
    obtain ⟨hr1, hr2, hr3, hr4⟩ := hrxq metR payR hmetR hpayR
    obtain ⟨metT, -, hmetT, -⟩ := hM sock.tx.meta
    obtain ⟨payT, -, hpayT, -⟩ := hP sock.tx.payload
    obtain ⟨ht1, ht2, ht3⟩ := htxq metT payT hmetT hpayT
    refine ⟨by simp [handlePort, hp0],
      ⟨[], metR, payR, ⟨hmetR, hpayR, hr1, by simp [hrl], by simp [hrl], by simp [hrs]; omega,
        fun _ hk => by simp at hk, by simp [UdpRing.Layout, hrt], hr3, hr4⟩,
        hr2, (fun _ h => by cases h), (fun _ => rfl), (fun h => absurd hp0 h)⟩,
      ⟨[], metT, payT, ⟨hmetT, hpayT, ht1, by simp [htl], by simp [htl], by simp [hts]; omega,
        fun _ hk => by simp at hk, by simp [UdpRing.Layout, htt], ht2, ht3⟩, .nil⟩⟩

/-! ## The top theorem -/

/-- The translated UDP layer (`FictionetLayerUdp`) meets `rfc/udp`
(`Udp.Host.form`) in the call form (`Machines.Calls.MeetsRfc`) from any valid
empty initial state `s₀`, for any configured receive buffer capacity `cap`
meeting the RFC minimum (`Udp.Host.minReceiveBuffer false ≤ cap`). -/
theorem udp_meets_rfc {X M P R : Type}
    (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta))
    (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))
    (rowsI : fictionet_core.layer.Rows R (Socket M P))
    (s₀ : Udp X M P R) (n : Usize) (cap : Nat)
    (hcap : Udp.Host.minReceiveBuffer false ≤ cap)
    (ef : Udp.Ephemeral.Facts)
    (hef : ef.Permitted)
    (draw : List Udp.Host.ReceivePort → Udp.Host.BindRequest → Udp.Ephemeral.Draw)
    (hdraw : ∀ ports req, (draw ports req).Valid ef)
    (hM : lawful refM mutM) (hP : lawful refP mutP) (hRows : rowsOkN rowsI)
    (hs4 : s₀.source4 ≠ 0#u32 → group4 s₀.source4 = ok false)
    (hs6 : s₀.source6 ≠ 0#u128 → group6 s₀.source6 = ok false)
    (hse₀ : s₀.send_error = none)
    (hn : rowsI.count s₀.rows = ok n)
    (hsocks : ∀ i sock, i.val < n.val → rowsI.row s₀.rows i = ok (some sock) →
      sock.port = 0#u16 ∧
      sock.rx.start = 0#usize ∧ sock.rx.len = 0#usize ∧ sock.rx.tail = 0#usize ∧
      sock.tx.start = 0#usize ∧ sock.tx.len = 0#usize ∧ sock.tx.tail = 0#usize ∧
      (∀ met pay, refM.as_ref sock.rx.meta = ok met → refP.as_ref sock.rx.payload = ok pay →
        0 < met.length ∧ cap ≤ pay.length ∧ pay.length + pay.length ≤ Usize.max ∧
        met.length + met.length ≤ Usize.max) ∧
      (∀ met pay, refM.as_ref sock.tx.meta = ok met → refP.as_ref sock.tx.payload = ok pay →
        0 < met.length ∧ pay.length + pay.length ≤ Usize.max ∧
        met.length + met.length ≤ Usize.max)) :
    ∃ Rel,
      Rel s₀ [] [] ∧
      MeetsRfc
        (Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple
          ⟨refM, mutM, refP, mutP, rowsI⟩)
        (udpApiN refM mutM refP mutP rowsI)
        (Udp.Host.form fictionet_interface_datagrams.IcmpMessage (udpFactsN s₀ cap ef draw))
        udpReadingN
        Udp.maxLength
        udpBackN
        (fun _ _ => False)
        Rel := by
  set c : Cfg := ⟨s₀.source4, s₀.source6, s₀.size4_max, s₀.size6_max, cap⟩ with hcdef
  set facts : Udp.Host.Facts := udpFactsN s₀ cap ef draw with hfactsdef
  set rd : Reading (Udp.Host.FromIp Msg) (Udp.Host.Up Msg) Udp.Host.Call Udp.Host.ToIp
      (Took Bl Nr) Up' (Asked fictionet_core.layer.NoUnit Ur Qy) (Item Rd Rf) :=
    udpReadingN with hrddef
  have hbelow : ∀ ds b, rd.below ds b = belowOf b := belowN_eq'
  have habove : ∀ ups qy, rd.above ups (.call qy) = callOf ups qy := aboveN_call_eq
  have hupRel : ∀ t u, rd.up t u ↔ upRel t u := upRelN_eq
  have hdownRel : ∀ d o, rd.down d o ↔ downRel d o := downRelN_eq
  obtain ⟨hf_set, hf_hosts, hf_tp, hf_frag, hf_scope, hf_send, hf_view, hf_ef, hf_draw⟩ :=
    factsN_eq s₀ cap ef draw
  have hcfg : CfgOk c := ⟨hcap, hs4, hs6⟩
  have hcoh : facts.Coherent :=
    factsCoherent_of_cfg hcfg facts hf_set hf_hosts hf_tp hf_frag hf_scope hf_send hf_view
      (by rw [hf_ef]; exact hef) (by rw [hf_ef, hf_draw]; exact hdraw)
  have hM' : Lawful refM mutM := hM
  have hP' : Lawful refP mutP := hP
  have hRows' : RowsOk rowsI := hRows
  set Rel : Udp X M P R → List (Udp.Host.Ev Msg) →
      List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) → Prop :=
    fun s l h => ∃ q,
      Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
        (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') l q ∧
      Kept (Udp.Host.form Msg facts) rd l h ∧
      Sim refM refP rowsI c s q (ups h) n with hReldef
  refine ⟨Rel, ?_, ?_⟩
  · refine ⟨{ host := { ports := [] }, sending := [], errors := [] },
      Rfc.Runs.nil ⟨hcoh, rfl⟩,
      ⟨⟨_, Rfc.Runs.nil ⟨hcoh, rfl⟩⟩, rfl, rfl, .nil, .nil⟩,
      sim_init refM mutM refP mutP rowsI hM' hP' s₀ n cap hn hse₀ hsocks⟩
  · refine
      { kept := fun ⟨_, _, k, _⟩ => k
        arrive := ?_
        call := ?_
        pull := ?_
        header := fun rq _ => nomatch rq
        want := fun _ rq _ => nomatch rq
        prepare := ?_
        wake := ?_
        progress := ?_ }
    · -- arrive
      intro s l h now b ⟨q, hrun, hk, hsim⟩
      obtain ⟨a, s', harr, hneHeld, hhands, ev, q', hfact, hstep, hbel, habv, hup, hdn, hsim'⟩ :=
        arrive_sim refM mutM refP mutP rowsI hM' hP' hRows' hcfg hsim now b facts hf_set hf_hosts hf_tp
      have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hstep⟩
      let xs : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) :=
        .below b :: answer a
      have htb : [ev].flatMap Udp.Host.Ev.below = tookBelow rd h xs := by
        have hta : tookBelow rd (h ++ [.below b]) (answer a) = [] := by
          cases a <;> rfl
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, hbel, tookBelow,
          hta, hbelow]
      have hta : [ev].flatMap Udp.Host.Ev.above = tookAbove rd h xs := by
        have hta' : tookAbove rd (h ++ [.below b]) (answer a) = [] := by
          cases a <;> rfl
        simp only [xs, List.flatMap_cons, List.flatMap_nil, List.append_nil, habv, tookAbove, hta']
      have hup' : List.Forall₂ rd.up (ups xs) ([ev].flatMap Udp.Host.Ev.up) := by
        have hu1 : ups xs = (match (generalizing := false) a with | .Up x => [.record x] | _ => []) := by
          cases a <;> rfl
        rw [hu1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hup.imp (fun x y hxy => (hupRel x y).2 hxy)
      have hdn' : List.Forall₂ rd.down (downs xs) ([ev].flatMap Udp.Host.Ev.down) := by
        have hd1 : downs xs = (match (generalizing := false) a with | .Refused f => [.refusal f] | _ => []) := by
          cases a <;> rfl
        rw [hd1, List.flatMap_cons, List.flatMap_nil, List.append_nil]
        exact hdn.imp (fun x y hxy => (hdownRel x y).2 hxy)
      have hups_eq : ups (h ++ xs) =
          ups h ++ (match (generalizing := false) a with | .Up x => [.record x] | _ => []) := by
        rw [ups_append]; congr 1; cases a <;> rfl
      have hk' := kept_step hrun hk (RunSteps.cons hfact hstep .nil) htb hta hup' hdn'
      have hsim'' : Sim refM refP rowsI c s' q' (ups (h ++ xs)) n := by
        rw [hups_eq]; exact hsim'
      refine ⟨a, s', harr, hhands, Or.inl ⟨[ev], ⟨q', hrun', hk', hsim''⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _),
        (fun hH => absurd hH hneHeld),
        (fun _ _ _ hf => False.elim hf)⟩⟩
    · -- call
      intro s l h now qy hadm ⟨q, hrun, hk, hsim⟩
      rcases qy with ⟨cmd, out⟩
      have hups_call : ∀ x out',
          ups (h ++ [.above (.call (cmd, out)), .up (.answer (x, out'))]) =
            ups h ++ [.answer (x, out')] := fun x out' => by
        rw [ups_append]; rfl
      cases cmd with
      | Bind req =>
        obtain ⟨n', i, sock, hcnt', hi, hsi, hp0⟩ := hadm
        have hn' : n' = n := by rw [hsim.count, Result.ok.injEq] at hcnt'; exact hcnt'.symm
        subst n'
        set d0 : Udp.Ephemeral.Draw := facts.ephemeralDraw q.host.ports (bindOf req)
        obtain ⟨x, s', hcall, r, host', hstep, hans, hsim'⟩ :=
          bind_sim refM mutM refP mutP rowsI hRows' hcfg hsim now req out facts.ephemeral d0
            ⟨i, hi, sock, hsi, hp0⟩
        set ev : Udp.Host.Ev Msg := .step (.bind (hostAddressesOf c) facts.ephemeral d0 (bindOf req)) (.bind r)
        have hrun' : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
            (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
            (l ++ [ev]) { q with host := host' } :=
          Rfc.Runs.snoc hrun ⟨⟨hf_hosts.symm, rfl, rfl⟩,
            ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩⟩
        have hk' : Kept (Udp.Host.form Msg facts) rd (l ++ [ev])
            (h ++ [.above (.call (.Bind req, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk
            (RunSteps.cons (e := ev) (q1 := { q with host := host' })
              ⟨hf_hosts.symm, rfl, rfl⟩
              ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩ .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, habove, callOf])
            (.cons ((hupRel _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Bind req, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Close hd =>
        obtain ⟨x, s', hcall, host', hstep, hans, hsim'⟩ :=
          close_sim refM mutM refP mutP rowsI hRows' hsim now hd out
        set ev : Udp.Host.Ev Msg := .step (.close (handlePort (ups h) hd)) .closed
        have hrun' : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
            (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
            (l ++ [ev]) { q with host := host' } :=
          Rfc.Runs.snoc hrun ⟨trivial,
            ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩⟩
        have hk' : Kept (Udp.Host.form Msg facts) rd (l ++ [ev])
            (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk
            (RunSteps.cons (e := ev) (q1 := { q with host := host' })
              trivial ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩ .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, habove, callOf])
            (.cons ((hupRel _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Close hd, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Receive hd =>
        obtain ⟨x, s', out', hcall, r, host', hstep, hans, hsim'⟩ :=
          receive_sim refM mutM refP mutP rowsI hRows' hsim now hd out hadm
        set ev : Udp.Host.Ev Msg := .step (.receive (handlePort (ups h) hd)) (.received r)
        have hrun' : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
            (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
            (l ++ [ev]) { q with host := host' } :=
          Rfc.Runs.snoc hrun ⟨trivial,
            ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩⟩
        have hk' : Kept (Udp.Host.form Msg facts) rd (l ++ [ev])
            (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))]) :=
          kept_step hrun hk
            (RunSteps.cons (e := ev) (q1 := { q with host := host' })
              trivial ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩ .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, habove, callOf])
            (.cons ((hupRel _ _).2 hans) .nil)
            .nil
        have hsim'' : Sim refM refP rowsI c s' { q with host := host' }
            (ups (h ++ [.above (.call (.Receive hd, out)), .up (.answer (x, out'))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out'), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨{ q with host := host' }, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Query qy =>
        obtain ⟨x, s', hcall, r, hstep, hans, hsim'⟩ :=
          query_sim refM mutM refP mutP rowsI hcfg hsim now qy hadm out
        set ev : Udp.Host.Ev Msg := .step (.query (hostViewOf c) (queryOf qy)) (.reply r)
        have hrun' : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
            (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
            (l ++ [ev]) q :=
          Rfc.Runs.snoc hrun ⟨hf_view.symm,
            ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩⟩
        have hdown_ev : ev.down = [] := by
          cases r with
          | srcAddr _ => rfl
          | maxSizes _ _ => rfl
          | advise _ _ _ _ =>
            cases qy with
            | SrcAddr _ _ => cases hstep.1
            | MaxSizes _ _ _ => cases hstep.1
            | Advise p l r t => exact absurd rfl (hadm p l r t)
        have hk' : Kept (Udp.Host.form Msg facts) rd (l ++ [ev])
            (h ++ [.above (.call (.Query qy, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk
            (RunSteps.cons (e := ev) (q1 := q) hf_view.symm
              ⟨(fun _ h => by cases h), hstep, rfl, rfl⟩ .nil)
            rfl
            (by simp only [ev, Udp.Host.Ev.above, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, tookAbove, habove, callOf])
            (.cons ((hupRel _ _).2 hans) .nil)
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hdown_ev, downs]; exact .nil)
        have hsim'' : Sim refM refP rowsI c s' q
            (ups (h ++ [.above (.call (.Query qy, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q, hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
      | Send req =>
        obtain ⟨hopt, n', i, sock, at0, hcnt', hi, hsi, hpl⟩ := hadm
        have hn' : n' = n := by rw [hsim.count, Result.ok.injEq] at hcnt'; exact hcnt'.symm
        subst n'
        obtain ⟨x, s', ev, q', hcall, hfact, hstep, hbel, habv, hup, hdn, hsim'⟩ :=
          send_sim refM mutM refP mutP rowsI hM' hP' hRows' hcfg hsim now req out hopt
            ⟨i, sock, at0, hi, hsi, hpl⟩ facts hf_send
        have hrun' := Rfc.Runs.snoc hrun ⟨hfact, hstep⟩
        have hk' : Kept (Udp.Host.form Msg facts) rd (l ++ [ev])
            (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))]) :=
          kept_step hrun hk (RunSteps.cons hfact hstep .nil)
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hbel, tookBelow])
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, habv, tookAbove,
              habove, callOf])
            (by
              have hup0 : ups (Bl := Bl) (Ab := Ab) (Rq := fictionet_core.layer.NoUnit) (Ur := Ur)
                  (Rd := Rd) (Rf := Rf) (Q := Qy) (A := An) (N := Nr)
                  [.above (.call (.Send req, out)), .up (.answer (x, out))] =
                [(x, out)].map Told.answer := rfl
              rw [hup0, List.forall₂_map_left_iff]
              simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
              exact hup.imp (fun a u h => (hupRel (.answer a) u).2 h))
            (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hdn, downs]; exact .nil)
        have hsim'' : Sim refM refP rowsI c s' q'
            (ups (h ++ [.above (.call (.Send req, out)), .up (.answer (x, out))])) n := by
          rw [hups_call]; exact hsim'
        refine ⟨(x, out), s', [ev], (by dsimp only; rw [hcall]; simp only [bind_ok]; rfl),
          ⟨q', hrun', hk', hsim''⟩,
          (fun _ _ _ ht => nomatch ht),
          (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _)⟩
    · -- pull
      intro s l h now ⟨q, hrun, hk, hsim⟩
      obtain ⟨p, s', es, q', hpull, hfacts, hstep, hbel, habv, hup, hdn, hsim'⟩ :=
        pull_sim refM mutM refP mutP rowsI hRows' hsim now facts hf_send
      have hsteps : RunSteps facts q es q' := by
        rcases hstep with ⟨rfl, rfl⟩ | ⟨e, rfl, hs1⟩
        · exact .nil
        · exact .cons (hfacts e List.mem_cons_self) hs1 .nil
      have hrun' := runs_of_runSteps hrun hsteps
      let px : List (Calls.Ev Bl Ab fictionet_core.layer.NoUnit Ur Rd Rf Qy An Nr) := pulled p
      have htb : es.flatMap Udp.Host.Ev.below = tookBelow rd h px := by
        rw [hbel]; cases p <;> rfl
      have hta : es.flatMap Udp.Host.Ev.above = tookAbove rd h px := by
        rw [habv]; cases p <;> rfl
      have hup' : List.Forall₂ rd.up (ups px) (es.flatMap Udp.Host.Ev.up) := by
        have hu1 : ups px = (match (generalizing := false) p with | .Up x => [.record x] | _ => []) := by
          cases p <;> rfl
        rw [hu1]
        exact hup.imp (fun x y hxy => (hupRel x y).2 hxy)
      have hdn' : List.Forall₂ rd.down (downs px) (es.flatMap Udp.Host.Ev.down) := by
        have hd1 : downs px = [] := by cases p <;> rfl
        rw [hd1, hdn]; exact .nil
      have hk' := kept_step hrun hk hsteps htb hta hup' hdn'
      have hups_eq : ups (h ++ px) =
          ups h ++ (match (generalizing := false) p with | .Up x => [.record x] | _ => []) := by
        rw [ups_append]; congr 1; cases p <;> rfl
      have hsim'' : Sim refM refP rowsI c s' q' (ups (h ++ px)) n := by
        rw [hups_eq]; exact hsim'.1
      refine ⟨p, s', es, hpull, ⟨q', hrun', hk', hsim''⟩,
        (fun _ _ _ ht => nomatch ht),
        (fun _ => recoverable_udp hRows' facts hf_send hrun' hsim'' _),
        (fun _ _ _ hf => False.elim hf)⟩
    · -- prepare
      intro s l h now ⟨q, hrun, hk, hsim⟩
      obtain ⟨o, s1, hprep, hsim1, hnone, hsome⟩ :=
        prepare_sim refM mutM refP mutP rowsI hRows' hsim now
      have hrun1 : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
          (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q') (l ++ []) q := by
        rw [List.append_nil]; exact hrun
      have hk1 : Kept (Udp.Host.form Msg facts) rd (l ++ []) h := by
        rw [List.append_nil]; exact hk
      refine ⟨o, s1, [], hprep, ⟨q, hrun1, hk1, hsim1⟩,
        (fun _ _ _ ht => nomatch ht),
        fun hdh ho => ?_,
        fun ho => ⟨fun _ => recoverable_udp hRows' facts hf_send hrun1 hsim1 _,
          fun hpullN => ⟨fun _ _ _ hdue => hdue, fun _ _ _ _ => ?_⟩⟩⟩
      · obtain ⟨hle, hready⟩ := hsome hdh ho
        refine ⟨hle, trivial, (fun _ => recoverable_udp hRows' facts hf_send hrun1 hsim1 _),
          ?_, ?_, ?_⟩
        · -- emit
          intro out hout
          obtain ⟨s2, out', ev, q2, hemit, hout', hfact, hstep, hbe, hae, hue, hde, hsim2⟩ :=
            emit_sim refM mutM refP mutP rowsI hRows' hsim1 hready now out hout facts hf_send
          have hrun2 := Rfc.Runs.snoc hrun1 ⟨hfact, hstep⟩
          have hk2 : Kept (Udp.Host.form Msg facts) rd (l ++ [] ++ [ev])
              (h ++ [.down (.unit hdh.requested out'.val)]) :=
            kept_step hrun1 hk1 (RunSteps.cons hfact hstep .nil)
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hbe, tookBelow])
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hae, tookAbove])
              (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, hue, ups]; exact .nil)
              (by
                simp only [downs, List.flatMap_cons, List.flatMap_nil, List.append_nil]
                exact hde.imp (fun x y hxy => (hdownRel x y).2 hxy))
          have hsim2' : Sim refM refP rowsI c s2 q2
              (ups (h ++ [.down (.unit hdh.requested out'.val)])) n := by
            rw [ups_append, show ups [.down (.unit hdh.requested out'.val)] = [] from rfl,
              List.append_nil]
            exact hsim2.1
          refine ⟨s2, out', [ev], hemit, hout',
            ⟨q2, hrun2, hk2, hsim2'⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2' _)⟩
        · -- unsent
          intro f
          obtain ⟨s2, es', q2, hunsent, hsteps', hbu, hau, huu, hdu, hsim2⟩ :=
            unsent_sim refM mutM refP mutP rowsI hRows' hsim1 hready now f facts hf_send
          have hrun2 := runs_of_runSteps hrun1 hsteps'
          have hk2 : Kept (Udp.Host.form Msg facts) rd (l ++ [] ++ es')
              (h ++ [.down (.request hdh.requested), .unsent f]) :=
            kept_step hrun1 hk1 hsteps'
              (by simp only [hbu, tookBelow, hbelow, List.nil_append, List.append_nil])
              (by simp only [hau, tookAbove, List.nil_append, List.append_nil])
              (by simp only [huu, ups]; exact .nil)
              (by
                simp only [downs]
                exact hdu.imp (fun x y hxy => (hdownRel x y).2 hxy))
          have hsim2' : Sim refM refP rowsI c s2 q2
              (ups (h ++ [.down (.request hdh.requested), .unsent f])) n := by
            rw [ups_append, show ups [.down (.request hdh.requested), .unsent f] = [] from rfl,
              List.append_nil]
            exact hsim2.1
          refine ⟨s2, es', hunsent,
            ⟨q2, hrun2, hk2, hsim2'⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim2' _)⟩
        · -- deferred: UDP keeps `Layer::deferred`'s default, which changes nothing
          have hrun2 : Rfc.Runs (fun q : Udp.Host.Run => facts.Coherent ∧ q = { host := { ports := [] } })
              (fun q e q' => e.Factual facts q ∧ Udp.Host.RunStep (Message := Msg) q e q')
              (l ++ [] ++ []) q := by
            simp only [List.append_nil]; exact hrun
          have hk2 : Kept (Udp.Host.form Msg facts) rd (l ++ [] ++ []) h := by
            simp only [List.append_nil]; exact hk
          exact ⟨s1, [], rfl, ⟨q, hrun2, hk2, hsim1⟩,
            (fun _ _ _ ht => nomatch ht),
            (fun _ => recoverable_udp hRows' facts hf_send hrun2 hsim1 _)⟩
      · -- o = none, pull = Nothing ⇒ Finished
        obtain ⟨s'', hpullN⟩ := hpullN
        exact ⟨q, hrun1, hnone ho _ s'' hpullN⟩
    · -- wake
      intro s l h ⟨q, hrun, _, hsim⟩
      obtain ⟨w, hw⟩ := wake_sim refM mutM refP mutP rowsI hRows' hsim
      exact ⟨w, hw.1, fun _ t hnot => absurd (recoverable_udp hRows' facts hf_send hrun hsim t) hnot⟩
    · -- progress
      let rowTxLen (s : Udp X M P R) (j : Nat) : Nat :=
        if hj : j < n.val then
          match rowsI.row s.rows (UScalar.ofNatCore j (Nat.lt_trans hj n.hBounds)) with
          | .ok (some sock) => sock.tx.len.val
          | _ => 0
        else 0
      let burst (s : Udp X M P R) : Nat := ((List.range n.val).map (rowTxLen s)).sum
      have hburst_eq : ∀ {s q ups}, Sim refM refP rowsI c s q ups n →
          burst s = q.sending.length := by
        intro s q ups hs
        obtain ⟨g, hg, hgn, hperm⟩ := hs.rows
        have hlen : q.sending.length = ((List.range n.val).flatMap g).length :=
          hperm.length_eq.symm
        rw [hlen, List.length_flatMap]
        dsimp only [burst]
        congr 1
        apply List.map_congr_left
        intro j hj
        have hjlt : j < n.val := List.mem_range.mp hj
        let ji : Usize := UScalar.ofNatCore j (Nat.lt_trans hjlt n.hBounds)
        have hjiv : ji.val = j := UScalar.ofNatCore_val_eq (Nat.lt_trans hjlt n.hBounds)
        obtain ⟨o, -, hro, -⟩ := hRows'.1.1 s.rows ji
        dsimp only [rowTxLen]
        simp only [hjlt, ↓reduceDIte]
        change (match rowsI.row s.rows ji with | .ok (some sock) => sock.tx.len.val | _ => 0) = (g j).length
        rw [hro]
        cases o with
        | none =>
          have hnil := (hgn ji (by omega) hro).1
          rw [hjiv] at hnil
          simp [hnil]
        | some sock =>
          obtain ⟨es, met, pay, hv, hfa⟩ := (hg ji sock (by omega) hro).tx
          rw [hjiv] at hfa
          exact hv.len.trans hfa.length_eq
      refine ⟨fun _ => 0, burst, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · -- pull = .Taken is impossible for UDP
        intro s l h now s' ⟨q, _, _, hsim⟩ hpull
        obtain ⟨p, _, _, _, hpull', -, -, -, -, -, -, -, hne⟩ :=
          pull_sim refM mutM refP mutP rowsI hRows' hsim now facts hf_send
        have hpull0 :
            Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s now = .ok (.Taken, s') := hpull
        rw [hpull0] at hpull'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hpull'
        exact absurd hpull'.1.symm hne
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
      · -- prepare = none ∧ pull = Nothing ⇒ wake = U64.max
        intro s l h now s' s'' w ⟨q, _, _, hsim⟩ hprep hpull hwake hne _
        obtain ⟨o, s1, hprep', hsim1, hnone, -⟩ :=
          prepare_sim refM mutM refP mutP rowsI hRows' hsim now
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s now = .ok (none, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        have hqnil := (hnone rfl now s'' hpull).1
        obtain ⟨w', hwake', hmax⟩ := wake_sim refM mutM refP mutP rowsI hRows' hsim1
        have hwake0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s1 = .ok w := hwake
        rw [hwake0] at hwake'
        simp only [Result.ok.injEq] at hwake'
        subst hwake'
        have hwmax : w = core.num.U64.MAX := hmax hqnil
        subst hwmax
        exact absurd (by simp [core.num.U64.MAX, U64.max_eq, U64.rMax]) hne
      · -- emit strictly decreases burst
        intro s l h now hd s' out s'' out' ⟨q, _, _, hsim⟩ hprep hout hemit
        obtain ⟨o, s1, hprep', hsim1, -, hsome⟩ :=
          prepare_sim refM mutM refP mutP rowsI hRows' hsim now
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s now = .ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, out2, _, q2, hemit', -, -, -, -, -, -, -, hsim2, hlt⟩ :=
          emit_sim refM mutM refP mutP rowsI hRows' hsim1 hready now out hout facts hf_send
        have hemit0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s1 now out = .ok (s'', out') := hemit
        rw [hemit0] at hemit'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hemit'
        obtain ⟨rfl, -⟩ := hemit'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt
      · -- unsent strictly decreases burst
        intro s l h now hd s' f s'' ⟨q, _, _, hsim⟩ hprep hunsent
        obtain ⟨o, s1, hprep', hsim1, -, hsome⟩ :=
          prepare_sim refM mutM refP mutP rowsI hRows' hsim now
        have hprep0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s now = .ok (some hd, s') := hprep
        rw [hprep0] at hprep'
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep'
        obtain ⟨rfl, rfl⟩ := hprep'
        obtain ⟨-, hready⟩ := hsome hd rfl
        obtain ⟨s2, _, q2, hunsent', -, -, -, -, -, hsim2, hlt⟩ :=
          unsent_sim refM mutM refP mutP rowsI hRows' hsim1 hready now f facts hf_send
        have hunsent0 :
            Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
              { coreconvertAsRefSelf_MetaSliceMetaInst := refM, coreconvertAsMutSelf_MetaSliceMetaInst := mutM,
                coreconvertAsRefSelf_PayloadSliceU8Inst := refP, coreconvertAsMutSelf_PayloadSliceU8Inst := mutP,
                fictionet_corelayerRowsSelf_RowsSocketInst := rowsI } s1 now f = .ok s'' := hunsent
        rw [hunsent0] at hunsent'
        simp only [Result.ok.injEq] at hunsent'
        subst hunsent'
        rw [hburst_eq hsim2, hburst_eq hsim]
        exact hlt

#print axioms udp_meets_rfc

end UdpLayerTop
