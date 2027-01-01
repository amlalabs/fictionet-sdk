import DhcpEngine.Effect.Client.Step
import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Valid
import DhcpEngine.Effect.Values.Address
import DhcpEngine.Effect.Values.Times
import DhcpEngine.Effect.Send.Defs
import DhcpEngine.Effect.Send.Message
import DhcpEngine.Effect.Send.Timers
import DhcpEngine.Effect.Client.Base
import DhcpEngine.Lemmas.Client.Steps.Fire
import DhcpEngine.Lemmas.Client.Steps.Input
import DhcpEngine.Top.Server.Rfc
import DhcpEngine.Top.Server.Should.Rfc
import DhcpEngine.Top.Server.Send.Rfc

/-! # The DHCPv4 engine against the RFC 2131 / 2132 / 6842 spec

Top-level acceptance theorems for `crates/engines/dhcp`, stated strictly in terms of
the Aeneas-translated Rust (`FictionetEngineDhcp`, `FictionetProtoDhcp`,
`FictionetCore`), the DHCP RFC specification (`rfc/dhcp`: `DhcpProtoSpec`,
`DhcpBehavior`), `core/verification` (`RingProofs`, `Machines.Storage.SliceLawful`), Aeneas,
and Lean core.
All conversions between translated types and RFC spec types are written as
`local notation`s so no statement names any helper definition from
`crates/engines/dhcp/verification/`. `EngineDhcpAcceptance.lean` checks every theorem here. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

local notation "specOctet " x:max => (⟨UScalar.bv x⟩ : UInt8)
local notation "specBytes " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l
local notation "u16Of " x:max => UInt16.ofNat (x).val
local notation "u32Of " x:max => UInt32.ofNat (x).val

local notation "ipOf " a:max => (u32Of (core.num.U32.from_be_bytes (a).octets))

local notation "be16Bytes " x:max =>
  ([UInt8.ofNat ((x).val / 256), UInt8.ofNat (x).val] : Dhcp.Bytes)

local notation "be32Bytes " x:max =>
  ([UInt8.ofNat ((x).val / 16777216), UInt8.ofNat ((x).val / 65536),
    UInt8.ofNat ((x).val / 256), UInt8.ofNat (x).val] : Dhcp.Bytes)

local notation "specDuration " d:max =>
  ((fun x : fictionet_engine_dhcp.Duration =>
    match x with
    | fictionet_engine_dhcp.Duration.Seconds n => Dhcp.Duration.seconds n.val
    | fictionet_engine_dhcp.Duration.Infinity => Dhcp.Duration.infinity) d)

local notation "specPhase " p:max =>
  ((fun x : Phase =>
    match x with
    | Phase.Init => Dhcp.ClientPhase.init
    | Phase.InitReboot => Dhcp.ClientPhase.initReboot
    | Phase.Selecting => Dhcp.ClientPhase.selecting
    | Phase.Requesting => Dhcp.ClientPhase.requesting
    | Phase.Bound => Dhcp.ClientPhase.bound
    | Phase.Renewing => Dhcp.ClientPhase.renewing
    | Phase.Rebinding => Dhcp.ClientPhase.rebinding
    | Phase.Rebooting => Dhcp.ClientPhase.rebooting
    | Phase.Informing => Dhcp.ClientPhase.informing
    | Phase.Informed => Dhcp.ClientPhase.informed
    | Phase.Stopped => Dhcp.ClientPhase.init) p)

local notation "specLease " l:max =>
  ({ addr := ipOf (l).configuration.address
     server := ipOf (l).server
     t1 := (l).t1.map UScalar.val
     t2 := (l).t2.map UScalar.val
     expiry := (l).expires.map UScalar.val } : Dhcp.Lease)

local notation "specTimesLease " yi:max t:max =>
  ({ addr := UInt32.ofNat (yi).val
     server := ipOf (t).server
     t1 := (t).t1.map UScalar.val
     t2 := (t).t2.map UScalar.val
     expiry := (t).expires.map UScalar.val } : Dhcp.Lease)

local notation "specKnownDest " kt:max ks:max =>
  (if kt then Dhcp.limitedBroadcast
   else match ks with | none => Dhcp.limitedBroadcast | some s => ipOf s)

local notation "specSelectDest " tr:max kt:max dd:max =>
  (if (tr > 1#u64) && kt then Dhcp.limitedBroadcast else ipOf dd)

local notation "specClientSend " self:max offer:max kind:max =>
  ((fun k : Kind =>
    match k with
    | Kind.Discover =>
      Dhcp.ClientSend.discover (specKnownDest (self).known_tried (self).config.known_server)
    | Kind.Select _ _ _ =>
      Dhcp.ClientSend.requestSelecting offer (u16Of (self).discover_secs)
        (specSelectDest (self).tries (self).known_tried (self).discover_destination)
        ((self).tries != 1#u64)
    | Kind.Reboot address => Dhcp.ClientSend.requestInitReboot (ipOf address)
    | Kind.Renew address server => Dhcp.ClientSend.requestRenewing (ipOf address) (ipOf server)
    | Kind.Rebind address => Dhcp.ClientSend.requestRebinding (ipOf address)
    | Kind.Inform address => Dhcp.ClientSend.inform (ipOf address)
    | Kind.Decline address server => Dhcp.ClientSend.decline (ipOf address) (ipOf server)
    | Kind.Release address server => Dhcp.ClientSend.release (ipOf address) (ipOf server)) kind)

local notation "hwOf " cfg:max => ((cfg).chaddr.val.take (cfg).hlen.val)

local notation "spanOf " vals:max sp:max =>
  (if (sp).start.val + (sp).length.val ≤ (vals).length then
    ((vals).drop (sp).start.val).take (sp).length.val
   else ([] : List U8))

local notation "clientIdOf " cfg:max vals:max =>
  ((fun c : Identifier =>
    match c with
    | Identifier.Absent => (none : Option (List U8))
    | Identifier.Hardware => some ((cfg).htype :: hwOf cfg)
    | Identifier.Octets sp => some (spanOf vals sp)) (cfg).client_id)

local notation "specSendMsg " cfg:max vals:max s:max =>
  ({ op := Dhcp.Op.bootRequest
     htype := specOctet (cfg).htype
     hlen := UInt8.ofNat (hwOf cfg).length
     hops := 0
     xid := u32Of (s).xid
     secs := u16Of (s).secs
     broadcast := (s).broadcast
     reservedFlags := 0
     ciaddr := ipOf (s).ciaddr
     yiaddr := 0
     siaddr := 0
     giaddr := 0
     chaddr := (specBytes (hwOf cfg)).take 16 ++
       List.replicate (16 - (hwOf cfg).length) 0
     sname := Dhcp.FieldContent.text []
     file := Dhcp.FieldContent.text []
     opts := fun c =>
       match c.toNat with
       | 50 => (s).requested_ip.map (fun x => specBytes x.octets.val)
       | 51 => (s).lease_time.map (fun d =>
           be32Bytes (match d with
             | fictionet_engine_dhcp.Duration.Seconds n => n
             | fictionet_engine_dhcp.Duration.Infinity => 4294967295#u32))
       | 53 => some [(match (s).kind with
           | SendType.Discover => Dhcp.MessageType.discover
           | SendType.Request => Dhcp.MessageType.request
           | SendType.Decline => Dhcp.MessageType.decline
           | SendType.Release => Dhcp.MessageType.release
           | SendType.Inform => Dhcp.MessageType.inform).code]
       | 54 => (s).server_id.map (fun x => specBytes x.octets.val)
       | 55 =>
         match (s).prl with
         | .Omitted => none
         | .Configured => (cfg).prl.map (fun sp => specBytes (spanOf vals sp))
         | .Filtered => (cfg).prl.map (fun sp => specBytes ((spanOf vals sp).filter
             (fun code : U8 => ((code != 51#u8) && (code != 58#u8)) && (code != 59#u8))))
       | 56 =>
         match (s).diagnostic with
         | Diagnostic.None => none
         | Diagnostic.InUse =>
           some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101]
         | Diagnostic.Released =>
           some [82, 101, 108, 101, 97, 115, 101, 100]
       | 57 => if (s).extras then some (be16Bytes (cfg).maximum_size) else none
       | 60 => if (s).extras then (cfg).vendor_class.map (fun sp => specBytes (spanOf vals sp))
           else none
       | 61 => (clientIdOf cfg vals).map (fun v => specBytes v)
       | _ => none } : Dhcp.Message)

local notation "specSendDest " s:max =>
  ({ srcIp := some (ipOf (s).source)
     dstIp := ipOf (s).destination
     dstPort := Dhcp.serverPort
     linkBroadcast := (s).link_broadcast
     linkDst := none } : Dhcp.Dest)

local notation "specNeedsBcast " cfg:max kind:max =>
  ((fun k : Kind =>
    match k with
    | Kind.Discover | Kind.Select _ _ _ | Kind.Reboot _ =>
      !(cfg).can_receive_unconfigured_unicast || (cfg).hlen == 0#u8
    | Kind.Renew _ _ | Kind.Rebind _ | Kind.Inform _ | Kind.Decline _ _ | Kind.Release _ _ =>
      false) kind)

local notation "specFactsMatch " facts:max ack:max =>
  ((facts).server_id.map (fun s => u32Of s) = (ack).serverId ∧
   (facts).lease_time.map (fun d => specDuration d) = (ack).durationOpt 51 ∧
   (facts).renewal.map (fun d => specDuration d) = (ack).durationOpt 58 ∧
   (facts).rebinding.map (fun d => specDuration d) = (ack).durationOpt 59 ∧
   (facts).mask.map (fun m => u32Of m) = (ack).addrOpt 1)

local notation "specServerDest " d:max =>
  ({ srcIp := some (u32Of (d).src_ip)
     dstIp := u32Of (d).dst_ip
     dstPort := (d).dst_port.val
     linkBroadcast := (d).link_broadcast
     linkDst := (d).link_dst.map (fun v => specBytes v.val) } : Dhcp.Dest)

local notation "clientRefines " inst:max self:max s:max =>
  ((s).phase = specPhase (self).phase ∧
   (s).htype = specOctet (self).config.htype ∧
   (s).hw = specBytes (hwOf (self).config) ∧
   (∀ vals : Slice U8,
     (inst).coreconvertAsRefSelf_ValuesSliceU8Inst.as_ref (self).values = ok vals →
     (s).clientId = (clientIdOf (self).config vals.val).map (fun v => specBytes v)) ∧
   (s).xid = u32Of (self).xid ∧
   (s).lease = (self).lease.map (fun l => specLease l) ∧
   ((self).phase = Phase.Informing →
     (s).informAddr = (self).inform_address.map (fun a => ipOf a)))

local notation "offersLawful " inst:max =>
  Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_OffersSliceOptionOfferInst
    (inst).coreconvertAsMutSelf_OffersSliceOptionOfferInst

local notation "outputsLawful " inst:max =>
  Machines.Storage.SliceLawful (inst).coreconvertAsRefSelf_OutputsSliceOptionOutputInst
    (inst).coreconvertAsMutSelf_OutputsSliceOptionOutputInst

local notation "outputsHold " inst:max N:max q:max xs:max =>
  RingProofs.Holds (inst).coreconvertAsRefSelf_OutputsSliceOptionOutputInst N q xs

local notation "specServerKey " k:max =>
  ((fun x : server.ClientKey =>
    match x with
    | server.ClientKey.ClientId v => Dhcp.ClientKey.clientId (specBytes v.val)
    | server.ClientKey.Hw h v => Dhcp.ClientKey.hw (specOctet h) (specBytes v.val)) k)

local notation "specServerBinding " b:max =>
  ({ addr := u32Of (b).address
     expiry := (b).expires.map (fun t => t.val / 1000)
     t1 := none
     t2 := none
     params := fun _ => none
     released := match (b).activity with
       | server.Activity.Active => false
       | server.Activity.Inactive => true } : Dhcp.Binding)

local notation "specServerDb " sub:max s:max =>
  ({ binding := fun k =>
       ((s).bindings.val.find? (fun b =>
         decide (Dhcp.ClientKey.scoped sub (specServerKey b.key) = k))).map
         (fun b => specServerBinding b)
     unavailable := fun a => ∃ u ∈ (s).unavailable.val, u32Of u = a
     offered := fun a =>
       ((s).offers.val.find? (fun o => decide (u32Of o.address = a))).map
         (fun o => Dhcp.ClientKey.scoped sub (specServerKey o.key))
     declinedAt := fun _ => none } : Dhcp.ServerDb)

local notation "specServerReplyMsg " r:max =>
  ((fun x : server.Reply =>
    ({ op := Dhcp.Op.bootReply
       htype := specOctet x.htype
       hlen := UInt8.ofNat x.hw_addr.val.length
       hops := 0
       xid := u32Of x.xid
       secs := 0
       broadcast := x.broadcast
       reservedFlags := 0
       ciaddr := u32Of x.ciaddr
       yiaddr := u32Of x.yiaddr
       siaddr := u32Of x.siaddr
       giaddr := u32Of x.giaddr
       chaddr := (specBytes x.hw_addr.val).take 16 ++
         List.replicate (16 - x.hw_addr.val.length) 0
       sname := Dhcp.FieldContent.text (specBytes x.server_name.val)
       file := Dhcp.FieldContent.text (specBytes x.boot_file.val)
       opts := fun c =>
         match c.toNat with
         | 51 => x.lease_time.map (fun d : fictionet_engine_dhcp.Duration =>
             be32Bytes (match d with
               | fictionet_engine_dhcp.Duration.Seconds n => n
               | fictionet_engine_dhcp.Duration.Infinity => 4294967295#u32))
         | 53 => some [(match x.kind with
             | server.ReplyType.Offer => Dhcp.MessageType.offer
             | server.ReplyType.Ack => Dhcp.MessageType.ack
             | server.ReplyType.Nak => Dhcp.MessageType.nak).code]
         | 54 => some (be32Bytes x.server_id)
         | 56 => x.diagnostic.map (fun v : alloc.vec.Vec U8 => specBytes v.val)
         | 58 => x.renewal_time.map (fun d : fictionet_engine_dhcp.Duration =>
             be32Bytes (match d with
               | fictionet_engine_dhcp.Duration.Seconds n => n
               | fictionet_engine_dhcp.Duration.Infinity => 4294967295#u32))
         | 59 => x.rebinding_time.map (fun d : fictionet_engine_dhcp.Duration =>
             be32Bytes (match d with
               | fictionet_engine_dhcp.Duration.Seconds n => n
               | fictionet_engine_dhcp.Duration.Infinity => 4294967295#u32))
         | 61 => x.client_id.map (fun v : alloc.vec.Vec U8 => specBytes v.val)
         | _ => (x.parameters.val.find? (fun p : Parameter => decide (specOctet p.code = c))).map
             (fun _ => [0]) } : Dhcp.Message)) r)

/-! ## 1. Wire decoding, option validation, and address usability -/

/-- `Received.new` accepts a payload iff `Dhcp.decode` succeeds with no `opMismatch`
deviation, matching every fixed header field, overload, and message type. -/
theorem received_new_rfc (B : Type)
    (asRef : core.convert.AsRef B (Slice U8)) (payload : B) (sl : Slice U8)
    (href : asRef.as_ref payload = ok sl) :
    ∃ r, Received.new asRef payload = ok r ∧
      match r with
      | some recv =>
        recv.payload = payload ∧
        dhcp.decode sl = ok (.Ok recv.reading) ∧
        ∃ rd, Dhcp.decode (specBytes sl.val) = .ok rd ∧
          Dhcp.Deviation.opMismatch ∉ rd.deviations ∧
          Dhcp.OverloadIs (specBytes sl.val) (match recv.reading.overload with
            | .None => none
            | .File => some Dhcp.Overload.file
            | .Sname => some Dhcp.Overload.sname
            | .Both => some Dhcp.Overload.both) ∧
          rd.msg.msgType = some (match recv.reading.kind with
            | .Discover => .discover | .Offer => .offer | .Request => .request
            | .Decline => .decline | .Ack => .ack | .Nak => .nak
            | .Release => .release | .Inform => .inform) ∧
          rd.msg.op = (if recv.reading.header.op = 1#u8 then .bootRequest else .bootReply) ∧
          rd.msg.htype = specOctet recv.reading.header.htype ∧
          rd.msg.hlen = specOctet recv.reading.header.hlen ∧
          rd.msg.hops = specOctet recv.reading.header.hops ∧
          rd.msg.xid = u32Of recv.reading.header.xid ∧
          rd.msg.secs = u16Of recv.reading.header.secs ∧
          rd.msg.broadcast = decide (32768 ≤ recv.reading.header.flags.val) ∧
          rd.msg.reservedFlags = UInt16.ofNat (recv.reading.header.flags.val % 32768) ∧
          rd.msg.ciaddr = u32Of recv.reading.header.ciaddr ∧
          rd.msg.yiaddr = u32Of recv.reading.header.yiaddr ∧
          rd.msg.siaddr = u32Of recv.reading.header.siaddr ∧
          rd.msg.giaddr = u32Of recv.reading.header.giaddr
      | none =>
        (∃ e, Dhcp.decode (specBytes sl.val) = .error e) ∨
        (∃ rd, Dhcp.decode (specBytes sl.val) = .ok rd ∧
          Dhcp.Deviation.opMismatch ∈ rd.deviations) :=
  DhcpEngineValues.received_new_spec asRef payload sl href

/-- `values.valid` matches RFC 2132 `Dhcp.isConfigParam` (excluding timer options 58/59)
and `Dhcp.Kind.decode` (including `Dhcp.Kind.lengthOk`) for every DHCP-sized option value. -/
theorem values_valid_rfc (code : U8) (value : Slice U8) (h : value.val.length ≤ 65507) :
    values.valid code value =
      ok ((Dhcp.isConfigParam (specOctet code) && (specOctet code != 58) &&
          (specOctet code != 59)) &&
        ((Dhcp.kindOf (specOctet code)).bind
          (fun k => k.decode (specBytes value.val))).isSome) :=
  DhcpEngineValues.values_valid_spec_dhcp code value h

/-- `host_address` matches `Dhcp.hostAddress` on every 32-bit IPv4 address. -/
theorem host_address_rfc (a : U32) :
    host_address a = ok (Dhcp.hostAddress (u32Of a)) :=
  DhcpEngineValues.host_address_spec a

/-- `usable` matches `Dhcp.usableAddress` on every IPv4 address and optional subnet mask. -/
theorem usable_address_rfc (a : U32) (mask : Option U32) :
    usable a mask = ok (Dhcp.usableAddress (u32Of a) (mask.map (fun m => u32Of m))) :=
  DhcpEngineValues.usable_spec a mask

/-! ## 2. Outgoing client messages (`Client.message`) -/

local macro "factsMatch_of " h:term : term =>
  `(by
     obtain ⟨h1, h2, h3, hr⟩ := $h
     obtain ⟨h4, h5⟩ := hr
     exact ({ server_id := h1, lease_time := h2, renewal := h3, rebinding := h4, mask := h5 } :
       DhcpEngineValues.FactsMatch _ _))

local macro "clientRefines_of " h:term : term =>
  `(by
     obtain ⟨h1, h2, h3, hr⟩ := $h
     obtain ⟨h4, h5, h6, h7⟩ := hr
     exact ({ phase := h1, htype := h2, hw := h3, client_id := h4,
              xid := h5, lease := h6, inform_addr := h7 } :
       DhcpEngineClient.ClientRefines _ _ _))

local notation "clientRefines_to " h:max =>
  ⟨(h).phase, (h).htype, (h).hw, ⟨(h).client_id, (h).xid, (h).lease, (h).inform_addr⟩⟩

section ClientRfc

variable (B E M O Q V W S : Type)

/-- Every outgoing message built by `Client.message` satisfies `Dhcp.ClientSendMust`
(RFC 2131 §2, §3, §4.3.2 Table 4, §4.4 Table 5). -/
theorem client_message_must_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : Slice U8)
    (hoffer : ∀ xid server address, kind = .Select xid server address →
      offer.serverId = some (ipOf server) ∧
      offer.yiaddr = ipOf address ∧
      offer.xid = u32Of xid)
    (hmsg : Client.message asRef cl inst self kind = ok send) :
    Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes (hwOf self.config))
      (specClientSend self offer kind)
      (specSendMsg self.config vals.val send) := by
  have must := DhcpEngineSend.message_client_send_must asRef cl inst self kind offer send vals.val
    hoffer hmsg
  cases kind <;> simp only [DhcpEngineSend.kindToClientSend, DhcpEngineSend.ipOf_knownDest,
    DhcpEngineSend.ipOf_selectDest] at must <;> exact must

/-- Every outgoing message built by `Client.message` satisfies `Dhcp.ClientDestOk`
(RFC 2131 §3.1, §4.1, §4.3.2, §4.4.1–§4.4.4). -/
theorem client_message_dest_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hsrv : ∀ a s, (kind = .Renew a s ∨ kind = .Release a s) → ipOf s ≠ Dhcp.limitedBroadcast)
    (hmsg : Client.message asRef cl inst self kind = ok send) :
    Dhcp.ClientDestOk (specClientSend self offer kind)
      (self.config.known_server.map (fun x => ipOf x))
      (specSendDest send) := by
  have dest := DhcpEngineSend.message_client_dest_ok asRef cl inst self kind offer send hknown hsrv
    hmsg
  cases kind <;> simp only [DhcpEngineSend.kindToClientSend, DhcpEngineSend.ipOf_knownDest,
    DhcpEngineSend.ipOf_selectDest] at dest <;> exact dest

/-- Every outgoing message built by `Client.message` satisfies `Dhcp.ClientSendShould`
and `Dhcp.VendorClassShould` (RFC 2131 §3.5, §4.1, §4.2, §4.4.3, Table 5). -/
theorem client_message_should_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (vals : Slice U8)
    (hinform : ∀ a, kind = .Inform a → self.discover_sent = false)
    (hmsg : Client.message asRef cl inst self kind = ok send) :
    Dhcp.ClientSendShould (specNeedsBcast self.config kind)
      (specClientSend self offer kind)
      (specSendMsg self.config vals.val send) ∧
    Dhcp.VendorClassShould (self.config.vendor_class.map (fun sp => specBytes (spanOf vals.val sp)))
      (specClientSend self offer kind)
      (specSendMsg self.config vals.val send) := by
  have both := And.intro
    (DhcpEngineSend.message_client_send_should asRef cl inst self kind offer send vals.val hinform
      hmsg)
    (DhcpEngineSend.message_vendor_class_should asRef cl inst self kind offer send vals.val hmsg)
  cases kind <;> simp only [DhcpEngineSend.kindToClientSend, DhcpEngineSend.ipOf_knownDest,
    DhcpEngineSend.ipOf_selectDest] at both <;> exact both

/-! ## 3. Lease timing, fuzzing, backoff, and restart delays -/

/-- `Client.times` computes T1/T2/expiry satisfying `Dhcp.LeaseFromWithMin`
for `self.config.lease_seconds_min` (recovering strict RFC 2131 §4.4.5
`Dhcp.LeaseFrom` when `lease_seconds_min = 0`) and
`Dhcp.LeaseTimesShouldWithMin 0`, or rejects exactly when no lease satisfies
`Dhcp.LeaseFromWithMin`. -/
theorem client_times_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (yiaddr : U32) (facts : Facts) (ack : Dhcp.Message)
    (hreq : self.request_at.val ≤ 2 ^ 62)
    (hyi : u32Of yiaddr = ack.yiaddr)
    (hfacts : specFactsMatch facts ack) :
    ∃ r, Client.times asRef cl inst self yiaddr facts = ok r ∧
      match r with
      | some t =>
        Dhcp.LeaseFromWithMin self.config.lease_seconds_min.val self.request_at.val ack
          (specTimesLease yiaddr t) ∧
        (self.config.lease_seconds_min = 0#u32 →
          Dhcp.LeaseFrom self.request_at.val ack (specTimesLease yiaddr t)) ∧
        Dhcp.LeaseTimesShouldWithMin self.config.lease_seconds_min.val 0 self.request_at.val ack
          (specTimesLease yiaddr t)
      | none =>
        ¬ ∃ l, Dhcp.LeaseFromWithMin self.config.lease_seconds_min.val self.request_at.val ack l := by
  obtain ⟨r, hr, hpost⟩ :=
    DhcpEngineValues.times_spec asRef cl inst self yiaddr facts ack hreq hyi (factsMatch_of hfacts)
  refine ⟨r, hr, ?_⟩
  cases r with
  | none =>
    rintro ⟨l, hl⟩
    obtain ⟨-, hsid, hus, ⟨hexp, -, hhost⟩⟩ := hl
    apply hpost
    refine ⟨fun h => ?_, ⟨l.server, hsid, hhost⟩, hus⟩
    rw [h] at hexp
    exact hexp
  | some t =>
    refine ⟨hpost.1, fun h0 => ?_, hpost.2.1⟩
    have h0v : self.config.lease_seconds_min.val = 0 := by rw [h0]; rfl
    exact (Dhcp.leaseFromWithMin_zero_iff _ _ _).mp (h0v ▸ hpost.1)

/-- `Client.fuzz` preserves `Dhcp.LeaseFrom` and `Dhcp.LeaseTimesOk` of a lease whose
timers are in order, and achieves `Dhcp.LeaseTimesShould` within the quarter-margin
radius. -/
theorem client_fuzz_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (entInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (yiaddr : U32) (facts : Facts) (times : Times) (sentAt : Nat) (ack : Dhcp.Message)
    (hbounded : ∀ u, ∃ x, entInst.bounded entropy self.entropy_index u = ok x)
    (hfacts : specFactsMatch facts ack)
    (hfrom : Dhcp.LeaseFrom sentAt ack (specTimesLease yiaddr times))
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hshould0 : Dhcp.LeaseTimesShould 0 sentAt ack (specTimesLease yiaddr times)) :
    let radius := match times.t1, times.t2, times.expires with
      | some a, some b, some c => min (b.val - a.val) (c.val - b.val) / 4
      | _, _, _ => 0
    ∃ fuzzed, Client.fuzz asRef cl inst entInst self entropy facts times = ok fuzzed ∧
      Dhcp.LeaseFrom sentAt ack (specTimesLease yiaddr fuzzed) ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      Dhcp.LeaseTimesShould radius sentAt ack (specTimesLease yiaddr fuzzed) :=
  DhcpEngineValues.fuzz_lease_spec asRef cl inst entInst self entropy yiaddr facts times
    sentAt ack hbounded (factsMatch_of hfacts) hfrom hok hshould0

/-- `Client.schedule_retry` obeys RFC 2131 §4.1 `Dhcp.BackoffShould`. -/
theorem client_backoff_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (entInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hdraw : ∃ x, entInst.bounded entropy self.entropy_index 2000#u64 = ok x) :
    ∃ self' t,
      Client.schedule_retry asRef cl inst entInst self entropy = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.BackoffShould (if self.tries.val = 0 then 0 else self.tries.val - 1)
        (t.val - self.now.val) := by
  obtain ⟨r⟩ :=
    DhcpEngineSend.schedule_retry_backoff asRef cl inst entInst self entropy hnow (by omega) hdraw
  exact ⟨r.client', r.next_at, r.result, ⟨r.next_at_eq, r.backoff_should⟩⟩

/-- `Client.schedule_retry` and `Client.new_transaction` (with random
identifiers)
jointly satisfy RFC 2131 §4.1 `Dhcp.ClientRandomMust` (`Dhcp.BackoffMust` and
`Dhcp.XidMapMust`) when driven by a uniform 32-bit entropy source. -/
theorem client_random_must_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hpol : self.config.sequential_identifiers = false) :
    let ent : Entropy UInt32 :=
      { word := fun (w : UInt32) _ => ok (⟨w.toBitVec⟩ : U32)
        bounded := fun (w : UInt32) _ _ =>
          ok (if w.toNat % 2 = 0 then 1000#u64 else 2000#u64) }
    ∃ (pol : Dhcp.Backoff) (xidOf : UInt32 → UInt32),
      (∀ k w, ∃ s' t,
        Client.schedule_retry asRef cl inst ent
          { self with tries := match min k 4 with
              | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 } w = ok s' ∧
        s'.next_at = some t ∧
        t.val - self.now.val = pol k w) ∧
      (∀ w, ∃ s',
        Client.new_transaction asRef cl inst ent self w = ok s' ∧
        u32Of s'.xid = xidOf w) ∧
      Dhcp.ClientRandomMust pol xidOf := by
  intro ent
  exact DhcpEngineSend.client_random_must_spec asRef cl inst self hnow hent hpol ent
    (fun _ _ => rfl) (fun _ _ _ => rfl)

/-- `Client.schedule_renewal` obeys RFC 2131 §4.4.5 `Dhcp.RenewWaitShould`. -/
theorem client_renewal_wait_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E) (tg : U64)
    (hbound : self.now.val + max ((tg.val - self.now.val) / 2) 60000 ≤ U64.max) :
    ∃ self' t,
      Client.schedule_renewal asRef cl inst EInst self entropy (some tg) = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.RenewWaitShould self.now.val tg.val (t.val - self.now.val) := by
  obtain ⟨self', t, h, ⟨-, hnext, hrw⟩⟩ :=
    DhcpEngineSend.schedule_renewal_wait asRef cl inst EInst self entropy tg hbound
  exact ⟨self', t, h, ⟨hnext, hrw⟩⟩

/-- `Client.restart` obeys `Dhcp.StartDelayShould` (`delay = 0`) and
`Dhcp.DeclineRestartShould` (`delay = 10000`). -/
theorem client_restart_delay_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (hofferslaw : offersLawful inst)
    (entInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (hnow : self.now.val + 20000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, entInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    (∃ self0 t0,
      Client.restart asRef cl inst entInst self entropy 0#u64 = ok self0 ∧
      self0.next_at = some t0 ∧
      Dhcp.StartDelayShould self.now.val t0.val) ∧
    (∃ self10 t10,
      Client.restart asRef cl inst entInst self entropy 10000#u64 = ok self10 ∧
      self10.next_at = some t10 ∧
      Dhcp.DeclineRestartShould self.now.val t10.val) :=
  DhcpEngineSend.restart_delay_should asRef cl inst hofferslaw entInst self entropy hnow hent hdraw

/-! ## 4. Client state-machine transitions (`Client.timer`, `Client.step`, `Client.fire`, `Client.input`, `Client.take_above`) -/

/-- RFC 2131 §3.7, §4.4.5 (`Dhcp.ClientExpiryMust`) directly on `Client.timer`:
for ANY client state refining `s`, whatever timer `t` `Client.timer` chooses,
the corresponding event at `self.now` obeys `Dhcp.ClientExpiryMust s` because an
expired lease forces `Timer.Expire` above every other timer. -/
theorem client_expiry_must_rfc
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (self : Client B M O Q V W S) (s : Dhcp.ClientState) (offer : Dhcp.Message) (t : Timer)
    (href : clientRefines inst self s)
    (ht : Client.timer asRef cl inst self = ok (some t)) :
    Dhcp.ClientExpiryMust s
      ((fun x : Timer =>
        match x with
        | Timer.Expire => .expire self.now.val
        | Timer.CandidateExpire => .expire self.now.val
        | Timer.Rebind => .timeT2 self.now.val
        | Timer.Renew => .timeT1 self.now.val
        | Timer.Choose => .select offer self.now.val
        | Timer.Start => .boot none self.now.val
        | Timer.Retry => .retransmit self.now.val
        | Timer.GiveUp => .giveUp self.now.val) t) :=
  DhcpEngineClient.timer_expiry_must_spec asRef cl inst self s offer t (clientRefines_of href) ht

/-- `Client.step` on an expiring lease transitions to `Init`, clears `lease`, emits
`StopAddress`, preserves `clientRefines`, and witnesses `Dhcp.ClientStep` (`.expire`). -/
theorem client_step_expire_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (hofferslaw : offersLawful inst) (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E) (now : fictionet_core.Time)
    (l : Lease B) (exp : U64) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs) (hroom : xs.length < N)
    (hl : self.lease = some l) (hexp : l.expires = some exp)
    (hstart : self.config.opened_ms.val + self.now.val ≤ now.micros.val / 1000)
    (hn : now.micros.val / 1000 - self.config.opened_ms.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hdue : exp.val ≤ now.micros.val / 1000 - self.config.opened_ms.val)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : clientRefines inst self s)
    (huse : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' q' s',
      Client.step asRef cl inst EInst self now entropy = ok (true, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.now.val = now.micros.val / 1000 - self.config.opened_ms.val ∧
      self'.outputs = q' ∧
      outputsHold inst N q' (xs ++ [.Notice (.StopAddress l.configuration.address)]) ∧
      Dhcp.ClientStep s (.expire self'.now.val) s' [] :=
  by
    obtain ⟨elapsed, read, clock⟩ := DhcpEffect.elapsed_of_le asRef cl inst self now hstart
    rw [← clock] at hn hdue ⊢
    obtain ⟨r⟩ := DhcpEngineClient.tick_expire_spec asRef cl inst hofferslaw EInst self entropy elapsed l exp xs
      ⟨houtslaw, hq⟩ hroom hl hexp hn he htries hdue x hb s (clientRefines_of href) huse
    have step := DhcpEffect.step_of_advance asRef cl inst EInst self r.client' now elapsed entropy read r.result
    exact ⟨r.client', r.outputs, r.state', ⟨step, clientRefines_to r.refines, r.phase,
        ⟨r.lease, r.now, r.outputs_eq, ⟨r.queue_holds.2, r.step⟩⟩⟩⟩

/-- `Client.fire` in `Bound` at T1 transitions to `Renewing`, unicasts a renewal
request to `l.server`, preserves `clientRefines`, and satisfies `Dhcp.ClientStep`
(`.timeT1`), `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk`
on the engine's actual emitted `send`. -/
theorem client_fire_renew_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (t1 : U64) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs) (hroom : xs.length < N)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hsrv : ipOf l.server ≠ Dhcp.limitedBroadcast)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map UScalar.val) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hdraw : l.t2 = none → ∀ i : U64, i.val = self.entropy_index.val + 1 →
      ∃ x, EInst.bounded entropy i 2000#u64 = ok x)
    (s : Dhcp.ClientState) (href : clientRefines inst self s) :
    ∃ self' send q' s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Renewing ∧
      self'.outputs = q' ∧
      outputsHold inst N q' (xs ++ [.Send send]) ∧
      send.destination = l.server ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT1 self.now.val) s'
        [(.requestRenewing (specLease l).addr (specLease l).server,
          specSendMsg self.config vals.val send)] ∧
      Dhcp.ClientTimersMust s (.timeT1 self.now.val) s' ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes (hwOf self.config))
        (.requestRenewing (specLease l).addr (specLease l).server)
        (specSendMsg self.config vals.val send) ∧
      Dhcp.ClientDestOk (.requestRenewing (specLease l).addr (specLease l).server)
        (self.config.known_server.map (fun x => ipOf x))
        (specSendDest send) :=
  by
    obtain ⟨r⟩ := DhcpEngineClient.fire_renew_spec asRef cl inst EInst self entropy l t1 xs
      ⟨houtslaw, hq⟩ hroom hp hl hc vals hknown hsrv hn he hnotexp ht1 hdue ht2b hexpb w hw hdraw s
      (clientRefines_of href)
    exact ⟨r.client', r.send, r.outputs,
      ⟨r.state', r.result, clientRefines_to r.refines,
        ⟨r.phase, r.outputs_eq, r.queue_holds.2,
          ⟨r.send_destination, r.send_ciaddr, r.step,
            ⟨r.timers_must, r.send_must, r.dest_ok⟩⟩⟩⟩⟩

/-- `Client.fire` in `Renewing` at T2 transitions to `Rebinding`, broadcasts a rebind
request, preserves `clientRefines`, and satisfies `Dhcp.ClientStep` (`.timeT2`),
`Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the
engine's actual emitted `send`. -/
theorem client_fire_rebind_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (t2 : U64) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs) (hroom : xs.length < N)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map UScalar.val) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hdraw : l.expires = none → ∀ i : U64, i.val = self.entropy_index.val + 1 →
      ∃ x, EInst.bounded entropy i 2000#u64 = ok x)
    (s : Dhcp.ClientState) (href : clientRefines inst self s) :
    ∃ self' send q' s',
      Client.fire asRef cl inst EInst self entropy = ok (true, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Rebinding ∧
      self'.outputs = q' ∧
      outputsHold inst N q' (xs ++ [.Send send]) ∧
      ipOf send.destination = Dhcp.limitedBroadcast ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT2 self.now.val) s'
        [(.requestRebinding (specLease l).addr,
          specSendMsg self.config vals.val send)] ∧
      Dhcp.ClientTimersMust s (.timeT2 self.now.val) s' ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes (hwOf self.config))
        (.requestRebinding (specLease l).addr)
        (specSendMsg self.config vals.val send) ∧
      Dhcp.ClientDestOk (.requestRebinding (specLease l).addr)
        (self.config.known_server.map (fun x => ipOf x))
        (specSendDest send) :=
  by
    obtain ⟨r⟩ := DhcpEngineClient.fire_rebind_spec asRef cl inst EInst self entropy l t2 xs
      ⟨houtslaw, hq⟩ hroom hp hl hc vals hknown hn he hnotexp ht2 hdue ht2b hexpb w hw hdraw s
      (clientRefines_of href)
    exact ⟨r.client', r.send, r.outputs,
      ⟨r.state', r.result, clientRefines_to r.refines,
        ⟨r.phase, r.outputs_eq, r.queue_holds.2,
          ⟨(DhcpEngineSend.ipOf_eq_limitedBroadcast _).mpr r.send_destination,
            r.send_ciaddr, r.step,
            ⟨r.timers_must, r.send_must, r.dest_ok⟩⟩⟩⟩⟩

/-- `Client.input` on a matching `DHCPNAK` transitions to `Init`, drops `lease`/
`chosen`/`remembered`, preserves `clientRefines`, and witnesses `Dhcp.ClientStep`
(`.recv` NAK). -/
theorem client_input_nak_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (hofferslaw : offersLawful inst) (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (message : Received B) (sl : Slice U8) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs) (hroom : xs.length < N)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (hlaw : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ScratchSliceU8Inst
      inst.coreconvertAsMutSelf_ScratchSliceU8Inst)
    (hscr : ∀ sc, inst.coreconvertAsRefSelf_ScratchSliceU8Inst.as_ref self.scratch = ok sc →
      sl.val.length ≤ sc.val.length)
    (hvlaw : Machines.Storage.SliceLawful inst.coreconvertAsRefSelf_ValuesSliceU8Inst
      inst.coreconvertAsMutSelf_ValuesSliceU8Inst)
    (hp : self.phase = Phase.Requesting ∨ self.phase = Phase.Rebooting ∨
          self.phase = Phase.Renewing ∨ self.phase = Phase.Rebinding)
    (hkind : message.reading.kind = dhcp.MessageType.Nak)
    (hxid : message.reading.header.xid = self.xid)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnak : self.nak_backoff_ms.val ≤ 2 ^ 62)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : clientRefines inst self s)
    (hmatchIn : ∀ rd : Dhcp.Reading, Dhcp.decode (specBytes sl.val) = .ok rd → s.matches rd.msg) :
    ∃ rd self' t s',
      Dhcp.decode (specBytes sl.val) = .ok rd ∧
      Client.input asRef cl inst EInst self entropy message = ok self' ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.chosen = none ∧
      self'.remembered = none ∧
      self'.next_at = some t ∧
      self.now.val + 1000 ≤ t.val ∧
      Dhcp.ClientStep s (.recv rd.msg false self.now.val) s' [] := by
  obtain ⟨r⟩ := DhcpEngineClient.input_nak_spec asRef cl inst hofferslaw EInst self entropy message sl xs
    ⟨houtslaw, hq⟩ hroom hasRef hdec hlaw hscr hvlaw hp hkind hxid hn he hnak x hb s (clientRefines_of href) hmatchIn
  exact ⟨r.decoded, r.client', r.next_at,
    ⟨r.state', r.decode_ok, r.result,
      ⟨clientRefines_to r.refines, r.phase, r.lease,
        ⟨r.chosen, r.remembered, r.next_at_eq, ⟨r.delay_lo, r.step⟩⟩⟩⟩⟩

/-- `Client.take_above` with `ProbeResult.Clear` binds the candidate lease to `Bound`,
queues `Initialized` + `AnnounceAddress`, preserves `clientRefines`, and witnesses
`Dhcp.ClientStep` (`.recv` ACK) and `Dhcp.ClientAnnounceShould`. -/
theorem client_probe_clear_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (hofferslaw : offersLawful inst) (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hcl : ∀ b : B, cl.clone b = ok b)
    (hq : outputsHold inst N self.outputs xs)
    (hOUT : 6 ≤ N) (hlen : xs.length + 6 ≤ N)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (hnotexp : Dhcp.ltT (some self.now.val) (cand.expires.map UScalar.val) = true)
    (hnott2 : Dhcp.ltT (some self.now.val) (cand.t2.map UScalar.val) = true)
    (hnott1 : Dhcp.ltT (some self.now.val) (cand.t1.map UScalar.val) = true)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : clientRefines inst self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hlo : s.LeaseOf ack (specLease cand))
    (hnoReuse : s.phase = .rebooting → (specLease cand).addr ∉ s.noReuse) :
    ∃ self' q' s',
      Client.take_above asRef cl inst EInst self entropy (.Probe cand.configuration.address .Clear) =
        ok (Answer.Consumed, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Bound ∧
      self'.lease = some cand ∧
      self'.candidate = none ∧
      self'.outputs = q' ∧
      (outputsHold inst N q' (xs ++ [.Notice (.Initialized cand.configuration),
          .AnnounceAddress cand.configuration.address]) ∨
        ∃ old, self.previous_address = some old ∧ old ≠ cand.configuration.address ∧
          outputsHold inst N q' (xs ++ [.Notice (.Initialized cand.configuration),
            .AnnounceAddress cand.configuration.address,
            .Notice (.AddressChanged old cand.configuration.address)])) ∧
      Dhcp.ClientStep s (.recv ack false self.now.val) s' [] ∧
      Dhcp.ClientAnnounceShould (fun a => a = ipOf cand.configuration.address) s
        (.recv ack false self.now.val) s' :=
  by
    obtain ⟨r⟩ := DhcpEngineClient.probe_clear_spec asRef cl inst hofferslaw EInst self entropy cand xs
      hcl ⟨houtslaw, hq⟩ hOUT hlen hn he htries hcand hnotexp hnott2 hnott1 s ack (clientRefines_of href)
      hsp hsm hmt hlo hnoReuse
    exact ⟨r.client', r.outputs, r.state', ⟨r.result, clientRefines_to r.refines, r.phase,
        ⟨r.lease, r.candidate, r.outputs_eq,
          ⟨r.queue_holds.imp And.right fun ⟨old, was, new, holds⟩ => ⟨old, was, new, holds.2⟩, r.step,
            r.announce_should⟩⟩⟩⟩

/-- `Client.take_above` with `ProbeResult.InUse` sends `DHCPDECLINE`, restarts after at least
10 s (`Dhcp.DeclineRestartShould`), preserves `clientRefines`, and satisfies
`Dhcp.ClientStep` (`ackDecline`), `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on
the engine's actual emitted `send`. -/
theorem client_probe_in_use_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (hofferslaw : offersLawful inst) (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs)
    (hOUT : 6 ≤ N) (hlen : xs.length + 6 ≤ N)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val + 1 ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (x : U64) (hb : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      EInst.bounded entropy ei 9000#u64 = ok x)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : clientRefines inst self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hleaseOf : s.LeaseOf ack (specLease cand))
    (hsrv : ack.serverId = some (ipOf cand.server)) :
    ∃ self' send q' t s',
      Client.take_above asRef cl inst EInst self entropy (.Probe cand.configuration.address .InUse) =
        ok (Answer.Consumed, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.candidate = none ∧
      self'.next_at = some t ∧
      Dhcp.DeclineRestartShould self.now.val t.val ∧
      self'.outputs = q' ∧
      outputsHold inst N q' (xs ++ [.Send send]) ∧
      send.kind = SendType.Decline ∧
      send.requested_ip = some cand.configuration.address ∧
      send.server_id = some cand.server ∧
      Dhcp.ClientStep s (.recv ack true self.now.val) s'
        [(.decline ack.yiaddr (ipOf cand.server),
          specSendMsg self.config vals.val send)] ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes (hwOf self.config))
        (.decline ack.yiaddr (ipOf cand.server))
        (specSendMsg self.config vals.val send) ∧
      Dhcp.ClientDestOk (.decline ack.yiaddr (ipOf cand.server))
        (self.config.known_server.map (fun x => ipOf x))
        (specSendDest send) ∧
      (send.xid = w ∨
        (self.config.sequential_identifiers = true ∧
          ∃ prev, self.last_xid = some prev ∧ send.xid = U32.wrapping_add prev 1#u32)) :=
  by
    obtain ⟨r⟩ := DhcpEngineClient.probe_in_use_spec asRef cl inst hofferslaw EInst self entropy cand xs
      ⟨houtslaw, hq⟩ hOUT hlen vals hknown hn he htries hcand w hw x hb s ack (clientRefines_of href)
      hsp hsm hmt hleaseOf hsrv
    exact ⟨r.client', r.send, r.outputs,
      ⟨r.next_at, r.state', r.result,
        ⟨clientRefines_to r.refines, r.phase, r.lease,
          ⟨r.candidate, r.next_at_eq, r.decline_restart,
            ⟨r.outputs_eq, r.queue_holds.2, r.send_kind,
              ⟨r.send_requested_ip, r.send_server_id, r.step,
                ⟨r.send_must, r.dest_ok, r.xid_rule⟩⟩⟩⟩⟩⟩⟩

/-- `Client.take_above` with `Command.Release` sends `DHCPRELEASE` to the server, drops the
lease, emits `StopAddress`, preserves `clientRefines`, and satisfies `Dhcp.ClientStep`
(`.release`), `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the engine's actual
emitted `send`. -/
theorem client_command_release_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (l : Lease B) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs)
    (hOUT : 6 ≤ N) (hlen : xs.length + 6 ≤ N)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hsrv : ipOf l.server ≠ Dhcp.limitedBroadcast)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hl : self.lease = some l)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : clientRefines inst self s)
    (hsp : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' send q' s',
      Client.take_above asRef cl inst EInst self entropy (.Command .Release) = ok (Answer.Consumed, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Stopped ∧
      self'.lease = none ∧
      self'.outputs = q' ∧
      outputsHold inst N q' (xs ++ [.Send send, .Notice (.StopAddress l.configuration.address)]) ∧
      send.kind = SendType.Release ∧
      send.ciaddr = l.configuration.address ∧
      send.server_id = some l.server ∧
      send.destination = l.server ∧
      Dhcp.ClientStep s (.release self.now.val) s'
        [(.release (specLease l).addr (specLease l).server,
          specSendMsg self.config vals.val send)] ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes (hwOf self.config))
        (.release (specLease l).addr (specLease l).server)
        (specSendMsg self.config vals.val send) ∧
      Dhcp.ClientDestOk (.release (specLease l).addr (specLease l).server)
        (self.config.known_server.map (fun x => ipOf x))
        (specSendDest send) ∧
      (send.xid = w ∨
        (self.config.sequential_identifiers = true ∧
          ∃ prev, self.last_xid = some prev ∧ send.xid = U32.wrapping_add prev 1#u32)) :=
  by
    obtain ⟨r⟩ := DhcpEngineClient.command_release_spec asRef cl inst EInst self entropy l xs
      ⟨houtslaw, hq⟩ hOUT hlen vals hknown hsrv hn he htries hl w hw s (clientRefines_of href) hsp
    exact ⟨r.client', r.send, r.outputs,
      ⟨r.state', r.result, clientRefines_to r.refines,
        ⟨r.phase, r.lease, r.outputs_eq,
          ⟨r.queue_holds.2, r.send_kind, r.send_ciaddr,
            ⟨r.send_server_id, r.send_destination, r.step,
              ⟨r.send_must, r.dest_ok, r.xid_rule⟩⟩⟩⟩⟩⟩

/-- `Client.take_above` with `Command.Inform addr` on a valid `Dhcp.hostAddress` transitions
`Stopped` to `Informing`, sends `DHCPINFORM`, preserves `clientRefines`, and satisfies
`Dhcp.ClientStep` (`.startInform`), `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on
the engine's actual emitted `send`. -/
theorem client_command_inform_rfc (N : Nat)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B) (inst : Memory M B O Q V W S)
    (houtslaw : outputsLawful inst)
    (EInst : Entropy E) (self : Client B M O Q V W S) (entropy : E)
    (addr : core.net.ip_addr.Ipv4Addr) (xs : List (Output B))
    (hq : outputsHold inst N self.outputs xs)
    (hOUT : 6 ≤ N) (hlen : xs.length + 6 ≤ N)
    (vals : Slice U8)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (ipOf a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hp : self.phase = Phase.Stopped) (hl : self.lease = none) (hc : self.candidate = none)
    (hhost : Dhcp.hostAddress (ipOf addr) = true)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hbj : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      ∃ xj, EInst.bounded entropy ei 2000#u64 = ok xj)
    (s : Dhcp.ClientState) (href : clientRefines inst self s) :
    ∃ self' send q' t s',
      Client.take_above asRef cl inst EInst self entropy (.Command (.Inform addr)) = ok (Answer.Consumed, self') ∧
      clientRefines inst self' s' ∧
      self'.phase = Phase.Informing ∧
      self'.inform_address = some addr ∧
      self'.next_at = some t ∧
      self.now.val + 3000 ≤ t.val ∧
      self'.outputs = q' ∧
      outputsHold inst N q' (xs ++ [.Send send]) ∧
      send.kind = SendType.Inform ∧
      send.ciaddr = addr ∧
      send.source = addr ∧
      Dhcp.ClientStep s (.startInform (ipOf addr) self.now.val) s'
        [(.inform (ipOf addr),
          specSendMsg self.config vals.val send)] ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes (hwOf self.config))
        (.inform (ipOf addr))
        (specSendMsg self.config vals.val send) ∧
      Dhcp.ClientDestOk (.inform (ipOf addr))
        (self.config.known_server.map (fun x => ipOf x))
        (specSendDest send) :=
  by
    obtain ⟨r⟩ := DhcpEngineClient.command_inform_spec asRef cl inst EInst self entropy addr xs
      ⟨houtslaw, hq⟩ hOUT hlen vals hknown hn he htries hp hl hc hhost w hw hbj s (clientRefines_of href)
    exact ⟨r.client', r.send, r.outputs,
      ⟨r.next_at, r.state', r.result,
        ⟨clientRefines_to r.refines, r.phase, r.inform_address,
          ⟨r.next_at_eq, r.delay_lo, r.outputs_eq,
            ⟨r.queue_holds.2, r.send_kind, r.send_ciaddr,
              ⟨r.send_source, r.step, r.send_must, r.dest_ok⟩⟩⟩⟩⟩⟩

end ClientRfc

end DhcpEngineRfc
