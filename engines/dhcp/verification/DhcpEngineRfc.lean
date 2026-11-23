import DhcpEngineValues
import DhcpEngineSend
import DhcpEngineClient
import DhcpEngineServer

/-! # The DHCPv4 engine against the RFC 2131 / 2132 / 6842 spec

Top-level acceptance theorems for `engines/dhcp`, stated strictly in terms of
the Aeneas-translated Rust (`FictionetEngineDhcp`, `FictionetProtoDhcp`,
`FictionetCore`), the DHCP RFC specification (`rfc/dhcp`: `DhcpProtoSpec`,
`DhcpBehavior`), `core/verification` (`QueueProofs`), Aeneas, and Lean core.
All conversions between translated types and RFC spec types are written as
`local notation`s so no statement names any helper definition from
`engines/dhcp/verification/`. `Acceptance.lean` checks every theorem here. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineRfc

set_option quotPrecheck false

local notation "specOctet " x:max => (⟨UScalar.bv x⟩ : UInt8)
local notation "specBytes " l:max => List.map (fun x : U8 => (⟨UScalar.bv x⟩ : UInt8)) l
local notation "u16Of " x:max => UInt16.ofNat (x).val
local notation "u32Of " x:max => UInt32.ofNat (x).val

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
  ({ addr := UInt32.ofNat (l).configuration.address.val
     server := UInt32.ofNat (l).server.val
     t1 := (l).t1.map UScalar.val
     t2 := (l).t2.map UScalar.val
     expiry := (l).expires.map UScalar.val } : Dhcp.Lease)

local notation "specTimesLease " yi:max t:max =>
  ({ addr := UInt32.ofNat (yi).val
     server := UInt32.ofNat (t).server.val
     t1 := (t).t1.map UScalar.val
     t2 := (t).t2.map UScalar.val
     expiry := (t).expires.map UScalar.val } : Dhcp.Lease)

local notation "specKnownDest " kt:max ks:max =>
  (if kt then BROADCAST else match ks with | none => BROADCAST | some s => s)

local notation "specSelectDest " tr:max kt:max dd:max =>
  (if (tr > 1#u64) && kt then BROADCAST else dd)

local notation "specClientSend " self:max offer:max kind:max =>
  ((fun k : Kind =>
    match k with
    | Kind.Discover =>
      Dhcp.ClientSend.discover (u32Of (specKnownDest (self).known_tried (self).config.known_server))
    | Kind.Select _ _ _ =>
      Dhcp.ClientSend.requestSelecting offer (u16Of (self).discover_secs)
        (u32Of (specSelectDest (self).tries (self).known_tried (self).discover_destination))
        ((self).tries != 1#u64)
    | Kind.Reboot address => Dhcp.ClientSend.requestInitReboot (u32Of address)
    | Kind.Renew address server => Dhcp.ClientSend.requestRenewing (u32Of address) (u32Of server)
    | Kind.Rebind address => Dhcp.ClientSend.requestRebinding (u32Of address)
    | Kind.Inform address => Dhcp.ClientSend.inform (u32Of address)
    | Kind.Decline address server => Dhcp.ClientSend.decline (u32Of address) (u32Of server)
    | Kind.Release address server => Dhcp.ClientSend.release (u32Of address) (u32Of server)) kind)

local notation "specSendMsg " cfg:max prlF:max s:max =>
  ({ op := Dhcp.Op.bootRequest
     htype := specOctet (cfg).htype
     hlen := UInt8.ofNat (cfg).hw_addr.val.length
     hops := 0
     xid := u32Of (s).xid
     secs := u16Of (s).secs
     broadcast := (s).broadcast
     reservedFlags := 0
     ciaddr := u32Of (s).ciaddr
     yiaddr := 0
     siaddr := 0
     giaddr := 0
     chaddr := (specBytes (cfg).hw_addr.val).take 16 ++
       List.replicate (16 - (cfg).hw_addr.val.length) 0
     sname := Dhcp.FieldContent.text []
     file := Dhcp.FieldContent.text []
     opts := fun c =>
       match c.toNat with
       | 50 => (s).requested_ip.map (fun x => be32Bytes x)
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
       | 54 => (s).server_id.map (fun x => be32Bytes x)
       | 55 =>
         match (s).prl with
         | .Omitted => none
         | .Configured => (cfg).prl.map (fun v => specBytes v.val)
         | .Filtered => (prlF).map (fun v => specBytes v.val)
       | 56 =>
         match (s).diagnostic with
         | Diagnostic.None => none
         | Diagnostic.InUse =>
           some [65, 100, 100, 114, 101, 115, 115, 32, 105, 110, 32, 117, 115, 101]
         | Diagnostic.Released =>
           some [82, 101, 108, 101, 97, 115, 101, 100]
       | 57 => if (s).extras then some (be16Bytes (cfg).maximum_size) else none
       | 60 => if (s).extras then (cfg).vendor_class.map (fun v => specBytes v.val) else none
       | 61 => (cfg).client_id.map (fun v => specBytes v.val)
       | _ => none } : Dhcp.Message)

local notation "specSendDest " s:max =>
  ({ srcIp := some (u32Of (s).source)
     dstIp := u32Of (s).destination
     dstPort := Dhcp.serverPort
     linkBroadcast := (s).link_broadcast
     linkDst := none } : Dhcp.Dest)

local notation "specNeedsBcast " cfg:max kind:max =>
  ((fun k : Kind =>
    match k with
    | Kind.Discover | Kind.Select _ _ _ | Kind.Reboot _ =>
      !(cfg).can_receive_unconfigured_unicast || (cfg).hw_addr.val.length == 0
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

local notation "clientRefines " self:max s:max =>
  ((s).phase = specPhase (self).phase ∧
   (s).htype = specOctet (self).config.htype ∧
   (s).hw = specBytes (self).config.hw_addr.val ∧
   (s).clientId = (self).config.client_id.map (fun v => specBytes v.val) ∧
   (s).xid = u32Of (self).xid ∧
   (s).lease = (self).lease.map (fun l => specLease l) ∧
   ((self).phase = Phase.Informing →
     (s).informAddr = (self).inform_address.map (fun a => u32Of a)))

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

/-- Every outgoing message built by `Client.message` satisfies `Dhcp.ClientSendMust`
(RFC 2131 §2, §3, §4.3.2 Table 4, §4.4 Table 5). -/
theorem client_message_must_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hoffer : ∀ xid server address, kind = .Select xid server address →
      offer.serverId = some (u32Of server) ∧
      offer.yiaddr = u32Of address ∧
      offer.xid = u32Of xid)
    (hmsg : Client.message asRef cl self kind = ok send) :
    Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes self.config.hw_addr.val)
      (specClientSend self offer kind)
      (specSendMsg self.config self.prl_filtered send) :=
  DhcpEngineSend.message_client_send_must asRef cl self kind offer send hhw hoffer hmsg

/-- Every outgoing message built by `Client.message` satisfies `Dhcp.ClientDestOk`
(RFC 2131 §3.1, §4.1, §4.3.2, §4.4.1–§4.4.4). -/
theorem client_message_dest_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hsrv : ∀ a s, (kind = .Renew a s ∨ kind = .Release a s) → s ≠ BROADCAST)
    (hmsg : Client.message asRef cl self kind = ok send) :
    Dhcp.ClientDestOk (specClientSend self offer kind)
      (self.config.known_server.map (fun x => u32Of x))
      (specSendDest send) :=
  DhcpEngineSend.message_client_dest_ok asRef cl self kind offer send hknown hsrv hmsg

/-- Every outgoing message built by `Client.message` satisfies `Dhcp.ClientSendShould`
and `Dhcp.VendorClassShould` (RFC 2131 §3.5, §4.1, §4.2, §4.4.3, Table 5). -/
theorem client_message_should_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT) (kind : Kind) (offer : Dhcp.Message) (send : Send)
    (hinform : ∀ a, kind = .Inform a →
      self.discover_sent = false ∧
      ∀ v, self.prl_filtered = some v → ∀ c ∈ specBytes v.val, c ≠ 51 ∧ c ≠ 58 ∧ c ≠ 59)
    (hmsg : Client.message asRef cl self kind = ok send) :
    Dhcp.ClientSendShould (specNeedsBcast self.config kind)
      (specClientSend self offer kind)
      (specSendMsg self.config self.prl_filtered send) ∧
    Dhcp.VendorClassShould (self.config.vendor_class.map (fun v => specBytes v.val))
      (specClientSend self offer kind)
      (specSendMsg self.config self.prl_filtered send) :=
  ⟨DhcpEngineSend.message_client_send_should asRef cl self kind offer send hinform hmsg,
   DhcpEngineSend.message_vendor_class_should asRef cl self kind offer send hmsg⟩

/-! ## 3. Lease timing, fuzzing, backoff, and restart delays -/

/-- `Client.times` computes T1/T2/expiry satisfying `Dhcp.LeaseFrom`, `Dhcp.LeaseTimesOk`,
and `Dhcp.LeaseTimesShould 0`, or rejects iff a mandatory lease precondition fails. -/
theorem client_times_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT) (yiaddr : U32) (facts : Facts) (ack : Dhcp.Message)
    (hreq : self.request_at.val ≤ 2 ^ 62)
    (hyi : u32Of yiaddr = ack.yiaddr)
    (hfacts : specFactsMatch facts ack) :
    ∃ r, Client.times asRef cl self yiaddr facts = ok r ∧
      match r with
      | some t =>
        Dhcp.LeaseFrom self.request_at.val ack (specTimesLease yiaddr t) ∧
        Dhcp.LeaseTimesOk (t.t1.map UScalar.val) (t.t2.map UScalar.val)
          (t.expires.map UScalar.val) ∧
        Dhcp.LeaseTimesShould 0 self.request_at.val ack (specTimesLease yiaddr t)
      | none =>
        ¬ (ack.durationOpt 51 ≠ none ∧ ack.serverId ≠ none ∧
          Dhcp.usableAddress ack.yiaddr (ack.addrOpt 1) = true ∧
          Dhcp.ServerTimesMust ack) := by
  obtain ⟨r, hr, hpost⟩ :=
    DhcpEngineValues.times_spec asRef cl self yiaddr facts ack hreq hyi hfacts
  refine ⟨r, hr, ?_⟩
  cases r with
  | none => exact hpost
  | some t => exact ⟨hpost.1, hpost.2.1, hpost.2.2.1⟩

/-- `Client.fuzz` preserves `Dhcp.LeaseFrom` and `Dhcp.LeaseTimesOk`, and achieves
`Dhcp.LeaseTimesShould` within the quarter-margin radius. -/
theorem client_fuzz_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (entInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (yiaddr : U32) (facts : Facts) (times : Times) (sentAt : Nat) (ack : Dhcp.Message)
    (hbounded : ∀ u, ∃ x, entInst.bounded entropy self.entropy_index u = ok x)
    (hfacts : specFactsMatch facts ack)
    (hfrom : Dhcp.LeaseFrom sentAt ack (specTimesLease yiaddr times))
    (hshould0 : Dhcp.LeaseTimesShould 0 sentAt ack (specTimesLease yiaddr times)) :
    let radius := match times.t1, times.t2, times.expires with
      | some a, some b, some c => min (b.val - a.val) (c.val - b.val) / 4
      | _, _, _ => 0
    ∃ fuzzed, Client.fuzz asRef cl entInst self entropy facts times = ok fuzzed ∧
      Dhcp.LeaseFrom sentAt ack (specTimesLease yiaddr fuzzed) ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      Dhcp.LeaseTimesShould radius sentAt ack (specTimesLease yiaddr fuzzed) :=
  DhcpEngineValues.fuzz_lease_spec asRef cl entInst self entropy yiaddr facts times
    sentAt ack hbounded hfacts hfrom hshould0

/-- `Client.schedule_retry` obeys RFC 2131 §4.1 `Dhcp.BackoffShould`. -/
theorem client_backoff_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (entInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hdraw : ∃ x, entInst.bounded entropy self.entropy_index 2000#u64 = ok x) :
    ∃ self' t,
      Client.schedule_retry asRef cl entInst self entropy = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.BackoffShould (if self.tries.val = 0 then 0 else self.tries.val - 1)
        (t.val - self.now.val) := by
  obtain ⟨self', t, h, hnext, -, -, hbo⟩ :=
    DhcpEngineSend.schedule_retry_backoff asRef cl entInst self entropy hnow hent hdraw
  exact ⟨self', t, h, hnext, hbo⟩

/-- `Client.schedule_retry` and `Client.new_transaction` (under `XidPolicy.Random`)
jointly satisfy RFC 2131 §4.1 `Dhcp.ClientRandomMust` (`Dhcp.BackoffMust` and
`Dhcp.XidMapMust`) when driven by a uniform 32-bit entropy source. -/
theorem client_random_must_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hpol : self.config.transaction_identifiers = XidPolicy.Random) :
    let ent : Entropy UInt32 :=
      { word := fun (w : UInt32) _ => ok (⟨w.toBitVec⟩ : U32)
        bounded := fun (w : UInt32) _ _ =>
          ok (if w.toNat % 2 = 0 then 1000#u64 else 2000#u64) }
    ∃ (pol : Dhcp.Backoff) (xidOf : UInt32 → UInt32),
      (∀ k w, ∃ s' t,
        Client.schedule_retry asRef cl ent
          { self with tries := match min k 4 with
              | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 } w = ok s' ∧
        s'.next_at = some t ∧
        t.val - self.now.val = pol k w) ∧
      (∀ w, ∃ s',
        Client.new_transaction asRef cl ent self w = ok s' ∧
        u32Of s'.xid = xidOf w) ∧
      Dhcp.ClientRandomMust pol xidOf :=
  DhcpEngineSend.client_random_must_spec asRef cl self hnow hent hpol

/-- `Client.schedule_renewal` obeys RFC 2131 §4.4.5 `Dhcp.RenewWaitShould`. -/
theorem client_renewal_wait_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT) (tg : U64)
    (hbound : self.now.val + max ((tg.val - self.now.val) / 2) 60000 ≤ U64.max) :
    ∃ self' t,
      Client.schedule_renewal asRef cl self (some tg) = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.RenewWaitShould self.now.val tg.val (t.val - self.now.val) := by
  obtain ⟨self', t, h, -, hnext, hrw⟩ :=
    DhcpEngineSend.schedule_renewal_wait asRef cl self tg hbound
  exact ⟨self', t, h, hnext, hrw⟩

/-- `Client.restart` obeys `Dhcp.StartDelayShould` (`delay = 0`) and
`Dhcp.DeclineRestartShould` (`delay = 10000`). -/
theorem client_restart_delay_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (entInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 20000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, entInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    (∃ self0 t0,
      Client.restart asRef cl entInst self entropy 0#u64 = ok self0 ∧
      self0.next_at = some t0 ∧
      Dhcp.StartDelayShould self.now.val t0.val) ∧
    (∃ self10 t10,
      Client.restart asRef cl entInst self entropy 10000#u64 = ok self10 ∧
      self10.next_at = some t10 ∧
      Dhcp.DeclineRestartShould self.now.val t10.val) :=
  DhcpEngineSend.restart_delay_should asRef cl entInst self entropy hnow hent hdraw

/-! ## 4. Client state-machine transitions (`Client.timer`, `Client.tick`, `Client.fire`, `Client.input`, `Client.probe`, `Client.command`) -/

/-- RFC 2131 §3.7, §4.4.5 (`Dhcp.ClientExpiryMust`) directly on `Client.timer`:
for ANY client state refining `s`, whatever timer `t` `Client.timer` chooses,
the corresponding event at `self.now` obeys `Dhcp.ClientExpiryMust s` because an
expired lease forces `Timer.Expire` above every other timer. -/
theorem client_expiry_must_rfc (B : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (self : Client B OFFERS OUT) (s : Dhcp.ClientState) (offer : Dhcp.Message) (t : Timer)
    (href : clientRefines self s)
    (ht : Client.timer asRef cl self = ok (some t)) :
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
  DhcpEngineClient.timer_expiry_must_spec asRef cl self s offer t href ht

/-- `Client.tick` on an expiring lease transitions to `Init`, clears `lease`, emits
`StopAddress`, preserves `clientRefines`, and witnesses `Dhcp.ClientStep` (`.expire`). -/
theorem client_tick_expire_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E) (elapsed : U64)
    (l : Lease B) (exp : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hl : self.lease = some l) (hexp : l.expires = some exp)
    (hn : self.now.val + elapsed.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hdue : exp.val ≤ self.now.val + elapsed.val)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : clientRefines self s)
    (huse : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' q' s',
      Client.tick asRef cl EInst self entropy elapsed = ok (true, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.now.val = self.now.val + elapsed.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Notice (.StopAddress l.configuration.address)]) ∧
      Dhcp.ClientStep s (.expire self'.now.val) s' [] :=
  DhcpEngineClient.tick_expire_spec asRef cl EInst self entropy elapsed l exp xs
    hq hroom hl hexp hn he htries hdue x hb s href huse

/-- `Client.fire` in `Bound` at T1 transitions to `Renewing`, unicasts a renewal
request to `l.server`, preserves `clientRefines`, and satisfies `Dhcp.ClientStep`
(`.timeT1`), `Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk`
on the engine's actual emitted `send`. -/
theorem client_fire_renew_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (l : Lease B) (t1 : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hp : self.phase = Phase.Bound) (hl : self.lease = some l) (hc : self.candidate = none)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hsrv : l.server ≠ BROADCAST)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map UScalar.val) = true)
    (hnott2 : Dhcp.ltT (some self.now.val) (l.t2.map UScalar.val) = true)
    (ht1 : l.t1 = some t1) (hdue : t1.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : clientRefines self s) :
    ∃ self' send q' s',
      Client.fire asRef cl EInst self entropy = ok (true, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Renewing ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.destination = l.server ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT1 self.now.val) s'
        [(.requestRenewing (specLease l).addr (specLease l).server,
          specSendMsg self.config self.prl_filtered send)] ∧
      Dhcp.ClientTimersMust s (.timeT1 self.now.val) s' ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes self.config.hw_addr.val)
        (.requestRenewing (specLease l).addr (specLease l).server)
        (specSendMsg self.config self.prl_filtered send) ∧
      Dhcp.ClientDestOk (.requestRenewing (specLease l).addr (specLease l).server)
        (self.config.known_server.map (fun x => u32Of x))
        (specSendDest send) :=
  DhcpEngineClient.fire_renew_spec asRef cl EInst self entropy l t1 xs
    hq hroom hp hl hc hhw hknown hsrv hn he hnotexp hnott2 ht1 hdue ht2b hexpb w hw s href

/-- `Client.fire` in `Renewing` at T2 transitions to `Rebinding`, broadcasts a rebind
request, preserves `clientRefines`, and satisfies `Dhcp.ClientStep` (`.timeT2`),
`Dhcp.ClientTimersMust`, `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the
engine's actual emitted `send`. -/
theorem client_fire_rebind_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (l : Lease B) (t2 : U64) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hp : self.phase = Phase.Renewing) (hl : self.lease = some l) (hc : self.candidate = none)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (hnotexp : Dhcp.ltT (some self.now.val) (l.expires.map UScalar.val) = true)
    (ht2 : l.t2 = some t2) (hdue : t2.val ≤ self.now.val)
    (ht2b : ∀ t, l.t2 = some t → t.val ≤ self.now.val + 2 ^ 61)
    (hexpb : ∀ t, l.expires = some t → t.val ≤ self.now.val + 2 ^ 61)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (s : Dhcp.ClientState) (href : clientRefines self s) :
    ∃ self' send q' s',
      Client.fire asRef cl EInst self entropy = ok (true, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Rebinding ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.destination = BROADCAST ∧
      send.ciaddr = l.configuration.address ∧
      Dhcp.ClientStep s (.timeT2 self.now.val) s'
        [(.requestRebinding (specLease l).addr,
          specSendMsg self.config self.prl_filtered send)] ∧
      Dhcp.ClientTimersMust s (.timeT2 self.now.val) s' ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes self.config.hw_addr.val)
        (.requestRebinding (specLease l).addr)
        (specSendMsg self.config self.prl_filtered send) ∧
      Dhcp.ClientDestOk (.requestRebinding (specLease l).addr)
        (self.config.known_server.map (fun x => u32Of x))
        (specSendDest send) :=
  DhcpEngineClient.fire_rebind_spec asRef cl EInst self entropy l t2 xs
    hq hroom hp hl hc hhw hknown hn he hnotexp ht2 hdue ht2b hexpb w hw s href

/-- `Client.input` on a matching `DHCPNAK` transitions to `Init`, drops `lease`/
`chosen`/`remembered`, preserves `clientRefines`, and witnesses `Dhcp.ClientStep`
(`.recv` NAK). -/
theorem client_input_nak_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (message : Received B) (sl : Slice U8) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs) (hroom : xs.length < OUT.val)
    (hasRef : asRef.as_ref message.payload = ok sl)
    (hdec : dhcp.decode sl = ok (.Ok message.reading))
    (hscr : sl.val.length ≤ self.scratch.val.length)
    (hp : self.phase = Phase.Requesting ∨ self.phase = Phase.Rebooting ∨
          self.phase = Phase.Renewing ∨ self.phase = Phase.Rebinding)
    (hkind : message.reading.kind = dhcp.MessageType.Nak)
    (hxid : message.reading.header.xid = self.xid)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState)
    (href : clientRefines self s)
    (hmatchIn : ∀ rd : Dhcp.Reading, Dhcp.decode (specBytes sl.val) = .ok rd → s.matches rd.msg) :
    ∃ rd self' t s',
      Dhcp.decode (specBytes sl.val) = .ok rd ∧
      Client.input asRef cl EInst self entropy message = ok self' ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.chosen = none ∧
      self'.remembered = none ∧
      self'.next_at = some t ∧
      self.now.val + 1000 ≤ t.val ∧
      Dhcp.ClientStep s (.recv rd.msg false self.now.val) s' [] := by
  obtain ⟨rd, self', t, s', hrd, hin, href', hp', hl', hc', hr', hn', hlo, -, -, hstep⟩ :=
    DhcpEngineClient.input_nak_spec asRef cl EInst self entropy message sl xs
      hq hroom hasRef hdec hscr hp hkind hxid hn he x hb s href hmatchIn
  exact ⟨rd, self', t, s', hrd, hin, href', hp', hl', hc', hr', hn', hlo, hstep⟩

/-- `Client.probe` with `ProbeResult.Clear` binds the candidate lease to `Bound`,
queues `Initialized` + `AnnounceAddress`, preserves `clientRefines`, and witnesses
`Dhcp.ClientStep` (`.recv` ACK) and `Dhcp.ClientAnnounceShould`. -/
theorem client_probe_clear_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hcl : ∀ b : B, cl.clone b = ok b)
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (hnotexp : Dhcp.ltT (some self.now.val) (cand.expires.map UScalar.val) = true)
    (hnott2 : Dhcp.ltT (some self.now.val) (cand.t2.map UScalar.val) = true)
    (hnott1 : Dhcp.ltT (some self.now.val) (cand.t1.map UScalar.val) = true)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : clientRefines self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hlo : s.LeaseOf ack (specLease cand))
    (hnoReuse : s.phase = .rebooting → (specLease cand).addr ∉ s.noReuse) :
    ∃ self' q' s',
      Client.probe asRef cl EInst self entropy cand.configuration.address ProbeResult.Clear =
        ok (Answer.Consumed, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Bound ∧
      self'.lease = some cand ∧
      self'.candidate = none ∧
      self'.outputs = q' ∧
      (QueueProofs.Holds q' (xs ++ [.Notice (.Initialized cand.configuration),
          .AnnounceAddress cand.configuration.address]) ∨
        ∃ old, self.previous_address = some old ∧ old ≠ cand.configuration.address ∧
          QueueProofs.Holds q' (xs ++ [.Notice (.Initialized cand.configuration),
            .AnnounceAddress cand.configuration.address,
            .Notice (.AddressChanged old cand.configuration.address)])) ∧
      Dhcp.ClientStep s (.recv ack false self.now.val) s' [] ∧
      Dhcp.ClientAnnounceShould (fun a => a = u32Of cand.configuration.address) s
        (.recv ack false self.now.val) s' :=
  DhcpEngineClient.probe_clear_spec asRef cl EInst self entropy cand xs
    hcl hq hOUT hlen hn he htries hcand hnotexp hnott2 hnott1 s ack href hsp hsm hmt hlo hnoReuse

/-- `Client.probe` with `ProbeResult.InUse` sends `DHCPDECLINE`, restarts after at least
10 s (`Dhcp.DeclineRestartShould`), preserves `clientRefines`, and satisfies
`Dhcp.ClientStep` (`ackDecline`), `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on
the engine's actual emitted `send`. -/
theorem client_probe_in_use_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (cand : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hcand : self.candidate = some cand)
    (x : U64) (hb : EInst.bounded entropy self.entropy_index 9000#u64 = ok x)
    (s : Dhcp.ClientState) (ack : Dhcp.Message)
    (href : clientRefines self s)
    (hsp : s.phase = .requesting ∨ s.phase = .rebooting)
    (hsm : s.matches ack) (hmt : ack.msgType = some .ack)
    (hleaseOf : s.LeaseOf ack (specLease cand))
    (hsrv : ack.serverId = some (u32Of cand.server)) :
    ∃ self' send q' t s',
      Client.probe asRef cl EInst self entropy cand.configuration.address ProbeResult.InUse =
        ok (Answer.Consumed, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Init ∧
      self'.lease = none ∧
      self'.candidate = none ∧
      self'.next_at = some t ∧
      Dhcp.DeclineRestartShould self.now.val t.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.kind = SendType.Decline ∧
      send.requested_ip = some cand.configuration.address ∧
      send.server_id = some cand.server ∧
      Dhcp.ClientStep s (.recv ack true self.now.val) s'
        [(.decline ack.yiaddr (u32Of cand.server),
          specSendMsg self.config self.prl_filtered send)] ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes self.config.hw_addr.val)
        (.decline ack.yiaddr (u32Of cand.server))
        (specSendMsg self.config self.prl_filtered send) ∧
      Dhcp.ClientDestOk (.decline ack.yiaddr (u32Of cand.server))
        (self.config.known_server.map (fun x => u32Of x))
        (specSendDest send) :=
  DhcpEngineClient.probe_in_use_spec asRef cl EInst self entropy cand xs
    hq hOUT hlen hhw hknown hn he htries hcand x hb s ack href hsp hsm hmt hleaseOf hsrv

/-- `Client.command` with `Command.Release` sends `DHCPRELEASE` to the server, drops the
lease, emits `StopAddress`, preserves `clientRefines`, and satisfies `Dhcp.ClientStep`
(`.release`), `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on the engine's actual
emitted `send`. -/
theorem client_command_release_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (l : Lease B) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hsrv : l.server ≠ BROADCAST)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hl : self.lease = some l)
    (s : Dhcp.ClientState) (href : clientRefines self s)
    (hsp : s.phase = .bound ∨ s.phase = .renewing ∨ s.phase = .rebinding) :
    ∃ self' send q' s',
      Client.command asRef cl EInst self entropy Command.Release = ok (Answer.Consumed, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Stopped ∧
      self'.lease = none ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send, .Notice (.StopAddress l.configuration.address)]) ∧
      send.kind = SendType.Release ∧
      send.ciaddr = l.configuration.address ∧
      send.server_id = some l.server ∧
      send.destination = l.server ∧
      Dhcp.ClientStep s (.release self.now.val) s'
        [(.release (specLease l).addr (specLease l).server,
          specSendMsg self.config self.prl_filtered send)] ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes self.config.hw_addr.val)
        (.release (specLease l).addr (specLease l).server)
        (specSendMsg self.config self.prl_filtered send) ∧
      Dhcp.ClientDestOk (.release (specLease l).addr (specLease l).server)
        (self.config.known_server.map (fun x => u32Of x))
        (specSendDest send) :=
  DhcpEngineClient.command_release_spec asRef cl EInst self entropy l xs
    hq hOUT hlen hhw hknown hsrv hn he htries hl s href hsp

/-- `Client.command` with `Command.Inform addr` on a valid `Dhcp.hostAddress` transitions
`Stopped` to `Informing`, sends `DHCPINFORM`, preserves `clientRefines`, and satisfies
`Dhcp.ClientStep` (`.startInform`), `Dhcp.ClientSendMust`, and `Dhcp.ClientDestOk` on
the engine's actual emitted `send`. -/
theorem client_command_inform_rfc (B E : Type) (OFFERS OUT : Usize)
    (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
    (EInst : Entropy E) (self : Client B OFFERS OUT) (entropy : E)
    (addr : U32) (xs : List (Output B))
    (hq : QueueProofs.Holds self.outputs xs)
    (hOUT : 6 ≤ OUT.val) (hlen : xs.length + 6 ≤ OUT.val)
    (hhw : self.config.hw_addr.val.length ≤ 16)
    (hknown : ∀ a, self.config.known_server = some a → Dhcp.hostAddress (u32Of a) = true)
    (hn : self.now.val ≤ 2 ^ 62) (he : self.entropy_index.val ≤ 2 ^ 62)
    (htries : self.tries.val ≤ 2 ^ 62)
    (hp : self.phase = Phase.Stopped) (hl : self.lease = none) (hc : self.candidate = none)
    (hhost : Dhcp.hostAddress (u32Of addr) = true)
    (w : U32) (hw : EInst.word entropy self.entropy_index = ok w)
    (hbj : ∀ ei : U64, ei.val = self.entropy_index.val + 1 →
      ∃ xj, EInst.bounded entropy ei 2000#u64 = ok xj)
    (s : Dhcp.ClientState) (href : clientRefines self s) :
    ∃ self' send q' t s',
      Client.command asRef cl EInst self entropy (Command.Inform addr) = ok (Answer.Consumed, self') ∧
      clientRefines self' s' ∧
      self'.phase = Phase.Informing ∧
      self'.inform_address = some addr ∧
      self'.next_at = some t ∧
      self.now.val + 3000 ≤ t.val ∧
      self'.outputs = q' ∧
      QueueProofs.Holds q' (xs ++ [.Send send]) ∧
      send.kind = SendType.Inform ∧
      send.ciaddr = addr ∧
      send.source = addr ∧
      Dhcp.ClientStep s (.startInform (u32Of addr) self.now.val) s'
        [(.inform (u32Of addr),
          specSendMsg self.config self.prl_filtered send)] ∧
      Dhcp.ClientSendMust (specOctet self.config.htype) (specBytes self.config.hw_addr.val)
        (.inform (u32Of addr))
        (specSendMsg self.config self.prl_filtered send) ∧
      Dhcp.ClientDestOk (.inform (u32Of addr))
        (self.config.known_server.map (fun x => u32Of x))
        (specSendDest send) :=
  DhcpEngineClient.command_inform_spec asRef cl EInst self entropy addr xs
    hq hOUT hlen hhw hknown hn he htries hp hl hc hhost w hw hbj s href

/-! ## 5. Server engine paths -/

/-- `server.reply.reply_destination` always succeeds and satisfies `Dhcp.ReplyDestOk`
(RFC 2131 §3.4, §4.1, §4.3.2, §4.3.5). -/
theorem server_reply_dest_rfc
    (canUnicast : Dhcp.IPv4 → Dhcp.Bytes → Bool)
    (request : server.reply.Request) (reply : server.Reply)
    (unicast : server.Unicast)
    (req rep : Dhcp.Message) (s : Dhcp.ServerSend)
    (hReq : s.req = req)
    (hKind : match s with
      | .offer _ => request.kind = .Discover ∧ reply.kind = .Offer
      | .ackRequest _ => request.kind = .Request ∧ reply.kind = .Ack
      | .ackInform _ => request.kind = .Inform ∧ reply.kind = .Ack ∧ req.ciaddr ≠ 0
      | .nak _ => request.kind ≠ .Inform ∧ reply.kind = .Nak)
    (hGiaddr : u32Of request.giaddr = req.giaddr)
    (hCiaddr : u32Of request.ciaddr = req.ciaddr)
    (hBcast : request.broadcast = req.broadcast)
    (hHw : specBytes request.hw_addr.val = req.hwAddr)
    (hYiaddr : u32Of reply.yiaddr = rep.yiaddr)
    (hUnicast : unicast = .Impossible → canUnicast rep.yiaddr req.hwAddr = false) :
    ∃ d,
      server.reply.reply_destination request reply unicast = ok d ∧
      d.src_ip = reply.server_id ∧
      Dhcp.ReplyDestOk canUnicast s rep (specServerDest d) :=
  DhcpEngineServer.reply_destination_spec canUnicast request reply unicast req rep s
    hReq hKind hGiaddr hCiaddr hBcast hHw hYiaddr hUnicast

/-- `server.reply.reply_base` builds a complete reply satisfying `Dhcp.ServerSendMust`
for all four `Dhcp.ServerSend` variants (`.nak`, `.ackInform`, `.offer`, `.ackRequest`),
with EVERY field of `server.Reply` mapped into `Dhcp.Message` via `specServerReplyMsg`
(including `lease_time`, `renewal_time`, `rebinding_time`, `parameters`, `hw_addr`,
`server_name`, `boot_file`, `diagnostic`) — RFC 2131 Table 3, §4.3.2, RFC 6842 §3. -/
theorem server_reply_base_rfc
    (selfAddr : Dhcp.IPv4 → Prop)
    (config : server.ServerConfig) (request : server.reply.Request) (own : U32)
    (s : Dhcp.ServerSend) (yi : U32) (lease : Duration)
    (hOwn : selfAddr (u32Of own))
    (hReqType : s.req.msgType = some s.reqType)
    (hReqKind : match s with
      | .offer _ => request.kind = .Discover
      | .ackRequest _ => request.kind = .Request ∧ s.req.requestAddr = some (u32Of yi)
      | .ackInform _ => request.kind = .Inform
      | .nak _ => True)
    (hHtype : specOctet request.htype = s.req.htype)
    (hHlen : UInt8.ofNat request.hw_addr.val.length = s.req.hlen)
    (hChaddr : (specBytes request.hw_addr.val).take 16 ++
        List.replicate (16 - request.hw_addr.val.length) 0 = s.req.chaddr)
    (hXid : u32Of request.xid = s.req.xid)
    (hCiaddr : u32Of request.ciaddr = s.req.ciaddr)
    (hBcast : request.broadcast = s.req.broadcast)
    (hGiaddr : u32Of request.giaddr = s.req.giaddr)
    (hCid : request.client_id.map (fun v => specBytes v.val) = s.req.opts 61) :
    let rk : server.ReplyType := match s with
      | .offer _ => .Offer | .ackRequest _ | .ackInform _ => .Ack | .nak _ => .Nak
    ∃ r,
      server.reply.reply_base config request rk own = ok r ∧
      Dhcp.ServerSendMust selfAddr s
        (specServerReplyMsg (match (generalizing := false) s with
          | .offer _ | .ackRequest _ => { r with yiaddr := yi, lease_time := some lease }
          | .ackInform _ | .nak _ => r)) := by
  obtain ⟨r, hr, hmust⟩ := DhcpEngineServer.reply_base_all_send_must selfAddr config request own s
    yi lease hOwn hReqType hReqKind hHtype hHlen hChaddr hXid hCiaddr hBcast hGiaddr hCid
  cases s <;> exact ⟨r, hr, hmust⟩

/-- `server.receive.on_subnet` matches `Dhcp.ServerConfig.onSubnet` (RFC 2131 §4.3.2). -/
theorem server_on_subnet_rfc (cfg : Dhcp.ServerConfig) (pool : server.Pool) (addr : U32)
    (hMask : ∀ a : Dhcp.IPv4, cfg.subnetOf a = a &&& u32Of pool.mask) :
    server.receive.on_subnet pool addr = ok true ↔
      cfg.onSubnet (u32Of pool.network) (u32Of addr) :=
  DhcpEngineServer.on_subnet_iff_spec cfg pool addr hMask

/-- `server.receive.server_timers` produces renewal and rebinding times satisfying
`Dhcp.ServerTimesMust` (RFC 2131 §4.4.5). -/
theorem server_timers_rfc (duration : Duration) (t1 t2 : Option Duration) (word : U32)
    (hNonZero : duration ≠ Duration.Seconds 0#u32) :
    ∃ r1 r2,
      server.receive.server_timers duration t1 t2 word = ok (r1, r2) ∧
      ∀ m : Dhcp.Message,
        m.durationOpt 51 = some (specDuration duration) →
        m.durationOpt 58 = r1.map (fun d => specDuration d) →
        m.durationOpt 59 = r2.map (fun d => specDuration d) →
        Dhcp.ServerTimesMust m :=
  DhcpEngineServer.server_timers_spec duration t1 t2 word hNonZero

/-- `server.Server.tick` advances the clock, marks expired bindings inactive,
reclaims timed-out held offers per `Dhcp.OfferReclaimShould`, and satisfies
`Dhcp.ServerTickStep` and `Dhcp.ServerRunOk` (RFC 2131 §1.6, §3.1, §4.3.2, §4.3.3). -/
theorem server_tick_rfc (B : Type) (OUT : Usize)
    (selfAddr : Dhcp.IPv4 → Prop) (cfg : Dhcp.ServerConfig) (subnet : Dhcp.IPv4)
    (self : server.Server B OUT) (milliseconds : U64)
    (hNow : self.now.val ≤ 2 ^ 62)
    (hMs : milliseconds.val ≤ 2 ^ 62 - self.now.val)
    (hUniqOffers : ∀ o1 ∈ self.offers.val, ∀ o2 ∈ self.offers.val,
      o1.address = o2.address → o1.key = o2.key) :
    ∃ self',
      server.Server.tick self milliseconds = ok (.Consumed, self') ∧
      self'.now.val = self.now.val + milliseconds.val ∧
      Dhcp.ServerTickStep cfg (self'.now.val / 1000) (specServerDb subnet self) (specServerDb subnet self') ∧
      Dhcp.ServerRunOk selfAddr cfg
        [{ now := self'.now.val / 1000, db := specServerDb subnet self, ev := .tick,
           db' := specServerDb subnet self' }] ∧
      Dhcp.OfferReclaimShould
        (fun a => ∀ o ∈ self.offers.val,
          u32Of o.address = a → o.held_until.val ≤ self'.now.val)
        (specServerDb subnet self') :=
  DhcpEngineServer.server_tick_run_spec selfAddr cfg subnet self milliseconds hNow hMs hUniqOffers

/-- `server.receive.Server.available` returning `ok true` implies `Dhcp.ServerDb.mayGive`
(RFC 2131 §1.6, §4.3.3). -/
theorem server_available_rfc (B : Type) (OUT : Usize)
    (subnet : Dhcp.IPv4) (self : server.Server B OUT) (key : server.ClientKey) (addr : U32)
    (hAvail : server.receive.Server.available self key addr = ok true) :
    (specServerDb subnet self).mayGive (self.now.val / 1000)
      (Dhcp.ClientKey.scoped subnet (specServerKey key)) (u32Of addr) :=
  DhcpEngineServer.server_available_mayGive_spec subnet self key addr hAvail

/-- `server.receive.Server.offer_duration` produces a lease duration satisfying
`Dhcp.OfferLeaseMust` (RFC 2131 §3.3, §4.3.1). -/
theorem server_offer_duration_rfc (B : Type) (OUT : Usize)
    (cfg : Dhcp.ServerConfig) (rxIface : Dhcp.IPv4) (req : Dhcp.Message)
    (self : server.Server B OUT) (index : Usize) (key : server.ClientKey)
    (leaseTime : Option Duration) (pool : server.Pool)
    (hPoolIdx : index.val < self.config.pools.val.length)
    (hPoolEq : self.config.pools.val[index.val]'hPoolIdx = pool)
    (hNoOverride : self.config.client_lease_durations.val = [])
    (hDefault : specDuration pool.default_lease = cfg.defaultLease)
    (hKey : req.key = specServerKey key)
    (hReqLease : leaseTime.map (fun d => specDuration d) = req.durationOpt 51) :
    ∃ d,
      server.receive.Server.offer_duration self index key leaseTime = ok d ∧
      ∀ m : Dhcp.Message,
        m.durationOpt 51 = some (specDuration d) →
        Dhcp.OfferLeaseMust cfg (specServerDb (cfg.subnetOf (Dhcp.netOf req rxIface)) self)
          (self.now.val / 1000) rxIface req m :=
  DhcpEngineServer.server_offer_duration_spec cfg rxIface req self index key leaseTime pool
    hPoolIdx hPoolEq hNoOverride hDefault hKey hReqLease

/-- RFC 2131 §4.3.2 INIT-REBOOT rules in `server.receive.Server.may_acknowledge`
and `server.receive.Server.should_nak`: silence for an unknown on-subnet client,
NAK for an off-subnet request. -/
theorem server_init_reboot_rfc (B : Type) (OUT : Usize)
    (cfg : Dhcp.ServerConfig) (subnet : Dhcp.IPv4)
    (self : server.Server B OUT) (index : Usize) (pool : server.Pool)
    (key : server.ClientKey) (addr : U32)
    (hPoolIdx : index.val < self.config.pools.val.length)
    (hPoolEq : self.config.pools.val[index.val]'hPoolIdx = pool)
    (hMask : ∀ a : Dhcp.IPv4, cfg.subnetOf a = a &&& u32Of pool.mask) :
    (cfg.onSubnet (u32Of pool.network) (u32Of addr) →
      (specServerDb subnet self).binding (Dhcp.ClientKey.scoped subnet (specServerKey key)) = none →
      server.receive.Server.may_acknowledge self key (some (.Rebooting addr)) index = ok false ∧
      server.receive.Server.should_nak self key (some (.Rebooting addr)) index = ok false) ∧
    (¬ cfg.onSubnet (u32Of pool.network) (u32Of addr) →
      server.receive.Server.may_acknowledge self key (some (.Rebooting addr)) index = ok false ∧
      server.receive.Server.should_nak self key (some (.Rebooting addr)) index = ok true) :=
  DhcpEngineServer.server_init_reboot_spec cfg subnet self index pool key addr hPoolIdx hPoolEq hMask

/-- RFC 2131 §4.3.2 non-authoritative renewal: without renewal authority on the
pool, `server.receive.Server.ack_expiry` preserves the client's existing binding
expiry rather than extending it. -/
theorem server_ack_expiry_rfc (B : Type) (OUT : Usize)
    (subnet : Dhcp.IPv4) (self : server.Server B OUT) (index : Usize) (key : server.ClientKey)
    (addr : U32) (committed : Duration) (bSpec : Dhcp.Binding)
    (hNoAuth : index ∉ self.config.renewal_authority.val)
    (hBound : (specServerDb subnet self).binding
      (Dhcp.ClientKey.scoped subnet (specServerKey key)) = some bSpec) :
    ∃ exp,
      server.receive.Server.ack_expiry self index key (some (.Extending addr)) committed = ok exp ∧
      exp.map (fun t => t.val / 1000) = bSpec.expiry :=
  DhcpEngineServer.server_ack_expiry_spec subnet self index key addr committed bSpec hNoAuth hBound

end DhcpEngineRfc
