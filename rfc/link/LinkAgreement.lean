import LinkSatisfiable

/-
# Link layer: each protocol reads what the one below gives

Proofs about `LinkProtoSpec` and `LinkHostRules` by themselves. ARP, IPv4 and Neighbor Discovery sit on Ethernet; Neighbor
Discovery also sits on IPv6, through the binding `Nd.Ipv6PacketMatches`;


| Layer on layer | What is proved | Theorem |
| --- | --- | --- |
| A frame on Ethernet and its station (IEEE 802.3 4.2.4.1.1) | A frame sent to a station's address, broadcast or an active group is delivered and recognized; one sent to another station's individual address is delivered and not recognized, so nothing goes to IP | `Link.Eth.Recognition.recognizes_sent`, `Link.Eth.Recognition.ignores_sent` |
| ARP on Ethernet (RFC 826, RFC 894) | A packet sent in a frame is the packet ARP reads from the frame Ethernet decodes, from the sender, broadcast or to the asker | `Link.Arp.ofFrame_of_ethFrameFor`, `Link.Arp.EthRequestEncodes.delivers`, `Link.Arp.EthReplyEncodes.delivers` |
| IPv4 on Ethernet (RFC 894) | A datagram sent in a frame is delivered as type 0x0800 with zero pad after it | `Link.Eth.Ipv4Encodes.delivers` |
| ND on IPv6 on Ethernet (RFC 4861, RFC 2464, RFC 8200) | A message sent in a frame is received from that frame by every receiver it is addressed to, and may be acted on | `Link.Nd.EncodesInEthernet.receives`, witness `Link.rs_in_ethernet` |
-/

namespace Link

/-! ## A frame and the station it is for (IEEE 802.3 clause 4.2.4.1.1) -/

/-- A frame a sender sends to a station's individual address, to broadcast,
or to a group address the station has activated is delivered by Ethernet
(`Eth.decode`) with that destination, and the station recognizes it. -/
theorem Eth.Recognition.recognizes_sent {rq : Eth.Request} {wire : Bytes} (r : Eth.Recognition)
    (he : Eth.Encodes rq wire)
    (hd : rq.dst = r.station ∨ rq.dst = Eth.broadcast ∨ r.active rq.dst = true) :
    ∃ f, Eth.decode wire = .ok f ∧ f.dst = rq.dst ∧ r.Recognizes f.dst := by
  obtain ⟨pad, -, dec⟩ := Eth.decode_of_encodes he
  exact ⟨_, dec, rfl, .inr hd⟩

/-- A frame a sender sends to another station's individual address is
delivered with that destination; a station out of promiscuous mode does not
recognize it, and hands IP nothing for it. -/
theorem Eth.Recognition.ignores_sent {rq : Eth.Request} {wire : Bytes} (r : Eth.Recognition)
    (he : Eth.Encodes rq wire) (hp : r.promiscuous = false) (hi : Eth.isGroup rq.dst = false)
    (hne : rq.dst ≠ r.station) :
    ∃ f, Eth.decode wire = .ok f ∧ f.dst = rq.dst ∧ ¬ r.Recognizes f.dst
      ∧ ∀ out, Eth.HandsUp r f out → out = none := by
  obtain ⟨pad, -, dec⟩ := Eth.decode_of_encodes he
  have no : ¬ r.Recognizes rq.dst := fun h => hne ((r.recognizes_individual hp hi).1 h)
  exact ⟨_, dec, rfl, no, fun _ h => h.unrecognized no⟩

/-! ## ARP on Ethernet -/

/-- RFC 826 Packet format with RFC 894 and IEEE 802.3: an ARP packet a station
sends in an Ethernet frame (`Arp.EthFrameFor`, `Eth.Encodes`) is what ARP
reads from the frame Ethernet delivers (`Eth.decode`, `Arp.ofFrame`): the
same packet, from the sender's address, broadcast for a request and to the
asking station for a reply. -/
theorem Arp.ofFrame_of_ethFrameFor {src : Bytes} {p : Arp.Packet} {toHw : Option Bytes}
    {r : Eth.Request} {wire : Bytes} (hp : Arp.WellFormed p) (hf : Arp.EthFrameFor src p toHw r)
    (he : Eth.Encodes r wire) :
    ∃ f, Eth.decode wire = .ok f ∧ Arp.ofFrame f = some (.ok p) ∧ f.src.toList = src
      ∧ (match toHw with
         | none => f.dst = Eth.broadcast
         | some hw => f.dst.toList = hw) := by
  obtain ⟨hsrc, hbody, hdst, htag⟩ := hf
  obtain ⟨pad, -, dec⟩ := Eth.decode_of_encodes he
  refine ⟨_, dec, ?_, hsrc, by cases toHw <;> exact hdst⟩
  have client : (Eth.received r pad).client = some (Eth.etherTypeArp, Arp.bytes p ++ pad) := by
    apply Eth.Frame.client_typed
    simp [Eth.received, hbody]
  have untagged : (Eth.received r pad).tag = none := by simp [Eth.received, htag]
  simp only [Arp.ofFrame, untagged, client, ite_true, Arp.decode_bytes p hp]

/-- The request a station broadcasts on a cache miss reaches ARP whole. -/
theorem Arp.EthRequestEncodes.delivers {st : Arp.Station} {tbl : Arp.Table} {pro : Nat}
    {target : Bytes} {p : Arp.Packet} {r : Eth.Request} {wire : Bytes}
    (h : Arp.EthRequestEncodes st tbl pro target p r wire) :
    ∃ f, Eth.decode wire = .ok f ∧ Arp.ofFrame f = some (.ok p) ∧ f.dst = Eth.broadcast := by
  obtain ⟨f, d, o, -, b⟩ := Arp.ofFrame_of_ethFrameFor h.2.1.2.2 h.2.2.1 h.2.2.2
  exact ⟨f, d, o, b⟩

/-- The reply a station sends reaches ARP whole at the asking station's
address. -/
theorem Arp.EthReplyEncodes.delivers {st : Arp.Station} {chk : Arp.OptionalChecks}
    {tbl tbl' : Arp.Table} {request : Arp.Packet} {reply : Arp.Reply} {r : Eth.Request} {wire : Bytes}
    (h : Arp.EthReplyEncodes st chk tbl tbl' request reply r wire) :
    ∃ f, Eth.decode wire = .ok f ∧ Arp.ofFrame f = some (.ok reply.packet)
      ∧ f.dst.toList = reply.toHw := by
  obtain ⟨f, d, o, -, b⟩ := Arp.ofFrame_of_ethFrameFor h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2
  exact ⟨f, d, o, b⟩

/-! ## IPv4 on Ethernet -/

/-- RFC 894: an IP datagram sent in an Ethernet frame (`Eth.Ipv4Encodes`) is
delivered to the client as type 0x0800 with the datagram followed by zero
octets of pad, which the IP header's total length excludes ("This padding is
not part of the IP packet and is not included in the total length field of
the IP header"). -/
theorem Eth.Ipv4Encodes.delivers {dst src : Eth.Mac} {tag : Option Eth.Tci} {datagram b : Bytes}
    (h : Eth.Ipv4Encodes dst src tag datagram b) :
    ∃ f pad, Eth.decode b = .ok f ∧ f.client = some (Eth.etherTypeIPv4, datagram ++ pad)
      ∧ (∀ x ∈ pad, x = 0) ∧ datagram.length ≤ Eth.maxClientData := by
  obtain ⟨size, enc, zero⟩ := h
  obtain ⟨pad, hb, dec⟩ := Eth.decode_of_encodes enc
  obtain ⟨pad', zeros, hb'⟩ := zero
  have same : pad' = pad := by
    rw [hb] at hb'
    exact (List.append_cancel_left hb').symm
  refine ⟨_, pad, dec, Eth.Frame.client_typed rfl, same ▸ zeros, size⟩

/-! ## Neighbor Discovery on IPv6 on Ethernet -/

/-- The extension chain a sender writes is a chain a receiver reads when
every option in it is one to skip (`ExtensionChain.Skips`): AH's reserved
field depends on the direction, and only the sender must zero it (RFC 4302
section 2.3); an option whose action is to discard the packet has the
receiver discard it (RFC 8200 section 4.2). -/
theorem Nd.ExtensionChain.toReceive {layer : Nd.Ipv6Layer} {packet icmp : Bytes} {first : Bool}
    {next : Nat} {wire headers : Bytes} {extra : Nat} {route : Option Nd.Ip6}
    {h : Nd.ExtensionChain layer packet icmp true first next wire headers extra route}
    (skips : h.Skips) (hr : route = none) :
    Nd.ExtensionChain layer packet icmp false first next wire headers extra none := by
  induction skips with
  | upper first => exact .upper first
  | options first kind h rest headers extra route kindOk hopFirst size _ _ skip _ ih =>
    exact .options first kind h rest headers extra none kindOk hopFirst size (fun _ => skip) (ih hr)
  | routing first h rest headers extra route here size _ destination _ _ ih =>
    have ⟨hhere, hroute⟩ : here = none ∧ route = none := by
      cases here <;> cases route <;> simp at hr; exact ⟨rfl, rfl⟩
    subst hhere; subst hroute
    have hzero : byteAt h 3 = 0 := by
      by_contra hne
      simp [hne] at destination
    exact .routing first h rest headers extra none none size (fun _ => hzero) destination (ih rfl)
  | authentication first h rest headers extra route size minimum alignment _ authenticated _ _ ih =>
    exact .authentication first h rest headers extra none size minimum alignment
      (fun e => by cases e) authenticated (ih hr)
  | esp first wire plain headers next extra route authenticated nextByte size _ _ ih =>
    exact .esp first wire plain headers next extra none authenticated nextByte size (ih hr)

/-- RFC 4861 sections 4 and 9, RFC 2464 sections 3 and 7, RFC 8200 sections 3,
4 and 8.1: an ND message a sender emits in an Ethernet frame
(`Nd.EncodesInEthernet`) is received from that frame (`Nd.ReceivesInEthernet`)
by every receiver it is addressed to, and may be acted on with its fixed part
and every used option the receiver can act on. Ethernet delivers the IPv6
packet with its pad, and the Payload Length separates them; the IPv6 binding
the sender wrote is the one the receiver reads. The frame is received as sent,
on the one link: no Routing header in it names a further destination
(`checksumDestination = none`). A message forwarded on such a header could
not arrive with the Hop Limit of 255 every ND message needs (RFC 4861 sections
6.1, 7.1, 8.1). Every option the sender wrote in a Hop-by-Hop or Destination
Options header is one to skip (`written`): an option whose action is to
discard the packet has a receiver that does not recognize it discard it
(RFC 8200 section 4.2). -/
theorem Nd.EncodesInEthernet.receives {s : Nd.Sender} {cause : Nd.Cause} {body : Nd.Body}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes} {r : Eth.Request} {wire : Bytes}
    {layer : Nd.Ipv6Layer} (h : Nd.EncodesInEthernet s cause body opts ip icmp r wire layer)
    (oneLink : ip.checksumDestination = none) {rx : Nd.Receiver} (hrx : rx.WellFormed)
    (adm : Nd.Admits rx ip body)
    (written : ∀ packet, r.body = .typed Eth.etherTypeIPv6 packet → ∀ (hdr payload : Bytes)
      (route : Option Nd.Ip6) (c : Nd.ExtensionChain layer packet icmp true true (byteAt hdr 6)
        payload ip.extensionHeaders ip.securityOverhead route), c.Skips) :
    Nd.ReceivesInEthernet rx wire (.accept body ((Nd.usedOptions ⟨body, opts.map Nd.interpret⟩).filter
      fun o => !Nd.unusableOnEthernet o && !Nd.mustIgnore rx o)) layer := by
  obtain ⟨enc, -, ⟨-, untagged, -⟩, ethEnc, packet, hbody, ⟨hdr, payload, route, hp, hl, ver, plen, hop,
    src, dst, chain, len, cd⟩, -⟩ := h
  obtain ⟨pad, -, dec⟩ := Eth.decode_of_encodes ethEnc
  refine ⟨Eth.received r pad, packet ++ pad, ⟨.envelope, true, Or.inl dec⟩,
    by simp [Eth.received, untagged], by simp [Eth.received, hbody], ?_⟩
  have b4 : be16At (packet ++ pad) 4 = payload.length := by
    rw [hp, List.append_assoc, ← plen]
    simp only [be16At]
    rw [byteAt_append_left _ (by omega), byteAt_append_left _ (by omega)]
  have take : (packet ++ pad).take (40 + be16At (packet ++ pad) 4) = packet := by
    rw [b4, hp, show 40 + payload.length = (hdr ++ payload).length by simp [hl], List.take_left' rfl]
  simp only [take]
  have hroute : route = none := by simpa [oneLink] using cd.symm
  refine Or.inl ⟨ip, icmp, ⟨hdr, payload, none, hp, hl, ver, plen, hop, src, dst,
    (chain.toReceive (written packet hbody hdr payload route chain) hroute), len, by simp [oneLink]⟩, enc.receives hrx adm⟩

/-- The premise of `Nd.EncodesInEthernet.receives` holds: the Router
Solicitation of `Examples` in an IPv6 packet with no extension header, in an
Ethernet frame to the all-routers group's address, is a frame the host may
send; a router receives it from that frame and acts on it. -/
def rsHeader : Bytes :=
  [0x60, 0, 0, 0, 0, 8, 58, 255] ++ (Vector.replicate 16 (0 : UInt8)).toList ++ Nd.allRouters.toList
def rsPacket : Bytes := rsHeader ++ Examples.rsWire
def rsFrame : Eth.Request := ⟨Nd.multicastMac Nd.allRouters, Examples.xMac, none, .typed Eth.etherTypeIPv6 rsPacket⟩

theorem rs_in_ethernet :
    Nd.EncodesInEthernet Examples.soliciting .none .rs [] Examples.rsIp Examples.rsWire rsFrame
      (Model.frame rsFrame)
    ∧ Nd.ReceivesInEthernet Examples.router (Model.frame rsFrame) (.accept .rs []) := by
  have enc : Nd.EncodesInEthernet Examples.soliciting .none .rs [] Examples.rsIp Examples.rsWire rsFrame
      (Model.frame rsFrame) := by
    refine ⟨Model.rs_encodes, rfl, ⟨⟨_, rfl⟩, rfl, fun _ => rfl⟩, (Model.encodes_frame (by decide +kernel)).1,
      rsPacket, rfl, ⟨rsHeader, Examples.rsWire, none, rfl, rfl, by decide, by decide, by decide,
        by decide, by decide, ?_, by decide, rfl⟩, Or.inl rfl⟩
    exact .upper true
  refine ⟨enc, ?_⟩
  have := enc.receives rfl Model.router_wellFormed (show Examples.router.role = .router from rfl)
    (fun _ _ _ _ _ c => c.skips_of_no_headers)
  have none : (List.filter (fun o => !Nd.unusableOnEthernet o && !Nd.mustIgnore Examples.router o)
      (Nd.usedOptions { body := Nd.Body.rs, options := List.map Nd.interpret [] })) = [] := rfl
  rwa [none] at this

end Link
