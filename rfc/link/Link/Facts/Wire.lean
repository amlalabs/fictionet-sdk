import Link.Spec.Wire
import WirePrelude

section

namespace Link
namespace Eth
/-- A type frame's client is its EtherType and data (RFC 894). -/
theorem Frame.client_typed {f : Frame} {etherType : Nat} {data : Bytes}
    (h : f.payload = .typed etherType data) : f.client = some (etherType, data) := by
  simp [Frame.client, h]

/-- The LLC and SNAP headers in front of `data` read back as the EtherType
their last two octets spell, high octet first, and `data` (RFC 1042,
Header Format). -/
theorem snapClient_octets (hi lo : UInt8) (data : Bytes) :
    snapClient ([170, 170, 3, 0, 0, 0, hi, lo] ++ data) =
      some (hi.toNat * 256 + lo.toNat, data) := by
  simp [snapClient, be16At, byteAt]

/-- "IP = 2048, ARP = 2054" (RFC 1042, Frame Format): an IP datagram or an
ARP packet behind its SNAP header is read back whole. -/
theorem snapClient_ipv4 (data : Bytes) :
    snapClient (snapHeader etherTypeIPv4 ++ data) = some (etherTypeIPv4, data) := by
  have header : snapHeader etherTypeIPv4 = [170, 170, 3, 0, 0, 0, 8, 0] := by decide
  rw [header, snapClient_octets]
  rfl

theorem snapClient_arp (data : Bytes) :
    snapClient (snapHeader etherTypeArp ++ data) = some (etherTypeArp, data) := by
  have header : snapHeader etherTypeArp = [170, 170, 3, 0, 0, 0, 8, 6] := by decide
  rw [header, snapClient_octets]
  rfl

theorem encodesFor_envelope (r : Request) (b : Bytes) :
    EncodesFor .envelope r b ↔ Encodes r b :=
  ⟨fun h => h.2, fun h => ⟨h.2.1, h⟩⟩

end Eth
namespace Arp
end Arp
namespace Nd
/-- Every body cell is visited at most twice; the header charge and final
case are covered independently of option lengths and malformed suffixes. -/
theorem scanOptionsAux_work (b : Bytes) :
    (scanOptionsAux b.length b).2 ≤ 2 * b.length + 1 := by
  match b with
  | [] => simp [scanOptionsAux]
  | [_] => simp [scanOptionsAux]
  | t :: l :: rest =>
    rw [scanOptionsAux]
    split
    · simp; omega
    · rename_i nonzero
      split
      · simp; omega
      · rename_i fits
        have positive : 0 < l.toNat := by omega
        have enough : 8 * l.toNat - 2 ≤ rest.length := by
          simp only [List.length_cons] at fits
          omega
        have length : (t :: l :: rest).length - 8 * l.toNat =
            (rest.drop (8 * l.toNat - 2)).length := by simp; omega
        rw [length]
        have tail := scanOptionsAux_work (rest.drop (8 * l.toNat - 2))
        simp only [List.length_drop, List.length_cons] at tail ⊢
        omega
termination_by b.length
decreasing_by simp; omega

theorem scanOptions_work (b : Bytes) : scanOptionsWork b ≤ 3 * b.length + 1 := by
  have bound := scanOptionsAux_work b
  unfold scanOptionsWork
  omega

end Nd
namespace Examples
/-- Positive witness of `Arp.EthFrameFor`'s tag rule: Y's reply to X, in an
untagged frame to X's hardware address. -/
theorem ethFrameFor_reply_untagged :
    Arp.EthFrameFor yMac.toList arpReply (some xMac.toList)
      ⟨xMac, yMac, none, .typed Eth.etherTypeArp (Arp.bytes arpReply)⟩ :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative witness: the same reply on VLAN 7 (R4-L14) is not one RFC 826
allows the station to send. -/
theorem ethFrameFor_reply_tagged_refused :
    ¬ Arp.EthFrameFor yMac.toList arpReply (some xMac.toList)
      ⟨xMac, yMac, some ⟨0, false, 7⟩, .typed Eth.etherTypeArp (Arp.bytes arpReply)⟩ := by
  rintro ⟨-, -, -, h⟩
  cases h

theorem soliciting_wellFormed : soliciting.WellFormed :=
  ⟨by decide, by decide, by decide, fun _ h => by simp [soliciting] at h,
    fun _ h => by simp [soliciting] at h⟩

/-- RFC 4861 section 6.3.7: "A host sends Router Solicitations to the
all-routers multicast address." No sender may address one to all-nodes,
whatever its octets. -/
theorem rs_not_allNodes (s : Nd.Sender) (cause : Nd.Cause) (opts : List Nd.RawOption)
    (ip : Nd.IpFields) (icmp : Bytes) (dst : ip.dst = Nd.allNodes) :
    ¬ Nd.Encodes s cause .rs opts ip icmp := by
  intro h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, dest⟩ := h
  rw [dst] at dest
  exact absurd dest (by decide)

theorem advertiser_wellFormed (interval : Nat) : (advertiser interval).WellFormed := by
  refine ⟨by simp [advertiser, Nd.minLinkMtu], by simp [advertiser, Nd.maxEthernetMtu],
    by show Eth.isGroup yMac = false; decide, fun a h => ?_, fun _ h => by simp [advertiser] at h⟩
  simp only [advertiser, or_false] at h
  subst h
  decide

/-- RFC 8319 section 4: no advertisement has a MaxRtrAdvInterval or a
nonzero Router Lifetime above 65535 seconds. -/
theorem ra_ceilings {s : Nd.Sender} {cause : Nd.Cause} {hop : Option Nat}
    {managed other : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes}
    (h : Nd.Encodes s cause (.ra hop managed other lifetime reachable retrans) opts ip icmp) :
    4 ≤ s.maxRtrAdvInterval ∧ s.maxRtrAdvInterval ≤ 65535 ∧ lifetime ≤ 65535 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, low, high, -, -, life, -⟩ := h
  exact ⟨low, high, by omega⟩

/-- RFC 4861 section 6.2.1: MinRtrAdvInterval "MUST be no less than 3
seconds and no greater than .75 * MaxRtrAdvInterval" for every interface
that sends a Router Advertisement. -/
theorem ra_min_interval {s : Nd.Sender} {cause : Nd.Cause} {hop : Option Nat}
    {managed other : Bool} {lifetime : Nat} {reachable retrans : Option Nat}
    {opts : List Nd.RawOption} {ip : Nd.IpFields} {icmp : Bytes}
    (h : Nd.Encodes s cause (.ra hop managed other lifetime reachable retrans) opts ip icmp) :
    3 ≤ s.minRtrAdvInterval ∧ 4 * s.minRtrAdvInterval ≤ 3 * s.maxRtrAdvInterval := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, low, high, -⟩ := h
  exact ⟨low, high⟩

end Examples

/-! ## Every frame and every ND message has a permitted result

The receive relations of Parts 1 and 3 leave no input without an allowed
result. The choices they leave open stay open: the frame capacity and
maximum-size enforcement on receive (`Eth.Receives`), and the options a host
may ignore (`Nd.mayIgnore`). -/

/-- Every frame has a permitted receive result: the envelope capacity with
the maximum enforced is one choice (IEEE 802.3 clauses 3.2.7, 4.2.4.2.1). -/
theorem eth_receives_total (b : Bytes) : ∃ out, Eth.Receives b out :=
  ⟨_, .envelope, true, Or.inl rfl⟩

/-- Every ICMPv6 message has a permitted ND outcome for a well-formed
receiver. -/
theorem nd_receives_total {rx : Nd.Receiver} (hrx : rx.WellFormed) (ip : Nd.IpFields)
    (icmp : Bytes) : ∃ out, Nd.Receives rx ip icmp out := by
  by_cases hr : rx.role = .router ∧ byteAt icmp 0 = Nd.Kind.redirect.type
  · refine ⟨.discard, hrx, ?_⟩
    split
    · exact Or.inl rfl
    · exact absurd hr ‹_›
  · by_cases hv : ∃ m, Nd.Valid rx ip icmp m
    · obtain ⟨m, hm⟩ := hv
      refine ⟨.accept m.body ((Nd.usedOptions m).filter fun o =>
        !Nd.unusableOnEthernet o && !Nd.mustIgnore rx o && !false), hrx, ?_⟩
      split
      · exact absurd ‹_› hr
      · exact Or.inr ⟨m, hm, Or.inl ⟨fun _ => false, ⟨fun _ h => by simp at h, rfl⟩⟩⟩
    · refine ⟨.discard, hrx, ?_⟩
      split
      · exact absurd ‹_› hr
      · exact Or.inl ⟨hv, rfl⟩

theorem Nd.usedOptionsWithNonce_false (m : Nd.Message) :
    Nd.usedOptionsWithNonce false m = Nd.usedOptions m := by
  unfold Nd.usedOptionsWithNonce Nd.usedOptions
  cases m.body.kind <;> rfl

/-- When no configured MTU is set, or the configured MTU is at most 1500,
`Nd.mustIgnoreConfigured` agrees with RFC 2464's `Nd.mustIgnore`. -/
theorem Nd.mustIgnoreConfigured_eq_mustIgnore (rx : Nd.Receiver)
    (hle : ∀ c, rx.configuredMtu = some c → c ≤ Nd.maxEthernetMtu) (o : Nd.Option') :
    Nd.mustIgnoreConfigured rx o = Nd.mustIgnore rx o := by
  cases o with
  | mtu v =>
    cases hcfg : rx.configuredMtu with
    | none =>
      simp [Nd.mustIgnoreConfigured, Nd.mustIgnore, hcfg]
    | some c =>
      have hc : c ≤ Nd.maxEthernetMtu := hle c hcfg
      simp only [Nd.mustIgnoreConfigured, Nd.mustIgnore, hcfg]
      by_cases hvc : v > c
      · simp [hvc]
      · have hmax : ¬ (v > Nd.maxEthernetMtu) := by omega
        simp [hvc, hmax]
  | _ => rfl

/-- When no configured MTU is set, or the configured MTU is at most 1500,
`Nd.ReceivesConfigured` agrees with canonical `Nd.Receives`. -/
theorem Nd.receivesConfigured_iff_receives (rx : Nd.Receiver)
    (hle : ∀ c, rx.configuredMtu = some c → c ≤ Nd.maxEthernetMtu)
    (ip : Nd.IpFields) (icmp : Bytes) (out : Nd.Outcome) :
    Nd.ReceivesConfigured rx ip icmp out ↔ Nd.Receives rx ip icmp out := by
  have hfun : Nd.mustIgnoreConfigured rx = Nd.mustIgnore rx :=
    funext (Nd.mustIgnoreConfigured_eq_mustIgnore rx hle)
  unfold Nd.ReceivesConfigured Nd.ReceivesConfiguredFor Nd.Receives
  simp only [hfun, Nd.usedOptionsWithNonce_false]

/-- Header length of an Ethernet request: 18 octets with an outer C-tag, 14
octets without one (IEEE 802.3 clause 3.2; IEEE 802.1Q clause 9.3). -/
private theorem Eth.header_len_eq (r : Eth.Request) :
    (Eth.header r).length = if r.tag.isSome then 18 else 14 := by
  cases r with
  | mk dst src tag body =>
    cases tag <;> cases body <;>
      simp [Eth.header, Eth.Client.lengthType, Eth.tciBytes, u16]

/-- On untagged frames at `maxData = maxClientData` (1500), `Eth.EncodesUpTo`
is equivalent to canonical `Eth.EncodesFor .basic` (1514 octets without FCS). -/
theorem Eth.encodesUpTo_maxClientData_untagged_iff_basic (r : Eth.Request) (b : Bytes)
    (huntagged : r.tag = none) :
    Eth.EncodesUpTo Eth.maxClientData r b ↔ Eth.EncodesFor .basic r b := by
  have hhdr : (Eth.header r).length = 14 := by simp [Eth.header_len_eq, huntagged]
  constructor
  · rintro ⟨hgrp, hllc, htyp, hctag, hvid, hpad⟩
    have hdata : r.body.data.length ≤ Eth.maxClientData := by
      cases hb : r.body with
      | llc d => exact hllc d hb
      | typed et d => exact (htyp et d hb).2.2
    refine ⟨?_, hgrp, ?_, hllc, fun et d h => ⟨(htyp et d h).1, (htyp et d h).2.1⟩,
      hctag, hvid, hpad⟩
    · simp only [hhdr, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hdata ⊢; omega
    · simp only [hhdr, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hdata ⊢; omega
  · rintro ⟨hbasic, hgrp, -, hllc, htyp, hctag, hvid, hpad⟩
    refine ⟨hgrp, hllc, fun et d h => ?_, hctag, hvid, hpad⟩
    have hlt := htyp et d h
    refine ⟨hlt.1, hlt.2, ?_⟩
    simp only [hhdr, h, Eth.Client.data, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hbasic ⊢
    omega

/-- On C-tagged frames at `maxData = maxClientData` (1500), `Eth.EncodesUpTo`
is equivalent to canonical `Eth.EncodesFor .qTagged` (1518 octets without FCS). -/
theorem Eth.encodesUpTo_maxClientData_tagged_iff_qTagged (r : Eth.Request) (b : Bytes)
    (htagged : r.tag.isSome = true) :
    Eth.EncodesUpTo Eth.maxClientData r b ↔ Eth.EncodesFor .qTagged r b := by
  have hhdr : (Eth.header r).length = 18 := by simp [Eth.header_len_eq, htagged]
  constructor
  · rintro ⟨hgrp, hllc, htyp, hctag, hvid, hpad⟩
    have hdata : r.body.data.length ≤ Eth.maxClientData := by
      cases hb : r.body with
      | llc d => exact hllc d hb
      | typed et d => exact (htyp et d hb).2.2
    refine ⟨?_, hgrp, ?_, hllc, fun et d h => ⟨(htyp et d h).1, (htyp et d h).2.1⟩,
      hctag, hvid, hpad⟩
    · simp only [hhdr, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hdata ⊢; omega
    · simp only [hhdr, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hdata ⊢; omega
  · rintro ⟨hq, hgrp, -, hllc, htyp, hctag, hvid, hpad⟩
    refine ⟨hgrp, hllc, fun et d h => ?_, hctag, hvid, hpad⟩
    have hlt := htyp et d h
    refine ⟨hlt.1, hlt.2, ?_⟩
    simp only [hhdr, h, Eth.Client.data, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hq ⊢
    omega

/-- Frame length bound for `Eth.EncodesUpTo`: an untagged typed frame carrying
client data up to `maxData` octets has wire length at most `max 60 (14 + maxData)`
(and a C-tagged typed frame at most `max 64 (18 + maxData)`). -/
theorem Eth.encodesUpTo_typed_length_le {maxData et : Nat} {d : Bytes} {r : Eth.Request} {b : Bytes}
    (h : Eth.EncodesUpTo maxData r b) (hb : r.body = .typed et d) :
    b.length ≤ max (if r.tag.isSome then 64 else Eth.minFrameNoFcs)
      ((if r.tag.isSome then 18 else 14) + maxData) := by
  rcases h with ⟨-, -, htyp, -, -, pad, hpad, rfl⟩
  have hd : d.length ≤ maxData := (htyp et d hb).2.2
  have hhdr : (Eth.header r).length = if r.tag.isSome then 18 else 14 := Eth.header_len_eq r
  have hlen : (Eth.header r ++ r.body.data ++ pad).length =
      (if r.tag.isSome then 18 else 14) + d.length + pad.length := by
    simp [hhdr, hb, Eth.Client.data, Nat.add_assoc]
  rw [hlen]
  unfold Eth.padLengthOk at hpad
  unfold Eth.minFrameNoFcs at hpad ⊢
  simp only [hb, Eth.Client.data] at hpad
  cases htag : r.tag.isSome <;>
    simp only [htag, Bool.false_eq_true, ↓reduceIte] at hpad ⊢ <;> omega

/-- At `maxMtu = maxClientData` (1500), `Eth.Ipv4EncodesUpTo` agrees with
canonical `Eth.Ipv4Encodes` (both untagged and C-tagged). -/
theorem Eth.ipv4EncodesUpTo_maxClientData_iff (dst src : Eth.Mac) (tag : Option Eth.Tci)
    (datagram b : Bytes) :
    Eth.Ipv4EncodesUpTo Eth.maxClientData dst src tag datagram b ↔
      Eth.Ipv4Encodes dst src tag datagram b := by
  unfold Eth.Ipv4EncodesUpTo Eth.Ipv4Encodes
  dsimp only
  cases tag with
  | none =>
    rw [Eth.encodesUpTo_maxClientData_untagged_iff_basic _ _ rfl]
    constructor
    · rintro ⟨hd, ⟨-, he⟩, hz⟩; exact ⟨hd, he, hz⟩
    · rintro ⟨hd, he, hz⟩
      refine ⟨hd, ⟨?_, he⟩, hz⟩
      have hhdr : (Eth.header ⟨dst, src, none, .typed Eth.etherTypeIPv4 datagram⟩).length = 14 := by
        simp [Eth.header_len_eq]
      simp only [hhdr, Eth.Client.data, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hd ⊢
      omega
  | some t =>
    rw [Eth.encodesUpTo_maxClientData_tagged_iff_qTagged _ _ rfl]
    constructor
    · rintro ⟨hd, ⟨-, he⟩, hz⟩; exact ⟨hd, he, hz⟩
    · rintro ⟨hd, he, hz⟩
      refine ⟨hd, ⟨?_, he⟩, hz⟩
      have hhdr : (Eth.header ⟨dst, src, some t, .typed Eth.etherTypeIPv4 datagram⟩).length = 18 := by
        simp [Eth.header_len_eq]
      simp only [hhdr, Eth.Client.data, Eth.FrameLimit.withoutFcs, Eth.maxClientData] at hd ⊢
      omega

/-- At `maxMtu = maxEthernetMtu` (1500), `Nd.Sender.WellFormedUpTo` agrees
with canonical `Nd.Sender.WellFormed`. -/
theorem Nd.sender_wellFormedUpTo_maxEthernetMtu_iff (s : Nd.Sender) :
    s.WellFormedUpTo Nd.maxEthernetMtu ↔ s.WellFormed := Iff.rfl

/-- At `maxMtu = maxEthernetMtu` (1500), `Nd.EncodesUpTo` agrees with
canonical `Nd.Encodes`. -/
theorem Nd.encodesUpTo_maxEthernetMtu_iff (s : Nd.Sender) (cause : Nd.Cause) (body : Nd.Body)
    (opts : List Nd.RawOption) (ip : Nd.IpFields) (icmp : Bytes) :
    Nd.EncodesUpTo Nd.maxEthernetMtu s cause body opts ip icmp ↔
      Nd.Encodes s cause body opts ip icmp := by
  unfold Nd.EncodesUpTo
  constructor
  · rintro ⟨hwf, -, henc⟩
    have hcl : max Nd.minLinkMtu (min s.linkMtu Nd.maxEthernetMtu) = s.linkMtu := by
      have hlo := hwf.1
      have hhi := hwf.2.1
      omega
    have hs : { s with linkMtu := max Nd.minLinkMtu (min s.linkMtu Nd.maxEthernetMtu) } = s := by
      cases s; simp [hcl]
    rwa [hs] at henc
  · intro henc
    have hwf : s.WellFormed := henc.1
    have hlo := hwf.1
    have hhi := hwf.2.1
    have hcl : max Nd.minLinkMtu (min s.linkMtu Nd.maxEthernetMtu) = s.linkMtu := by omega
    have hs : { s with linkMtu := max Nd.minLinkMtu (min s.linkMtu Nd.maxEthernetMtu) } = s := by
      cases s; simp [hcl]
    refine ⟨hwf, henc.2.2.2.2.2.2.2.2.2.2.2.2.2.1, ?_⟩
    rwa [hs]

end Link

end
