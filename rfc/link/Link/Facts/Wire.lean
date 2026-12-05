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

end Link

end
