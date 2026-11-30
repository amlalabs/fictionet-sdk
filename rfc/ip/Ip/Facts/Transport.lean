import Ip.Facts.Pmtu
import Ip.Spec.Transport

section

namespace FictionetSpec.Ip.Host
open FictionetSpec.Ip (byteAt slice v4Ihl v4Tos v4Protocol v4MF v4FragmentOffset RawOption frameIpv4Options)
theorem mem_octetLists : ∀ (n : Nat) (a : List UInt8), a.length = n → a ∈ octetLists n
  | 0, a, h => by simp [List.length_eq_zero_iff.mp h, octetLists]
  | n + 1, x :: rest, h => by
    simp only [octetLists, List.mem_flatMap, List.mem_map]
    exact ⟨x, ⟨x.toNat, List.mem_range.mpr x.toNat_lt, UInt8.ofNat_toNat⟩,
      rest, mem_octetLists n rest (by simpa using h), rfl⟩

theorem recv4WithAcquiring_disabled (cfg : HostConfig) (p : List UInt8)
    (link : LinkCast) (u : Upward) (timestamps : Bool) :
    Recv4WithAcquiring cfg false p link u timestamps ↔ Recv4 cfg p link u timestamps := by
  have disabled : ¬ AcceptedAcquiring4 cfg false p link timestamps := by
    rintro ⟨_, _, d, _, allowed⟩
    exact Bool.false_ne_true allowed.1
  cases u <;> simp [Recv4WithAcquiring, Recv4, disabled]

/-! ## The rules can be met, and only by passing the datagram up -/

/-- Under a valid configuration the interface's addresses are a finite set:
there is a list of them (`HostConfig.Valid.local4`, `own6`: every address has
the length of its family). -/
theorem interfaceAddresses_exist (cfg : HostConfig) (valid : cfg.Valid) (ipv6 : Bool) :
    ∃ l, InterfaceAddresses cfg ipv6 l := by
  refine ⟨(octetLists (if ipv6 then 16 else 4)).filter
    (fun a => if ipv6 then cfg.own6 a else cfg.local4 a), fun a => ?_⟩
  simp only [List.mem_filter]
  refine ⟨fun h => h.2, fun h => ⟨mem_octetLists _ a ?_, h⟩⟩
  cases ipv6
  · exact (valid.local4 a h).1
  · exact (valid.own6 a h).1

open Classical in
/-- A specific destination `SpecDest` allows exists for every destination. -/
theorem specDest_exists (cfg : HostConfig) (ipv6 : Bool) (destination : List UInt8) :
    ∃ spec, SpecDest cfg ipv6 destination spec := by
  cases ipv6
  · by_cases g : (broadcastTo4 cfg destination || multicast4 destination) = true
    · by_cases h : ∃ a, cfg.local4 a = true
      · obtain ⟨a, ha⟩ := h
        refine ⟨some a, ?_⟩
        simp only [SpecDest, Bool.false_eq_true, ↓reduceIte, g]
        exact ⟨fun b hb => by cases hb; exact ha, fun hn => nomatch hn⟩
      · refine ⟨none, ?_⟩
        simp only [SpecDest, Bool.false_eq_true, ↓reduceIte, g, reduceCtorEq, false_imp_iff,
          implies_true, true_and, forall_const]
        intro a
        cases e : cfg.local4 a
        · rfl
        · exact absurd ⟨a, e⟩ h
    · refine ⟨some destination, ?_⟩
      simp only [SpecDest, Bool.false_eq_true, ↓reduceIte, g]
  · exact ⟨some destination, by simp only [SpecDest, ↓reduceIte]⟩

open Classical in
/-- RECV is never stuck: under a valid configuration every whole IPv4 datagram
has an allowed outcome. -/
theorem recv4_total (cfg : HostConfig) (valid : cfg.Valid) (p : List UInt8) (link : LinkCast) :
    ∃ u, Recv4 cfg p link u := by
  by_cases h : Accepted4 cfg p link ∧ v4Protocol p ≠ 1 ∧ cfg.upper4 (v4Protocol p) = true
  · obtain ⟨spec, hs⟩ := specDest_exists cfg false (destination4 p)
    obtain ⟨l, hl⟩ := interfaceAddresses_exist cfg valid false
    exact ⟨.transport _ (received4 cfg p link spec l), h.1, rfl, h.2.1, h.2.2, spec, l, hs, hl, rfl⟩
  · exact ⟨.none, h⟩

open Classical in
/-- The same for IPv6. -/
theorem recv6_total (cfg : HostConfig) (valid : cfg.Valid) (p : List UInt8) (linkGroup : Bool) :
    ∃ u, Recv6 cfg p linkGroup u := by
  by_cases h : ∃ protocol position, Accepted6 cfg p protocol position ∧ protocol ≠ 58 ∧
      protocol ≠ 50 ∧ protocol ≠ 51 ∧ cfg.upper6 protocol = true
  · obtain ⟨protocol, position, ha, h58, h50, h51, hu⟩ := h
    obtain ⟨spec, hs⟩ := specDest_exists cfg true (destination6 p)
    obtain ⟨l, hl⟩ := interfaceAddresses_exist cfg valid true
    exact ⟨.transport protocol (received6 cfg p position linkGroup spec l),
      position, ha, h58, h50, h51, hu, spec, l, hs, hl, rfl⟩
  · exact ⟨.none, h⟩

/-- The datagram goes up to its protocol only: a transport outcome names the
datagram's protocol. -/
theorem recv4_protocol {cfg : HostConfig} {p : List UInt8} {link : LinkCast} {protocol : Nat}
    {d : Received} (h : Recv4 cfg p link (.transport protocol d)) : protocol = v4Protocol p :=
  h.2.1

/-- What IP hands up is what the protocol spec's host contract delivers:
every IPv4 datagram passed to a transport is one `Ipv4HostDelivery` allows
delivering, and the record's addresses are its header's. -/
theorem recv4_hostDelivery {cfg : HostConfig} {p : List UInt8} {link : LinkCast}
    {protocol : Nat} {d : Received} (h : Recv4 cfg p link (.transport protocol d)) :
    ∃ dg, FictionetSpec.Ip.ipv4Meaning p = some dg ∧
      FictionetSpec.Ip.Ipv4HostDelivery (hostAddresses cfg) true (link == .broadcast) dg true ∧
      dg.header.src = addr4 d.source ∧ dg.header.dst = addr4 d.destination := by
  obtain ⟨⟨ok, _, addressed, clean⟩, _, _, _, spec, l, _, _, rfl⟩ := h
  obtain ⟨dg, opts, meaning, _, _, dst, src⟩ := meaning4 p ok clean.1
  obtain ⟨dg', meaning', delivery⟩ := hostDelivery4_accept cfg p link ok addressed clean
  have same : dg' = dg := Option.some.inj (meaning'.symm.trans meaning)
  subst same
  exact ⟨dg', meaning, delivery, src, dst⟩

namespace Witness
theorem exampleHost_valid : exampleHost.Valid where
  mtu4 := by decide
  mtu6 := by decide
  pmtuPath6 := fun _ h => h
  emtu4 := by decide
  emtu6 := by decide
  timeout4 := by decide
  gateways := by simp [exampleHost]
  mdl := by decide
  ttl := by decide
  hopLimit := by decide
  icmpHeader := rfl
  udpHeader := rfl
  tcpHeader := rfl
  local4 := fun a h => by
    have e : a = [192, 0, 2, 2] := beq_iff_eq.mp h
    subst e; decide
  own6 := fun a h => by
    have e : a = ex6 := beq_iff_eq.mp h
    subst e; decide
  source6 := ⟨ex6, by decide⟩
  oldMtu := fun current total headerOctets floor => legacyMtu_valid current total headerOctets floor
  oldMtuDescends := fun current total headerOctets above =>
    legacyMtu_lt current total headerOctets above
  allNodes6 := by decide
  solicitedNodes6 := fun a h _ => by
    have e : a = ex6 := beq_iff_eq.mp h
    subst e; decide

theorem ipv4Example_accepted : Accepted4 exampleHost ipv4Example .unicast := by
  unfold Accepted4 WellFormed4 Whole4 Addressed4 Clean4 FictionetSpec.Ip.ChecksumVerifies
  unfold ipv4Example
  decide +kernel

theorem exampleHost_interfaces4 : InterfaceAddresses exampleHost false [[192, 0, 2, 2]] := by
  intro a
  simp only [List.mem_singleton, Bool.false_eq_true, ↓reduceIte, exampleHost, beq_iff_eq]

/-- The rules can be met by passing the datagram up: RECV gives the example to
UDP with `ipv4ExampleReceived`. -/
theorem ipv4Example_passed :
    Recv4 exampleHost ipv4Example .unicast (.transport 17 ipv4ExampleReceived) := by
  refine ⟨ipv4Example_accepted, by unfold ipv4Example; decide +kernel, by decide, rfl,
    some [192, 0, 2, 2], [[192, 0, 2, 2]], ?_, exampleHost_interfaces4, rfl⟩
  unfold SpecDest
  have : (broadcastTo4 exampleHost (destination4 ipv4Example) ||
      multicast4 (destination4 ipv4Example)) = false := by unfold ipv4Example; decide +kernel
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  unfold ipv4Example; decide +kernel

/-- The host that never passes a datagram up breaks RECV (RFC 791 3.3: "the
pending call is satisfied by passing the information from the datagram to the
user"). -/
theorem nothing4_breaks : ¬ Recv4 exampleHost ipv4Example .unicast .none := by
  intro h
  exact h ⟨ipv4Example_accepted, by unfold ipv4Example; decide +kernel, rfl⟩

private def quotedIpv4WithOptions (p : UInt8) (n : Nat) : List UInt8 :=
  [0x46, 0, 0, 44, 0, 0, 0, 0, 64, p] ++ List.replicate (14 + n) 0

theorem icmp4_tcp_quote_counts_octets_after_ip_options :
    FictionetSpec.Ip.quotedProtocol (quotedIpv4WithOptions 6 7) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol4 (quotedIpv4WithOptions 6 7) = none ∧
    FictionetSpec.Ip.deliveredQuotedProtocol4 (quotedIpv4WithOptions 6 8) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol4 (quotedIpv4WithOptions 17 7) = some 17 := by
  decide +kernel

private def quotedIpv6WithOptions (p : UInt8) (n : Nat) : List UInt8 :=
  [0x60] ++ List.replicate 39 0 ++ [p] ++ List.replicate (7 + n) 0

theorem icmp6_tcp_quote_counts_octets_after_extensions :
    FictionetSpec.Ip.invokingProtocol (quotedIpv6WithOptions 6 7) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol6 (quotedIpv6WithOptions 6 7) = none ∧
    FictionetSpec.Ip.deliveredQuotedProtocol6 (quotedIpv6WithOptions 6 8) = some 6 ∧
    FictionetSpec.Ip.deliveredQuotedProtocol6 (quotedIpv6WithOptions 17 7) = some 17 := by
  decide +kernel

end Witness
end FictionetSpec.Ip.Host

end
