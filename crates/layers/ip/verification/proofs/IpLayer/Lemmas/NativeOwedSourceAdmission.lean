import IpLayer.Lemmas.NativeOwedPacket
import IpLayer.Top.Routes.Lookup4Loop
import Library

/-! Source admission on a successful native owed-packet recheck. -/

open Aeneas Aeneas.Std Result
open fictionet_core.addresses (Address)
open fictionet_layer_ip FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerDropTo

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

local notation "HostState" => Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6
local notation "Mem" => memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- The native any-IP source arm is justified at the host's stored clock by
an active longest-prefix match through a held gateway. -/
theorem native_sends_from4_longest_prefix (mem : Mem) {host : HostState} {source : U32}
    (admitted : Host.sends_from4 mem host source = ok true) :
    Host.holds4 mem host source = ok true ∨
      (host.config.any_ip = true ∧ routes.is_unicast4 source = ok true ∧
        ∃ table gateway,
          mem.coreconvertAsRefSelf_Routes4SliceRoute4Inst.as_ref host.routes4 = ok table ∧
          LongestPrefixRoute4
            ((table.val.take host.routes4_len.val).map (fun route =>
              ⟨route.«prefix».bv, route.prefix_len.val, route.gateway.bv, route.expires_at.val⟩))
            source.bv host.now.val (some gateway.bv) ∧
          Host.holds4 mem host gateway = ok true) := by
  rcases native_sends_from4_source mem admitted with held | ⟨_, _, cfg, unicast, table, gateway, read, call, localGw⟩
  · exact .inl held
  · obtain ⟨found, lookup, longest⟩ := IpLayerRoutes.lookup4_rfc table host.routes4_len host.default4 source host.now
    have result := Library.ok_inj (lookup.symm.trans call)
    rw [result] at longest
    exact .inr ⟨cfg, unicast, table, gateway, read, longest, localGw⟩

/-- IPv6 source admission has the corresponding active longest-prefix
witness, through a gateway the native IPv6 host owns. -/
theorem native_sends_from6_longest_prefix (mem : Mem) {host : HostState} {source : U128}
    (admitted : Host.sends_from6 mem host source = ok true) :
    Host.holds6 mem host source = ok true ∨
      (host.config.any_ip = true ∧ routes.is_unicast6 source = ok true ∧
        ∃ table gateway,
          mem.coreconvertAsRefSelf_Routes6SliceRoute6Inst.as_ref host.routes6 = ok table ∧
          LongestPrefixRoute6
            ((table.val.take host.routes6_len.val).map (fun route =>
              ⟨route.«prefix».bv, route.prefix_len.val, route.gateway.bv, route.expires_at.val⟩))
            source.bv host.now.val (some gateway.bv) ∧
          v6.Host.own6 mem host gateway = ok true) := by
  rcases native_sends_from6_source mem admitted with held | ⟨_, cfg, unicast, table, gateway, read, call, localGw⟩
  · exact .inl held
  · obtain ⟨found, lookup, longest⟩ := IpLayerRoutes.lookup6_rfc table host.routes6_len host.default6 source host.now
    have result := Library.ok_inj (lookup.symm.trans call)
    rw [result] at longest
    exact .inr ⟨cfg, unicast, table, gateway, read, longest, localGw⟩

/-- For a retained IPv4 packet, the result exposes its actual decoded header,
route key, and the exact source test or unspecified IGMP guard. -/
theorem native_owed_hop4_admission (mem : Mem) {host : HostState} {packet : Slice U8}
    {now : U64} {hop : Address} (kept : nativeOwedPacketHop4 mem host packet now = ok (some hop)) :
    ∃ header gateway,
      v4.taken packet = ok (some header) ∧
      ((header.source = 0#u32 ∧ header.protocol = igmp.PROTOCOL) ∨
        Host.sends_from4 mem host header.source = ok true) ∧
      Host.next_hop4_for_at mem host header.source header.destination header.tos now =
        ok (some gateway) ∧ Address.v4 gateway = ok hop := by
  unfold nativeOwedPacketHop4 at kept
  obtain ⟨decoded, parse, kept⟩ := Library.bind_ok_inv kept
  cases decoded with
  | none => simp at kept
  | some header =>
    obtain ⟨eligible, checked, kept⟩ := Library.bind_ok_inv kept
    cases eligible with
    | false => simp at kept
    | true =>
      obtain ⟨route, routed, kept⟩ := Library.bind_ok_inv kept
      cases route with
      | none => simp at kept
      | some gateway =>
        obtain ⟨address, packed, kept⟩ := Library.bind_ok_inv kept
        have addressEq := Option.some.inj (Library.ok_inj kept)
        refine ⟨header, gateway, parse, ?_, routed, addressEq ▸ packed⟩
        split at checked
        · exact .inl ‹_›
        · exact .inr checked

/-- For a retained IPv6 packet, expose the parsed header and actual route
through the source test or the literal unspecified MLD destination guard. -/
theorem native_owed_hop6_admission (mem : Mem) {host : HostState} {packet : Slice U8}
    {now : U64} {hop : Address} (kept : nativeOwedPacketHop6 mem host packet now = ok (some hop)) :
    ∃ header,
      fictionet_proto_ip.ipv6.fixed packet = ok (some header) ∧
      ((header.source = 0#u128 ∧ header.destination = mld.ALL_MLDV2_ROUTERS) ∨
        Host.sends_from6 mem host header.source = ok true) ∧
      Host.next_hop6_at mem host header.destination now = ok (some hop) := by
  unfold nativeOwedPacketHop6 at kept
  obtain ⟨decoded, parse, kept⟩ := Library.bind_ok_inv kept
  cases decoded with
  | none => simp at kept
  | some header =>
    obtain ⟨eligible, checked, kept⟩ := Library.bind_ok_inv kept
    cases eligible with
    | false => simp at kept
    | true =>
      refine ⟨header, parse, ?_, kept⟩
      split at checked
      · exact .inl ‹_›
      · exact .inr checked

end IpLayerDropTo
