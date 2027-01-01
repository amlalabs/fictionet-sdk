import DatagramsInterface.Effect.LeadingNone
import IpLayer.Top.HostWrap
import StackProofs.Top.Glue.PollBareIpLoopbackUdpEmit
import Ipv4Write
import CallTime
import AddressOctets
import IpLayer.Effect.Host.CacheHop4

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open StackDifftest (StackHost)
open StackDriven.Prepare (ipLayer)
open FictionetSpec.Ip
open scoped UdpLayerRfc
open fictionet_layer_udp (PROTOCOL)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

private abbrev addr := bareIpLoopbackCidr.address
private abbrev octets := core.num.U32.to_be_bytes addr

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem cache_loopback_hop (h : StackHost im) (ready : BareIpLoopbackIpv4Ready h) :
    Host.cache_hop4 (ipMem im) h addr addr 0#u8 =
      ok { h with last4 := (addr, some addr), last4_until := core.num.U64.MAX } :=
  IpEffect.cache_hop4_effect.mpr (.filled
    ⟨ready.addressCount, ready.noRedirect, ready.emptyRoutes, by decide, by decide⟩
    (bare_ip_loopback_ipv4_route h ready))

/-- The native IPv4 wrap writes the atomic IPv4 packet over the already
serialized UDP payload, preserving every UDP byte. -/
theorem bare_ip_loopback_ipv4_wrap (ip : StackEffect.StackIp im)
    (ready : BareIpLoopbackIpv4Ready ip.host) (now : U64) (len : Usize) (out : Slice U8)
    (fits : 20 ≤ out.length ∧ out.length ≤ 65535) :
    ∃ (ip' : StackEffect.StackIp im) (frame : Slice U8) (packet : Ipv4Datagram),
      (ipLayer im).wrap ip now (bareIpLoopbackUdpHeader len none .Want).requested out = ok (ip', frame) ∧
      ip' = { ip with host := { ip.host with
        now := max (Machines.callNow now) ip.host.now
        last4 := (addr, some addr)
        last4_until := core.num.U64.MAX } } ∧
      frame.length = out.length ∧ frame.val.drop 20 = out.val.drop 20 ∧
      Ipv4Encodes packet (octs frame.val) ∧ packet.header.ihl.toNat = 5 ∧
      packet.header.totalLength.toNat = out.length ∧ packet.header.df = true ∧
      packet.header.mf = false ∧ packet.header.fragmentOffset.toNat = 0 ∧
      packet.header.ttl.toNat = 64 ∧ packet.header.protocol.toNat = PROTOCOL.val ∧
      packet.header.src.toNat = addr.val ∧ packet.header.dst.toNat = addr.val ∧
      packet.payload = octs (out.val.drop 20) := by
  let eff := max (Machines.callNow now) ip.host.now
  let base : StackHost im := { ip.host with now := eff }
  let h : StackHost im := { base with last4 := (addr, some addr), last4_until := core.num.U64.MAX }
  have baseReady : BareIpLoopbackIpv4Ready base :=
    ⟨ready.addressCount, ready.address, ready.config, ready.lastRoute, ready.noRedirect,
      ready.emptyRoutes, ready.noPmtu, ready.payloadLimit⟩
  have cache : Host.cache_hop4 (ipMem im) base addr addr 0#u8 = ok h := cache_loopback_hop base baseReady
  have df : Host.send_df4 (ipMem im) h .Want addr = ok .Set := by
    rw [IpEffect.send_df4_eq]
    change (if ip.host.has_pmtu4 then _ else _) = _
    rw [ready.noPmtu]
    rfl
  let bits : fictionet_proto_ip.ipv4.Outgoing :=
    { tos := 0#u8
      identification := 0#u16
      dont_fragment := true
      ttl := 64#u8
      protocol := PROTOCOL
      source := addr
      destination := addr }
  obtain ⟨⟨flag, frame⟩, written, fields⟩ :=
    Library.ok_of_spec (Ipv4Write.ipv4_header_write out bits)
  have success : flag = true := by
    cases flag
    · exact (fields.2 fits).elim
    · rfl
  subst flag
  obtain ⟨_, _, sameLength, sameBody, packet, encoded, ihl, total, _, _, _, flag, mf, off, ttl, proto,
    src, dst, _, payload⟩ := fields
  have byteBody : frame.val.drop 20 = out.val.drop 20 := by
    apply UdpLayerRfc.octs_inj
    rw [List.map_drop, List.map_drop]
    exact sameBody
  refine ⟨{ ip with host := h }, frame, packet, ?_, rfl, sameLength, byteBody, encoded,
    ihl, total, flag, mf, off, ttl, proto, src, dst, ?_⟩
  · have timestamp : (if Machines.callNow now > ip.host.now then ok (Machines.callNow now)
        else ok ip.host.now) = ok eff := by
      by_cases later : ip.host.now < Machines.callNow now
      · simp only [eff, later, ↓reduceIte, max_eq_left (le_of_lt later)]
      · simp only [eff, later, ↓reduceIte, max_eq_right (not_lt.mp later)]
    have defaultTtl : ip.host.config.hop_limit = 64#u8 := by rw [ready.config]; rfl
    have readAddr : core.num.U32.from_be_bytes octets = addr := AddressOctets.u32_from_to _
    have differs : (0#u32 : U32) ≠ addr := by
      change (0#u32 : U32) ≠ bareIpLoopbackCidr.address
      unfold bareIpLoopbackCidr
      decide
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32LeadingFrameU32SendRefusal.wrap (ipMem im) ip now
      (bareIpLoopbackUdpHeader len none .Want).requested out = _
    refine IpLayerTop.wrap_iff.mpr ⟨_, rfl, (IpLayerTop.host_wrap_bare_iff DatagramsEffect.none_len).mpr ?_⟩
    unfold fictionet_layer_ip.Host.wrap_bare
    simp only [Machines.call_time_eq, Std.bind_ok, Std.uncurry_apply_pair, timestamp,
      bareIpLoopbackUdpHeader, lift, readAddr, ready.lastRoute, bne_iff_ne, defaultTtl]
    rw [ite_eq_left differs, ← ready.lastRoute]
    exact thenOk cache (thenOk df (thenOk rfl (thenOk rfl (thenOk written rfl))))
  · simpa only [List.map_drop] using payload

#print axioms bare_ip_loopback_ipv4_wrap

end StackGlue.Poll
