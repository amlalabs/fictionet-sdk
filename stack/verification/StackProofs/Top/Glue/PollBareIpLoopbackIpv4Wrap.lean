import StackProofs.Top.Glue.PollBareIpLoopbackUdpEmit
import Ipv4Write
import CallTime
import AddressOctets

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open StackEffect.Tx (ipMem)
open StackDifftest (StackHost)
open StackDriven.Prepare (ipLayer)
open FictionetSpec.Ip
open scoped UdpLayerRfc
open fictionet_layer_udp (PROTOCOL)

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

private abbrev mem := ipMem R0 MB0
private abbrev addr := bareIpLoopbackCidr.address
private abbrev octets := core.num.U32.to_be_bytes addr

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem cache_loopback_hop (h : StackHost R0 MB0) (ready : BareIpLoopbackIpv4Ready h) :
    Host.cache_hop4 mem h addr addr 0#u8 =
      ok { h with last4 := (addr, some addr), last4_until := core.num.U64.MAX } := by
  have top16 : addr >>> 16#i32 = ok 49152#u32 := by
    obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
      (U32.ShiftRight_IScalar_spec addr 16#i32 (by decide) (by decide))
    have eq : v = 49152#u32 := UScalar.eq_of_val_eq (value.trans (by decide))
    rwa [eq] at run
  have route := bare_ip_loopback_ipv4_route h ready
  have normalized : ({ h with v4_len := 1#usize, routes4_len := 0#usize, redirect4_set := false } :
      StackHost R0 MB0) = h := by rw [← ready.noRedirect, ← ready.addressCount, ← ready.emptyRoutes]
  unfold Host.cache_hop4
  simp [ready.noRedirect, bare_ip_loopback_addr4_first_byte, top16, ready.addressCount, ready.emptyRoutes]
  have lookup : Host.next_hop4_for_at mem
      { h with v4_len := 1#usize, routes4_len := 0#usize, redirect4_set := false } addr addr 0#u8 h.now =
      ok (some addr) := by rwa [normalized]
  exact thenOk lookup rfl

/-- The native IPv4 wrap writes the atomic IPv4 packet over the already
serialized UDP payload, preserving every UDP byte. -/
theorem bare_ip_loopback_ipv4_wrap (ip : StackEffect.StackIp R0 MB0)
    (ready : BareIpLoopbackIpv4Ready ip.host) (now : U64) (len : Usize) (out : Slice U8)
    (fits : 20 ≤ out.length ∧ out.length ≤ 65535) :
    ∃ (ip' : StackEffect.StackIp R0 MB0) (frame : Slice U8) (packet : Ipv4Datagram),
      (ipLayer R0 MB0).wrap ip now (bareIpLoopbackUdpHeader len none .Want).requested out = ok (ip', frame) ∧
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
  let base : StackHost R0 MB0 := { ip.host with now := eff }
  let h : StackHost R0 MB0 := { base with last4 := (addr, some addr), last4_until := core.num.U64.MAX }
  have baseReady : BareIpLoopbackIpv4Ready base :=
    ⟨ready.addressCount, ready.address, ready.config, ready.lastRoute, ready.noRedirect,
      ready.emptyRoutes, ready.noPmtu, ready.payloadLimit⟩
  have cache : Host.cache_hop4 mem base addr addr 0#u8 = ok h := cache_loopback_hop base baseReady
  have df : Host.send_df4 mem h .Want addr = ok .Set := by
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
    change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap mem ip now
      (bareIpLoopbackUdpHeader len none .Want).requested out = _
    unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.wrap
    simp only [Machines.call_time_eq, Std.bind_ok, Std.uncurry_apply_pair, timestamp,
      bareIpLoopbackUdpHeader, lift, readAddr, ready.lastRoute, bne_iff_ne, defaultTtl]
    rw [ite_eq_left differs, ← ready.lastRoute]
    exact thenOk cache (thenOk df (thenOk written rfl))
  · simpa only [List.map_drop] using payload

#print axioms bare_ip_loopback_ipv4_wrap

end StackGlue.Poll
