import StackProofs.Top.Glue.PollAnyIpSender
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase

/-! The IPv4 datagram the host writes for a send from any source it sends from is one it may
send: a source only taken in counts as its own for that send. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip fictionet_interface_datagrams IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- The sources `header_for` sends an IPv4 datagram from at the clock `clock`: none, in address
initialization; an address the host holds; one it only takes in. -/
def SendSource4 (c : Config) (e4 : List Cidr4) (r4 : List routes.Route4) (clock : U64)
    (rq : IpSend U32 Unit) (src dst : U32) : Prop :=
  (src.val / 2 ^ 24 = 0 ∧ rq.initializing = true ∧ rq.protocol.val = 17 ∧
      src.val = 0 ∧ dst.val = 4294967295) ∨
    (src.val / 2 ^ 24 ≠ 0 ∧
      (e4.any (fun e => e.address == src) = true ∨ takenSender4 c e4 r4 clock src = true))

/-- What is written for the source `s` alone, as the one address the host holds. -/
private theorem taken_addr_ok {src : U32} (unicast : unicastSource4 src = true) :
    Addr4Ok [⟨src, 32#u8⟩] ⟨src, 32#u8⟩ := by
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
  obtain ⟨⟨⟨zero, loopback⟩, multicast⟩, linkLocal⟩ := unicast
  have narrow : ¬ ((32#u8 : U8).val < 31) := by decide
  refine ⟨(by show (32#u8 : U8).val ≤ 32; decide), zero, loopback, ?_, linkLocal, fun less => absurd less narrow,
    fun f inside less => ?_⟩
  · show src.val / 16777216 < 224
    omega
  · obtain rfl := List.mem_singleton.mp inside
    exact absurd less narrow

/-- What `ipv4.write` wrote for a send from `s` to `d`, and that `host` may send it. -/
structure SenderWrote4 (host : HostConfig) (c : Config) (rq : IpSend U32 Unit) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat) (out' : Slice U8) (dg : Ipv4Datagram) (floorHeld : Bool)
    (identification : U16) : Prop where
  write_eq : fictionet_proto_ip.ipv4.write out
      { tos := rq.tos, identification,
        dont_fragment := (sendOf rq (wire (out.val.drop 20))).df4 floorHeld,
        ttl := rq.hop_limit.getD c.hop_limit, protocol := rq.protocol,
        source := core.num.U32.from_be_bytes s, destination := core.num.U32.from_be_bytes d } =
      ok (true, out')
  length_eq : out'.length = out.length
  drop_eq : out'.val.drop 20 = out.val.drop 20
  encodes : Ipv4Encodes dg (wire out'.val)
  total_length : dg.header.totalLength.toNat = out.length
  tos_eq : dg.header.tos.toNat = rq.tos.val
  identification_eq : dg.header.identification.toNat = identification.val
  key_eq : Ipv4IdKey dg =
    ((core.num.U32.from_be_bytes s).val, (core.num.U32.from_be_bytes d).val, rq.protocol.val)
  df_eq : dg.header.df = (sendOf rq (wire (out.val.drop 20))).df4 floorHeld
  atomic : (sendOf rq (wire (out.val.drop 20))).df4 floorHeld = true → Ipv4Atomic dg
  built : Ipv4Built host clockMs (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld)

private theorem senderWrote4 {host : HostConfig} {c : Config} {held : List Cidr4} {e6 : Addresses6} {g4 : List U32}
    {g6 : List U128} {rq : IpSend U32 Unit} {s d : Std.Array U8 4#usize} {out out' : Slice U8} {clockMs : Nat}
    {dg : Ipv4Datagram} {floorHeld : Bool} {identification : U16}
    (written : Ipv4BuiltOfWrite c held e6 g4 g6 rq s d out clockMs out' dg floorHeld identification)
    (built : Ipv4Built host clockMs (sendOf rq (wire (out.val.drop 20))) dg (floorHeld := floorHeld)) :
    SenderWrote4 host c rq s d out clockMs out' dg floorHeld identification :=
  ⟨written.write_eq, written.length_eq, written.drop_eq, written.encodes, written.total_length,
    written.tos_eq, written.identification_eq, written.key_eq, written.df_eq, written.atomic, built⟩

/-- The datagram written for a send from `s`, and that the host with the source among its own
may send it. -/
theorem sender4_built_of_write
    {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {clock : U64}
    (hok : RoutedConfigOk c e4 e6 g4 g6)
    (rq : IpSend U32 Unit) (s d : Std.Array U8 4#usize)
    (out : Slice U8) (clockMs : Nat)
    (hsrc_eq : rq.source = .V4 s) (hdst_eq : rq.destination = .V4 d)
    (h20 : 20 ≤ out.length) (hmax : out.length ≤ 65535)
    (httl : (rq.hop_limit.getD c.hop_limit).val ≠ 0)
    (hsrc_ok : SendSource4 c e4 r4 clock rq (core.num.U32.from_be_bytes s) (core.num.U32.from_be_bytes d))
    (hdst_nz : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 0)
    (hdst_nlb : (core.num.U32.from_be_bytes d).val / 2 ^ 24 ≠ 127)
    (floorHeld : Bool := false) (identification : U16 := 0#u16) :
    ∃ out' dg, SenderWrote4 (sendHost c e4 e6 g4 g6 r4 r6 clock rq) c rq s d out clockMs out' dg floorHeld identification := by
  unfold sendHost
  rw [senderOf_v4 hsrc_eq hdst_eq]
  set src := core.num.U32.from_be_bytes s with srcIs
  cases is : takenSender4 c e4 r4 clock src with
  | false =>
    obtain ⟨out', dg, written⟩ := ipv4_built_of_write_ge_68 c e4 e6 g4 g6 hok rq s d out clockMs
      hsrc_eq hdst_eq h20 hmax httl
      (hsrc_ok.imp id fun ok => ⟨ok.1, ok.2.resolve_right (by rw [is]; simp)⟩)
      hdst_nz hdst_nlb floorHeld identification
    refine ⟨out', dg, senderWrote4 written ?_⟩
    rw [senderAddress4_of_no is, hostConfigTaking_none]
    exact written.built
  | true =>
  have taken := takenSender4_iff.mp is
  have assigned : src.val / 2 ^ 24 ≠ 0 := fun zero => by
    rw [takenSender4_of_zero zero] at is; cases is
  have okAlone : RoutedConfigOk c [⟨src, 32#u8⟩] e6 g4 g6 := {
    mtu_ge := hok.mtu_ge, mtu_le := hok.mtu_le, hop_limit_pos := hok.hop_limit_pos
    reassembly_timeout_pos := hok.reassembly_timeout_pos
    addrs4_ok := fun e inside => by rw [List.mem_singleton.mp inside]; exact taken_addr_ok taken.unicast
    addrs6_ok := hok.addrs6_ok, groups4_ok := hok.groups4_ok, groups6_ok := hok.groups6_ok }
  obtain ⟨out', dg, written⟩ := ipv4_built_of_write_ge_68 c [⟨src, 32#u8⟩] e6 g4 g6 okAlone rq s d out clockMs
    hsrc_eq hdst_eq h20 hmax httl (.inr ⟨assigned, by simp [← srcIs]⟩) hdst_nz hdst_nlb floorHeld identification
  refine ⟨out', dg, senderWrote4 written ?_⟩
  have fields := written.built.fields
  have source : dg.header.src = src.bv := by
    have read := fields.src_eq
    simp only [RfcFormIpReading.ipSendOf, hsrc_eq, RfcFormIpReading.ipAddrOf,
      IpLayerSend.ipWire_eq_wire] at read
    rw [← u32_from_be_bytes_wire s, addr4_natBytes] at read
    exact read
  have value : dg.header.src.toNat = src.val := by rw [source]; rfl
  refine Ipv4BuiltFields.spec { fields with ttl_eq := fields.ttl_eq, may_send := ?_ }
  obtain ⟨ttl, from_, destination, outside, _⟩ := fields.may_send
  refine ⟨ttl, ?_, destination, outside, (fun no => nomatch no)⟩
  rcases from_ with ⟨_, network, limited, _, multicast⟩ | init
  · refine .inl ⟨?_, network, limited, ?_, multicast⟩
    · show (hostConfigTaking _ _).local4 (natBytes 4 dg.header.src.toNat) = true
      rw [value]
      simp [hostConfigTaking, senderAddress4, is, TakenAddress.names4]
    · show ¬ (hostOf c e4 e6 g4 g6).broadcast4 (natBytes 4 dg.header.src.toNat) = true
      rw [value, hostOf_broadcast4]
      intro wide
      obtain ⟨cidr, inside, same⟩ := List.any_eq_true.mp wide
      have none_ := taken.notBroadcast
      simp only [bcast4, Bool.or_eq_false_iff, List.any_eq_false, decide_eq_true_eq] at none_
      apply none_.2 cidr inside
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at same
      exact ⟨same.1, (natBytes4_inj _ _ (u32_lt src) (directed cidr).isLt same.2).symm⟩
  · exact .inr init

#print axioms sender4_built_of_write

end StackGlue.Poll
