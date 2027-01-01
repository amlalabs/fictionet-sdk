import StackProofs.Top.Glue.PollAnyIpSender
import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import StackProofs.Top.Glue.PollAnyIpSender4Native
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import IpLayer.Top.Arguments6
import IpLayer.Lemmas.Send.Ipv6BuiltOfWrite
import IpLayer.Top.NotOwnAnswer6

/-! An IPv6 send from any source the host sends from, with `any_ip` on or off: which sources get a
header, what the host answers for them, and that the packet it writes is one it may send. A source
only taken in counts as its own for that send. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip fictionet_interface_datagrams
open IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4}
  {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {clock : U64}
  {s : StackDriven.IpState im} {q : Whole.State} {rq : IpSend U32 fictionet_interface_datagrams.Leading}

/-- The sources `header_for` sends an IPv6 packet from at the clock `clock`: none, in address
initialization; an address the host holds; one it only takes in. -/
def SendSource6 (c : Config) (e6 : Addresses6) (r6 : List routes.Route6) (clock : U64)
    (rq : IpSend U32 fictionet_interface_datagrams.Leading) (src : U128) : Prop :=
  (src.val = 0 ∧ Initialization6Send (sendOf rq []) = true) ∨
    (src.val ≠ 0 ∧
      (e6.held.any (fun e => e.address == src) = true ∨ takenSender6 c e6 r6 clock src = true))

/-- What `ipv6.write` wrote for a send from `s` to `d`, and that `host` may send it. -/
structure SenderWrote6 (host : HostConfig) (c : Config) (rq : IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 16#usize)
    (nh : U128) (out out' : Slice U8) : Prop where
  write_eq : fictionet_proto_ip.ipv6.write out
      { traffic_class := rq.tos, flow_label := 0#u32, next_header := rq.protocol,
        hop_limit := rq.hop_limit.getD c.hop_limit,
        source := core.num.U128.from_be_bytes s, destination := core.num.U128.from_be_bytes d } =
      ok (true, out')
  length_eq : out'.length = out.length
  drop_eq : out'.val.drop 40 = out.val.drop 40
  source_eq : source6 (wire out'.val) = wire s.val
  destination_eq : destination6 (wire out'.val) = wire d.val
  traffic_class_eq : trafficClass6 (wire out'.val) = rq.tos.val
  next_header_eq : v6NextHeader (wire out'.val) = rq.protocol.val
  built : Ipv6Built host (sendOf rq (wire (out.val.drop 40))) ⟨natBytes 16 nh.val, wire out'.val, rq.tos.val⟩

/-- The packet written for a send from `s`, and that the host with the source among its own may
send it. -/
theorem sender6_built_of_write (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (clock : U64)
    (rq : IpSend U32 fictionet_interface_datagrams.Leading) (s d : Std.Array U8 16#usize) (nh : U128) (out : Slice U8)
    (hsrc_eq : rq.source = .V6 s) (hdst_eq : rq.destination = .V6 d) (bare : rq.options.len = 0#u8)
    (h40 : 40 ≤ out.length) (hmax : out.length - 40 ≤ 65535)
    (hp0 : rq.protocol.val ≠ 0) (hp43 : rq.protocol.val ≠ 43) (hp44 : rq.protocol.val ≠ 44)
    (hp46 : rq.protocol.val ≠ 46) (hp50 : rq.protocol.val ≠ 50) (hp51 : rq.protocol.val ≠ 51)
    (hp59 : rq.protocol.val ≠ 59) (hp60 : rq.protocol.val ≠ 60)
    (hd0 : (core.num.U128.from_be_bytes d).val ≠ 0)
    (hd1 : (core.num.U128.from_be_bytes d).val ≠ 1)
    (hdmc : ¬ ((core.num.U128.from_be_bytes d).val / 2 ^ 120 = 255 ∧
      (((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 0 ∨
        (((core.num.U128.from_be_bytes d).val / 2 ^ 112) % 16 = 1 ∧ c.loopback = false))))
    (hs1 : (core.num.U128.from_be_bytes s).val ≠ 1)
    (hsmc : (core.num.U128.from_be_bytes s).val / 2 ^ 120 ≠ 255)
    (hs_ok : SendSource6 c e6 r6 clock rq (core.num.U128.from_be_bytes s)) :
    ∃ out', SenderWrote6 (sendHost c e4 e6 g4 g6 r4 r6 clock rq) c rq s d nh out out' := by
  unfold sendHost
  rw [senderOf_v6 hsrc_eq hdst_eq]
  set src := core.num.U128.from_be_bytes s with srcIs
  cases is : takenSender6 c e6 r6 clock src with
  | false =>
    obtain ⟨out', written⟩ := ipv6_built_of_write c e4 e6 g4 g6 rq s d nh out hsrc_eq hdst_eq bare h40 hmax
      hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc
      (hs_ok.imp id fun ok => ⟨ok.1, ok.2.resolve_right (by rw [is]; simp)⟩)
    refine ⟨out', written.write_eq, written.length_eq, written.drop_eq, written.source_eq, written.destination_eq,
      written.traffic_class_eq, written.next_header_eq, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte, hostConfigTaking_none]
    exact written.built
  | true =>
    have set' : src.val ≠ 0 := fun zero => by
      have none_ : src = 0#u128 := UScalar.eq_of_val_eq zero
      rw [none_] at is
      simp [takenSender6, unicastSource6] at is
    obtain ⟨out', written⟩ := ipv6_built_of_write c e4 { e6 with held := [⟨src, 128#u8⟩] } g4 g6 rq s d nh out
      hsrc_eq hdst_eq bare h40 hmax hp0 hp43 hp44 hp46 hp50 hp51 hp59 hp60 hd0 hd1 hdmc hs1 hsmc
      (.inr ⟨set', by simp [← srcIs]⟩)
    refine ⟨out', written.write_eq, written.length_eq, written.drop_eq, written.source_eq, written.destination_eq,
      written.traffic_class_eq, written.next_header_eq, ?_⟩
    obtain ⟨pk, off, fields⟩ := written.built.fields
    refine Ipv6BuiltFields.spec (pk := pk) (off := off) { fields with
      encodes := fields.encodes, hop_limit_eq := fields.hop_limit_eq, may_send := ?_ }
    refine ⟨fields.may_send.1.imp (fun own => ?_) id, fields.may_send.2⟩
    simp only [nodeAddresses, hostOf_own6, List.any_cons, List.any_nil, Bool.or_false, beq_iff_eq] at own
    show (hostConfigTaking _ _).own6 (natBytes 16 pk.header.src.toNat) = true
    simp only [↓reduceIte, hostConfigTaking, TakenAddress.names6, Bool.or_eq_true]
    exact .inr (by simpa using own)

end StackGlue.Poll
