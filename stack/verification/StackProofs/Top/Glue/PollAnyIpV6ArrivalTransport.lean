import StackProofs.Top.Glue.PollAnyIpV6ArrivalQuiet
import StackProofs.Top.Glue.PollAnyIpV6ArrivalHeld
import IpLayer.Lemmas.V6.Icmp.V6Transport

/-! # An IPv6 datagram handed up with `any_ip` on or off

For one packet an address the host takes in counts like one more address held, with a prefix of 128.
The laws of `v6.transport` are read at that list. The record handed up names the address taken in
among the interface's own. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV6 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState R MB} {q : Whole.State}

private theorem handedBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- A whole datagram for an upper layer other than ICMPv6, to an address held, joined or taken in,
goes up and leaves the host as it is. It is one receipt of the wider host. -/
theorem native_v6_arrive_handed_up (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (p : Slice U8) (mc : Bool) (header : fictionet_proto_ip.ipv6.Packet) (pr : U8) (offset : Usize)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (tail : header.tail = .Upper pr offset) (bound : header.end.val ≤ U32.max)
    (accepted : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val))
    (transport : pr.val ≠ 58) :
    let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
    ∃ u record, v6.arrive (ipMem R MB) s now link p = ok (.Up u, s) ∧
      V6TransportPost { c with mtu := 1280#usize, any_ip := false } e4
        (withTaken6 e6 (takenFor6 s.host (wire p.val))) g4 g6 header pr offset link p u record ∧
      Whole.Step (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices q
        (.recv6 (wire p.val) mc (.transport pr.val record)) q := by
  dsimp only
  set taken := takenFor6 s.host (wire p.val) with takenEq
  let link : fictionet_interface_packets.LinkCast := if mc then .Multicast else .Unicast
  obtain ⟨wf, limit, hend_le, source, destination, jumbo, walked⟩ :=
    native_v6_decode_ok_readback p header decode
  have h40p : 40 ≤ p.length := by simpa [wire_length] using wf.1
  have walk : (ipv6Walk Ipv6Walk.C (wire p.val)).result = .ok (.upper pr.val offset.val) := by
    rw [tail] at walked; exact walked
  have bounds := chainUpperAt_bounds _ _ _ _ _
    (chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire p.val))
      (v6PayloadLength (wire p.val)) (v6Payload (wire p.val)) (v6NextHeader (wire p.val)) 6 40 true
      pr.val offset.val (by unfold ipv6Walk at walk; rw [ite_eq_right jumbo] at walk; exact walk))
  have offsetBound : offset.val ≤ header.end.val := by
    have dataLen : (v6Payload (wire p.val)).length = v6PacketPayloadLength (wire p.val) := by
      unfold v6Payload slice
      simp only [List.length_take, List.length_drop]
      have fit : 40 + v6PacketPayloadLength (wire p.val) ≤ (wire p.val).length := wf.2.2
      omega
    have := bounds.2
    rw [dataLen] at this
    change header.end.val = 40 + v6PacketPayloadLength (wire p.val) at limit
    omega
  have config := configOk_hostTaking6 (s := s) inv.cfgOk (wire p.val)
  have place : walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
      (v6NextHeader (wire p.val)) 40 6 true = .upper pr.val offset.val :=
    (walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo wf.1 wf.2.1
      (native_v6_decode_ok_option_limit p header decode)).upper _ _ walk
  have wide : Accepted6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) pr.val offset.val :=
    accepted6_taking.2 ⟨wf, accepted, place⟩
  have acceptedHeld : Accepted6 (hostOf { c with mtu := 1280#usize, any_ip := false } e4
      (withTaken6 e6 taken) g4 g6) (wire p.val) pr.val offset.val := (accepted6_held inv).1 wide
  have addressedHeld := acceptedHeld.2.1
  obtain ⟨u, record, delivered⟩ := v6_transport_spec { c with mtu := 1280#usize, any_ip := false } e4
    (withTaken6 e6 taken) g4 g6 config header pr offset link p h40p wf.2.1 bounds.1 offsetBound hend_le
    bound limit source destination jumbo walk addressedHeld acceptedHeld transport
  have recv : Recv6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) mc
      (.transport pr.val record) := by
    obtain ⟨position, atHeld, h58, h50, h51, upper, spec, interfaces, specOk, listed, same⟩ := delivered.recv
    have here : position = offset.val := by
      have one := atHeld.2.2
      rw [acceptedHeld.2.2] at one
      injection one with _ place; exact place.symm
    subst here
    refine ⟨_, wide, h58, h50, h51, upper, spec, interfaces, specOk, ?_, ?_⟩
    · intro a
      have each := listed a
      rw [ite_eq_left rfl] at each ⊢
      rw [each, own6_withTaken6 (c := { c with mtu := 1280#usize, any_ip := false })]; exact Iff.rfl
    · rw [same]; cases mc <;> simp [link, bne, BEq.beq] <;> rfl
  have noIcmp : ¬ ∃ pos, Accepted6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) 58 pos := by
    rintro ⟨pos, other⟩
    have equiv := other.2.2
    rw [wide.2.2] at equiv
    injection equiv with protocol _
    exact transport protocol
  have notIcmp : pr ≠ v6.ICMP6 := by
    intro eq
    apply transport
    rw [eq]; unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
  have leWord : ¬ header.end > UScalar.cast .Usize core.num.U32.MAX := by
    have maxVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    intro tooBig
    have tooBigVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < header.end.val := tooBig
    rw [maxVal] at tooBigVal; omega
  have deliver : v6.deliver (ipMem R MB) s.host now header link false p = ok (.Up u, s.host) := by
    unfold v6.deliver
    rw [tail]
    simp only [lift, bind_ok, leWord, ↓reduceIte, notIcmp, delivered.transport_ok]
  obtain ⟨good, yes, sourceRun, destinationRun, meaning⟩ :=
    v6_ends_hostTaking6 inv wf.1 source destination
  obtain ⟨rfl, rfl⟩ := meaning.1 accepted
  refine ⟨u, record, ?_, delivered, .inl ⟨recv, noIcmp, fun position fragment =>
    (Accepted6.not_fragment wide position fragment).elim⟩, rfl⟩
  rw [v6_arrive_delivers decode sourceRun destinationRun, tail]
  exact handedBind deliver rfl

#print axioms native_v6_arrive_handed_up

end StackGlue.Poll
