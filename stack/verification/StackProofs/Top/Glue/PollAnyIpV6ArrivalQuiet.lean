import StackProofs.Top.Glue.PollAnyIpV6ArrivalHost
import StackProofs.Top.Glue.PollNativeIpv6DecodeReadback

/-! # IPv6 arrivals that leave the host as it is, with `any_ip` on or off

A packet the wider host does not accept is dropped. Of the packets it accepts, those with no next
header, with an IPsec header, or with more octets than the native datagram counts go no further.
Each is one step of the wider host, with nothing handed up. -/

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

private theorem quietBind {α β : Type} {x : Result α} {a : α} {f : α → Result β} {r : Result β}
    (run : x = ok a) (rest : f a = r) : (do let y ← x; f y) = r := by rw [run, bind_ok, rest]

/-- What the configured host accepts, the wider one accepts. -/
theorem addressed6_hostTaking6_of_held {p full : Bytes}
    (held : Addressed6 (hostOf c e4 e6 g4 g6) full) :
    Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host p) full :=
  (addressed6_taking fun d named => takes6_unicast (by
    obtain ⟨rfl, takes, _⟩ := IpAdmissionView.taken_v6 named; exact takes)).2 (.inl held)

/-- A packet with no upper-layer header the host delivers takes no step but its receipt. -/
theorem recv6_nothing {cfg : HostConfig} {p : Bytes} {group : Bool}
    (ipsecOnly : ∀ protocol pos, Accepted6 cfg p protocol pos → protocol = 50 ∨ protocol = 51) :
    Whole.Step cfg ipChoices q (.recv6 p group .none) q := by
  refine ⟨.inl ⟨?_, ?_⟩, rfl⟩
  · rintro ⟨protocol, pos, accepted, _, notEsp, notAh, _⟩
    rcases ipsecOnly protocol pos accepted with esp | ah <;> contradiction
  · rintro ⟨pos, accepted⟩
    rcases ipsecOnly 58 pos accepted with esp | ah <;> omega

/-- A packet the wider host does not accept is dropped, and neither it nor the configured host takes
a step but the receipt. -/
theorem native_v6_arrive_not_accepted {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (p : Slice U8) (mc : Bool)
    (foreign : ¬ Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val)) :
    v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = ok (.Done, s) ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.recv6 (wire p.val) mc .none) q := by
  refine ⟨?_, recv6_nothing fun _ _ accepted =>
    absurd (addressed6_hostTaking6_of_held accepted.2.1) foreign⟩
  obtain ⟨decoded, run, info⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode p)
  cases decoded with
  | Ok header =>
    obtain ⟨wf, _, _, source, destination, _, _⟩ := native_v6_decode_ok_readback p header run
    obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
      v6_ends_hostTaking6 inv wf.1 source destination
    refine v6_arrive_not_ours run sourceRun fun yes => ?_
    cases ours with
    | false => exact destinationRun
    | true => exact absurd (meaning.2 ⟨yes, rfl⟩) foreign
  | Err refusal =>
    obtain ⟨fixed?, fixedRun, fixedInfo⟩ := ok_of_spec (Ipv6Write.ipv6_fixed_read Ipv6Walk.C p)
    have ends : v6.ends (.Err refusal) p =
        ok (fixed?.map fun f => (f.source, f.destination)) := by
      unfold v6.ends
      exact quietBind fixedRun (by cases fixed? <;> rfl)
    unfold v6.arrive
    refine quietBind run (quietBind ends ?_)
    cases fixed? with
    | none => rfl
    | some fixed =>
      have fields := Ipv6FixedFields.of fixedInfo
      obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
        v6_ends_hostTaking6 inv fields.len_ge_40 fields.source_eq fields.destination_eq
      dsimp only
      refine quietBind sourceRun ?_
      cases good with
      | false => rfl
      | true =>
        rw [ite_eq_left rfl]
        refine quietBind destinationRun ?_
        cases ours with
        | false => rfl
        | true => exact absurd (meaning.2 ⟨rfl, rfl⟩) foreign

/-- A packet the wider host accepts that has no next header, an IPsec header, or too many octets is
dropped, as one receipt of that host. -/
theorem native_v6_arrive_no_delivery {times : IpTimes} (inv : IpNativeEvolvedInv (times := times) c e4 e6 r4 r6 g4 g6 s q) (now : U64)
    (p : Slice U8) (mc : Bool) (header : fictionet_proto_ip.ipv6.Packet)
    (decode : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok header))
    (accepted : Addressed6 (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val))
    (terminal : (∃ at_, header.tail = .NoNext at_) ∨ (∃ pr at_, header.tail = .Ipsec pr at_) ∨
      (∃ pr at_, header.tail = .Upper pr at_ ∧ U32.max < header.end.val)) :
    v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = ok (.Done, s) ∧
      Whole.Step (hostTaking6 c e4 e6 g4 g6 s.host (wire p.val)) ipChoices q
        (.recv6 (wire p.val) mc .none) q := by
  obtain ⟨wf, limit, _, source, destination, jumbo, walk⟩ :=
    native_v6_decode_ok_readback p header decode
  have view := walkChain_to_walkFrom c e4 e6 g4 g6 (wire p.val) wf.2.2 jumbo
  obtain ⟨good, ours, sourceRun, destinationRun, meaning⟩ :=
    v6_ends_hostTaking6 inv wf.1 source destination
  obtain ⟨rfl, rfl⟩ := meaning.1 accepted
  have arrive (whole : ∀ at_, header.tail ≠ .Fragment at_)
      (deliver : v6.deliver (ipMem R MB) s.host now header (if mc then .Multicast else .Unicast)
        false p = ok (.Done, s.host)) :
      v6.arrive (ipMem R MB) s now (if mc then .Multicast else .Unicast) p = ok (.Done, s) := by
    rw [v6_arrive_delivers decode sourceRun destinationRun]
    cases tail : header.tail with
    | Fragment at_ => exact absurd tail (whole at_)
    | Upper _ _ | Ipsec _ _ | NoNext _ => exact quietBind deliver rfl
  rcases terminal with ⟨at_, tail⟩ | ⟨pr, at_, tail⟩ | ⟨pr, at_, tail, size⟩
  · rw [tail] at walk
    have noNext := view.no_next at_.val walk
    refine ⟨arrive (by intro offset; simp [tail]) (by unfold v6.deliver; rw [tail]),
      recv6_nothing fun protocol pos taken => ?_⟩
    have impossible := (accepted6_taking.1 taken).2.2
    rw [show walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
      (v6NextHeader (wire p.val)) 40 6 true = .noNext from noNext] at impossible
    cases impossible
  · rw [tail] at walk
    obtain ⟨known, viewIpsec⟩ := view.ipsec pr.val at_.val walk
    refine ⟨arrive (by intro offset; simp [tail]) (by unfold v6.deliver; rw [tail]),
      recv6_nothing fun protocol pos taken => ?_⟩
    have equal := (accepted6_taking.1 taken).2.2
    rw [show walkFrom (hostOf c e4 e6 g4 g6) (wire p.val) (limit6 (wire p.val))
      (v6NextHeader (wire p.val)) 40 6 true = .upper pr.val at_.val from viewIpsec] at equal
    injection equal with same _
    rw [← same]; exact known
  · have maxVal : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
      rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
    have oversized : header.end > UScalar.cast .Usize core.num.U32.MAX := by
      change (UScalar.cast .Usize core.num.U32.MAX : Usize).val < header.end.val
      rw [maxVal]; exact size
    have sizeLimit : 2 ^ 32 ≤ limit6 (wire p.val) := by
      have : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
      rw [← limit]; omega
    exact ⟨arrive (by intro offset; simp [tail]) (by
      unfold v6.deliver
      rw [tail]
      simp only [lift, bind_ok, oversized, ↓reduceIte]), .inr ⟨rfl, rfl, sizeLimit⟩, rfl⟩

#print axioms native_v6_arrive_not_accepted
#print axioms native_v6_arrive_no_delivery

end StackGlue.Poll
