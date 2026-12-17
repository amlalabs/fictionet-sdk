import StackProofs.Lemmas.StackStorageSliceVec
import FictionetStack

/-! # When IP discards a whole datagram for a transport

IP hands up every whole datagram with a valid header that is not ICMP, unless its
destination or its source rules it out. For IPv4 that is `addressed4`, and while
the host acquires an address also `acquired4`. For IPv6 it is `for_us6` and
`source_ok`. So a valid UDP datagram that reached IP is dropped there for its
addresses alone, and after that only for the reasons of `UdpArrivalFate`. -/

open Aeneas Aeneas.Std Result fictionet_core
open fictionet_layer_ip fictionet_interface_packets

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
local notation "IpState" => Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6

/-- Why IP discarded the IPv4 datagram with the header `h`, in a frame sent as
`link`. -/
inductive IpDiscards4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : IpState) (p : Slice U8)
    (link : LinkCast) (h : fictionet_proto_ip.ipv4.Header) : Prop where
  /-- It is not for this host, and the host acquires no address on this link. -/
  | notOurs (cast : v4.Host.addressed4 mem ip.host h.source h.destination link = ok .Not)
      (settled : ip.host.acquiring4 = .No) : IpDiscards4 mem ip p link h
  /-- The host acquires an address, and this is no datagram for that. -/
  | notAcquired (cast : v4.Host.addressed4 mem ip.host h.source h.destination link = ok .Not)
      (acquires : ip.host.acquiring4 = .OnLink)
      (refused : v4.Host.acquired4 mem ip.host h link = ok false) : IpDiscards4 mem ip p link h

theorem ip_whole_datagram_v4 {ip ip' : IpState} {now : U64} {link : LinkCast} {p : Slice U8}
    {h : fictionet_proto_ip.ipv4.Header} {answer}
    (header : v4.taken_ingress p = ok (some h)) (whole : v4.is_fragment h = ok false) (upper : h.protocol ≠ v4.ICMP)
    (run : v4.arrive mem ip now link p = ok (answer, ip')) :
    (∃ d, answer = .Up (.Upward (.Transport h.protocol d))) ∨ answer = .Done ∧ IpDiscards4 mem ip p link h := by
  unfold v4.arrive at run
  rw [header, Std.bind_ok] at run
  dsimp only at run
  obtain ⟨cast, read, run⟩ := Library.bind_ok_inv run
  have handed : ∀ {gives} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {arrived},
      v4.deliver mem ip.host now h arrived p = ok (gives, host) →
      ∃ d, gives = .Up (.Upward (.Transport h.protocol d)) := by
    intro _ _ _ gave
    unfold v4.deliver at gave
    simp only [upper, ↓reduceIte] at gave
    obtain ⟨_, _, gave⟩ := Library.bind_ok_inv gave
    obtain ⟨d, _, gave⟩ := Library.bind_ok_inv gave
    exact ⟨d, (Library.ok_pair_inj gave).1.symm⟩
  cases cast with
  | Ours | Broadcast | Multicast | Acquiring =>
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, whole] at run
    obtain ⟨⟨_, _⟩, gave, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
    exact .inl (handed gave)
  | Not =>
    simp only [Std.bind_ok, ↓reduceIte] at run
    cases acquires : ip.host.acquiring4 with
    | No =>
      simp only [acquires, Std.bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at run
      exact .inr ⟨(Library.ok_pair_inj run).1.symm, .notOurs read acquires⟩
    | OnLink =>
      have same_ : ({ ip.host with acquiring4 := .OnLink } : _) = ip.host := by rw [← acquires]
      simp only [acquires, Std.bind_ok, uncurry_apply_pair, ↓reduceIte, same_] at run
      obtain ⟨_, taken, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
      unfold v4.acquired at taken
      rw [header, Std.bind_ok] at taken
      dsimp only at taken
      obtain ⟨takes, asked, taken⟩ := Library.bind_ok_inv taken
      cases takes with
      | true =>
        simp only [↓reduceIte] at taken
        obtain ⟨_, _, taken⟩ := Library.bind_ok_inv taken
        obtain ⟨d, _, taken⟩ := Library.bind_ok_inv taken
        exact .inl ⟨d, (Library.ok_inj taken).symm⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at taken
        exact .inr ⟨(Library.ok_inj taken).symm, .notAcquired read acquires asked⟩

/-- Why IP discarded the IPv6 packet from `source` to `destination`. -/
inductive IpDiscards6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (ip : IpState)
    (source destination : U128) : Prop where
  | source (invalid : v6.source_ok source = ok false) : IpDiscards6 mem ip source destination
  /-- The destination is no address assigned to the host, and no group it is in. A
  tentative address is not assigned (RFC 4862 5.4). -/
  | notOurs (other : v6.Host.for_us6 mem ip.host destination = ok false) :
      IpDiscards6 mem ip source destination

theorem ip_whole_datagram_v6 {ip ip' : IpState} {now : U64} {link : LinkCast} {p : Slice U8}
    {h : fictionet_proto_ip.ipv6.Packet} {protocol : U8} {at_ : Usize} {answer}
    (decoded : fictionet_proto_ip.ipv6.decode
      fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes p = ok (.Ok h))
    (tail : h.tail = .Upper protocol at_) (upper : protocol ≠ v6.ICMP6) (size : h.end.val ≤ U32.max)
    (run : v6.arrive mem ip now link p = ok (answer, ip')) :
    (∃ record, answer = .Up record ∧ v6.transport h protocol at_ link p = ok record) ∨
      answer = .Done ∧ ∃ ends, v6.ends (.Ok h) p = ok ends ∧
        (ends = none ∨ ∃ source destination, ends = some (source, destination) ∧
          IpDiscards6 mem ip source destination) := by
  unfold v6.arrive at run
  rw [decoded, Std.bind_ok] at run
  obtain ⟨ends, read, run⟩ := Library.bind_ok_inv run
  cases ends with
  | none => exact .inr ⟨(Library.ok_pair_inj run).1.symm, none, read, .inl rfl⟩
  | some pair =>
    obtain ⟨source, destination⟩ := pair
    dsimp only at run
    obtain ⟨fine, asked, run⟩ := Library.bind_ok_inv run
    cases fine with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at run
      exact .inr ⟨(Library.ok_pair_inj run).1.symm, _, read, .inr ⟨_, _, rfl, .source asked⟩⟩
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨ours, held, run⟩ := Library.bind_ok_inv run
      cases ours with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at run
        exact .inr ⟨(Library.ok_pair_inj run).1.symm, _, read, .inr ⟨_, _, rfl, .notOurs held⟩⟩
      | true =>
        simp only [↓reduceIte, tail] at run
        obtain ⟨⟨_, _⟩, gave, run⟩ := Library.bind_ok_inv run
        obtain ⟨rfl, _⟩ := Library.ok_pair_inj run
        unfold v6.deliver at gave
        have fits : ¬ h.end > (UScalar.cast .Usize core.num.U32.MAX : Usize) := by
          change ¬ h.end.val > _
          have most : core.num.U32.MAX.val = 4294967295 := by
            have top : core.num.U32.MAX.val = U32.max := by simp [U32.max, U32.numBits]; rfl
            rw [top, U32.max_eq]
          have limit : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = 4294967295 := by
            rw [UScalar.cast_val_eq, most]
            exact Nat.mod_eq_of_lt (by scalar_tac)
          rw [U32.max_eq] at size
          omega
        simp only [tail, lift, Std.bind_ok, fits, ↓reduceIte, upper] at gave
        obtain ⟨record, up, gave⟩ := Library.bind_ok_inv gave
        exact .inl ⟨record, (Library.ok_pair_inj gave).1.symm, up⟩

#print axioms ip_whole_datagram_v4
#print axioms ip_whole_datagram_v6

end StackGlue.Poll
