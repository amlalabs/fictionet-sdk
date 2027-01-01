import IpLayer.Lemmas.Host.OwedSource
import IpLayer.Lemmas.Send.OwedFrame
import IpLayer.Top.Inside.Arrive

/-! # An IPv4 datagram that the host wrote to itself arrives

A datagram as the host writes one has a header of 20 octets and is whole, so the host takes it in as it takes one from the link. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend IpLayerOwedSource Machines
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

/-- The octets are a whole IPv4 datagram without options, and nothing after it. -/
structure Simple4 (b : List UInt8) : Prop where
  formed : WellFormed4 b
  first : byteAt b 0 = 69
  whole : Whole4 b
  size : v4TotalLength b = b.length

/-- What is written of a whole datagram whose header has 20 octets. -/
theorem simple4_of_encodes {d : Ipv4Datagram} {b : List UInt8} (encodes : Ipv4Encodes d b)
    (size : b.length = 20 + d.payload.length) (more : d.header.mf = false) (offset : d.header.fragmentOffset.toNat = 0) :
    Simple4 b ∧ v4Protocol b = d.header.protocol.toNat ∧ source4 b = natBytes 4 d.header.src.toNat ∧
      destination4 b = natBytes 4 d.header.dst.toNat := by
  have formed := (encodes4_source encodes).1
  have total := encodes.2.1
  have meaning := encodes.2.2.2.2
  unfold ipv4Meaning at meaning
  dsimp only at meaning
  split at meaning
  swap
  · cases meaning
  rename_i shape
  split at meaning
  swap
  · cases meaning
  obtain rfl := Option.some.inj meaning
  have ihl : v4Ihl b = 5 := by
    simp only [slice, List.length_take, List.length_drop, v4HeaderLen] at size shape
    omega
  have small : v4Dst b < 2 ^ 32 := beNat_lt b 16 4
  have from_ : v4Src b < 2 ^ 32 := beNat_lt b 12 4
  have octet : byteAt b 9 < 256 := by
    unfold byteAt
    cases b[9]? with
    | none => decide
    | some o => exact o.toNat_lt
  refine ⟨⟨formed, ?_, ⟨more, ?_⟩, total.symm⟩, ?_, ?_, ?_⟩
  · have version := formed.2.1
    unfold v4Ihl at ihl
    omega
  · have low : v4FragmentOffset b < 8192 := Nat.mod_lt _ (by decide)
    simpa [Nat.mod_eq_of_lt low] using offset
  · exact ((BitVec.toNat_ofNat ..).trans (Nat.mod_eq_of_lt octet)).symm
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt from_]
    exact slice_eq b 12 4 (by omega)
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
    exact slice_eq b 16 4 (by omega)

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {h : Hosted} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {st : IpEvolvedState} {now : U64} {p : Slice U8}

/-- **A datagram that the host wrote to itself is taken in.** What goes up from it is the datagram itself. -/
theorem RoutedAt.arrive_simple4 (at_ : RoutedAt mem c₀ h s st) (forward : s.host.now.val ≤ (callNow now).val)
    (plain : Simple4 (wire p.val)) (other : v4Protocol (wire p.val) ≠ 1)
    (self : st.ToSelf c₀ (callNow now).val (destination4 (wire p.val)))
    (back : st.ToSelf c₀ (callNow now).val (source4 (wire p.val))) :
    ∃ a host ev address, Host.arrive_local mem s.host now p = ok (a, host) ∧
      CameInsideAt mem c₀ h s st (callNow now) (.input (.ipv4 (wire p.val) .unicast)) a host ev address ∧
      ∀ {n d}, a = .Up (.Upward (.Transport n d)) → wire d.packet.val = wire p.val := by
  have none_ : options4 (wire p.val) = [] := by simp [options4, header4, v4Ihl, plain.first, optionList]
  obtain ⟨taken, run, read⟩ := ok_of_spec (taken_ingress_spec p)
  cases taken with
  | none => exact absurd ⟨plain.formed, clean4_of_first plain.first, by rw [none_]; rfl⟩ read
  | some =>
    obtain ⟨a, host, ev, address, run, came⟩ := at_.arrive_inside4 forward run plain.whole self (fun _ => back) fun icmp =>
      absurd (read.1.protocol_eq.symm.trans (by rw [icmp]; rfl)) other
    refine ⟨a, host, ev, address, run, came, fun is => ?_⟩
    cases (came.handed is).1 with
    | four _ cut => rw [cut, datagram4, plain.size, List.take_length]

end IpLayerTop
