import IpLayer.Top.Routed.Config
import IpLayer.Lemmas.V6.Base.ForUs6Loop
import IpLayer.Top.Admission.Accept6
import IpLayer.Top.Runs.TakenState

/-! # An IPv6 address taken in, read as one more address held

For one packet to that address, the host accepts what a host accepts that holds the address with a prefix of 128, and
so the laws proved for a list of addresses held serve at that list. The two are not the same host for what they send:
an error could go from the address. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}

/-- The addresses held, and the one taken in as a further one. -/
def withTaken6 (e6 : List Cidr6) (taken : TakenAddress) : List Cidr6 :=
  e6 ++ taken.v6.toList.map fun d => ⟨d, 128#u8⟩

/-- The host that holds the address has the wider host's own addresses. -/
theorem own6_withTaken6 (taken : TakenAddress) :
    (hostOf c e4 (withTaken6 e6 taken) g4 g6).own6 =
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).own6 := by
  funext a
  show ((withTaken6 e6 taken).map fun e => (e.address, e.«prefix»)).any
      (fun e => a == natBytes 16 e.1.val) =
    ((e6.map fun e => (e.address, e.«prefix»)).any (fun e => a == natBytes 16 e.1.val) ||
      taken.names6 a)
  unfold withTaken6 TakenAddress.names6
  rw [List.map_append, List.any_append]
  cases taken.v6 <;> simp

/-- Holding one more address leaves the groups the host had. -/
theorem groups6_withTaken6 {c' : Config} {taken : TakenAddress} {a : List UInt8}
    (joined : (hostOf c e4 e6 g4 g6).groups6 a = true) :
    (hostOf c' e4 (withTaken6 e6 taken) g4 g6).groups6 a = true := by
  simp only [hostOf, RfcFormIpReading.ipHostOf, withTaken6, List.map_append, List.any_append,
    Bool.or_eq_true] at joined ⊢
  rcases joined with (all | solicited) | reported
  · exact .inl (.inl all)
  · exact .inl (.inr (.inl solicited))
  · exact .inr reported

theorem addrs6_withTaken6 {taken : TakenAddress}
    (held : ∀ e ∈ e6, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1)
    (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) :
    ∀ e ∈ withTaken6 e6 taken, e.«prefix».val ≤ 128 ∧
      e.address.val / 2 ^ 120 ≠ 255 ∧ e.address.val ≠ 0 ∧ e.address.val ≠ 1 := by
  intro e member
  rcases List.mem_append.mp member with old | added
  · exact held e old
  · obtain ⟨d, named, rfl⟩ := List.mem_map.mp added
    have single := unicast d (by simpa using named)
    unfold unicastSource6 at single
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at single
    exact ⟨by show (128#u8 : U8).val ≤ 128; decide, single.2, single.1.1, single.1.2⟩

/-- Such a host is still well configured, for calls that read neither its MTU nor `any_ip`. -/
theorem configOk_withTaken6 (ok_ : RoutedConfigOk c e4 e6 g4 g6) {taken : TakenAddress}
    (unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true) :
    ConfigOk { c with mtu := 1280#usize, any_ip := false } e4 (withTaken6 e6 taken) g4 g6 :=
  { ok_.at1280 with
    mtu_ge := by
      show (if withTaken6 e6 taken = [] then 576 else 1280) ≤ (1280#usize : Usize).val
      split <;> decide
    addrs6_ok := addrs6_withTaken6 ok_.addrs6_ok unicast }

/-- A packet the host accepts with the address taken in, it accepts with the address held, on the same
kind of link. -/
theorem addressed6_withTaken6 {c' : Config} {taken : TakenAddress} {p : List UInt8}
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p)
    (loopback : c'.loopback = c.loopback) :
    Addressed6 (hostOf c' e4 (withTaken6 e6 taken) g4 g6) p := by
  obtain ⟨loop, ours, rest⟩ := accepted
  have inside : (hostOf c' e4 (withTaken6 e6 taken) g4 g6).loopback =
      (hostConfigTaking (hostOf c e4 e6 g4 g6) taken).loopback := loopback
  refine ⟨loop, ?_, by rw [inside]; exact rest⟩
  rw [own6_withTaken6 (c := c')]
  rw [Bool.or_eq_true] at ours ⊢
  rcases ours with own | joined
  · exact .inl own
  · rw [Bool.and_eq_true] at joined
    exact .inr (Bool.and_eq_true_iff.2 ⟨joined.1, groups6_withTaken6 (c := c) joined.2⟩)

/-- For a packet to such an address the two hosts accept the same protocols. -/
theorem accepted6_withTaken6 {c' : Config} {taken : TakenAddress} {p : List UInt8}
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p)
    (loopback : c'.loopback = c.loopback) {protocol pos : Nat} :
    Accepted6 (hostOf c' e4 (withTaken6 e6 taken) g4 g6) p protocol pos ↔
      Accepted6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p protocol pos := by
  unfold Accepted6
  rw [walkFrom_same (cfg := hostOf c' e4 (withTaken6 e6 taken) g4 g6)
    (other := hostConfigTaking (hostOf c e4 e6 g4 g6) taken) rfl rfl]
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun _ => accepted, fun _ => addressed6_withTaken6 accepted loopback⟩

/-- What such a packet hands to a transport is the same. -/
theorem recv6_withTaken6 {c' : Config} {taken : TakenAddress} {p : List UInt8}
    (accepted : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p)
    (loopback : c'.loopback = c.loopback) {group : Bool} {protocol : Nat} {record : Received}
    (received : Recv6 (hostOf c' e4 (withTaken6 e6 taken) g4 g6) p group (.transport protocol record)) :
    Recv6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) p group (.transport protocol record) := by
  obtain ⟨position, here, h58, h50, h51, upper, spec, interfaces, specOk, listed, record_⟩ := received
  refine ⟨position, (accepted6_withTaken6 accepted loopback).1 here, h58, h50, h51, upper, spec, interfaces, specOk,
    fun a => ?_, record_⟩
  have each := listed a
  rw [ite_eq_left rfl] at each ⊢
  rw [each, own6_withTaken6 (c := c')]; rfl

#print axioms configOk_withTaken6
#print axioms accepted6_withTaken6

end IpLayerTop
