import StackProofs.Top.Glue.PollEntryIpTaken
import IpLayer.Lemmas.V6.Base.ForUs6Loop

/-! # What a host with an address taken in accepts over IPv6

Headers are read as before. For one packet to that address, the host accepts what a host accepts that
holds the address with a prefix of 128, and so the laws proved for a list of addresses held serve at
that list. The two are not the same host for what they send: an error could go from the address. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerTop IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

private theorem optionsRaw_same {cfg other : HostConfig}
    (options : cfg.knownOption6 = other.knownOption6) (p : Bytes) (group hopByHop : Bool) :
    ∀ fuel pos stop, Host.optionsRaw cfg p group hopByHop fuel pos stop =
      Host.optionsRaw other p group hopByHop fuel pos stop
  | 0, _, _ => rfl
  | fuel + 1, pos, stop => by
    unfold Host.optionsRaw
    have ih := fun a => optionsRaw_same options p group hopByHop fuel a stop
    simp only [options, ih]

theorem options_same {cfg other : HostConfig}
    (options : cfg.knownOption6 = other.knownOption6) (p : Bytes) (group hopByHop : Bool)
    (fuel pos stop : Nat) :
    Host.options cfg p group hopByHop fuel pos stop =
      Host.options other p group hopByHop fuel pos stop := by
  simp only [Host.options, optionsRaw_same options]

private theorem walk_same {cfg other : HostConfig} (options : cfg.knownOption6 = other.knownOption6)
    (uppers : cfg.upper6 = other.upper6) (p : Bytes) (limit : Nat) (group : Bool) :
    ∀ fuel next pos field first, walk cfg p limit group fuel next pos field first =
      walk other p limit group fuel next pos field first
  | 0, _, _, _, _ => rfl
  | fuel + 1, next, pos, field, first => by
    unfold walk
    have ih := fun a b c d => walk_same options uppers p limit group fuel a b c d
    simp only [ih, options_same options, uppers]

/-- How a packet's headers are read depends on the options and upper layers known, nothing else. -/
theorem walkFrom_same {cfg other : HostConfig} (options : cfg.knownOption6 = other.knownOption6)
    (uppers : cfg.upper6 = other.upper6) : walkFrom cfg = walkFrom other := by
  funext p limit next pos field first
  exact walk_same options uppers p limit _ _ next pos field first

theorem walkFrom_taking {cfg : HostConfig} {taken : TakenAddress} :
    walkFrom (hostConfigTaking cfg taken) = walkFrom cfg := walkFrom_same rfl rfl

theorem walkFrom_withStatic {cfg : HostConfig} {sg4 : Option U32} {sg6 : Option U128} :
    walkFrom (hostConfigWithStatic cfg sg4 sg6) = walkFrom cfg := walkFrom_same rfl rfl

/-- What a host accepts does not depend on its default routers. -/
theorem accepted6_hostConfigWithStatic_iff (cfg : HostConfig) (sg4 : Option U32) (sg6 : Option U128)
    (p : Bytes) (pr pos : Nat) :
    Accepted6 (hostConfigWithStatic cfg sg4 sg6) p pr pos ↔ Accepted6 cfg p pr pos := by
  unfold Accepted6
  rw [walkFrom_withStatic]
  rfl

private theorem firstHeaderEnd_same {cfg other : HostConfig}
    (read : protocolConfig6 cfg = protocolConfig6 other) (p : List UInt8) (limit : Nat) :
    ∀ fuel next pos, firstHeaderEnd cfg p limit fuel next pos = firstHeaderEnd other p limit fuel next pos
  | 0, _, _ => rfl
  | fuel + 1, next, pos => by
    unfold firstHeaderEnd
    have ih := fun a b => firstHeaderEnd_same read p limit fuel a b
    simp only [ih, read]

/-- Which fragments are kept depends on the protocols known, nothing else. -/
theorem queueable_same {cfg other : HostConfig} (read : protocolConfig6 cfg = protocolConfig6 other)
    {p : List UInt8} {limit pos : Nat} : Queueable cfg p limit pos ↔ Queueable other p limit pos := by
  unfold Queueable headersIncluded
  rw [firstHeaderEnd_same read]

theorem queueable_taking {cfg : HostConfig} {taken : TakenAddress} {p : List UInt8} {limit pos : Nat} :
    Queueable (hostConfigTaking cfg taken) p limit pos ↔ Queueable cfg p limit pos := queueable_same (by rfl)

/-- The wider host accepts the same protocols, at the same places, as the configured one. -/
theorem accepted6_taking {cfg : HostConfig} {taken : TakenAddress} {p : Bytes}
    {protocol pos : Nat} :
    Accepted6 (hostConfigTaking cfg taken) p protocol pos ↔
      WellFormed6 p ∧ Addressed6 (hostConfigTaking cfg taken) p ∧
        walkFrom cfg p (limit6 p) (v6NextHeader p) 40 6 true = .upper protocol pos := by
  unfold Accepted6
  rw [walkFrom_taking]
  exact Iff.rfl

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

/-- What a host may take in: an address for one interface, by a router it holds. -/
structure _root_.IpLayerTop.TakenAddress.Fits6 (taken : TakenAddress) (e6 : List Cidr6) : Prop where
  unicast : ∀ d, taken.v6 = some d → unicastSource6 d = true
  router : taken.v6.isSome = true → e6 ≠ []

theorem _root_.IpLayerTop.TakenAddress.fits6_none (e6 : List Cidr6) : ({} : TakenAddress).Fits6 e6 :=
  ⟨fun _ named => (by cases named), fun named => (by cases named)⟩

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

/-- The host that holds the address is well configured. -/
theorem configOk_fits6 (ok_ : ConfigOk c e4 e6 g4 g6) {taken : TakenAddress}
    (fits : taken.Fits6 e6) : ConfigOk c e4 (withTaken6 e6 taken) g4 g6 where
  hop_limit_pos := ok_.hop_limit_pos
  reassembly_timeout_pos := ok_.reassembly_timeout_pos
  mtu_ge := by
    have least := ok_.mtu_ge
    by_cases none : e6 = []
    · have nothing : taken.v6 = Option.none := by
        cases which : taken.v6 with
        | none => rfl
        | some _ => exact absurd none (fits.router (by rw [which]; rfl))
      rw [show withTaken6 e6 taken = e6 by simp [withTaken6, nothing]]; exact least
    · rw [ite_eq_right none] at least
      split <;> omega
  mtu_le := ok_.mtu_le
  addrs4_ok := ok_.addrs4_ok
  addrs6_ok := addrs6_withTaken6 ok_.addrs6_ok fits.unicast
  groups4_ok := ok_.groups4_ok
  groups6_ok := ok_.groups6_ok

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

/-- A header with a source that may send, and the destination of a packet the host accepts, is one the
host accepts. -/
theorem addressed6_same_destination {cfg : HostConfig} {stored current : List UInt8}
    (legal : multicast6 (source6 stored) = false ∧ loopback6 (source6 stored) = false)
    (accepted : Addressed6 cfg current) (same : destination6 stored = destination6 current) :
    Addressed6 cfg stored := by
  obtain ⟨loop, ours, _, _, zero⟩ := accepted
  unfold Addressed6
  rw [same]
  exact ⟨loop, ours, legal.1, legal.2, zero⟩

#print axioms accepted6_withTaken6
#print axioms configOk_fits6

end StackGlue.Poll
