import StackAcceptance.IpRuns

/-! # IPv6 fragments for the refutations

Two fragments that make one UDP datagram, and what the rules read of them. The rules read three things of the host to
walk a packet's headers, which are the same for every host of the stack (`Walks`). -/

open Aeneas Aeneas.Std
open fictionet_core fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open IpLayerHost IpLayerTop
open IpLayerAcceptance.Runs

set_option autoImplicit false

namespace StackAcceptance.IpRuns

/-- A host with no address. -/
def bare : HostConfig := RfcFormIpReading.ipHostAt 0#u8 0#usize [] [] [] [] none none false 0

/-- The host walks a packet's headers as every host of the stack does. -/
structure Walks (cfg : HostConfig) : Prop where
  upper6 : cfg.upper6 = bare.upper6
  option6 : cfg.knownOption6 = bare.knownOption6
  protocol : protocolConfig6 cfg = protocolConfig6 bare

theorem hostConfig_walks (c₀ : Config) (st : IpEvolvedState) (taken : TakenAddress) : Walks (hostConfigTaking (st.hostConfig c₀) taken) :=
  ⟨rfl, rfl, rfl⟩

theorem hostOn_walks (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (k : PathKey) : Walks (st.hostOn c₀ pick t k) :=
  ⟨rfl, rfl, rfl⟩

theorem hostFor_walks (c₀ : Config) (pick : RoutePick) (st : IpHost) (t : Nat) (ev : Whole.Ev) (k : PathKey) :
    Walks (st.hostFor c₀ pick t ev k) := by
  unfold IpHost.hostFor
  split
  · exact ⟨rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl⟩
  · split <;> exact ⟨rfl, rfl, rfl⟩

section Congr

variable {cfg : HostConfig} (same : Walks cfg)
include same

theorem Walks.optionsRaw (p : List UInt8) (group hop : Bool) : ∀ fuel position finish,
    optionsRaw cfg p group hop fuel position finish = optionsRaw bare p group hop fuel position finish := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih => intro position finish; simp only [FictionetSpec.Ip.Host.optionsRaw, same.option6, ih]

theorem Walks.options (p : List UInt8) (group hop : Bool) (fuel position finish : Nat) :
    options cfg p group hop fuel position finish = options bare p group hop fuel position finish := by
  simp only [FictionetSpec.Ip.Host.options, same.optionsRaw]

theorem Walks.walk (p : List UInt8) (limit : Nat) (group : Bool) : ∀ fuel nh position field first,
    walk cfg p limit group fuel nh position field first = walk bare p limit group fuel nh position field first := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih => intro nh position field first; simp only [FictionetSpec.Ip.Host.walk, same.upper6, same.options, ih]

theorem Walks.walkFrom (p : List UInt8) (limit nh position field : Nat) (first : Bool) :
    walkFrom cfg p limit nh position field first = walkFrom bare p limit nh position field first := same.walk ..

theorem Walks.walked (p : List UInt8) : walked cfg p = walked bare p := same.walk ..

theorem Walks.overPadded (p : List UInt8) : ∀ fuel nh position first,
    overPadded cfg p fuel nh position first = overPadded bare p fuel nh position first := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih => intro nh position first; simp only [IpLayerAcceptance.Runs.overPadded, same.options, ih]

theorem Walks.firstHeaderEnd (p : List UInt8) (limit : Nat) : ∀ fuel nh position,
    firstHeaderEnd cfg p limit fuel nh position = firstHeaderEnd bare p limit fuel nh position := by
  intro fuel
  induction fuel with
  | zero => intros; rfl
  | succ fuel ih => intro nh position; simp only [FictionetSpec.Ip.Host.firstHeaderEnd, same.protocol, ih]

theorem Walks.headersIncluded (p : List UInt8) (limit position : Nat) :
    headersIncluded cfg p limit position = headersIncluded bare p limit position := by
  unfold FictionetSpec.Ip.Host.headersIncluded; rw [same.firstHeaderEnd]

end Congr

/-- `p` has no error for the host, and no reason to be dropped whatever it is, but for its destination. -/
structure Clean6 (p : List UInt8) : Prop where
  long : 40 ≤ p.length ∧ v6Version p = 6 ∧ 40 + v6PacketPayloadLength p ≤ p.length ∧ 1 ≤ p.length
  early : v6EarlyHbhError (protocolConfig6 bare) p = none
  soft : (ipv6Walk (protocolConfig6 bare) p).soft = []
  walk : (ipv6Walk (protocolConfig6 bare) p).result.isOk = true
  padded : overPadded bare p (p.length + 1) (byteAt p 6) 40 true = false
  next : walked bare p ≠ .noNext
  size : limit6 p < 2 ^ 32
  source : multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false
  destination : interfaceLocal6 (destination6 p) = false ∧ loopback6 (destination6 p) = false ∧ scopeZero6 (destination6 p) = false
  whole : WellFormed6 p

theorem Clean6.noError {p : List UInt8} (clean : Clean6 p) (e : Ipv6Error) : ¬ Ipv6HasError (protocolConfig6 bare) p e := by
  obtain ⟨a, b, c, d⟩ := clean.long
  intro has
  have result : ∀ es, (ipv6Walk (protocolConfig6 bare) p).result ≠ .error es := by
    intro es is; have h := clean.walk; rw [is] at h; cases h
  cases e
  case truncated => rcases has with h | ⟨_, _, h⟩ <;> omega
  case badVersion => exact has.2 b
  all_goals
    obtain ⟨_, _, h | ⟨_, h | ⟨es, h, _⟩⟩⟩ := has
    · rw [clean.early] at h; cases h
    · rw [clean.soft] at h; cases h
    · exact result es h

/-- The host takes in the destination of `p`. -/
def ToHost (cfg : HostConfig) (p : List UInt8) : Prop :=
  (cfg.own6 (destination6 p) || (multicast6 (destination6 p) && cfg.groups6 (destination6 p))) = true

section Clean

variable {cfg : HostConfig} {p : List UInt8} (same : Walks cfg) (clean : Clean6 p)
include same clean

theorem Clean6.errors (e : Ipv6Error) : ¬ Ipv6HasError (protocolConfig6 cfg) p e := by
  rw [same.protocol]; exact clean.noError e

omit same in
theorem Clean6.addressed (here : ToHost cfg p) : Addressed6 cfg p :=
  ⟨clean.destination.2.1, here, clean.source.1, clean.source.2, clean.destination.2.2,
    fun local_ => by rw [clean.destination.1] at local_; cases local_⟩

theorem Clean6.dropped {loopback : Bool} (here : ToHost cfg p) : ¬ Dropped6 cfg loopback p := by
  rintro (h | h | (h | h) | h | h | h)
  · exact clean.errors same _ h
  · exact clean.errors same _ h
  · exact h (clean.addressed here)
  · rw [clean.destination.1] at h; cases h.2
  · unfold OverPadded6 at h; rw [same.overPadded, clean.padded] at h; cases h
  · exact clean.next (same.walked p ▸ h)
  · exact absurd h.1 (Nat.not_le.mpr clean.size)

theorem Clean6.stops (e : Ipv6Error) : ¬ Stops6 cfg p e := fun h => clean.errors same e h.1

end Clean

/-- A fragment from `fe80::2` to `destination` with the Identification `id`. -/
def fragment (destination : List UInt8) (field : UInt8) (id : UInt8) (data : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat (8 + data.length), 44, 64] ++ ([0xfe, 0x80] ++ List.replicate 13 0 ++ [2]) ++ destination ++
    [17, 0, 0, field, 0, 0, 0, id] ++ data

/-- The UDP header, and the eight octets after it. -/
def head8 : List UInt8 := [0x30, 0x39, 0x27, 0x0f, 0, 16, 0, 0]
def tail8 : List UInt8 := [1, 2, 3, 4, 5, 6, 7, 8]

/-- All nodes of the link (RFC 4291 2.7.1). -/
def allNodes : List UInt8 := [0xff, 2] ++ List.replicate 13 0 ++ [1]

/-- The first fragment of a datagram, and its last. -/
def firstOf (destination : List UInt8) (id : UInt8) : List UInt8 := fragment destination 1 id head8
def lastOf (destination : List UInt8) (id : UInt8) : List UInt8 := fragment destination 8 id tail8

/-- The datagram they make. -/
def wholeOf (destination : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, 16, 17, 64] ++ ([0xfe, 0x80] ++ List.replicate 13 0 ++ [2]) ++ destination ++ head8 ++ tail8

theorem first_clean : Clean6 (firstOf allNodes 1) := by
  constructor <;> first | decide +kernel | (unfold WellFormed6; decide +kernel)
theorem last_clean : Clean6 (lastOf allNodes 1) := by
  constructor <;> first | decide +kernel | (unfold WellFormed6; decide +kernel)
theorem next_clean : Clean6 (firstOf allNodes 2) := by
  constructor <;> first | decide +kernel | (unfold WellFormed6; decide +kernel)
theorem whole_clean : Clean6 (wholeOf allNodes) := by
  constructor <;> first | decide +kernel | (unfold WellFormed6; decide +kernel)

theorem whole_walked : walked bare (wholeOf allNodes) = .upper 17 40 := by decide +kernel

/-- The packet as the stack gives it to IP. -/
def slice (p : List UInt8) (short : p.length ≤ 100) : Slice U8 :=
  Slice.from (p.map fun b => ⟨b.toBitVec⟩) (by rw [List.length_map]; scalar_tac)

theorem slice_wire (p : List UInt8) (short : p.length ≤ 100) : RfcFormIpReading.ipWire (slice p short).val = p := by
  unfold slice RfcFormIpReading.ipWire
  rw [Slice.from_val, List.map_map]
  exact List.map_id'' (fun _ => rfl) p

end StackAcceptance.IpRuns
