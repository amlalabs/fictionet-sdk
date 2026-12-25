import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Join.V6KeysTook
import RfcFormIpReading
import LayerRfc

/-! # Every IPv6 datagram IP hands up came from an IPv6 packet from below

IP hands a transport an IPv6 datagram only for an event of `rfc/ip` that
makes one (`Kept.up`): `recv6` and `icmp6` take the IPv6 packet themselves;
`completeReasm6` and `completeReasmIcmp6` finish a reassembly whose key is
IPv6, which a `frag6` of the run opened by taking an IPv6
packet (`runs_v6_key_took`). The IPv4 events cannot make one: the source the
record carries is four octets for them (`received4`), sixteen for a datagram
with IPv6 endpoints (`ipDatagramWire`), and `RecvIcmp4` hands no datagram.
IP has no loopback path that hands a record up: every record comes from an
arrival or a held reassembly (`layers/ip/src/lib.rs`), so the packet taken
from below (`Kept.below`) is in IP's history. -/

open Aeneas Aeneas.Std Result
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

/-- One event of IP's history of calls, as IP's `MeetsRfc` records it. -/
abbrev IpHistory :=
  Machines.Calls.Ev (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken
    RfcFormIpReading.IpCall RfcFormIpReading.IpAnswer fictionet_interface_datagrams.SendRefusal

theorem forall₂_left_mem {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {a : α}, a ∈ xs → ∃ b ∈ ys, R a b
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hab rest, _, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, hab⟩
    · obtain ⟨b, hb, r⟩ := forall₂_left_mem rest h
      exact ⟨b, List.mem_cons_of_mem _ hb, r⟩

/-- Each event of a run is a step from a state an earlier part of the run reached. -/
theorem runs_mem_step {H : Whole.Hosts} {ch : Whole.Choices} :
    ∀ {l : List Whole.Ev} {q : Whole.State}, IpLayerRuns.Runs H ch l q → ∀ e ∈ l,
      ∃ l0 q0 q1, IpLayerRuns.Runs H ch l0 q0 ∧ Whole.HostStepAnyIds4 H ch q0 e q1 ∧ ∀ x ∈ l0, x ∈ l := by
  intro l q hrun
  induction hrun with
  | nil _ => intro e he; cases he
  | @snoc l0 q0 q1 e' prev hstep ih =>
    intro e he
    rcases List.mem_append.mp he with h | h
    · obtain ⟨l1, q2, q3, r, s, sub⟩ := ih e h
      exact ⟨l1, q2, q3, r, s, fun x hx => List.mem_append_left _ (sub x hx)⟩
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨l0, q0, q1, prev, hstep, fun x hx => List.mem_append_left _ hx⟩

/-- An input IP's reading took from below is the reading of a record of its history. -/
theorem mem_tookBelow_input : ∀ (done h : List IpHistory) {i : StackBoundary.IpInput (List UInt8)},
    Whole.Below.input i ∈ Machines.Calls.tookBelow RfcFormIpReading.ipReading done h →
    ∃ b, Machines.Calls.Ev.below b ∈ h ∧ ∃ sent, RfcFormIpReading.ipReading.below sent (.record b) = .input i
  | _, [], _, took => by simp [Machines.Calls.tookBelow] at took
  | done, e :: es, _, took => by
    simp only [Machines.Calls.tookBelow, List.mem_append] at took
    rcases took with now | later
    · cases e with
      | below b => exact ⟨b, List.mem_cons_self, _, (List.mem_singleton.mp now).symm⟩
      | _ => simp [RfcFormIpReading.ipReading] at now
    · obtain ⟨b, there, is⟩ := mem_tookBelow_input (done ++ [e]) es later
      exact ⟨b, List.mem_cons_of_mem _ there, is⟩

/-- An IPv4 input IP's reading took from below is an IPv4 packet of its history. -/
theorem mem_tookBelow_ipv4 (done h : List IpHistory) {p : List UInt8} {link : StackBoundary.LinkCast}
    (took : Whole.Below.input (.ipv4 p link) ∈ Machines.Calls.tookBelow RfcFormIpReading.ipReading done h) :
    ∃ bytes cast, (Machines.Calls.Ev.below (fictionet_interface_packets.ToIp.Packet (.Ipv4 bytes cast)) : IpHistory) ∈ h ∧
      p = RfcFormIpReading.ipWire bytes.val := by
  obtain ⟨(⟨bytes, cast⟩ | _ | _) | _ | _ | _, there, _, is⟩ := mem_tookBelow_input done h took <;> cases is
  exact ⟨bytes, cast, there, rfl⟩

/-- An IPv6 input IP's reading took from below is an IPv6 packet of its history. -/
theorem mem_tookBelow_ipv6 (done h : List IpHistory) {p : List UInt8} {g : Bool}
    (took : Whole.Below.input (.ipv6 p g) ∈ Machines.Calls.tookBelow RfcFormIpReading.ipReading done h) :
    ∃ bytes mc, (Machines.Calls.Ev.below (fictionet_interface_packets.ToIp.Packet (.Ipv6 bytes mc)) : IpHistory) ∈ h := by
  obtain ⟨(_ | _ | _) | _ | _ | _, there, _, is⟩ := mem_tookBelow_input done h took <;> cases is
  exact ⟨_, _, there⟩

/-- The record `received4` makes carries the IPv4 source, at most four octets. -/
theorem received4_source_len (cfg : HostConfig) (p : List UInt8) (link : StackBoundary.LinkCast)
    (spec : Option (List UInt8)) (interfaces : List (List UInt8)) :
    (received4 cfg p link spec interfaces).source.length ≤ 4 := by
  simp [received4, source4, slice]

/-- A datagram `Recv4WithAcquiring` hands up carries an IPv4 source. -/
theorem recv4WithAcquiring_source_len {cfg : HostConfig} {acq : Bool} {p : List UInt8}
    {link : StackBoundary.LinkCast} {x : Nat} {d : Received} {ts : Bool}
    (h : Recv4WithAcquiring cfg acq p link (.transport x d) ts) : d.source.length ≤ 4 := by
  rcases h with ⟨-, -, -, -, spec, interfaces, -, -, rfl⟩ | ⟨-, -, interfaces, -, rfl⟩
  · exact received4_source_len cfg p link spec interfaces
  · exact received4_source_len cfg p link none interfaces

/-- A datagram `Recv4` hands up carries an IPv4 source. -/
theorem recv4_source_len {cfg : HostConfig} {p : List UInt8}
    {link : StackBoundary.LinkCast} {x : Nat} {d : Received} {ts : Bool}
    (h : Recv4 cfg p link (.transport x d) ts) : d.source.length ≤ 4 := by
  obtain ⟨-, -, -, -, spec, interfaces, -, -, rfl⟩ := h
  exact received4_source_len cfg p link spec interfaces

/-- A native IPv6 transport record corresponds to a spec transport record with
a sixteen-octet source. -/
theorem read_v6_transport
    {h : List IpHistory} {o : List Whole.Up}
    (kept : List.Forall₂ RfcFormIpReading.ipReading.up (Machines.Calls.ups h) o)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Machines.Calls.Ev.up (.record (.Upward (.Transport pr dg))) : IpHistory) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ pr' d, Whole.Up.upward (.transport pr' d) ∈ o ∧ d.source.length = 16 := by
  have hup : Machines.Calls.Told.record (.Upward (.Transport pr dg)) ∈ Machines.Calls.ups h :=
    List.mem_filterMap.mpr ⟨_, handed, rfl⟩
  obtain ⟨o, ho, rd⟩ := forall₂_left_mem kept hup
  obtain ⟨pr', d, rfl, -, hread⟩ : ∃ pr' d, o = .upward (.transport pr' d) ∧ pr.val = pr' ∧
      (RfcFormIpReading.ipReadDg4 dg d ∨ RfcFormIpReading.ipReadDg6 dg d) := by
    rcases o with ((pr' | pr' | _) | _ | _ | _) <;> simp [RfcFormIpReading.ipReading] at rd
    exact ⟨pr', _, rfl, rd⟩
  have h6 : RfcFormIpReading.ipReadDg6 dg d := by
    rcases hread with h4 | h6
    · exfalso
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, ⟨s4, d4, e4⟩, -⟩ := h4
      rw [v6] at e4
      cases e4
    · exact h6
  have hsrc : d.source.length = 16 := by
    obtain ⟨hs, -, -, -, -, -, -, -, -, -, -, -, -, -, wire⟩ := h6
    simp only [RfcFormIpReading.ipDatagramWire, v6] at wire
    rw [hs, ← wire.1.2.1]
    simp [natBytes]
  exact ⟨pr', d, ho, hsrc⟩

/-- A step handing up an IPv6 datagram takes a packet below or uses a prior
IPv6 reassembly entry. -/
theorem hostStep_v6_transport_origin {H : Whole.Hosts} {ch : Whole.Choices}
    {q0 q1 : Whole.State} {e : Whole.Ev} (st : Whole.HostStepAnyIds4 H ch q0 e q1)
    {pr' : Nat} {d : Received} (hsrc : d.source.length = 16)
    (oe : Whole.Up.upward (.transport pr' d) ∈ (Whole.wholeAnyIds4 H ch).up e) :
    TakesV6 H ch e ∨ ∃ kr ∈ q0.reasm, ∃ s d i, kr.1 = .v6 s d i := by
  obtain ⟨_, st, -⟩ := st
  cases e with
  | recv4 p link out =>
    cases out <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
    obtain ⟨rfl, rfl⟩ := oe
    obtain ⟨⟨-, hr, -⟩ | ⟨-, hn⟩, -⟩ := (Whole.hostStep_iff id).1 st
    · have := recv4WithAcquiring_source_len hr
      omega
    · cases hn
  | icmp4 now p link out act owe =>
    cases out <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
    obtain ⟨rfl, rfl⟩ := oe
    obtain ⟨-, -, hr, -⟩ := (Whole.hostStep_iff id).1 st
    exact hr.elim
  | completeReasm4 kk full link out =>
    cases out <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
    obtain ⟨rfl, rfl⟩ := oe
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := (Whole.hostStep_iff id).1 st
    have := recv4_source_len hr
    omega
  | completeReasmIcmp4 now kk full link out act owe =>
    cases out <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
    obtain ⟨rfl, rfl⟩ := oe
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hr, -⟩ := (Whole.hostStep_iff id).1 st
    exact hr.elim
  | recv6 p g out => exact Or.inl ⟨p, g, rfl⟩
  | icmp6 now p g out act owe => exact Or.inl ⟨p, g, rfl⟩
  | completeReasm6 kk full group out =>
    obtain ⟨r, -, -, -, -, hmem, hk, -⟩ := (Whole.hostStep_iff id).1 st
    exact Or.inr ⟨(kk, r), hmem, hk⟩
  | completeReasmIcmp6 now kk full group out act owe =>
    obtain ⟨r, -, -, -, -, hmem, hk, -⟩ := (Whole.hostStep_iff id).1 st
    exact Or.inr ⟨(kk, r), hmem, hk⟩
  | send4 _ _ _ _ _ u => cases u <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
  | send6 _ _ _ u => cases u <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
  | setReassemblyTimeout _ ok => cases ok <;> simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe
  | _ =>
    simp [Whole.wholeAnyIds4, Whole.whole, Machines.Rfc.ofSteps] at oe

/-- The event is about an IPv6 packet that came from below, or takes an IPv6 reassembly away. -/
def aboutSix : Whole.Ev → Bool
  | .recv6 .. | .reject6 .. | .icmp6 .. | .frag6 .. | .dropFull6 .. | .completeReasm6 .. | .completeReasmIcmp6 ..
  | .completeReasmFrag6 .. | .completeReasmReject6 .. | .dropReasm6 .. | .expireReasm6 ..
  | .releaseHeld _ (.v6 ..) _ => true
  | _ => false

/-- A step with such an event takes a packet from below or finds an IPv6 reassembly open. -/
theorem hostStep_six_origin {H : Whole.Hosts} {ch : Whole.Choices} {q0 q1 : Whole.State} {e : Whole.Ev}
    (st : Whole.HostStep H ch q0 e q1) (six : aboutSix e = true) :
    TakesV6 H ch e ∨ ∃ kr ∈ q0.reasm, ∃ s d i, kr.1 = .v6 s d i := by
  cases e with
  | recv6 | reject6 | icmp6 | frag6 | dropFull6 => exact .inl ⟨_, _, rfl⟩
  | completeReasm6 | completeReasmIcmp6 | completeReasmFrag6 | completeReasmReject6 =>
    obtain ⟨r, -, -, -, -, mem, key, -⟩ := (Whole.hostStep_iff id).1 st
    exact .inr ⟨(_, r), mem, key⟩
  | dropReasm6 | expireReasm6 =>
    obtain ⟨r, mem, key, -⟩ := (Whole.hostStep_iff id).1 st
    exact .inr ⟨(_, r), mem, key⟩
  | releaseHeld now k =>
    cases k with
    | v4 => cases six
    | v6 =>
      obtain ⟨-, r, -, -, -, -, mem, -⟩ := (Whole.hostStep_iff id).1 st
      exact .inr ⟨(_, r), mem, _, _, _, rfl⟩
  | _ => cases six

/-- **Every IPv6 datagram IP hands up came from an IPv6 packet from below.**
In every history IP's RFC log keeps (`Kept`, which every state IP's relation
relates has: `MeetsRfc.kept`), a datagram with IPv6 endpoints IP handed a
transport has an IPv6 packet the link handed IP before it in the history. -/
theorem kept_v6_transport_from_below {H : Whole.Hosts} {ch : Whole.Choices}
    {l : List Whole.Ev} {h : List IpHistory}
    (k : Machines.Calls.Kept (Whole.wholeAnyIds4 H ch) RfcFormIpReading.ipReading l h)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Machines.Calls.Ev.up (.record (.Upward (.Transport pr dg))) : IpHistory) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Machines.Calls.Ev.below
      (fictionet_interface_packets.ToIp.Packet (.Ipv6 bytes mc)) : IpHistory) ∈ h := by
  suffices took : ∃ e ∈ l, TakesV6 H ch e by
    obtain ⟨e, he, p, g, hb⟩ := took
    have hm : Whole.Below.input (.ipv6 p g) ∈ l.flatMap (Whole.wholeAnyIds4 H ch).below :=
      List.mem_flatMap.mpr ⟨e, he, by rw [hb]; exact List.mem_singleton_self _⟩
    rw [k.below] at hm
    exact mem_tookBelow_ipv6 [] h hm
  obtain ⟨pr', d, ho, source⟩ := read_v6_transport k.up handed v6
  obtain ⟨e, he, oe⟩ := List.mem_flatMap.mp ho
  obtain ⟨q, hrun⟩ := k.allowed
  obtain ⟨l0, q0, q1, r0, st, sub⟩ := runs_mem_step hrun e he
  rcases hostStep_v6_transport_origin st source oe with took | ⟨kr, entry, key⟩
  · exact ⟨e, he, took⟩
  · obtain ⟨e', mem, took⟩ := runs_v6_key_took H ch r0 kr entry key
    exact ⟨e', sub e' mem, took⟩

/-- **The same, for every state a relation with IP's `kept` relates**
(`ip_meets_rfc`'s relation is one: `MeetsRfc.kept`). -/
theorem ip_v6_transport_from_below {S : Type} {H : Whole.Hosts} {ch : Whole.Choices}
    {Rel : S → List Whole.Ev → List IpHistory → Prop}
    (kept : ∀ ⦃s l h⦄, Rel s l h →
      Machines.Calls.Kept (Whole.wholeAnyIds4 H ch) RfcFormIpReading.ipReading l h)
    {s : S} {l : List Whole.Ev} {h : List IpHistory} (rel : Rel s l h)
    {pr : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    (handed : (Machines.Calls.Ev.up (.record (.Upward (.Transport pr dg))) : IpHistory) ∈ h)
    {a b : U128} (v6 : dg.endpoints = .V6 a b) :
    ∃ bytes mc, (Machines.Calls.Ev.below
      (fictionet_interface_packets.ToIp.Packet (.Ipv6 bytes mc)) : IpHistory) ∈ h :=
  kept_v6_transport_from_below (kept rel) handed v6

#print axioms read_v6_transport
#print axioms hostStep_v6_transport_origin
#print axioms kept_v6_transport_from_below
#print axioms ip_v6_transport_from_below

end IpLayerTop
