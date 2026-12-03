import IpLayerV6Icmp

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

Proves:
* `V6ZeroOk` & `ReasmV6Inv`: pure RFC-level invariant on `.v6` reassembly entries
  (requiring zero edits to `IpInv` or IPv4 modules);
* `v6_held_spec`: exact specification of `v6.held` on a rejoined IPv6 datagram;
* `v6_timed_out_spec`: 100% unconditional IPv6 reassembly timeout handler refining
  `Whole.Step.expireReasm6`;
* `ipv6_rejoin_eq_rebuildEcn6`: bridges `Ipv6Write.ipv6_rejoin` to `rebuildEcn6`;
* `V6HeldData` & `v6_reassembled_spec`: 100% unconditional IPv6 reassembly
  completion refining `Whole.Step.completeReasm6` / `completeReasmIcmp6` /
  `completeReasmReject6` / `dropReasm6` (with `V6HeldData` for `Arrival.Held`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false

namespace IpLayerV6

open scoped Classical

/-! ## Pure IPv6 offset-zero reassembly invariant (`V6ZeroOk`, `ReasmV6Inv`) -/

/-- Packet facts saved by the first fragment, independent of later address
or route changes. Only fragment parsing depends on the protocol profile. -/
structure V6ZeroStored (protocol : FictionetSpec.Ip.Ipv6Config)
    (z : FictionetSpec.Ip.Host.Zero) : Prop where
  head40 : 40 ≤ z.header.length
  fieldPos : z.nextHeaderField = 6 ∨ (40 ≤ z.nextHeaderField ∧ z.nextHeaderField < z.header.length)
  headerV6 : v6Version z.header = 6
  headerSource : multicast6 (source6 z.header) = false ∧ loopback6 (source6 z.header) = false
  inv40 : 40 ≤ z.invoking.length
  invV6 : v6Version z.invoking = 6
  invDestination : v6Dst z.invoking ≠ 1 ∧
    ¬ (v6IsMulticast (v6Dst z.invoking) = true ∧ v6MulticastScope (v6Dst z.invoking) = 0)
  invInspect : v6ErrorInspectLength z.invoking = z.invoking.length
  invFragExt : ∃ e ∈ (ipv6Walk protocol z.invoking).exts, ∃ i, e.ext = .fragment 0 true i
  invUpperShift :
    chainUpperAt (v6NextHeader z.invoking) 40 (slice z.invoking 40 (v6ErrorInspectLength z.invoking - 40)) =
      (chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8))).map
        (fun pr => (pr.1, pr.2 + z.header.length + 8))

/-- The existing live-admission certificate extends the stored packet facts. -/
structure V6ZeroOk (cfg : HostConfig) (z : FictionetSpec.Ip.Host.Zero) : Prop
    extends V6ZeroStored (protocolConfig6 cfg) z where
  headerAddr : Addressed6 cfg z.header
  invAddr : Addressed6 cfg z.invoking

/-- The native host's protocol profile is independent of its configured
addresses, routes and groups. Stored facts survive those changes without
asserting that either old packet is still addressed to the current host. -/
theorem V6ZeroOk.stored_for_host {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128} {z : FictionetSpec.Ip.Host.Zero}
    (saved : V6ZeroOk (hostOf c e4 e6 g4 g6) z)
    (c' : Config) (e4' : List Cidr4) (e6' : List Cidr6) (g4' : List U32) (g6' : List U128) :
    V6ZeroStored (protocolConfig6 (hostOf c' e4' e6' g4' g6')) z :=
  saved.toV6ZeroStored

#print axioms V6ZeroOk.stored_for_host

/-- The same retained entries, fragment bounds and original destination
keys carry either stored packet facts or the stronger live admission. -/
def ReasmV6Entries (zeroOk : FictionetSpec.Ip.Host.Zero → Prop)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) : Prop :=
  ∀ k r, (k, r) ∈ qr → (∃ s d i, k = .v6 s d i) →
    (∀ z, r.zero = some z → zeroOk z) ∧
    (∀ f ∈ r.fragments, f.start < f.finish) ∧
    (∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination)

abbrev ReasmV6Inv (cfg : HostConfig) := ReasmV6Entries (V6ZeroOk cfg)

abbrev ReasmV6Stored (protocol : FictionetSpec.Ip.Ipv6Config) :=
  ReasmV6Entries (V6ZeroStored protocol)

private theorem reasmV6Entries_nil (zeroOk : FictionetSpec.Ip.Host.Zero → Prop) :
    ReasmV6Entries zeroOk [] := by
  intro _ _ h; cases h

private theorem reasmV6Entries_filter {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Entries zeroOk qr) (p : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Entries zeroOk (qr.filter p) := fun k r hm hv6 =>
  h k r (List.mem_filter.mp hm).1 hv6

private theorem reasmV6Entries_append_v4 {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Entries zeroOk qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hv4 : ∃ s d p i, k = .v4 s d p i) :
    ReasmV6Entries zeroOk (qr ++ [(k, r)]) := by
  intro k0 r0 hm hv6
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hpair
  · exact h k0 r0 hm hv6
  · have hk_eq := (Prod.mk.inj hpair).1
    obtain ⟨_, _, _, _, hk4⟩ := hv4; obtain ⟨_, _, _, hk6⟩ := hv6
    rw [hk_eq, hk4] at hk6; cases hk6

private theorem reasmV6Entries_append_v6 {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Entries zeroOk qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hzok : ∀ z, r.zero = some z → zeroOk z)
    (hpos : ∀ f ∈ r.fragments, f.start < f.finish)
    (hkey : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Entries zeroOk (qr ++ [(k, r)]) := by
  intro k0 r0 hm hv6
  simp only [List.mem_append, List.mem_singleton] at hm
  rcases hm with hm | hpair
  · exact h k0 r0 hm hv6
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    exact ⟨hzok, hpos, hkey⟩

private theorem reasmV6Entries_map {before after : FictionetSpec.Ip.Host.Zero → Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (mapZero : ∀ z, before z → after z) (entries : ReasmV6Entries before qr) :
    ReasmV6Entries after qr := by
  intro k r member v6Key
  obtain ⟨zero, positive, keyed⟩ := entries k r member v6Key
  exact ⟨fun z stored => mapZero z (zero z stored), positive, keyed⟩

theorem reasmV6Inv_nil (cfg : HostConfig) : ReasmV6Inv cfg [] := reasmV6Entries_nil _

theorem reasmV6Inv_filter {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) (p : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Inv cfg (qr.filter p) := reasmV6Entries_filter h p

theorem reasmV6Inv_append_v4 {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hv4 : ∃ s d p i, k = .v4 s d p i) :
    ReasmV6Inv cfg (qr ++ [(k, r)]) := reasmV6Entries_append_v4 h hv4

theorem reasmV6Inv_append_v6 {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hzok : ∀ z, r.zero = some z → V6ZeroOk cfg z)
    (hpos : ∀ f ∈ r.fragments, f.start < f.finish)
    (hkey : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Inv cfg (qr ++ [(k, r)]) := reasmV6Entries_append_v6 h hzok hpos hkey

theorem reasmV6Inv_stored {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) : ReasmV6Stored (protocolConfig6 cfg) qr :=
  reasmV6Entries_map (fun _ zero => zero.toV6ZeroStored) h

/-- Retained packet facts are unconditional. Live admission is preserved
only when it held for the original table. -/
abbrev ReasmV6Carried (cfg : HostConfig) (live : Prop)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) : Prop :=
  ReasmV6Stored (protocolConfig6 cfg) qr ∧ (live → ReasmV6Inv cfg qr)

theorem reasmV6Carried_iff_entries {cfg : HostConfig} {live : Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)} :
    ReasmV6Carried cfg live qr ↔
      ReasmV6Entries (fun z => V6ZeroStored (protocolConfig6 cfg) z ∧ (live → V6ZeroOk cfg z)) qr := by
  constructor
  · rintro ⟨stored, admitted⟩ k r member keyV6
    obtain ⟨zero, positive, keyed⟩ := stored k r member keyV6
    exact ⟨fun z present => ⟨zero z present, fun input => (admitted input k r member keyV6).1 z present⟩,
      positive, keyed⟩
  · intro entries
    refine ⟨reasmV6Entries_map (fun _ zero => zero.1) entries, fun input => ?_⟩
    exact reasmV6Entries_map (fun _ zero => zero.2 input) entries

theorem reasmV6Carried_input {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (stored : ReasmV6Stored (protocolConfig6 cfg) qr) :
    ReasmV6Carried cfg (ReasmV6Inv cfg qr) qr := ⟨stored, id⟩

theorem reasmV6Carried_filter {cfg : HostConfig} {live : Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (entries : ReasmV6Carried cfg live qr)
    (keep : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Carried cfg live (qr.filter keep) :=
  ⟨reasmV6Entries_filter entries.1 keep, fun input => reasmV6Entries_filter (entries.2 input) keep⟩

theorem reasmV6Carried_append_v6 {cfg : HostConfig} {live : Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (entries : ReasmV6Carried cfg live qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (stored : ∀ z, r.zero = some z → V6ZeroStored (protocolConfig6 cfg) z)
    (admitted : live → ∀ z, r.zero = some z → V6ZeroOk cfg z)
    (positive : ∀ f ∈ r.fragments, f.start < f.finish)
    (keyed : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Carried cfg live (qr ++ [(k, r)]) :=
  ⟨reasmV6Entries_append_v6 entries.1 stored positive keyed,
    fun input => reasmV6Entries_append_v6 (entries.2 input) (admitted input) positive keyed⟩

#print axioms reasmV6Carried_iff_entries
#print axioms reasmV6Carried_input
#print axioms reasmV6Carried_append_v6

theorem reasmV6Inv_stored_for_host {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (saved : ReasmV6Inv (hostOf c e4 e6 g4 g6) qr)
    (c' : Config) (e4' : List Cidr4) (e6' : List Cidr6) (g4' : List U32) (g6' : List U128) :
    ReasmV6Stored (protocolConfig6 (hostOf c' e4' e6' g4' g6')) qr :=
  reasmV6Entries_map (fun _ zero => zero.stored_for_host c' e4' e6' g4' g6') saved

theorem reasmV6Stored_nil (protocol : FictionetSpec.Ip.Ipv6Config) : ReasmV6Stored protocol [] :=
  reasmV6Entries_nil _

theorem reasmV6Stored_filter {protocol : FictionetSpec.Ip.Ipv6Config}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Stored protocol qr) (p : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Stored protocol (qr.filter p) := reasmV6Entries_filter h p

theorem reasmV6Stored_append_v4 {protocol : FictionetSpec.Ip.Ipv6Config}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Stored protocol qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hv4 : ∃ s d p i, k = .v4 s d p i) :
    ReasmV6Stored protocol (qr ++ [(k, r)]) := reasmV6Entries_append_v4 h hv4

theorem reasmV6Stored_append_v6 {protocol : FictionetSpec.Ip.Ipv6Config}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Stored protocol qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hzok : ∀ z, r.zero = some z → V6ZeroStored protocol z)
    (hpos : ∀ f ∈ r.fragments, f.start < f.finish)
    (hkey : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Stored protocol (qr ++ [(k, r)]) := reasmV6Entries_append_v6 h hzok hpos hkey

#print axioms reasmV6Inv_stored_for_host
#print axioms reasmV6Stored_append_v6

/-- Non-fragment events retain or remove existing IPv6 entries. This is
the same frame for both stored facts and the stronger live admission. -/
theorem reasmV6Entries_of_step {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (hstep : Whole.Step cfg ch q ev q')
    (hnot6 : ∀ t p g pos fld, ev ≠ .frag6 t p g pos fld)
    (hinv6 : ReasmV6Entries zeroOk q.reasm) : ReasmV6Entries zeroOk q'.reasm := by
  cases ev with
  | frag6 t p g pos fld => exact absurd rfl (hnot6 t p g pos fld)
  | frag4 now p link =>
    obtain ⟨_, _, _, _, _, _, r', _, hq'⟩ := hstep
    rcases hq' with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;>
      (rw [hq']; exact reasmV6Entries_append_v4 (reasmV6Entries_filter hinv6 _) ⟨_, _, _, _, rfl⟩)
  | completeReasm4 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | dropReasm4 _ =>
    obtain ⟨_, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | expireReasm4 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | completeReasm6 _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | completeReasmIcmp6 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | dropReasm6 _ =>
    obtain ⟨_, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | releaseHeld _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | expireReasm6 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | recv4 _ _ _ => obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | recv6 _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send4Unsent _ _ _ _ _ _ _ => obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send6Unsent _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | maxSizes _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | reject6 _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | icmp4 _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | icmp6 _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | handBack4 _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | handBack6 _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send4 _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send6 _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | out _ _ =>
    obtain ⟨_, _, _, _, _, _, _, hq'⟩ := hstep
    have hqr : q'.reasm = q.reasm := by
      split_ifs at hq' <;> [rw [hq']; (obtain ⟨_, _, _, hq''⟩ := hq'; rw [hq''])]
    rw [hqr]; exact hinv6
  | outUnsent _ _ => obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | outTooBig _ _ => obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | linkUnreachable _ | linkMtu _ | setAcquiring4 _ => rw [hstep]; exact hinv6
  | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
    obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6

#print axioms reasmV6Entries_of_step

/-- Saving the per-fragment header changes no destination octet. -/
theorem zero6of_destination (cfg : HostConfig) (p : Bytes)
    (limit position field : Nat) (group : Bool)
    (head40 : 40 ≤ position) (headFits : position ≤ p.length)
    (fieldPos : field = 6 ∨ (40 ≤ field ∧ field < position)) :
    destination6 (zero6of cfg p limit position field group).header = destination6 p := by
  have saved : ∀ j, 24 ≤ j → j < 40 →
      ((p.take position).set field (UInt8.ofNat (fragNext p position)))[j]? = p[j]? := by
    intro j low high
    rw [List.getElem?_set_ne (by rcases fieldPos with h6 | ⟨h40, _⟩ <;> omega),
      List.getElem?_take_of_lt (by omega)]
  dsimp only [zero6of]
  unfold destination6 slice
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_set]
    omega
  · intro j hj1 hj2
    have h16 : j < 16 := by simp only [List.length_take, List.length_drop] at hj2; omega
    have first := List.getElem?_eq_getElem hj1
    have second := List.getElem?_eq_getElem hj2
    rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at first second
    exact Option.some.inj (first.symm.trans ((saved (24 + j) (by omega) (by omega)).trans second))

/-- The formal gather update either retains its old zero or saves this
packet's zero. A retained destination fact therefore follows that update. -/
theorem zeroIf6_destination_frame (cfg : HostConfig) (p : Bytes)
    (limit position field : Nat) (group : Bool) (g : Fragment)
    (previous : Option FictionetSpec.Ip.Host.Zero) (destination : Bytes)
    (head40 : 40 ≤ position) (headFits : position ≤ p.length)
    (fieldPos : field = 6 ∨ (40 ≤ field ∧ field < position))
    (packetDestination : destination6 p = destination)
    (old : ∀ z, previous = some z → destination6 z.header = destination) :
    ∀ z, (match previous with
      | some prior => some prior
      | none => zeroIf6 cfg p limit position field group g) = some z →
      destination6 z.header = destination := by
  intro z stored
  cases previous with
  | some prior =>
    cases stored
    exact old z rfl
  | none =>
    dsimp only [zeroIf6] at stored
    split at stored
    · cases stored
      exact (zero6of_destination cfg p limit position field group head40 headFits fieldPos).trans packetDestination
    · cases stored

#print axioms zero6of_destination
#print axioms zeroIf6_destination_frame

/-! ## `v6.held` specification on a rejoined IPv6 datagram -/

private theorem v6_held_icmp_dispatch (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (om : Option fictionet_proto_ip.icmp.Message)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit = ok (.Ok h))
    (htail : h.tail = .Upper v6.ICMP6 at_)
    (hnot_gt32 : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX)
    (hom : v6.message_of h at_ unit = ok om) :
    v6.held cast unit =
      match om with
      | none => ok none
      | some (.V6DestinationUnreachable _) | some (.V6TimeExceeded _) | some (.V6ParameterProblem _ _) =>
        v6.quoted h at_ true unit
      | some (.V6PacketTooBig mtu) =>
        do let i1 ← lift (UScalar.cast .Usize mtu)
           if i1 < v6.MTU_MIN then ok none else v6.quoted h at_ true unit
      | some (.V6Unknown k _) =>
        if k < 128#u8 then v6.quoted h at_ true unit else ok none
      | some _ => ok none := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail hnot_gt32; subst htail
  unfold v6.held
  conv_lhs =>
    rw [hdec, bind_ok]; dsimp only
    rw [show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl, bind_ok, v6_if_f hnot_gt32,
      show (v6.ICMP6 != v6.ICMP6) = false by simp, v6_if_f (by decide), hom, bind_ok]
  cases om with
  | none => rfl
  | some msg =>
    cases msg with
    | V6DestinationUnreachable _ | V6TimeExceeded _ | V6ParameterProblem _ _ | V6PacketTooBig _ =>
      simp only [v6.error_kind, bind_ok, ↓reduceIte]
    | V6Unknown k _ =>
      unfold v6.error_kind; dsimp only
      by_cases hk : k < 128#u8 <;> simp [hk]
    | _ => simp only [v6.error_kind, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- What `v6.released` does to a host when the transports are done with the
reassembled `ICMPv6` message `x` in `unit`: the Path MTU entries become `t`,
within their bounds; a Packet Too Big changes the PMTU records as
`TooBigReceived6` allows at the host's clock (RFC 8201 4, 5.2), anything else
leaves them. -/
def V6Released (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (unit : Slice U8) (x : Icmp6Message) : Prop :=
  ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State), IpInv0 mem c e4 e6 g4 g6 s q →
    ∃ t, v6.released mem s.host unit = ok { s.host with pmtu6 := t } ∧
      IpLayerPmtu.TableOk c.mtu.val t.val ∧
      (match x with
       | .packetTooBig mtu' q0 => ∀ sent,
           TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths s.host.now.val (Whole.key6 q0) mtu'.toNat sent
             { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }
       | _ => t = s.host.pmtu6)

/-- `v6.released` leaves every host as it is for `unit` (a datagram for a
transport). -/
def V6ReleasedKeeps (unit : Slice U8) : Prop :=
  ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe), v6.released mem host unit = ok host

/-- The `ICMPv6` message at `pos` of the packet `p` has no error and reads as
`x` (RFC 4443 2.3, 2.4). -/
def Icmp6Reads (p : Bytes) (pos : Nat) (x : Icmp6Message) : Prop :=
  icmp6Meaning (slice p pos (limit6 p - pos)) = some x ∧
  ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p pos (limit6 p - pos)) e

/-- `v6.released` on a unit whose `ICMPv6` message at `at_` reads as `om`: a
Packet Too Big goes to `v6.too_big` with the host's clock, anything else
leaves the host as it is. -/
private theorem v6_released_icmp_dispatch {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize) (unit : Slice U8)
    (om : Option fictionet_proto_ip.icmp.Message)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit = ok (.Ok h))
    (htail : h.tail = .Upper v6.ICMP6 at_)
    (hnot_gt32 : ¬ h.end > UScalar.cast .Usize core.num.U32.MAX)
    (hom : v6.message_of h at_ unit = ok om) :
    v6.released mem host unit =
      match (generalizing := false) om with
      | some (.V6PacketTooBig mtu) => v6.too_big mem host host.now mtu unit at_ h.end
      | _ => ok host := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail hnot_gt32; subst htail
  unfold v6.released
  conv_lhs =>
    rw [hdec, bind_ok]; dsimp only
    rw [show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl, bind_ok,
      show (v6.ICMP6 != v6.ICMP6) = false by simp, v6_if_f (by simpa using hnot_gt32), hom, bind_ok]
  cases om with
  | none => rfl
  | some msg => cases msg <;> rfl

/-- `v6.released` leaves the host as it is for a unit whose upper layer is
not `ICMPv6`. -/
private theorem v6_released_transport {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (h : fictionet_proto_ip.ipv6.Packet) (pr : U8) (at_ : Usize) (unit : Slice U8)
    (hdec : fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit = ok (.Ok h))
    (htail : h.tail = .Upper pr at_) (hpr : pr ≠ v6.ICMP6) :
    v6.released mem host unit = ok host := by
  rcases h with ⟨end_, tail, field_, src_, dst_⟩
  dsimp only at htail; subst htail
  unfold v6.released
  rw [hdec, bind_ok]; dsimp only
  rw [show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl, bind_ok,
    show (pr != v6.ICMP6) = true by simp [hpr]]
  rfl

private theorem reasm_walkOptions_soft_only (cfg : Ipv6Config) (isHbh : Bool) (hStart pl : Nat) :
    ∀ (n pos : Nat) (bs : Bytes), bs.length ≤ n →
      ∀ e ∈ (walkOptions cfg isHbh hStart pl pos bs).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons _ _ => simp at hle
  | succ n ih =>
    intro pos bs hle e he
    cases bs with
    | nil => unfold walkOptions at he; cases he
    | cons ty rest =>
      unfold walkOptions at he
      by_cases h0 : ty.toNat = 0
      · rw [v6_if_t h0] at he; exact ih (pos + 1) rest (by simp at hle; omega) e he
      · rw [v6_if_f h0] at he
        cases rest with
        | nil => cases he
        | cons len tail =>
          dsimp only at he
          by_cases hgt : len.toNat > tail.length
          · rw [v6_if_t hgt] at he; cases he
          · rw [v6_if_f hgt] at he
            have hdrop_le : (tail.drop len.toNat).length ≤ n := by simp at hle ⊢; omega
            by_cases h1 : ty.toNat = 1
            · rw [v6_if_t h1] at he; dsimp only at he
              simp only [List.mem_append, List.mem_map] at he
              rcases he with ⟨k, _, rfl⟩ | he
              · exact Or.inl ⟨_, rfl⟩
              · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
            · rw [v6_if_f h1] at he
              by_cases h5 : ty.toNat = 5 ∧ isHbh = true
              · rw [v6_if_t h5] at he
                by_cases hl2 : len.toNat ≠ 2
                · rw [v6_if_t hl2] at he; cases he
                · rw [v6_if_f hl2] at he; dsimp only at he
                  simp only [List.mem_append] at he
                  rcases he with he | he
                  · by_cases hmod : (pos - hStart) % 2 ≠ 0
                    · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                    · rw [v6_if_f hmod] at he; cases he
                  · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
              · rw [v6_if_f h5] at he
                by_cases h194 : ty.toNat = 194
                · rw [v6_if_t h194] at he
                  by_cases hnh : ¬ isHbh = true
                  · rw [v6_if_t hnh] at he; cases he
                  · rw [v6_if_f hnh] at he
                    by_cases hl4 : len.toNat ≠ 4
                    · rw [v6_if_t hl4] at he; cases he
                    · rw [v6_if_f hl4] at he
                      by_cases hpl0 : pl ≠ 0
                      · rw [v6_if_t hpl0] at he; cases he
                      · rw [v6_if_f hpl0] at he
                        by_cases hj : be32 (tail.take len.toNat) 0 ≤ 65535
                        · rw [v6_if_t hj] at he; cases he
                        · rw [v6_if_f hj] at he; dsimp only at he
                          simp only [List.mem_append] at he
                          rcases he with he | he
                          · by_cases hmod : (pos - hStart) % 4 ≠ 2
                            · rw [v6_if_t hmod] at he; simp only [List.mem_singleton] at he; exact Or.inr ⟨_, he⟩
                            · rw [v6_if_f hmod] at he; cases he
                          · exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                · rw [v6_if_f h194] at he
                  by_cases hrec : cfg.recognizesOption ty.toNat = true ∨ optionAction ty.toNat = 0
                  · rw [v6_if_t hrec] at he; exact ih (pos + 2 + len.toNat) (tail.drop len.toNat) hdrop_le e he
                  · rw [v6_if_f hrec] at he; cases he

private theorem reasm_walkChain_upper_soft_only (cfg : Ipv6Config) (pl : Nat) :
    ∀ (n nh nhPos : Nat) (isFirst : Bool) (pos : Nat) (l : Bytes) (basePl pr at_ : Nat),
      l.length ≤ n →
      (walkChain cfg pl nh nhPos isFirst pos l basePl).result = .ok (.upper pr at_) →
      ∀ e ∈ (walkChain cfg pl nh nhPos isFirst pos l basePl).soft,
        (∃ k, e = .padNonzero k) ∨ (∃ k, e = .optionFormat k) := by
  intro n; induction n with
  | zero =>
    intro nh nhPos isFirst pos l basePl pr at_ hle hres e he
    have hl0 : l.length = 0 := by omega
    unfold walkChain at hres he
    by_cases h59 : nh = nhNoNext; · rw [v6_if_t h59] at hres; cases hres
    rw [v6_if_f h59] at hres he
    by_cases h0f : nh = nhHopByHop ∧ ¬ isFirst = true; · rw [v6_if_t h0f] at hres; cases hres
    rw [v6_if_f h0f] at hres he
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t hext, v6_if_t (show l.length < 2 by omega)] at hres; cases hres
    rw [v6_if_f hext] at hres he
    by_cases h44 : nh = nhFragment
    · rw [v6_if_t h44] at hres
      by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at hres; cases hres
      have hl8 : l.length < 8 := by omega
      rw [v6_if_f hpl] at hres; simp only [hl8, ↓reduceDIte] at hres; cases hres
    rw [v6_if_f h44] at hres he
    by_cases h51 : nh = nhAuth
    · rw [v6_if_t h51] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h51] at hres he
    by_cases h50 : nh = 50
    · rw [v6_if_t h50] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h50] at hres he
    by_cases hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true
    · rw [v6_if_t hrec] at he; cases he
    · rw [v6_if_f hrec] at hres; cases hres
  | succ n ih =>
    intro nh nhPos isFirst pos l basePl pr at_ hle hres e he
    unfold walkChain at hres he
    by_cases h59 : nh = nhNoNext; · rw [v6_if_t h59] at hres; cases hres
    rw [v6_if_f h59] at hres he
    by_cases h0f : nh = nhHopByHop ∧ ¬ isFirst = true; · rw [v6_if_t h0f] at hres; cases hres
    rw [v6_if_f h0f] at hres he
    by_cases hext : nh = nhHopByHop ∨ nh = nhDestination ∨ nh = nhRouting
    · rw [v6_if_t hext] at hres he
      by_cases hl2 : l.length < 2; · rw [v6_if_t hl2] at hres; cases hres
      rw [v6_if_f hl2] at hres he
      by_cases hfit : 8 + 8 * byteAt l 1 ≤ l.length
      · simp only [hfit, ↓reduceDIte] at hres he
        have hdrop_le : (l.drop (8 + 8 * byteAt l 1)).length ≤ n := by simp; omega
        by_cases hr : nh = nhRouting
        · rw [v6_if_t hr] at hres he
          by_cases hsl : byteAt (slice l 2 (8 + 8 * byteAt l 1 - 2)) 1 ≠ 0
          · rw [v6_if_t hsl] at hres; cases hres
          · rw [v6_if_f hsl] at hres he
            exact ih _ _ false _ (l.drop (8 + 8 * byteAt l 1)) basePl pr at_ hdrop_le hres e he
        · rw [v6_if_f hr] at hres he
          cases hst : (walkOptions cfg (decide (nh = nhHopByHop)) pos basePl (pos + 2) (slice l 2 (8 + 8 * byteAt l 1 - 2))).stop with
          | some e0 => rw [hst] at hres; cases hres
          | none =>
            rw [hst] at hres he; simp only [List.mem_append] at he
            rcases he with he | he
            · exact reasm_walkOptions_soft_only cfg (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ (le_refl _) e he
            · exact ih _ _ false _ (l.drop (8 + 8 * byteAt l 1)) basePl pr at_ hdrop_le hres e he
      · simp only [hfit, ↓reduceDIte] at hres; cases hres
    rw [v6_if_f hext] at hres he
    by_cases h44 : nh = nhFragment
    · rw [v6_if_t h44] at hres
      by_cases hpl : pl > 65535; · rw [v6_if_t hpl] at hres; cases hres
      rw [v6_if_f hpl] at hres
      by_cases hl8 : l.length < 8
      · simp only [hl8, ↓reduceDIte] at hres; cases hres
      · simp only [hl8, ↓reduceDIte] at hres
        by_cases hc1 : be16 l 2 / 8 = 0 ∧ byteAt l 0 = nhHopByHop
        · rw [v6_if_t hc1] at hres; cases hres
        · rw [v6_if_f hc1] at hres
          by_cases hc2 : be16 l 2 / 8 = 0 ∧ ¬ (be16 l 2 % 2 = 1)
          · rw [v6_if_t hc2] at hres
            have hdrop_le : (l.drop 8).length ≤ n := by simp; omega
            rw [v6_if_t h44, v6_if_f hpl] at he; simp only [hl8, ↓reduceDIte] at he
            rw [v6_if_f hc1, v6_if_t hc2] at he
            exact ih _ _ false _ (l.drop 8) basePl pr at_ hdrop_le hres e he
          · rw [v6_if_f hc2] at hres; split_ifs at hres <;> cases hres
    rw [v6_if_f h44] at hres he
    by_cases h51 : nh = nhAuth
    · rw [v6_if_t h51] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h51] at hres he
    by_cases h50 : nh = 50
    · rw [v6_if_t h50] at hres; split_ifs at hres; all_goals cases hres
    rw [v6_if_f h50] at hres he
    by_cases hrec : nh = nhIcmpv6 ∨ cfg.recognizesUpper nh = true
    · rw [v6_if_t hrec] at he; cases he
    · rw [v6_if_f hrec] at hres; cases hres

private theorem reasm_not_acc_of_decode_err (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (b : Bytes) (refusal : fictionet_proto_ip.ipv6.Error)
    (herr_c : Ipv6HasError Ipv6Walk.C b (Ipv6Walk.spec6 refusal)) :
    ∀ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) b pr pos → pr = 50 ∨ pr = 51 := by
  intro pr pos ⟨⟨h40w, hv6w, hfitw⟩, _, hwf_u⟩
  have hrest : v6EarlyHbhError Ipv6Walk.C b = some (Ipv6Walk.spec6 refusal) ∨
      (b.length ≥ 40 + v6PacketPayloadLength b ∧
       (Ipv6Walk.spec6 refusal ∈ (ipv6Walk Ipv6Walk.C b).soft ∨
        ∃ es, (ipv6Walk Ipv6Walk.C b).result = .error es ∧ Ipv6Walk.spec6 refusal ∈ es)) := by
    cases refusal with
    | Truncated =>
      exfalso; unfold Ipv6HasError Ipv6Walk.spec6 at herr_c
      have hfitw' : 40 + v6PacketPayloadLength b ≤ b.length := hfitw
      rcases herr_c with hlt | ⟨_, _, hlt⟩ <;> omega
    | BadVersion =>
      exfalso; unfold Ipv6HasError Ipv6Walk.spec6 at herr_c; exact herr_c.2 hv6w
    | ExtOverrun _ | OptionOverrun _ | OptionUnrecognized _ _ | HopByHopMisplaced _
    | RoutingUnrecognized _ | FragmentMisaligned | FragmentTooLong _
    | FirstFragmentIncomplete | IpsecMalformed _ | JumboMalformed _ =>
      exact herr_c.2.2
  have hno_mj : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧
      v6ValidJumboField b = none) := by
    intro hmj
    have hwalk_u := hwf_u
    unfold walkFrom at hwalk_u; rw [walk] at hwalk_u
    have hnh0 : byteAt b 6 = 0 := hmj.2.1
    have hmj_t : (true && (byteAt b 6 == 0) && (v6PayloadLength b == 0) &&
        (validJumbo6 b).isNone) = true := by
      simp only [hnh0, hmj.1, validJumbo6, hmj.2.2, Option.map_none, Option.isNone_none, beq_self_eq_true, Bool.and_self]
    have hne59 : ¬ (byteAt b 6 = 59) := by omega
    have hne0f : ¬ (byteAt b 6 = 0 ∧ true = false) := by intro ⟨_, h⟩; cases h
    have hne44 : ¬ (byteAt b 6 = 44) := by omega
    have hisext : byteAt b 6 = 0 ∨ byteAt b 6 = 60 ∨ byteAt b 6 = 43 := Or.inl hnh0
    have hne43 : ¬ (byteAt b 6 = 43) := by omega
    rw [v6_if_f hne59, v6_if_f hne0f, v6_if_f hne44, v6_if_t hisext, hmj_t] at hwalk_u
    dsimp only at hwalk_u; rw [v6_if_t rfl] at hwalk_u
    by_cases h48 : b.length < 40 + (8 + 8 * byteAt b (40 + 1))
    · rw [v6_if_t h48] at hwalk_u; cases hwalk_u
    · rw [v6_if_f h48, v6_if_f hne43] at hwalk_u
      cases ho : options (hostOf c e4 e6 g4 g6) b (multicast6 (destination6 b))
          (byteAt b 6 == 0) (8 + 8 * byteAt b (40 + 1) - 2) (40 + 2)
          (40 + (8 + 8 * byteAt b (40 + 1))) <;>
        (rw [ho] at hwalk_u; cases hwalk_u)
  have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 b h40w hfitw hno_mj
  cases hcw : (ipv6Walk Ipv6Walk.C b).result with
  | error errs => exact hto_wf.2.2.2.2 errs hcw pr pos hwf_u
  | ok tl =>
    cases tl with
    | ipsec pr' at' =>
      obtain ⟨h5051, hwk⟩ := hto_wf.2.1 pr' at' hcw
      rw [hwk] at hwf_u; injection hwf_u with h1 _; rw [← h1]; exact h5051
    | noNext at' => have hwk := hto_wf.2.2.1 at' hcw; rw [hwk] at hwf_u; cases hwf_u
    | fragmentData at' => obtain ⟨_, _, hwk⟩ := hto_wf.2.2.2.1 at' hcw; rw [hwk] at hwf_u; cases hwf_u
    | upper pr' at' =>
      exfalso
      rcases hrest with hearly | ⟨_, hwalk_e⟩
      · unfold v6EarlyHbhError at hearly
        by_cases hc : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧
            b.length ≥ 48 + 8 * byteAt b 41
        · rw [v6_if_t hc] at hearly
          unfold ipv6Walk at hcw; rw [v6_if_f hno_mj] at hcw
          have hnh0 : v6NextHeader b = nhHopByHop := hc.2.1
          have hpl0 : v6PayloadLength b = 0 := hc.1
          rw [hnh0, hpl0] at hcw; unfold walkChain at hcw
          have hne59 : ¬ (nhHopByHop = nhNoNext) := by decide
          have hne0f : ¬ (nhHopByHop = nhHopByHop ∧ ¬ true = true) := by decide
          have hisext : nhHopByHop = nhHopByHop ∨ nhHopByHop = nhDestination ∨ nhHopByHop = nhRouting := Or.inl rfl
          have hne43 : ¬ (nhHopByHop = nhRouting) := by decide
          rw [v6_if_f hne59, v6_if_f hne0f, v6_if_t hisext] at hcw
          by_cases hl2 : (v6Payload b).length < 2
          · rw [v6_if_t hl2] at hcw; cases hcw
          · rw [v6_if_f hl2] at hcw
            by_cases hfit8 : 8 + 8 * byteAt (v6Payload b) 1 ≤ (v6Payload b).length
            · simp only [hfit8, ↓reduceDIte] at hcw; rw [v6_if_f hne43] at hcw
              have hb41 : byteAt (v6Payload b) 1 = byteAt b 41 := by
                unfold v6Payload slice byteAt
                rw [List.getElem?_take_of_lt (by unfold v6Payload slice at hl2; rw [List.length_take, List.length_drop] at hl2; omega),
                    List.getElem?_drop]
              have hsl42 : slice (v6Payload b) 2 (8 + 8 * byteAt (v6Payload b) 1 - 2) =
                  slice b 42 (6 + 8 * byteAt b 41) := by
                rw [hb41]; unfold v6Payload slice
                rw [List.drop_take, List.take_take, List.drop_drop]
                have hle8 : 8 + 8 * byteAt b 41 ≤ v6PacketPayloadLength b := by
                  rw [hb41] at hfit8; unfold v6Payload slice at hfit8; rw [List.length_take, List.length_drop] at hfit8; omega
                congr 1; omega
              rw [hsl42, show decide True = true from rfl, show (40 : Nat) + 2 = 42 from rfl, hearly] at hcw; cases hcw
            · simp only [hfit8, ↓reduceDIte] at hcw; cases hcw
        · rw [v6_if_f hc] at hearly; cases hearly
      · rcases hwalk_e with hsm | ⟨es, heq, _⟩
        · unfold ipv6Walk at hsm hcw; rw [v6_if_f hno_mj] at hsm hcw
          have hsoft := reasm_walkChain_upper_soft_only Ipv6Walk.C _ _ _ _ _ _ _ _ _ _ (le_refl _) hcw _ hsm
          cases refusal <;> rcases hsoft with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [Ipv6Walk.spec6] at h
        · rw [hcw] at heq; cases heq

theorem v6_held_spec (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (hok : ConfigOk c e4 e6 g4 g6)
    (cast : fictionet_interface_packets.LinkCast) (unit : Slice U8)
    (haddr : Addressed6 (hostOf c e4 e6 g4 g6) (wire unit.val)) :
    ∃ ou, v6.held cast unit = ok ou ∧
      match ou with
      | none =>
          limit6 (wire unit.val) ≤ U32.max →
          (¬ ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr pos ∧
              pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr = true) ∧
          (∀ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos →
              RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true ∨
              ∃ mtu q0, icmp6Meaning (slice (wire unit.val) pos (limit6 (wire unit.val) - pos)) =
                some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu)
      | some u =>
        (∃ pr rec6,
          Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
          (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧
          ReadUp6 u (.upward (.transport pr rec6)) ∧
          (∀ pr' dg', u = .Upward (.Transport pr' dg') →
            wire dg'.packet.val = (wire unit.val).take (limit6 (wire unit.val)) ∧
            dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit) ∨
        (∃ pos out pr x,
          Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
          RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧
          ReadUp6 u (.upward out) ∧
          (∀ (q : Whole.State) now st st' sent6 sent6Frag,
            (match x with
             | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
                 mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
             | _ => st' = st) →
            Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit.val) pos
              (.toUpperLayer pr x) [] sent6Frag st' true) ∧
          V6Released c e4 e6 g4 g6 unit x ∧ Icmp6Reads (wire unit.val) pos x) := by
  obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode unit)
  cases dec with
  | Err refusal =>
    have hnot_acc := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire unit.val) refusal (by cases refusal <;> exact hdec_spec)
    refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok], fun _ => ⟨?_, ?_⟩⟩
    · rintro ⟨pr, pos, ha, _, h50, h51, _⟩; rcases hnot_acc pr pos ha with rfl | rfl <;> contradiction
    · intro pos ha; exfalso; rcases hnot_acc 58 pos ha with h | h <;> omega
  | Ok h =>
    obtain ⟨m, hmean, hmtail, hend_eq, hsrc_eq, hdst_eq⟩ := hdec_spec
    have hcond : (wire unit.val).length ≥ 40 ∧ (wire unit.val).length ≥ 40 + v6PacketPayloadLength (wire unit.val) ∧
        v6Version (wire unit.val) = 6 := by
      unfold ipv6Meaning at hmean
      by_contra hc
      have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 6) := hc
      rw [v6_if_f hneg] at hmean; cases hmean
    have hfit : limit6 (wire unit.val) ≤ (wire unit.val).length := hcond.2.1
    have hno_mj : ¬ (v6PayloadLength (wire unit.val) = 0 ∧ v6NextHeader (wire unit.val) = nhHopByHop ∧
        v6ValidJumboField (wire unit.val) = none) := by
      intro hmj
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 6 := hcond
      have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 0 ∧
          v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = nhHopByHop ∧
          v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = none := hmj
      unfold ipv6Meaning ipv6Walk at hmean; rw [v6_if_t hcond', v6_if_t hmj'] at hmean
      by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
          48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) 41
      · rw [v6_if_t h48] at hmean; dsimp only at hmean
        cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
            true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) 42
            (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) 41))).stop <;>
          (rw [hws] at hmean; cases hmean)
      · rw [v6_if_f h48] at hmean; cases hmean
    have hcw_eq : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok m.tail := by
      unfold ipv6Meaning at hmean
      have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥ 40 ∧
          (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val).length ≥
            40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) ∧
          v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit.val) = 6 := hcond
      rw [v6_if_t hcond'] at hmean
      cases hw : (ipv6Walk Ipv6Walk.C (wire unit.val)).result with
      | error _ =>
        change (match (ipv6Walk Ipv6Walk.C (wire unit.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; cases hmean
      | ok t =>
        change (match (ipv6Walk Ipv6Walk.C (wire unit.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m at hmean
        rw [hw] at hmean; simp only [Option.some.injEq] at hmean; rw [← hmean]
    have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 (wire unit.val) hcond.1 hfit hno_mj
    cases htl : h.tail with
    | Ipsec pr_i at_i =>
      have hcw_i : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.ipsec pr_i.val at_i.val) := by
        rw [hcw_eq, hmtail, htl]
      obtain ⟨h5051, hwk⟩ := hto_wf.2.1 pr_i.val at_i.val hcw_i
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨pr, pos, ha, _, h50, h51, _⟩
        have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega
      · intro pos ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega
    | NoNext at_n =>
      have hcw_n : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.noNext at_n.val) := by
        rw [hcw_eq, hmtail, htl]
      have hwk := hto_wf.2.2.1 at_n.val hcw_n
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, ha, _⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw
      · intro _ ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; cases hw
    | Fragment at_f =>
      have hcw_f : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.fragmentData (at_f.val + 8)) := by
        rw [hcw_eq, hmtail, htl]
      obtain ⟨_, _, hwk⟩ := hto_wf.2.2.2.1 (at_f.val + 8) hcw_f
      refine ⟨none, by unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl], fun _ => ⟨?_, ?_⟩⟩
      · rintro ⟨_, _, ha, _⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw
      · intro _ ha; exfalso; have hw := ha.2.2; rw [hwk] at hw; cases hw
    | Upper pr at_ =>
      by_cases hgt32 : h.end > UScalar.cast .Usize core.num.U32.MAX
      · have hgt_lim : U32.max < limit6 (wire unit.val) := by
          have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
            rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
          have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := hgt32
          rw [hend_eq, hmax32] at this; exact this
        exact ⟨none, (by
          unfold v6.held; rw [hdec_ok, bind_ok]; dsimp only; rw [htl]
          exact v6_step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) (by rw [v6_if_t hgt32])),
          fun hle32 => absurd hle32 (Nat.not_le.mpr hgt_lim)⟩
      · have hend32 : h.end.val ≤ U32.max := by
          have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
            rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
          have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < h.end.val := fun hc => hgt32 hc
          omega
        have h40 : 40 ≤ unit.length := by simpa [wire_length] using hcond.1
        have hlim : h.end.val = limit6 (wire unit.val) := hend_eq
        have hend_le : h.end.val ≤ unit.length := by rw [hlim]; simpa [wire_length] using hfit
        have hcw_ok : (ipv6Walk Ipv6Walk.C (wire unit.val)).result = .ok (.upper pr.val at_.val) := by
          rw [hcw_eq, hmtail, htl]
        have hwf_eq := hto_wf.1 pr.val at_.val hcw_ok
        have hacc : Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr.val at_.val := ⟨⟨hcond.1, hcond.2.2, hfit⟩, haddr, hwf_eq⟩
        have hcu_at := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire unit.val))
          (v6PayloadLength (wire unit.val)) (v6Payload (wire unit.val)) (v6NextHeader (wire unit.val)) 6 40 true
          pr.val at_.val (by unfold ipv6Walk at hcw_ok; rw [v6_if_f hno_mj] at hcw_ok; exact hcw_ok)
        have h40_at : 40 ≤ at_.val := (chainUpperAt_bounds _ _ _ _ _ hcu_at).1
        have hle_end : at_.val ≤ h.end.val := by
          have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu_at).2
          have hwl : (wire unit.val).length = unit.val.length := wire_length unit.val
          have hpl_l : (v6Payload (wire unit.val)).length = v6PacketPayloadLength (wire unit.val) := by
            unfold v6Payload slice; simp [List.length_take, List.length_drop]; omega
          rw [hlim]; unfold limit6 payloadLength6; omega
        have hv6icmp : v6.ICMP6 = 58#u8 := by unfold v6.ICMP6 fictionet_proto_ip.ipv6.ICMPV6; rfl
        by_cases h58 : pr = v6.ICMP6
        · subst h58
          have h58v : v6.ICMP6.val = 58 := by rw [hv6icmp]; rfl
          have hacc58 : Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 at_.val := h58v ▸ hacc
          have hnot_other58 : ¬ ∃ pr' pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr' pos' ∧
              pr' ≠ 58 ∧ pr' ≠ 50 ∧ pr' ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr' = true := by
            rintro ⟨pr', pos', ha', hne58', _⟩
            have hw := ha'.2.2; rw [hwf_eq, h58v] at hw; injection hw with hp _; exact hne58' hp.symm
          have hacc58_uniq : ∀ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos' → pos' = at_.val := by
            intro pos' ha'; have hw := ha'.2.2; rw [hwf_eq] at hw; injection hw with _ hp; exact hp.symm
          obtain ⟨om, hom_ok, hom_spec⟩ := v6_message_of_spec h at_ unit h40 hle_end hend_le hsrc_eq hdst_eq hlim
          have hdisp := v6_held_icmp_dispatch h at_ cast unit om hdec_ok htl hgt32 hom_ok
          cases om with
          | none =>
            obtain ⟨err_i, herr_i⟩ := hom_spec
            have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
              rintro ⟨pos', _, _, _, ha', hval, _, heq', _⟩
              have := hacc58_uniq pos' ha'; subst this
              obtain ⟨hck', hlen8', _⟩ := hval none
              cases err_i with
              | truncated =>
                unfold Icmp6HasError at herr_i
                have : (slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val)).length ≥ 8 := hlen8'
                have hbound : (if icmp6IsKnown (icmpType (slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val))) then 8 else 4) ≤ 8 := by
                  split <;> omega
                omega
              | badChecksum =>
                apply herr_i.2
                unfold ValidChecksum Control.checksumBytes control6 at hck'
                have hs_nat : natBytes 16 (addr6 (source6 (wire unit.val))).toNat = source6 (wire unit.val) := by
                  rw [source6_eq (wire unit.val) hcond.1, show v6Src (wire unit.val) = h.source.val from hsrc_eq.symm,
                    addr6_natBytes, UScalar.bv_toNat]
                have hd_nat : natBytes 16 (addr6 (destination6 (wire unit.val))).toNat = destination6 (wire unit.val) := by
                  rw [destination6_eq (wire unit.val) hcond.1, show v6Dst (wire unit.val) = h.destination.val from hdst_eq.symm,
                    addr6_natBytes, UScalar.bv_toNat]
                unfold Icmp6ChecksumVerifies pseudoHeader6
                simpa [hs_nat, hd_nat, nhIcmpv6, List.append_assoc] using hck'
              | undefinedCode =>
                unfold Icmp6HasError icmpType icmpCode at herr_i
                obtain ⟨_, h128 | h129, _⟩ := herr_i
                · unfold icmp6Message errorQuote6 at heq'; rw [h128] at heq'; cases heq'
                · unfold icmp6Message errorQuote6 at heq'; rw [h129] at heq'; cases heq'
            exact ⟨none, hdisp, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
          | some msg =>
            obtain ⟨hno_err, hck, hmean_i⟩ := hom_spec
            let mm := slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val)
            let src6 := addr6 (source6 (wire unit.val))
            let dst6 := addr6 (destination6 (wire unit.val))
            have hsrc_bv : h.source.bv = src6 := by
              rw [show src6 = addr6 (source6 (wire unit.val)) from rfl, source6_eq (wire unit.val) hcond.1,
                show v6Src (wire unit.val) = h.source.val from hsrc_eq.symm, addr6_natBytes]
            have hdst_bv : h.destination.bv = dst6 := by
              rw [show dst6 = addr6 (destination6 (wire unit.val)) from rfl, destination6_eq (wire unit.val) hcond.1,
                show v6Dst (wire unit.val) = h.destination.val from hdst_eq.symm, addr6_natBytes]
            have hq_helper : ∀ (x : Icmp6Message),
                icmp6Meaning mm = some x → errorQuote6 x = some (mm.drop 8) →
                (∀ pr_q, deliveredQuotedProtocol6 (mm.drop 8) = some pr_q →
                  Icmp6AllowedAction (protocolConfig6 (hostOf c e4 e6 g4 g6)) ipChoices.recognizes6 false
                    (nodeAddresses (hostOf c e4 e6 g4 g6)) src6 dst6 mm x (.toUpperLayer pr_q x) false true) →
                ((∃ pr_q, invokingProtocol (mm.drop 8) = some pr_q) → V6Released c e4 e6 g4 g6 unit x) →
                v6.held cast unit = v6.quoted h at_ true unit →
                ∃ ou, v6.held cast unit = ok ou ∧
                  match ou with
                  | none =>
                      limit6 (wire unit.val) ≤ U32.max →
                      (¬ ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) pr pos ∧
                          pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr = true) ∧
                      (∀ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos →
                          RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true ∨
                          ∃ mtu q0, icmp6Meaning (slice (wire unit.val) pos (limit6 (wire unit.val) - pos)) =
                            some (.packetTooBig mtu q0) ∧ mtu.toNat < ipv6MinMtu)
                  | some u =>
                    (∃ pr rec6, Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
                      (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧ ReadUp6 u (.upward (.transport pr rec6)) ∧
                      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
                        wire dg'.packet.val = (wire unit.val).take (limit6 (wire unit.val)) ∧
                        dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit) ∨
                    (∃ pos out pr x, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
                      RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧ ReadUp6 u (.upward out) ∧
                      (∀ (q : Whole.State) now st st' sent6 sent6Frag,
                        (match x with
                         | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
                             mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
                         | _ => st' = st) →
                        Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit.val) pos
                          (.toUpperLayer pr x) [] sent6Frag st' true) ∧
                      V6Released c e4 e6 g4 g6 unit x ∧ Icmp6Reads (wire unit.val) pos x) := by
              intro x hx hxq hact hrel hheq
              obtain ⟨ou, hou_ok, hou_spec⟩ := v6_quoted_spec h at_ true unit h40 hcond.2.2 h40_at hle_end hend_le hend32 hsrc_eq hdst_eq hlim
              rw [← hheq] at hou_ok
              cases ou with
              | none =>
                have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                  rintro ⟨pos', q_, pr', up', hp', _, hup6', heq', hq40', hqv6', hcu', eligible⟩
                  have position := hacc58_uniq pos' hp'
                  subst pos'
                  rw [icmp6Message_eq_of_meaning mm x hx, hxq, Option.some.injEq] at heq'
                  subst q_
                  rcases hou_spec with ⟨_, undelivered⟩ | ⟨pr0, up0, _, _, hcu0, _, excluded⟩
                  · rw [deliveredQuotedProtocol6_of_upper hq40' hqv6' hcu', v6_if_t eligible] at undelivered
                    cases undelivered
                  · rw [hcu0, Option.some.injEq, Prod.mk.injEq] at hcu'
                    obtain ⟨rfl, rfl⟩ := hcu'
                    rcases excluded with unsupported | short
                    · rcases unsupported with rfl | rfl | rfl <;> simp [hostOf, RfcFormIpReading.ipHostOf] at hup6'
                    · rw [short] at eligible
                      cases eligible
                exact ⟨none, hou_ok, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
              | some u =>
                obtain ⟨pr_q, up_q, hq40, hqv6, hcu0, hinv_s, hne58_q, hne50_q, hne51_q, eligible, hread⟩ := hou_spec
                have selected : deliveredQuotedProtocol6 (mm.drop 8) = some pr_q := by
                  rw [deliveredQuotedProtocol6_of_upper hq40 hqv6 hcu0, v6_if_t eligible]
                have hup6 : (hostOf c e4 e6 g4 g6).upper6 pr_q = true := by
                  simp [hostOf, RfcFormIpReading.ipHostOf, hne58_q, hne50_q, hne51_q]
                have hkind_lt : byteAt mm 0 < 128 := by
                  unfold icmp6Meaning at hx
                  by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hx; cases hx
                  rw [v6_if_f htr] at hx
                  by_cases ht1 : icmpType mm = 1; · unfold icmpType at ht1; omega
                  by_cases ht2 : icmpType mm = 2; · unfold icmpType at ht2; omega
                  by_cases ht3 : icmpType mm = 3; · unfold icmpType at ht3; omega
                  by_cases ht4 : icmpType mm = 4; · unfold icmpType at ht4; omega
                  by_cases ht128 : icmpType mm = 128
                  · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_t ht128] at hx
                    simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
                  by_cases ht129 : icmpType mm = 129
                  · rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_t ht129] at hx
                    simp only [Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
                  rw [v6_if_f ht1, v6_if_f ht2, v6_if_f ht3, v6_if_f ht4, v6_if_f ht128, v6_if_f ht129] at hx
                  by_cases hlt : icmpType mm < 128
                  · exact hlt
                  · rw [v6_if_f hlt, Option.some.injEq] at hx; rw [← hx] at hxq; simp [errorQuote6] at hxq
                have hnd_f : icmp6NdNoFragmentType (byteAt mm 0) = false := by
                  unfold icmp6NdNoFragmentType
                  simp [show ¬ (133 ≤ byteAt mm 0) by omega, show byteAt mm 0 ≠ 148 by omega]
                have hvalid_icmp : ∀ spec, ValidIcmp (control6 (wire unit.val) at_.val spec true) := by
                  intro spec
                  have hm8 : 8 ≤ mm.length := by have hq40' : 40 ≤ (mm.drop 8).length := hq40; rw [List.length_drop] at hq40'; omega
                  refine ⟨?_, hm8, ?_⟩
                  · have hck_eq : (control6 (wire unit.val) at_.val spec true).checksumBytes =
                        pseudoHeader6 src6 dst6 mm.length nhIcmpv6 ++ mm := by
                      unfold Control.checksumBytes control6 pseudoHeader6
                      have hs_nat : natBytes 16 src6.toNat = source6 (wire unit.val) := by
                        rw [← hsrc_bv, UScalar.bv_toNat, show h.source.val = v6Src (wire unit.val) from hsrc_eq, source6_eq (wire unit.val) hcond.1]
                      have hd_nat : natBytes 16 dst6.toNat = destination6 (wire unit.val) := by
                        rw [← hdst_bv, UScalar.bv_toNat, show h.destination.val = v6Dst (wire unit.val) from hdst_eq, destination6_eq (wire unit.val) hcond.1]
                      rw [hs_nat, hd_nat]; simp only [mm, nhIcmpv6, List.append_assoc]; rfl
                    unfold ValidChecksum; rw [hck_eq]; exact hck
                  · simp only [control6, ↓reduceIte]; exact ⟨fun _ => hnd_f, Or.inl hkind_lt⟩
                have hrec : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val)
                    (.error pr_q (error6 (wire unit.val) at_.val (some (destination6 (wire unit.val))) (mm.drop 8) pr_q up_q true)) true :=
                  ⟨at_.val, hacc58, hvalid_icmp, hup6, mm.drop 8, up_q, by rw [icmp6Message_eq_of_meaning mm x hx]; exact hxq,
                    hq40, hqv6, hcu0, eligible, some (destination6 (wire unit.val)), rfl, rfl⟩
                refine ⟨some u, hou_ok, Or.inr ⟨at_.val, _, pr_q, x, hacc58, hrec, hread,
                  fun q now st st' sent6 sent6Frag hst => ?_, hrel ⟨pr_q, hinv_s⟩, hx, hno_err⟩⟩
                refine ⟨fun _ => ⟨x, false, hx, (fun h => by cases h), hact pr_q selected, ?_⟩,
                  fun ⟨e, he⟩ => absurd he (hno_err e)⟩
                cases x with
                | packetTooBig _ _ => exact ⟨rfl, rfl, hst⟩
                | _ => exact ⟨rfl, rfl, hst⟩
            have hnd_lt128 : ∀ k, k < 128 → icmp6NdNoFragmentType k = false := by
              intro k hk; unfold icmp6NdNoFragmentType
              simp [show ¬ (133 ≤ k) by omega, show k ≠ 148 by omega]
            have hrel_keep : ∀ x : Icmp6Message, icmp6Meaning mm = some x → (∀ mtu' q0, x ≠ .packetTooBig mtu' q0) →
                V6ReleasedKeeps unit → V6Released c e4 e6 g4 g6 unit x := by
              intro x _ hx hkeep M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe mem s q hinv
              refine ⟨s.host.pmtu6, by rw [hkeep], hinv.pmtu.2, ?_⟩
              cases x with
              | packetTooBig mtu' q0 => exact absurd rfl (hx mtu' q0)
              | _ => rfl
            cases msg with
            | V6DestinationUnreachable code =>
              dsimp only at hmean_i hdisp
              exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                have ht1 : icmpType mm < 128 := by
                  unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hmean_i; cases hmean_i
                  rw [v6_if_f htr] at hmean_i; by_cases h1 : icmpType mm = 1; · omega
                  rw [v6_if_f h1] at hmean_i; split_ifs at hmean_i <;> simp at hmean_i
                unfold Icmp6AllowedAction Icmp6MessageAction
                simp only [hnd_lt128 _ ht1, Bool.false_eq_true, and_false, ↓reduceIte]
                exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) hdisp
            | V6TimeExceeded code =>
              dsimp only at hmean_i hdisp
              exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                have ht3 : icmpType mm < 128 := by
                  unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hmean_i; cases hmean_i
                  rw [v6_if_f htr] at hmean_i; by_cases h3 : icmpType mm = 3; · omega
                  split_ifs at hmean_i <;> simp at hmean_i
                unfold Icmp6AllowedAction Icmp6MessageAction
                simp only [hnd_lt128 _ ht3, Bool.false_eq_true, and_false, ↓reduceIte]
                exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) hdisp
            | V6ParameterProblem code ptr =>
              dsimp only at hmean_i hdisp
              exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                have ht4 : icmpType mm < 128 := by
                  unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                  · rw [v6_if_t htr] at hmean_i; cases hmean_i
                  rw [v6_if_f htr] at hmean_i; by_cases h4 : icmpType mm = 4; · omega
                  split_ifs at hmean_i <;> simp at hmean_i
                unfold Icmp6AllowedAction Icmp6MessageAction
                simp only [hnd_lt128 _ ht4, Bool.false_eq_true, and_false, ↓reduceIte]
                exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) hdisp
            | V6PacketTooBig mtu =>
              dsimp only at hmean_i hdisp
              have hmtu_u : (UScalar.cast .Usize mtu : Usize).val = mtu.val := U32.cast_Usize_val_eq mtu
              have h1280_v : v6.MTU_MIN.val = 1280 := by unfold v6.MTU_MIN; rfl
              by_cases hlt1280 : UScalar.cast .Usize mtu < v6.MTU_MIN
              · have hlt_v : mtu.val < 1280 := by
                  have h1 : (UScalar.cast .Usize mtu : Usize).val < v6.MTU_MIN.val := by scalar_tac
                  omega
                have hlt_bv : (BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hlt_v
                exact ⟨none, by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_t hlt1280]),
                  fun _ => ⟨hnot_other58, fun pos' hp' => Or.inr ⟨_, _, by have hpeq := hacc58_uniq pos' hp'; subst hpeq; exact hmean_i, hlt_bv⟩⟩⟩
              · have hge_v : 1280 ≤ mtu.val := by
                  have h1 : v6.MTU_MIN.val ≤ (UScalar.cast .Usize mtu : Usize).val := by scalar_tac
                  omega
                have hge_bv : 1280 ≤ (BitVec.ofNat 32 mtu.val).toNat := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]; exact hge_v
                exact hq_helper _ hmean_i rfl (fun pr_q hs => by
                  have ht2 : icmpType mm < 128 := by
                    unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                    · rw [v6_if_t htr] at hmean_i; cases hmean_i
                    rw [v6_if_f htr] at hmean_i; by_cases h2 : icmpType mm = 2; · omega
                    split_ifs at hmean_i <;> simp at hmean_i
                  have hnot_lt : ¬ ((BitVec.ofNat 32 mtu.val).toNat < ipv6MinMtu ∨ false = true) := by
                    unfold ipv6MinMtu; simp; omega
                  unfold Icmp6AllowedAction Icmp6MessageAction; dsimp only
                  rw [v6_if_f hnot_lt]
                  simp only [hnd_lt128 _ ht2, Bool.false_eq_true, and_false, ↓reduceIte]
                  exact ⟨hmean_i, by rw [show slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val) = mm from rfl, hs]⟩)
                  (fun ⟨pr_q, hpr_q⟩ => fun mem s q hinv => by
                    have hpl : unit.val.length = unit.length := rfl
                    have hm_len : mm.length = h.end.val - at_.val := by
                      simp only [mm, slice, List.length_take, List.length_drop, wire_length, hpl, ← hlim]; omega
                    have hq0 : at_.val + 8 ≤ h.end.val → wire (unit.val.slice (at_.val + 8) h.end.val) = mm.drop 8 := by
                      intro _
                      simp only [mm, slice, List.slice, ← hlim]
                      unfold wire
                      rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
                      congr 1
                    have hq0len : (mm.drop 8).length = h.end.val - at_.val - 8 := by rw [List.length_drop, hm_len]
                    obtain ⟨t, htb, hok, _, hrec⟩ := too_big_spec mem c e4 e6 g4 g6 s q hinv s.host.now mtu unit
                      at_ h.end hle_end hend_le (mm.drop 8) hq0 hq0len
                    refine ⟨t, (v6_released_icmp_dispatch mem s.host h at_ unit _ hdec_ok htl hgt32 hom_ok).trans htb, hok, fun sent => ?_⟩
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32_lt mtu)]
                    exact hrec hge_v pr_q hpr_q sent)
                  (by rw [hdisp]; exact v6_step_bind (show lift (UScalar.cast .Usize mtu) = ok _ from rfl) (by rw [v6_if_f hlt1280]))
            | V6Unknown k code =>
              dsimp only at hmean_i hdisp
              by_cases hk : k < 128#u8
              · have hkv : k.val < 128 := by scalar_tac
                rw [v6_if_t hkv] at hmean_i
                have hdrop8 : (mm.drop 4).drop 4 = mm.drop 8 := by rw [List.drop_drop]
                exact hq_helper _ hmean_i (by simp only [errorQuote6, Option.some.injEq]; exact hdrop8) (fun pr_q hs => by
                  have ht_lt : icmpType mm < 128 := by
                    unfold icmp6Meaning at hmean_i; by_cases htr : mm.length < (if icmp6IsKnown (icmpType mm) then 8 else 4)
                    · rw [v6_if_t htr] at hmean_i; cases hmean_i
                    rw [v6_if_f htr] at hmean_i
                    by_cases hlt : icmpType mm < 128; · exact hlt
                    split_ifs at hmean_i <;> simp at hmean_i
                  unfold Icmp6AllowedAction Icmp6MessageAction
                  simp only [hnd_lt128 _ ht_lt, Bool.false_eq_true, and_false, ↓reduceIte]
                  refine ⟨hmean_i, ?_⟩
                  simp only [ipChoices, RfcFormIpReading.ipHostChoices, Bool.false_eq_true, ↓reduceIte]
                  rw [show (slice (wire unit.val) at_.val (limit6 (wire unit.val) - at_.val)).drop 4 = mm.drop 4 from rfl, hdrop8, hs])
                  (fun _ => hrel_keep _ hmean_i (by intro _ _ hc; cases hc)
                  (fun mem host => v6_released_icmp_dispatch mem host h at_ unit _ hdec_ok htl hgt32 hom_ok)) (by rw [hdisp, v6_if_t hk])
              · have hkv : ¬ k.val < 128 := by scalar_tac
                rw [v6_if_f hkv] at hmean_i
                have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                  rintro ⟨pos', _, _, _, hp', _, _, heq', _⟩
                  have := hacc58_uniq pos' hp'; subst this
                  rw [icmp6Message_eq_of_meaning mm _ hmean_i] at heq'; simp [errorQuote6] at heq'
                exact ⟨none, by rw [hdisp, v6_if_f hk], fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
            | V6EchoRequest _ | V6EchoReply _ =>
              dsimp only at hmean_i hdisp
              have hrec_n : RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) .none true := by
                rintro ⟨pos', _, _, _, hp', _, _, heq', _⟩
                have := hacc58_uniq pos' hp'; subst this
                rw [icmp6Message_eq_of_meaning mm _ hmean_i] at heq'; simp [errorQuote6] at heq'
              exact ⟨none, hdisp, fun _ => ⟨hnot_other58, fun _ _ => Or.inl hrec_n⟩⟩
            | _ =>
              dsimp only at hmean_i
              exfalso
              exact icmp6Meaning_ne_none_of_no_error src6 dst6 mm hno_err hmean_i
        · have hne58 : pr.val ≠ 58 := fun e => h58 (UScalar.eq_of_val_eq (by rw [hv6icmp]; exact e))
          obtain ⟨u, rec6, htr_ok, hrecv6, hread, htr_info⟩ :=
            v6_transport_spec c e4 e6 g4 g6 hok h pr at_ cast unit h40 hcond.2.2 h40_at hle_end hend_le hend32
              hlim hsrc_eq hdst_eq hno_mj hcw_ok haddr hacc hne58
          have hnot58 : ¬ ∃ pos', Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos' := by
            rintro ⟨pos', hacc'⟩; have := hacc'.2.2; rw [hwf_eq] at this; injection this with hp _; exact hne58 hp
          refine ⟨some u, ?_, Or.inl ⟨pr.val, rec6, hrecv6, hnot58, hread, fun pr' dg' heq => ?_,
            fun mem host => v6_released_transport mem host h pr at_ unit hdec_ok htl h58⟩⟩
          · unfold v6.held
            rw [hdec_ok, bind_ok]; dsimp only; rw [htl]
            refine v6_step_bind (show lift (UScalar.cast .Usize core.num.U32.MAX) = ok _ from rfl) ?_
            rw [v6_if_f hgt32, v6_if_t (by simp [h58] : (pr != v6.ICMP6) = true)]
            exact v6_step_bind htr_ok rfl
          · obtain ⟨hpw, hlk, _, _, _, _⟩ := htr_info pr' dg' heq
            exact ⟨hpw, hlk, by rw [← hlim]; exact hend32⟩

/-! ## `v6.timed_out` (100% unconditional IPv6 reassembly timeout) -/

/-- Timeout uses the admitted fragment's stored validity even when its
address is no longer assigned. The current host still governs reply source,
route, rate limit and output; the original slot and deadline are unchanged. -/
theorem v6_timed_out_static_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (atIdx : Usize) (now : U64)
    (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.first + timeout (hostOf c e4 e6 g4 g6) k ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z)
    (stored : ∀ z, r.zero = some z → V6ZeroStored (protocolConfig6 (hostOf c e4 e6 g4 g6)) z) :
    ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' }
        { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      HostSameCore s.host h' ∧
      h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
      (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
  let sl := ss.val[atIdx.val]'hvl
  obtain ⟨hvl', hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl_eq : ss.val[atIdx.val]'hvl' = sl := rfl; rw [hsl_eq] at hslot
  have hk_v6 : ∃ sv dv iv, k = .v6 sv dv iv := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  obtain ⟨_, _, _, _, _, _, _, hhd0_iff, hzero_m⟩ := hmatch.gathering hgath
  obtain ⟨z, hz⟩ : ∃ z, r.zero = some z := by
    cases hz0 : r.zero with
    | none => exact absurd (hhd0_iff.mpr hz0) (by omega)
    | some z => exact ⟨z, rfl⟩
  have hzok := stored z hz
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hzero_m z hz
  rw [hv6_sl] at hv6_m
  obtain ⟨hzero_le_dm, hnext_eq, hfield_eq, hzh_eq, hinv_eq, _, _⟩ := hv6_m
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl2, unit, hunit, _, hunit_app, hunit_len⟩ :=
    reasm_unit_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
  have hsl2 : ss.val[atIdx.val]'hvl2 = sl := rfl; rw [hsl2] at hunit_app hunit_len
  -- Compute `sl.head + sl.zero ≤ unit.length`!
  -- Wait: `unit.length = sl.head + (if sl.total = UNKNOWN then sl.reach else sl.total)` and `sl.zero ≤ sl.reach` (or `sl.total`)!
  obtain ⟨ss0, bs0, hss0, hbs0, _, hblen0, hswfs0, _, _⟩ := hinv.reasm.wf.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hswf := hswfs0 atIdx.val hat
  have hhz_le_u : sl.head.val + sl.zero.val ≤ unit.length := by
    have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
    have h2 : sl.reach.val ≤ s.reasm.data_max.val := hswf.reachBound
    split_ifs at hunit_len with hu
    · omega
    · have h3 := hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      rcases h3 with hu' | ⟨hge, _⟩
      · exact absurd hu' hu
      · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
  obtain ⟨inv, hinv_ok, hinv_v, hinv_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := sl.head } unit (by show sl.head.val ≤ unit.length; omega))
  dsimp only at hinv_v hinv_l
  have hun_le_max : unit.length ≤ Usize.max := by scalar_tac
  obtain ⟨hz_end, hhz_ok, hhz_v⟩ := ok_of_spec (Usize.add_spec (x := sl.head) (y := sl.zero) (by omega))
  obtain ⟨tail, htail_ok, htail_v, htail_l⟩ :=
    ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := sl.head, «end» := hz_end } unit
      (by show sl.head.val ≤ hz_end.val; omega) (by show hz_end.val ≤ unit.length; omega))
  dsimp only at htail_v htail_l
  have hhd_len : (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val).length = sl.head.val := by
    unfold slotHeadBytes; rw [List.slice_length]
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen0
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hinv.reasm.wf.dataMaxAligned; omega
    have h128 : sl.head.val ≤ 128 := hhd128
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simp only [Slice.length] at hsb; omega
  have hinv_eq_hd : inv.val = slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val := by
    rw [hinv_v, hunit_app]; unfold List.slice; rw [List.drop_zero, Nat.sub_zero, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have htail_eq_dat : tail.val = slotDataBytes bs s.reasm.data_max.val atIdx.val sl.zero.val := by
    rw [htail_v, hunit_app, hhz_v]; unfold List.slice
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [hhd_len]), List.nil_append, hhd_len, Nat.sub_self, List.drop_zero,
      show sl.head.val + sl.zero.val - sl.head.val = sl.zero.val by omega]
    unfold slotDataBytes List.slice
    rw [List.take_take]
    have hmin : min sl.zero.val (slotBase s.reasm.data_max.val atIdx.val + 128 +
        (if sl.total = reasm.UNKNOWN then sl.reach.val else sl.total.val) -
        (slotBase s.reasm.data_max.val atIdx.val + 128)) = sl.zero.val := by
      have h1 : sl.zero.val ≤ sl.reach.val := hswf.zeroBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc)
      split_ifs with hu
      · omega
      · rcases hswf.totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu' | ⟨hge, _⟩
        · exact absurd hu' hu
        · have hge' : sl.reach.val ≤ sl.total.val := hge; omega
    rw [hmin, show slotBase s.reasm.data_max.val atIdx.val + 128 + sl.zero.val - (slotBase s.reasm.data_max.val atIdx.val + 128) = sl.zero.val by omega]
  have hzh_len : z.header.length = sl.head.val := by
    have := congrArg List.length hzh_eq; rw [List.length_set, wire_length, hhd_len] at this; exact this.symm
  have hfrag_len : (wire sl.zero_quote.val).length = 8 := by rw [wire_length]; simp
  have hzq_sl : (Array.to_slice sl.zero_quote).val = sl.zero_quote.val :=
    (fun a : Std.Array U8 8#usize => by simp only [Array.to_slice, Slice.from_val]) sl.zero_quote
  have hzinv_cat : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := by
    rw [wire_append, wire_append, hinv_eq_hd, hzq_sl, htail_eq_dat, hinv_eq]
  have hinv_40 : 40 ≤ inv.length := by rw [hinv_l, ← hzh_len]; exact hzok.head40
  have hinv_v6_src_dst : v6Version (wire inv.val) = 6 ∧ v6Src (wire inv.val) = v6Src z.invoking ∧
      v6Dst (wire inv.val) = v6Dst z.invoking := by
    have hpre : z.invoking.take inv.length = wire inv.val := by
      rw [← hzinv_cat, List.append_assoc, wire_append, List.take_append_of_le_length (by rw [wire_length]),
        List.take_of_length_le (by rw [wire_length])]
    obtain ⟨hv, hs, hd, _, _⟩ := v6_fixed_header_prefix z.invoking inv.length hinv_40
      (by rw [← hzinv_cat, wire_length, List.length_append, List.length_append]; show inv.val.length ≤ inv.val.length + _ + _; omega)
    rw [hpre] at hv hs hd
    exact ⟨hv.trans hzok.invV6, hs, hd⟩
  obtain ⟨hdst_nl, hdst_nsc0⟩ := hzok.invDestination
  have hmono_ms : s.host.limit.last.val ≤ now.val := by rw [hnow_eq]; exact hinv.limitNow
  have hmono : s.host.limit.last.val / 100 ≤ now.val / 100 := Nat.div_le_div_right hmono_ms
  have htail_drop : wire tail.val = z.invoking.drop (z.header.length + 8) := by
    rw [← hzinv_cat, List.append_assoc, wire_append, wire_append,
      List.drop_append, List.drop_eq_nil_of_le (by rw [wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len]; omega),
      List.nil_append, wire_length, show inv.val.length = inv.length from rfl, hinv_l, hzh_len,
      show sl.head.val + 8 - sl.head.val = 8 by omega,
      List.drop_append, List.drop_eq_nil_of_le (by rw [hzq_sl, hfrag_len]),
      List.nil_append, hzq_sl, hfrag_len, Nat.sub_self, List.drop_zero]
  obtain ⟨ou, hou_ok, hou_eq⟩ := ok_of_spec (Ipv6Upper.ipv6_upper tail sl.next 0#usize (tail.length + 1) (by omega))
  have hqu_eq : quotedUpper (tail.length + 1) (wire tail.val) sl.next.val 0 =
      chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := by
    rw [hnext_eq, htail_drop]
    have h1 := quotedUpper_eq_chainUpperAt (z.invoking.drop (z.header.length + 8)) (tail.length + 1) z.nextHeader 0
      (by rw [← htail_drop, wire_length]; show tail.val.length < tail.length + 1; simp [Slice.length]) (Nat.zero_le _)
    simpa [List.drop_zero] using h1
  have hqu_eq' : quotedUpper (tail.length + 1) (List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) tail.val) sl.next.val (0#usize : Usize).val =
      chainUpperAt z.nextHeader 0 (z.invoking.drop (z.header.length + 8)) := hqu_eq
  rw [hqu_eq'] at hou_eq
  -- Helper when `v6.timed_out` leaves `s.host` unchanged (`owe = none` — ALWAYS valid for `expireReasm6`!):
  have hnone_done : ∀ (h' : _) (hrun : v6.timed_out mem s.host s.reasm atIdx now = ok h')
      (hcore' : HostSameCore s.host h') (hlast : h'.limit.last.val ≤ max s.host.limit.last.val now.val)
      (howes' : Owes mem h'.icmp q.owed) (hcnt' : h'.icmp.count = s.host.icmp.count) (hsz' : h'.icmp.size = s.host.icmp.size)
      (hlim' : LimitInv h'.limit q.errors6),
      ∃ h'_ owe, v6.timed_out mem s.host s.reasm atIdx now = ok h'_ ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
          { q.owe q.paths owe with
            reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
            errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h'_ }
          { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        HostSameCore s.host h'_ ∧ h'_.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
        (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
    intro h' hrun hcore' hlast howes' hcnt' hsz' hlim'
    have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
    have hinv' := ipInv_of_hostSameCore hinv h' hcore' rfl rfl rfl howes' hcnt' hsz'
      (by rw [hostSameCore_redirOf hcore']; exact hinv.owedOk) hlim' hlimNow'
    have hlen' : h'.icmp.len.val = s.host.icmp.len.val := by
      have h1 := howes'.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1; omega
    refine ⟨h', none, hrun, ⟨r, hmem, hk_v6, hexp, hunf, trivial, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn]⟩, by simpa [Whole.State.owe] using hinv', hcore', by omega, fun _ h => by cases h⟩
  -- Helper when `v6.timed_out` falls through to `v6.report` with `¬ carriesIcmp6ErrorOrRedirect`:
  let rep : v6.Report6 := { error := .V6TimeExceeded 1#u8, group := false }
  have hcall_report : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ →
      v6.timed_out mem s.host s.reasm atIdx now =
        v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep →
      ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
        Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
          { q.owe q.paths owe with
            reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
            errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        IpInv mem c e4 e6 g4 g6 { s with host := h' }
          { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
        HostSameCore s.host h' ∧ h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
        (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
    intro hncar hto_eq
    obtain ⟨h', owe, hrep_ok, hcore', hlast, howes', hcnt', hsz', hlim', hpost⟩ :=
      v6_report_spec_3 mem c e4 e6 g4 g6 s.host q now sl.cast hinv.memLaws hinv.cfgEq hinv.cfgOk hinv.addr6 hinv.defaults.2.2
        hinv.owed hinv.icmpSize.1 hinv.icmpCountHalf hinv.limit hmono inv (Array.to_slice sl.zero_quote) tail
        hinv_40 hinv_v6_src_dst.1 (by rw [hinv_v6_src_dst.2.2]; exact hdst_nl) rep (Or.inr (Or.inl ⟨1#u8, by decide, rfl⟩))
    rw [← hto_eq] at hrep_ok
    cases owe with
    | none =>
      exact hnone_done h' hrep_ok hcore' hlast (by simpa using howes') hcnt' hsz' (by simpa using hlim')
    | some f =>
      obtain ⟨hs_nz, hs_nl, hs_nm, hallow, hrl', hflen, hftos, hftc, hfdst_f, howed_f, hsrc_a,
        pk, x, hx_eq, henc, hmay, hexts, htail_pk, hi_enc⟩ := hpost
      rw [hinv_v6_src_dst.2.1] at hs_nz hs_nl hs_nm hfdst_f
      rw [hinv_v6_src_dst.2.2] at hallow hsrc_a
      dsimp only [rep] at hallow hx_eq
      obtain ⟨hdst_nm, huni_cast⟩ := hallow.resolve_right (by decide)
      have hlg_f : z.linkGroup = false := by rw [hlg_eq, huni_cast]; rfl
      have hnforb : ¬ Icmp6ErrorForbidden
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ false := by
        unfold Icmp6ErrorForbidden
        rintro (hcar | hsc0 | ⟨_, hm | hlg⟩ | hs0 | hsm | hany | ⟨_, hs1⟩)
        · exact hncar hcar
        · exact hdst_nsc0 hsc0
        · rw [hdst_nm] at hm; cases hm
        · rw [hlg_f] at hlg; cases hlg
        · exact hs_nz hs0
        · rw [hs_nm] at hsm; cases hsm
        · simp [hostOf, RfcFormIpReading.ipHostOf] at hany
        · exact hs_nl hs1
      have hcat_eq : wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val) = z.invoking := hzinv_cat
      have hquote : Icmp6Quote (40 - 40) (z.invoking.take (v6ErrorInspectLength z.invoking))
          ((wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232) := by
        unfold Icmp6Quote ipv6MinMtu; rw [hcat_eq, hzok.invInspect, List.take_of_length_le (le_refl _)]; exact ⟨by omega, rfl⟩
      have herr_for : Icmp6ErrorFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) z.invoking .reassemblyTimeout x :=
        ⟨hzok.invFragExt,
          (wire (inv.val ++ (Array.to_slice sl.zero_quote).val ++ tail.val)).take 1232, by rw [hx_eq]; rfl⟩
      have hresp : Icmp6ErrorResponse (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout f.bytes x := by
        refine ⟨hzok.inv40, hzok.invV6, by rw [hx_eq]; exact hnforb, (fun h => by cases h), herr_for,
          ⟨pk, 40, henc _ (fun _ => rfl), hmay, htail_pk, hi_enc, ?_⟩, hfdst_f, hsrc_a⟩
        rw [hx_eq]; exact hquote
      have hpast_le : ∀ t ∈ q.errors6.map (· / 100), t ≤ now.val / 100 := by
        intro t ht; simp only [List.mem_map] at ht; obtain ⟨x0, hx0, rfl⟩ := ht
        exact le_trans (hinv.limit.2.1 x0 hx0) hmono
      have hrep_for : Icmp6ReportFor (protocolConfig6 (hostOf c e4 e6 g4 g6)) (nodeAddresses (hostOf c e4 e6 g4 g6))
          ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩
          .reassemblyTimeout False ipChoices.burst ipChoices.perSecond (now.val / ipChoices.tickMs)
          (q.errors6.map (· / ipChoices.tickMs)) (some (f.bytes, x)) :=
        ⟨by decide, by decide, hpast_le, hinv.limit.2.2.1,
          by simpa [ipChoices, RfcFormIpReading.ipHostChoices, List.map_append] using hrl', hresp⟩
      have hlimNow' : h'.limit.last.val ≤ h'.now.val := by rw [hcore'.now_eq]; omega
      let q' : Whole.State := { q.owe q.paths (some f) with errors6 := q.errors6 ++ (Option.map (fun _ => now.val) (some f)).toList }
      have hinv' := ipInv_of_hostSameCore (q' := q') hinv h' hcore' rfl rfl rfl
        (by simpa [q', Whole.State.owe] using howes') hcnt' hsz'
        (fun g hg => by
          rw [hostSameCore_redirOf hcore']
          simp only [q', Whole.State.owe, Option.toList, List.mem_append, List.mem_singleton] at hg
          rcases hg with hg | rfl
          · exact hinv.owedOk g hg
          · exact howed_f) (by simpa [q'] using hlim') hlimNow'
      have hlen' : h'.icmp.len.val = s.host.icmp.len.val + 1 := by
        have h1 := howes'.2.2.2.2.2.1; have h2 := hinv.owed.2.2.2.2.2.1; simp at h1; omega
      exact ⟨h', some f, hrep_ok,
        ⟨r, hmem, hk_v6, hexp, hunf, ⟨z, some (f.bytes, x), f.bytes, x, hz, hr_nab, hrep_for, rfl, rfl, by rw [hftos, hftc]⟩, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, hhn]⟩,
        hinv', hcore', by omega, fun f' h => by cases h; exact hflen⟩
  have hto_eval : v6.timed_out mem s.host s.reasm atIdx now =
      match ou with
      | none => v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
      | some (pr_u, up_u) =>
        if pr_u = 58#u8 then
          if up_u < Slice.len tail then
            do let b_up ← Slice.index_usize tail up_u
               if (b_up < 128#u8) || (b_up = 137#u8) then ok s.host
               else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
          else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep
        else v6.report mem s.host now sl.cast (Array.make 3#usize [inv, Array.to_slice sl.zero_quote, tail]) rep := by
    unfold v6.timed_out
    simp only [core.slice.index.Slice.index]
    refine v6_step_bind hslot (v6_step_bind hunit (v6_step_bind hinv_ok (v6_step_bind hhz_ok (v6_step_bind htail_ok (v6_step_bind hou_ok ?_)))))
    cases ou with
    | none => simp [lift, bind_ok, rep]
    | some pr_up =>
      rcases pr_up with ⟨pr_u, up_u⟩; dsimp only
      by_cases h58 : pr_u = 58#u8
      · subst h58; rw [v6_if_t rfl]
        change (if up_u < Slice.len tail then do
            let i3 ← tail.index_usize up_u
            if (decide (i3 < 128#u8) || decide (i3 = 137#u8)) = true then ok s.host
            else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep
          else do let s_1 ← lift (Array.to_slice sl.zero_quote)
                  v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
        by_cases hlt_up : up_u < Slice.len tail
        · rw [v6_if_t hlt_up, v6_if_t hlt_up]; congr 1; funext b_up
          by_cases hb : ((b_up < 128#u8) || (b_up = 137#u8)) = true <;> simp [hb, lift, bind_ok, rep]
        · rw [v6_if_f hlt_up, v6_if_f hlt_up]; simp [lift, bind_ok, rep]
      · rw [v6_if_f h58]
        change (match pr_u with
          | UScalar.mk (58#8) => _
          | _ => do let s_1 ← lift (Array.to_slice sl.zero_quote)
                    v6.report mem s.host now sl.cast (Array.make 3#usize [inv, s_1, tail]) rep) = _
        split
        · exact absurd rfl h58
        · simp [lift, bind_ok, rep]
  cases ou with
  | none =>
    have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
      rintro ⟨off, hcu, _⟩; rw [hzok.invUpperShift, ← hou_eq] at hcu; simp at hcu
    exact hcall_report hncar hto_eval
  | some pr_up =>
    rcases pr_up with ⟨pr_u, up_u⟩; dsimp only at hto_eval
    by_cases h58 : pr_u = 58#u8
    · subst h58; rw [v6_if_t rfl] at hto_eval
      by_cases hlt_up : up_u < Slice.len tail
      · rw [v6_if_t hlt_up] at hto_eval
        have hlt_v : up_u.val < tail.length := hlt_up
        obtain ⟨b_up, hb_ok, hb_v⟩ := ok_of_spec (Slice.index_usize_spec tail up_u hlt_v)
        rw [hb_ok, bind_ok] at hto_eval
        have hb_byte : b_up.val = byteAt z.invoking (up_u.val + (z.header.length + 8)) := by
          have h1 : (wire tail.val)[up_u.val]? = some (UInt8.ofBitVec b_up.bv) := by
            unfold wire; rw [List.getElem?_map, List.getElem?_eq_getElem (by simpa [Slice.length] using hlt_v), ← hb_v]; rfl
          have h2 : byteAt (wire tail.val) up_u.val = b_up.val := by unfold byteAt; rw [h1]; rfl
          rw [← h2, htail_drop]; unfold byteAt; rw [List.getElem?_drop, Nat.add_comm]
        by_cases hcond_i : ((b_up < 128#u8) || (b_up = 137#u8)) = true
        · rw [v6_if_t hcond_i] at hto_eval
          exact hnone_done s.host hto_eval (hostSameCore_refl s.host) (le_max_left _ _) hinv.owed rfl rfl hinv.limit
        · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
            rintro ⟨off, hcu, _, _, hb_bad⟩
            rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
            obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
            dsimp only at hb_bad; rw [Nat.add_assoc, ← hb_byte] at hb_bad
            apply hcond_i; simp only [Bool.or_eq_true, decide_eq_true_eq]
            rcases hb_bad with h1 | h2
            · exact Or.inl (by show b_up.val < (128#u8 : U8).val; exact h1)
            · exact Or.inr (UScalar.eq_of_val_eq h2)
          rw [v6_if_f hcond_i] at hto_eval
          exact hcall_report hncar hto_eval
      · have hge_v : tail.length ≤ up_u.val := Nat.le_of_not_lt hlt_up
        have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
          rintro ⟨off, hcu, _, hlt_off, _⟩
          rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
          obtain ⟨_, hoff_eq⟩ := hcu; subst hoff_eq
          have hzinv_l : z.invoking.length = z.header.length + 8 + tail.length := by
            rw [← hzinv_cat, wire_length, List.length_append, List.length_append,
              show inv.val.length = inv.length from rfl, hinv_l, hzh_len, hzq_sl]
            have h8 : sl.zero_quote.val.length = 8 := by simp
            have htl : tail.val.length = tail.length := rfl
            omega
          dsimp only at hlt_off; omega
        rw [v6_if_f hlt_up] at hto_eval
        exact hcall_report hncar hto_eval
    · have hncar : ¬ carriesIcmp6ErrorOrRedirect ⟨z.invoking, z.linkGroup, (hostOf c e4 e6 g4 g6).anycast6 (source6 z.header), false⟩ := by
        rintro ⟨off, hcu, _, _, _⟩
        rw [hzok.invUpperShift, ← hou_eq] at hcu; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hcu
        exact h58 (UScalar.eq_of_val_eq hcu.1)
      rw [v6_if_f h58] at hto_eval
      exact hcall_report hncar hto_eval

#print axioms v6_timed_out_static_spec

theorem v6_timed_out_stored_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (storedCfg : HostConfig)
    (sameProtocol : protocolConfig6 storedCfg = protocolConfig6 (hostOf c e4 e6 g4 g6))
    (hinv6 : ReasmV6Inv storedCfg q.reasm)
    (atIdx : Usize) (now : U64)
    (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.first + timeout (hostOf c e4 e6 g4 g6) k ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z) :
    ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' }
        { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      HostSameCore s.host h' ∧
      h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
      (∀ f, owe = some f → f.bytes.length ≤ 1280) := by
  have keyV6 : ∃ source destination ident, k = .v6 source destination ident := by
    have keyed := hmatch.keyEq
    unfold keyOf at keyed
    rw [hv6_sl] at keyed
    exact ⟨_, _, _, keyed⟩
  apply v6_timed_out_static_spec mem c e4 e6 g4 g6 s q hinv atIdx now hnow_eq hat ss bs
    hss hbs hvl hgath hhead_pos hv6_sl k r hmem hmatch hexp hunf
  intro z zero
  have facts := ((hinv6 k r hmem keyV6).1 z zero).toV6ZeroStored
  exact sameProtocol ▸ facts

#print axioms v6_timed_out_stored_spec

theorem v6_timed_out_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (atIdx : Usize) (now : U64)
    (hnow_eq : now.val = s.host.now.val)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hhead_pos : 0 < (ss.val[atIdx.val]'hvl).head.val)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (hexp : r.first + timeout (hostOf c e4 e6 g4 g6) k ≤ now.val)
    (hunf : ¬ ∃ n z, Finished r n z) :
    ∃ h' owe, v6.timed_out mem s.host s.reasm atIdx now = ok h' ∧
      Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.expireReasm6 now.val k owe)
        { q.owe q.paths owe with
          reasm := q.reasm.filter (fun p => decide (p.1 ≠ k)),
          errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      IpInv mem c e4 e6 g4 g6 { s with host := h' }
        { q.owe q.paths owe with errors6 := q.errors6 ++ (owe.map (fun _ => now.val)).toList } ∧
      HostSameCore s.host h' ∧
      h'.icmp.len.val ≤ s.host.icmp.len.val + 1 ∧
      (∀ f, owe = some f → f.bytes.length ≤ 1280) :=
  v6_timed_out_stored_spec mem c e4 e6 g4 g6 s q hinv (hostOf c e4 e6 g4 g6) rfl hinv6
    atIdx now hnow_eq hat ss bs hss hbs hvl hgath hhead_pos hv6_sl k r hmem hmatch hexp hunf

#print axioms v6_timed_out_spec

/-! ## Bridging `ipv6.rejoin` to `rebuildEcn6` -/

private theorem overwrite_singleton_eq_set (l : Bytes) (pos : Nat) (b : UInt8) (h : pos < l.length) :
    overwrite l pos [b] = l.set pos b := by
  unfold overwrite
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    have hi : i < l.length := by simp at hi2; exact hi2
    rw [List.getElem_set]
    by_cases hlt : i < pos
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
      simp [show pos ≠ i by omega]
    · by_cases heq : i = pos
      · subst heq
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp [Nat.min_eq_left (le_of_lt h)]
      · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
        simp [Nat.min_eq_left (le_of_lt h), show pos ≠ i by omega]
        congr 1; omega

private theorem overwrite_nat2_eq_set45 (l : Bytes) (n : Nat) (h6 : 6 ≤ l.length) :
    overwrite l 4 (natBytes 2 n) = (l.set 4 (UInt8.ofNat (n / 256))).set 5 (UInt8.ofNat n) := by
  have hnb : natBytes 2 n = [UInt8.ofNat (n / 256), UInt8.ofNat n] := by
    unfold natBytes
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.map_cons, List.map_nil]
    congr 1
    · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
    · congr 1; apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simp
  unfold overwrite; rw [hnb]
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop]; omega
  · intro i hi1 hi2
    have hi : i < l.length := by simp at hi2; exact hi2
    rw [List.getElem_set, List.getElem_set]
    by_cases hlt4 : i < 4
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega), List.getElem_take]
      simp [show (5 : Nat) ≠ i by omega, show (4 : Nat) ≠ i by omega]
    · by_cases h4 : i = 4
      · subst h4
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp [show min 4 l.length = 4 by omega]
      · by_cases h5 : i = 5
        · subst h5
          rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
          simp [show min 4 l.length = 4 by omega]
        · rw [List.getElem_append_right (by simp; omega), List.getElem_drop]
          simp [show min 4 l.length = 4 by omega, show (5 : Nat) ≠ i by omega, show (4 : Nat) ≠ i by omega]
          congr 1; omega

/-- The actual rejoin writer changes header length and ECN fields while
preserving the stored endpoints. It needs no live address admission. -/
theorem ipv6_rejoin_eq_rebuildEcn6_static (unit : Slice U8) (field : Usize) (next ecn : U8)
    (hdrRaw body : Bytes) (z : FictionetSpec.Ip.Host.Zero)
    (hunit : wire unit.val = hdrRaw ++ body)
    (hzh : hdrRaw.set field.val (UInt8.ofNat next.val) = z.header)
    (hfield : field.val = z.nextHeaderField)
    (head40 : 40 ≤ z.header.length)
    (fieldPos : z.nextHeaderField = 6 ∨ (40 ≤ z.nextHeaderField ∧ z.nextHeaderField < z.header.length))
    (hecn : ecn.val < 4)
    (hfit : unit.length - 40 ≤ 65535) :
    ∃ unit1, fictionet_proto_ip.ipv6.rejoin unit field next ecn = ok (true, unit1) ∧
      unit1.length = unit.length ∧
      wire unit1.val = rebuildEcn6 z body ecn.val ∧
      source6 (wire unit1.val) = source6 z.header ∧
      destination6 (wire unit1.val) = destination6 z.header ∧
      v6PayloadLength (wire unit1.val) = unit1.length - 40 := by
  have hhdr_len : hdrRaw.length = z.header.length := by
    have := congrArg List.length hzh; rw [List.length_set] at this; exact this
  have hlen_u : unit.length = z.header.length + body.length := by
    have := congrArg List.length hunit; rw [wire_length, List.length_append, hhdr_len] at this; exact this
  have h40_u : 40 ≤ unit.length := by have := head40; omega
  have hfld_lt_h : field.val < hdrRaw.length := by
    rw [hhdr_len, hfield]; rcases fieldPos with h6 | ⟨_, hlt⟩
    · have := head40; omega
    · exact hlt
  have hfld_lt_u : field.val < unit.length := by omega
  obtain ⟨⟨rb, unit1⟩, hrej, hrb_iff, _, hrb_bytes⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit field next ecn)
  have hrb_t : rb = true := hrb_iff.mpr ⟨h40_u, hfit, hfld_lt_u⟩
  subst hrb_t
  have hbytes := hrb_bytes rfl
  dsimp only at hbytes
  have hov1 : overwrite (wire unit.val) field.val [UInt8.ofNat next.val] = z.header ++ body := by
    rw [overwrite_singleton_eq_set _ _ _ (by rw [wire_length]; exact hfld_lt_u), hunit,
      List.set_append_left field.val (UInt8.ofNat next.val) hfld_lt_h, hzh]
  have hov2 : overwrite (z.header ++ body) 4 (natBytes 2 (unit.length - 40)) = rebuild z body := by
    rw [overwrite_nat2_eq_set45 _ _ (by rw [List.length_append]; have := head40; omega)]
    unfold rebuild; simp [hlen_u]
  have hbase_eq : overwrite (overwrite (wire unit.val) field.val [UInt8.ofNat next.val]) 4 (natBytes 2 (unit.length - 40)) =
      rebuild z body := by rw [hov1, hov2]
  have hreb_len : (rebuild z body).length = unit.length := by unfold rebuild; simp [hlen_u]
  have hba1 : byteAt (rebuild z body) 1 = byteAt z.header 1 := by
    unfold rebuild byteAt
    rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
      List.getElem?_append_left (by have := head40; omega)]
  have hfull_eq : wire unit1.val = rebuildEcn6 z body ecn.val := by
    unfold wire; rw [hbytes]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl,
      hbase_eq, overwrite_singleton_eq_set _ _ _ (by omega), hba1, Nat.mod_eq_of_lt hecn]
    rfl
  have hlen1 : unit1.length = unit.length := by
    have := congrArg List.length hfull_eq; rw [wire_length] at this
    unfold rebuildEcn6 at this; rw [List.length_set, hreb_len] at this; exact this
  have hsrc_eq : source6 (wire unit1.val) = source6 z.header := by
    rw [hfull_eq]; unfold rebuildEcn6 rebuild source6 slice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_set]; have := head40; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [List.length_take, List.length_drop] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 8 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 8 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 8 + i by omega),
        List.getElem_append_left (show 8 + i < z.header.length by have := head40; omega)]
  have hdst_eq : destination6 (wire unit1.val) = destination6 z.header := by
    rw [hfull_eq]; unfold rebuildEcn6 rebuild destination6 slice
    apply List.ext_getElem
    · simp [List.length_take, List.length_drop, List.length_set]; have := head40; omega
    · intro i hi1 hi2
      have hi16 : i < 16 := by simp [List.length_take, List.length_drop] at hi2; omega
      simp only [List.getElem_take, List.getElem_drop,
        List.getElem_set_ne (show (1 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (5 : Nat) ≠ 24 + i by omega),
        List.getElem_set_ne (show (4 : Nat) ≠ 24 + i by omega),
        List.getElem_append_left (show 24 + i < z.header.length by have := head40; omega)]
  have hpl1 : v6PayloadLength (wire unit1.val) = unit1.length - 40 := by
    have hb4 : byteAt (wire unit1.val) 4 = (unit.length - 40) / 256 := by
      rw [hfull_eq]; unfold rebuildEcn6 rebuild byteAt
      rw [List.getElem?_set_ne (by decide : 1 ≠ 4), List.getElem?_set_ne (by decide : 5 ≠ 4),
        List.getElem?_set_self (by rw [List.length_append]; have := head40; omega)]
      simp [hlen_u]; omega
    have hb5 : byteAt (wire unit1.val) 5 = (unit.length - 40) % 256 := by
      rw [hfull_eq]; unfold rebuildEcn6 rebuild byteAt
      rw [List.getElem?_set_ne (by decide : 1 ≠ 5),
        List.getElem?_set_self (by rw [List.length_set, List.length_append]; have := head40; omega)]
      simp [hlen_u]
    have hbe : v6PayloadLength (wire unit1.val) = byteAt (wire unit1.val) 4 * 256 + byteAt (wire unit1.val) 5 := by
      unfold v6PayloadLength be16 beNat; rw [show List.range 2 = [0, 1] from rfl]; simp
    rw [hbe, hb4, hb5, hlen1, Nat.mul_comm]
    exact Nat.div_add_mod (unit.length - 40) 256
  exact ⟨unit1, hrej, hlen1, hfull_eq, hsrc_eq, hdst_eq, hpl1⟩

#print axioms ipv6_rejoin_eq_rebuildEcn6_static

theorem ipv6_rejoin_eq_rebuildEcn6 (cfg : HostConfig) (unit : Slice U8) (field : Usize) (next ecn : U8)
    (hdrRaw body : Bytes) (z : FictionetSpec.Ip.Host.Zero)
    (hunit : wire unit.val = hdrRaw ++ body)
    (hzh : hdrRaw.set field.val (UInt8.ofNat next.val) = z.header)
    (hfield : field.val = z.nextHeaderField)
    (hzok : V6ZeroOk cfg z)
    (hecn : ecn.val < 4)
    (hfit : unit.length - 40 ≤ 65535) :
    ∃ unit1, fictionet_proto_ip.ipv6.rejoin unit field next ecn = ok (true, unit1) ∧
      unit1.length = unit.length ∧
      wire unit1.val = rebuildEcn6 z body ecn.val ∧
      Addressed6 cfg (wire unit1.val) ∧
      v6PayloadLength (wire unit1.val) = unit1.length - 40 := by
  obtain ⟨unit1, run, length, bytes, source, destination, payload⟩ :=
    ipv6_rejoin_eq_rebuildEcn6_static unit field next ecn hdrRaw body z hunit hzh hfield
      hzok.head40 hzok.fieldPos hecn hfit
  refine ⟨unit1, run, length, bytes, ?_, payload⟩
  have admitted := hzok.headerAddr
  unfold Addressed6 at admitted ⊢
  rw [source, destination]
  exact admitted

#print axioms ipv6_rejoin_eq_rebuildEcn6

/-! ## `V6HeldData` and `v6_reassembled_spec` -/

/-- All invariants and RFC proof data carried when `v6.reassembled` returns
`Arrival.Held` — lets `IpLayerTop` discharge `HeldThen` in a few lines. -/
structure V6HeldStoredData {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (protocol : FictionetSpec.Ip.Ipv6Config := protocolConfig6 (hostOf c e4 e6 g4 g6)) where
  idx : Usize
  k : FictionetSpec.Ip.Host.Key
  r : FictionetSpec.Ip.Host.Reassembly
  n : Nat
  z : FictionetSpec.Ip.Host.Zero
  body : Bytes
  code : Nat
  cast : fictionet_interface_packets.LinkCast
  unit : Slice U8
  u : fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8))
  heldInv : ReasmHeldInv mem (hostOf c e4 e6 g4 g6) s.reasm
    (q.reasm.filter (fun e => decide (e.1 ≠ k))) idx k
  idxLt : idx.val < s.reasm.count.val
  holdingEq : s.reasm.holding = idx
  slotV6 : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss →
    ∃ (h : idx.val < ss.val.length), (ss.val[idx.val]'h).key.version = .V6 ∧ (ss.val[idx.val]'h).cast = cast
  unitOk : reasm.Reassembly.unit mem s.reasm idx = ok unit
  heldOk : v6.held cast unit = ok (some u)
  memQ : (k, r) ∈ q.reasm
  heldEq : q.held = some k
  kV6 : ∃ sv dv i, k = .v6 sv dv i
  notAbandoned : r.abandoned = false
  notTooLong : ¬ r.TooLong
  finished : Finished r n z
  reasmBody : Reassembles r.fragments n body
  reasmEcn : ReassemblyEcn r.fragments code
  fullEq : wire unit.val = rebuildEcn6 z body code
  linkEq : (cast != .Unicast) = z.linkGroup
  outcome :
    (∃ pr rec6,
      Recv6 (hostOf c e4 e6 g4 g6) (wire unit.val) (cast != .Unicast) (.transport pr rec6) ∧
      (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos) ∧
      ReadUp6 u (.upward (.transport pr rec6)) ∧
      (∀ pr' dg', u = .Upward (.Transport pr' dg') →
        wire dg'.packet.val = wire unit.val ∧ dg'.link = cast ∧ limit6 (wire unit.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit) ∨
    (∃ pos out pr x,
      Accepted6 (hostOf c e4 e6 g4 g6) (wire unit.val) 58 pos ∧
      RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit.val) out true ∧
      ReadUp6 u (.upward out) ∧
      (∀ (q : Whole.State) now st st' sent6 sent6Frag,
        (match x with
         | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
             mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
         | _ => st' = st) →
        Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit.val) pos
          (.toUpperLayer pr x) [] sent6Frag st' true) ∧
      V6Released c e4 e6 g4 g6 unit x ∧ Icmp6Reads (wire unit.val) pos x)
  hostInv : IpInv0 mem c e4 e6 g4 g6 s { q with reasm := q.reasm.filter (fun e => decide (e.1 ≠ k)), held := none }
  reasm6Stored : ReasmV6Stored protocol (q.reasm.filter (fun e => decide (e.1 ≠ k)))

/-- The existing live-profile result extends the same held data and stored
remainder, adding only its stronger live-admission certificate. -/
structure V6HeldData {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (storedCfg : HostConfig := hostOf c e4 e6 g4 g6)
    extends V6HeldStoredData mem c e4 e6 g4 g6 s q (protocolConfig6 storedCfg) where
  reasm6Inv : ReasmV6Inv storedCfg
    (q.reasm.filter (fun e => decide (e.1 ≠ toV6HeldStoredData.k)))

/-- The actual held datagram carries stored remainder facts unconditionally
and the old live remainder only under its original incoming guard. -/
def V6HeldCarried {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (live : Prop) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State) : Prop :=
  ∃ data : V6HeldStoredData mem c e4 e6 g4 g6 s q,
    live → ReasmV6Inv (hostOf c e4 e6 g4 g6) (q.reasm.filter (fun e => decide (e.1 ≠ data.k)))

theorem v6HeldCarried_live {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {c : Config} {e4 : List Cidr4} {e6 : List Cidr6} {g4 : List U32} {g6 : List U128}
    {live : Prop} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {q : Whole.State}
    (input : live) (held : V6HeldCarried mem c e4 e6 g4 g6 live s q) :
    Nonempty (V6HeldData mem c e4 e6 g4 g6 s q) := by
  obtain ⟨data, admitted⟩ := held
  exact ⟨{ toV6HeldStoredData := data, reasm6Inv := admitted input }⟩

/-- Current packet admission governs completion; retained entries need
only their stored packet facts and original slot semantics. -/
theorem v6_reassembled_static_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (storedProtocol : FictionetSpec.Ip.Ipv6Config) (hinv6 : ReasmV6Stored storedProtocol q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (current : Bytes) (admitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (currentKey : ∀ source destination ident, k = .v6 source destination ident →
      destination6 current = destination) :
    ∃ a s', v6.reassembled mem s now atIdx = ok (a, s') ∧
      HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 } ∧
      ((a = .Held ∧ Nonempty (V6HeldStoredData mem c e4 e6 g4 g6 s' { q with held := some k } storedProtocol)) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now.val) ∧
         IpInv mem c e4 e6 g4 g6 s' q' ∧
         ReasmV6Stored storedProtocol q'.reasm ∧
         q'.sent4 = q.sent4)) := by
  let sl := ss.val[atIdx.val]'hvl
  let qrRest := q.reasm.filter (fun e => decide (e.1 ≠ k))
  have hinv6_rest : ReasmV6Stored storedProtocol qrRest := reasmV6Stored_filter hinv6 _
  obtain ⟨hvl0, hslot⟩ := reasm_slot_spec mem s.reasm atIdx hinv.reasm.wf hat ss hss
  have hsl0 : ss.val[atIdx.val]'hvl0 = sl := rfl; rw [hsl0] at hslot
  have hnf_sl : ∀ ss0, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss0 →
      ∀ (h : atIdx.val < ss0.val.length), (ss0.val[atIdx.val]'h).phase ≠ .Free := by
    intro ss0 hss0 h0; rw [hss, Result.ok.injEq] at hss0; subst hss0
    change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc
  obtain ⟨hvl1, unit, backU, humut, hu_val, hu_len, hbackU⟩ :=
    reasm_unit_mut_spec mem s.reasm atIdx hinv.reasm.wf hat hnf_sl ss bs hss hbs
  have hsl1 : ss.val[atIdx.val]'hvl1 = sl := rfl
  have htot_sl : sl.total ≠ reasm.UNKNOWN := htot_ne
  rw [hsl1] at hu_val hu_len; simp only [htot_sl, ↓reduceIte] at hu_val hu_len
  have hk_v6 : ∃ sv dv i, k = .v6 sv dv i := by
    have hk := hmatch.keyEq; unfold keyOf at hk; rw [hv6_sl] at hk; exact ⟨_, _, _, hk⟩
  have hr_nab : r.abandoned = false := by
    rcases hmatch.phaseMatch with ⟨_, hab⟩ | ⟨hab, _⟩
    · exact hab
    · rw [hgath] at hab; cases hab
  obtain ⟨_, hreach_eq, _, _, _, hecn_fold, hecn_nmix, _, hzero_m⟩ := hmatch.gathering hgath
  obtain ⟨_, hhd128, hlg_eq, hv6_m⟩ := hzero_m z hfin.2.2
  rw [hv6_sl] at hv6_m
  obtain ⟨_, hnext_eq, hfield_eq, hzh_eq, _, hecn_first, _⟩ := hv6_m
  have hzok : V6ZeroStored storedProtocol z := (hinv6 k r hmem hk_v6).1 z hfin.2.2
  have currentHeader : Addressed6 (hostOf c e4 e6 g4 g6) z.header := by
    obtain ⟨source, destination, ident, keyed⟩ := hk_v6
    have storedKey := (hinv6 k r hmem ⟨source, destination, ident, keyed⟩).2.2 z hfin.2.2
      source destination ident keyed
    exact addressed6_of_source_and_current_destination c e4 e6 g4 g6 hinv.cfgOk z.header current
      hzok.head40 hzok.headerSource admitted (storedKey.trans (currentKey source destination ident keyed).symm)
  have hlg_cast : (sl.cast != .Unicast) = z.linkGroup := by
    rw [hlg_eq]; cases sl.cast <;> simp [linkOf, bne]
  have hwf_s := hinv.reasm.wf
  obtain ⟨ss0, bs0, hss0, hbs0, hcnt_le, hblen, hswfs, hheld_iff, huniq⟩ := hwf_s.memSlices
  rw [hss, Result.ok.injEq] at hss0; subst hss0
  rw [hbs, Result.ok.injEq] at hbs0; subst hbs0
  have hhold_ne : s.reasm.holding.val ≠ atIdx.val := by
    intro heq; have hh := (hheld_iff atIdx.val hat).mpr heq.symm
    change sl.phase = .Held at hh; rw [hgath] at hh; cases hh
  obtain ⟨_, hact_qr, hqr_act⟩ := hinv.reasm.matchSlices ss bs hss hbs
  have hpw_rest : qrRest.Pairwise (fun a b => a.1 ≠ b.1) := pairwise_filter hinv.reasm.pairwise k
  have hnot_in_rest : ∀ q0, (k, q0) ∉ qrRest := by
    intro q0 hm; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm; exact hm.2 rfl
  have hfree_after : ∀ (u' : Slice U8), u'.length = unit.length →
      ∃ r1, reasm.Reassembly.free mem (backU u') atIdx = ok r1 ∧
        ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest ∧ r1.count = s.reasm.count ∧
          r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding := by
    intro u' hu'l
    obtain ⟨hwf', hslots', hcnt', hdm', hhold', _, _, bs', hbs', hbs'l, _, hother'⟩ := hbackU u' hu'l
    obtain ⟨ss', bs'0, hss', hbs'0, hcnt'le, hblen', hswfs', hheld', huniq'⟩ := hwf'.memSlices
    rw [hslots', hss, Result.ok.injEq] at hss'; subst hss'
    rw [hbs', Result.ok.injEq] at hbs'0; subst hbs'0
    have hslices : ∃ (ss1 : Slice reasm.Slot) (bs1 : Slice U8),
        mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref (backU u').slots = ok ss1 ∧
        mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref (backU u').memory = ok bs1 ∧
        ∃ (hcnt1 : (backU u').count.val ≤ ss1.length),
          (backU u').count.val * slotBytesNat (backU u').data_max.val ≤ bs1.length ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val),
            SlotWf (backU u').data_max.val bs1 i (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega))) ∧
          (∀ (i : Nat) (hi : i < (backU u').count.val), i ≠ atIdx.val →
            ((ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase = .Held ↔ i = (backU u').holding.val)) ∧
          (∀ (i j : Nat) (hi : i < (backU u').count.val) (hj : j < (backU u').count.val),
            i ≠ j →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).phase.isActive = true →
            (ss1.val[i]'(by simp only [Slice.length] at hcnt1; omega)).key ≠
              (ss1.val[j]'(by simp only [Slice.length] at hcnt1; omega)).key) ∧
          (∀ (i : Nat), i < (backU u').count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < (backU u').count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) (backU u').data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
      refine ⟨ss, bs', by rw [hslots']; exact hss, hbs', hcnt'le, hblen', hswfs', fun i hi _ => hheld' i hi, huniq', ?_, ?_⟩
      · intro i hi hilen hne hact; rw [hcnt'] at hi
        obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
        have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
          intro heq
          exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
            (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
        refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
      · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
        obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
        have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
        refine ⟨i, by rw [hcnt']; exact hi, hilen, hne, hact, ?_⟩
        rw [hdm']
        have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
          simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
        exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs'l (hother' i hne) hmt0
    obtain ⟨r1, hfree, hrinv1, hc1, hd1, hh1⟩ :=
      reasm_free_other_spec mem (hostOf c e4 e6 g4 g6) (backU u') qrRest atIdx hwf'.laws
        hwf'.dataMaxBound hwf'.dataMaxAligned hwf'.holdingBound (by rw [hcnt']; exact hat)
        (by rw [hhold']; exact hhold_ne) hpw_rest hslices
    exact ⟨r1, hfree, hrinv1, hc1.trans hcnt', hd1.trans hdm', hh1.trans hhold'⟩
  have hinv_drop0 : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest → r1.count = s.reasm.count →
      r1.data_max = s.reasm.data_max →
      IpInv0 mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 hc1 hd1 =>
    { memLaws := hinv.memLaws, cfgEq := hinv.cfgEq, cfgOk := hinv.cfgOk, pmax := hinv.pmax,
      addr4 := hinv.addr4, addr6 := hinv.addr6, groups4 := hinv.groups4, groups6 := hinv.groups6,
      last4 := hinv.last4, last4Redir := hinv.last4Redir, last6 := hinv.last6,
      reasm := hr1, reasmV4Ok := fun k0 r0 hm0 hv40 => hinv.reasmV4Ok k0 r0 (List.mem_filter.mp hm0).1 hv40,
      owed := hinv.owed, icmpCountHalf := hinv.icmpCountHalf, icmpSize := hinv.icmpSize,
      owedOk := hinv.owedOk, limit := hinv.limit, limit4 := hinv.limit4, limitNow := hinv.limitNow,
      paths := hinv.paths, sent4Atomic := hinv.sent4Atomic, heldNone := hinv.heldNone, defaults := hinv.defaults,
      frozen := hinv.frozen_of rfl rfl hc1 rfl hd1,
      sound := fun k0 r0 hm0 => hinv.sound k0 r0 (List.mem_filter.mp hm0).1,
      v4Live := fun s0 d0 p0 i0 r0 hm0 => hinv.v4Live s0 d0 p0 i0 r0 (List.mem_filter.mp hm0).1,
      pmtu := hinv.pmtu, pmtu4 := hinv.pmtu4, acquiring4 := hinv.acquiring4 }
  have hinv_drop : ∀ (r1 : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe),
      ReasmInv mem (hostOf c e4 e6 g4 g6) r1 qrRest ∧ r1.count = s.reasm.count ∧
        r1.data_max = s.reasm.data_max ∧ r1.holding = s.reasm.holding →
      IpInv mem c e4 e6 g4 g6 { s with reasm := r1 } { q with reasm := qrRest } := fun r1 hr1 =>
    { hinv_drop0 r1 hr1.1 hr1.2.1 hr1.2.2.1 with
      holdNone := by show r1.holding = r1.count; rw [hr1.2.2.2, hr1.2.1]; exact hinv.holdNone }
  let hdrRaw := wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val sl.head.val)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = hdrRaw ++ body := by
    have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
      have htot_le : sl.total.val ≤ s.reasm.data_max.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨_, hle⟩
        · exact absurd hu htot_ne
        · exact hle
      have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
        Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
      have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simpa [Slice.length] using (show _ ≤ bs.length by omega)
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val (by omega) hlen_bs, wire_append]
  have hhdr_len : hdrRaw.length = z.header.length := by
    have := congrArg List.length hzh_eq; rw [List.length_set] at this; exact this
  have hzh_len : z.header.length = sl.head.val := by
    have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length :=
      Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
    have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; have := hwf_s.dataMaxAligned; omega
    have hhl_r : hdrRaw.length = sl.head.val := by
      have h128 : sl.head.val ≤ 128 := hhd128
      unfold hdrRaw slotHeadBytes; rw [wire_length, List.slice_length]
      unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
      simp only [Slice.length] at hsb; omega
    omega
  have h40_u : 40 ≤ unit.length := by have := hzok.head40; omega
  obtain ⟨ecn0, hecn0_ok, hecn0_v, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read unit (by omega))
  have hecn0_eq : ecn0.val = byteAt z.header 1 / 16 % 4 := by
    rw [hecn0_v]; unfold ecnField
    have hb1 : byteAt (wire unit.val) 1 = byteAt z.header 1 := by
      rw [hunit_app, ← hzh_eq]; unfold byteAt
      rw [List.getElem?_append_left (by have := hzok.head40; omega),
        List.getElem?_set_ne (by rw [hfield_eq]; rcases hzok.fieldPos with h6 | ⟨h40f, _⟩ <;> omega)]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl, hb1]; rfl
  have hecn0_in : ecn0.val % 4 ∈ r.fragments.map Fragment.ecn := by
    rw [hecn0_eq, Nat.mod_mod]; exact hecn_first
  have hnomix_in : ¬ (0 ∈ r.fragments.map Fragment.ecn ∧ 3 ∈ r.fragments.map Fragment.ecn) := by
    intro ⟨h0, h3⟩
    have hbit0 : (sl.ecn.val).testBit 0 = true := by rw [hecn_fold, testBit_fold]; simp [h0]
    have hbit3 : (sl.ecn.val).testBit 3 = true := by rw [hecn_fold, testBit_fold]; simp [h3]
    have h9 : sl.ecn.val &&& 9 = 9 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.testBit_and]
      match j with
      | 0 => simp [hbit0]
      | 1 => simp [show (9 : Nat).testBit 1 = false by decide]
      | 2 => simp [show (9 : Nat).testBit 2 = false by decide]
      | 3 => simp [hbit3]
      | j + 4 =>
        have hlt : 9 < 2 ^ (j + 4) := by have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (show 4 ≤ j + 4 by omega); omega
        have h9j : (9 : Nat).testBit (j + 4) = false := by rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt hlt]; rfl
        simp [h9j]
    exact hecn_nmix h9
  obtain ⟨code, hcode_ok, hcode_rfc⟩ := ecn_rfc (r.fragments.map Fragment.ecn) sl.ecn ecn0 hecn_fold hecn0_in hnomix_in
  by_cases hfit65 : unit.length - 40 ≤ 65535
  · obtain ⟨unit1, hrej_ok, hlen1, hfull_eq, sourceEq, destinationEq, hpl1⟩ :=
      ipv6_rejoin_eq_rebuildEcn6_static unit sl.field sl.next code hdrRaw body z hunit_app hzh_eq hfield_eq
        hzok.head40 hzok.fieldPos hcode_rfc.1 hfit65
    have haddr1 : Addressed6 (hostOf c e4 e6 g4 g6) (wire unit1.val) := by
      unfold Addressed6 at currentHeader ⊢
      rw [sourceEq, destinationEq]
      exact currentHeader
    have hnot_tl : ¬ r.TooLong := by
      rintro ⟨z', hz', hgt⟩
      rw [hfin.2.2, Option.some.injEq] at hz'; subst hz'
      have hreach_le : sl.reach.val ≤ sl.total.val := by
        rcases (hswfs atIdx.val hat).totalBound (by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc) with hu | ⟨hge, _⟩
        · exact absurd hu htot_ne
        · exact hge
      have hreach_eq' : sl.reach.val = r.reach := hreach_eq
      have : unit.length = sl.head.val + sl.total.val := hu_len
      have := hzok.head40
      omega
    let r_mut := backU unit1
    obtain ⟨hwf_m, hslots_m, hcnt_m, hdm_m, hhold_m, _, hunit_m, bs_m, hbs_m, hbs_ml, _, hother_m⟩ := hbackU unit1 hlen1
    obtain ⟨ou, hheld_op, hheld_post⟩ := v6_held_spec c e4 e6 g4 g6 hinv.cfgOk sl.cast unit1 haddr1
    have hprefix : v6.reassembled mem s now atIdx =
        (if core.option.Option.is_some ou then do
           let r1 ← reasm.Reassembly.hold mem r_mut atIdx
           ok (fictionet_core.layer.Arrival.Held, { s with reasm := r1 })
         else do
           let r1 ← fictionet_proto_ip.ipv6.decode fictionet_proto_ip.ipv6.Receiver.Insts.Fictionet_proto_ipIpv6Recognizes unit1
           let h ← match r1 with
             | .Ok h1 =>
               match h1.tail with
               | .Upper i1 icmp_at =>
                 match i1 with
                 | UScalar.mk (58#8) => v6.echo_whole mem s.host now h1 icmp_at unit1
                 | _ => ok s.host
               | .Ipsec _ _ => ok s.host
               | .NoNext _ => ok s.host
               | .Fragment _ => ok s.host
             | .Err refusal => do
               let o1 ← v6.problem_of refusal
               match o1 with
               | none => ok s.host
               | some problem => v6.parameter mem s.host now sl.cast unit1 problem
           let r2 ← reasm.Reassembly.free mem r_mut atIdx
           ok (fictionet_core.layer.Arrival.Done, { host := h, reasm := r2 })) := by
      unfold v6.reassembled
      refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
      change (if true = true then _ else _) = _; simp only [↓reduceIte]
      exact v6_step_bind hunit_m (v6_step_bind hheld_op rfl)
    cases ou with
    | some u =>
      have hother_hold : ∀ ss1 bs1,
          mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r_mut.slots = ok ss1 →
          mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r_mut.memory = ok bs1 →
          (∀ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).phase ≠ .Free ∧ keyOf (ss1.val[atIdx.val]'h).key = k) ∧
          (∀ (i : Nat), i < r_mut.count.val → ∀ (hilen : i < ss1.val.length), i ≠ atIdx.val →
            (ss1.val[i]'hilen).phase.isActive = true →
              ∃ q0, (keyOf (ss1.val[i]'hilen).key, q0) ∈ qrRest ∧
                SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen)
                  (keyOf (ss1.val[i]'hilen).key) q0) ∧
          (∀ k0 q0, (k0, q0) ∈ qrRest →
            ∃ (i : Nat), i < r_mut.count.val ∧ ∃ (hilen : i < ss1.val.length), i ≠ atIdx.val ∧
              (ss1.val[i]'hilen).phase.isActive = true ∧
              SlotMatches (hostOf c e4 e6 g4 g6) r_mut.data_max.val bs1 i (ss1.val[i]'hilen) k0 q0) := by
        intro ss1 bs1 hss1 hbs1
        rw [hslots_m, hss, Result.ok.injEq] at hss1; subst hss1
        rw [hbs_m, Result.ok.injEq] at hbs1; subst hbs1
        refine ⟨fun h => ⟨(by change sl.phase ≠ .Free; rw [hgath]; intro hc; cases hc), hmatch.keyEq.symm⟩, ?_, ?_⟩
        · intro i hi hilen hne hact; rw [hcnt_m] at hi
          obtain ⟨q0, hm0, hmt0⟩ := hact_qr i hi hilen hact
          have hkne : keyOf (ss.val[i]'hilen).key ≠ k := by
            intro heq
            exact huniq i atIdx.val hi hat hne hact (by change sl.phase.isActive = true; rw [hgath]; rfl)
              (keyOf_inj hmt0.keyCanon hmatch.keyCanon (heq.trans hmatch.keyEq))
          refine ⟨q0, List.mem_filter.mpr ⟨hm0, decide_eq_true hkne⟩, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
        · intro k0 q0 hm0; simp only [qrRest, List.mem_filter, decide_eq_true_eq] at hm0
          obtain ⟨i, hi, hilen, hact, hmt0⟩ := hqr_act k0 q0 hm0.1
          have hne : i ≠ atIdx.val := fun heq => hm0.2 (by subst heq; exact hmt0.keyEq.trans hmatch.keyEq.symm)
          refine ⟨i, by rw [hcnt_m]; exact hi, hilen, hne, hact, ?_⟩
          rw [hdm_m]
          have hblen_i : slotBase s.reasm.data_max.val (i + 1) ≤ bs.val.length := by
            simp only [Slice.length] at hblen; exact Nat.le_trans (Nat.mul_le_mul_right _ hi) hblen
          exact slotMatches_of_mem_eq hwf_s.dataMaxAligned hblen_i hbs_ml (hother_m i hne) hmt0
      obtain ⟨r1, hhold_op, hheldInv1, hcnt1, hdm1, hheld_eq, hkc1⟩ :=
        reasm_hold_other_spec mem (hostOf c e4 e6 g4 g6) r_mut qrRest atIdx k hwf_m
          (by rw [hcnt_m]; exact hat) (by rw [hhold_m]; exact hhold_ne) hnot_in_rest hpw_rest hother_hold
      have hrun : v6.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
        rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte, hhold_op, bind_ok]
      have hunit1_r1 : reasm.Reassembly.unit mem r1 atIdx = ok unit1 := by
        have := hheld_eq.trans hunit_m
        have hhi_eq : r1.holding = atIdx := hheldInv1.holdingEq
        have hge1 : ¬ (atIdx ≥ r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
        unfold reasm.Reassembly.held at this; simp only [hhi_eq, hge1, ↓reduceIte] at this; exact this
      have hslot_v6 : ∀ ss1, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r1.slots = ok ss1 →
          ∃ (h : atIdx.val < ss1.val.length), (ss1.val[atIdx.val]'h).key.version = .V6 ∧
            (ss1.val[atIdx.val]'h).cast = sl.cast := by
        intro ss1 hss1
        obtain ⟨ss1', _, hss1', _, hcnt1_le, _⟩ := hheldInv1.wf.memSlices
        rw [hss1, Result.ok.injEq] at hss1'; subst hss1'
        have hvl_r1 : atIdx.val < ss1.val.length := by simp only [Slice.length] at hcnt1_le; rw [hcnt1, hcnt_m] at hcnt1_le; omega
        obtain ⟨hk_eq, hc_eq⟩ := hkc1 ss ss1 (by rw [hslots_m]; exact hss) hss1 hvl hvl_r1
        exact ⟨hvl_r1, by rw [hk_eq]; exact hv6_sl, hc_eq⟩
      have hheld_post' :
          (∃ pr rec6,
            Recv6 (hostOf c e4 e6 g4 g6) (wire unit1.val) (sl.cast != .Unicast) (.transport pr rec6) ∧
            (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos) ∧
            ReadUp6 u (.upward (.transport pr rec6)) ∧
            (∀ pr' dg', u = .Upward (.Transport pr' dg') →
              wire dg'.packet.val = wire unit1.val ∧ dg'.link = sl.cast ∧ limit6 (wire unit1.val) ≤ U32.max) ∧
          V6ReleasedKeeps unit1) ∨
          (∃ pos out pr x,
            Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos ∧
            RecvIcmp6 (hostOf c e4 e6 g4 g6) (wire unit1.val) out true ∧
            ReadUp6 u (.upward out) ∧
            (∀ (q : Whole.State) now st st' sent6 sent6Frag,
              (match x with
               | .packetTooBig mtu' q0 => TooBigReceived6 (q.cfg6 (hostOf c e4 e6 g4 g6)) st now (Whole.key6 q0)
                   mtu'.toNat (decide ((source6 q0, destination6 q0) ∈ sent6)) st'
               | _ => st' = st) →
              Answer6 (q.cfg6 (hostOf c e4 e6 g4 g6)) ipChoices now st sent6 sent6Frag (wire unit1.val) pos
                (.toUpperLayer pr x) [] sent6Frag st' true) ∧
            V6Released c e4 e6 g4 g6 unit1 x ∧ Icmp6Reads (wire unit1.val) pos x) := by
        rcases hheld_post with ⟨pr, rec6, hrv, hn58, hru, htr_u, hkeep_r⟩ | hright
        · refine Or.inl ⟨pr, rec6, hrv, hn58, hru, fun pr' dg' heq => ?_, hkeep_r⟩
          obtain ⟨hpw, hlk, hlim32⟩ := htr_u pr' dg' heq
          have hlim_eq_len : limit6 (wire unit1.val) = (wire unit1.val).length := by
            have h40_u : 40 ≤ (wire unit1.val).length := by
              rw [wire_length]; show 40 ≤ unit1.length; rw [hlen1]
              have := congrArg List.length hunit_app
              rw [wire_length, List.length_append] at this
              have hzh_l : hdrRaw.length = z.header.length := by
                have := congrArg List.length hzh_eq; rw [List.length_set] at this; exact this
              have := hzok.head40; show 40 ≤ unit.val.length; omega
            have hpl_u : v6PayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
              rw [hpl1, wire_length]
            have hpl_pos_or_0 : v6PacketPayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
              unfold v6PacketPayloadLength
              by_cases h0 : v6PayloadLength (wire unit1.val) = 0
              · rw [v6_if_t h0]
                have hlen40 : (wire unit1.val).length = 40 := by omega
                have hj_none : v6ValidJumboField (wire unit1.val) = none := by
                  unfold v6ValidJumboField v6JumboField
                  rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
                rw [hj_none]; simp [hlen40]
              · rw [v6_if_f h0, hpl_u]
            unfold limit6 payloadLength6; rw [hpl_pos_or_0]; omega
          exact ⟨by rw [hpw, hlim_eq_len, List.take_length], hlk, hlim32⟩
        · exact Or.inr hright
      refine ⟨.Held, { s with reasm := r1 }, hrun, hostSameCore_refl s.host, Or.inl ⟨rfl, ⟨?_⟩⟩⟩
      exact
        { idx := atIdx, k := k, r := r, n := sl.total.val, z := z, body := body, code := code.val,
          cast := sl.cast, unit := unit1, u := u,
          heldInv := hheldInv1, idxLt := by rw [hcnt1, hcnt_m]; exact hat,
          holdingEq := hheldInv1.holdingEq, slotV6 := hslot_v6, unitOk := hunit1_r1, heldOk := hheld_op,
          memQ := hmem, heldEq := rfl, kV6 := hk_v6, notAbandoned := hr_nab, notTooLong := hnot_tl,
          finished := hfin, reasmBody := hreasm, reasmEcn := hcode_rfc, fullEq := hfull_eq,
          linkEq := hlg_cast, outcome := hheld_post',
          hostInv := by
            have hq0 : ({ q with reasm := qrRest, held := none } : Whole.State) = { q with reasm := qrRest } := by
              have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [hhn]
            rw [hq0]; exact hinv_drop0 r1 hheldInv1.toReasmInv (hcnt1.trans hcnt_m) (hdm1.trans hdm_m),
          reasm6Stored := hinv6_rest }
    | none =>
      obtain ⟨r2, hfree, hr2⟩ := hfree_after unit1 hlen1
      have hlim_u1_le32 : limit6 (wire unit1.val) ≤ U32.max := by
        have h40_u1 : 40 ≤ (wire unit1.val).length := by rw [wire_length]; show 40 ≤ unit1.length; omega
        have hpl_u1 : v6PayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by rw [hpl1, wire_length]
        have hpl_pkt : v6PacketPayloadLength (wire unit1.val) = (wire unit1.val).length - 40 := by
          unfold v6PacketPayloadLength
          by_cases h0 : v6PayloadLength (wire unit1.val) = 0
          · rw [v6_if_t h0]
            have hlen40 : (wire unit1.val).length = 40 := by omega
            have hj_none : v6ValidJumboField (wire unit1.val) = none := by
              unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
            rw [hj_none]; simp [hlen40]
          · rw [v6_if_f h0, hpl_u1]
        have hlim_eq : limit6 (wire unit1.val) = unit1.length := by
          have hu1l : unit1.val.length = unit1.length := rfl
          unfold limit6 payloadLength6; rw [hpl_pkt, wire_length, hu1l]; omega
        have h32 : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
        omega
      obtain ⟨hrecv6_none, hicmp6_none⟩ := hheld_post hlim_u1_le32
      have hcomp6_none :
          (¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos) →
          v6.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r2 }) →
          ∃ a s', v6.reassembled mem s now atIdx = ok (a, s') ∧ HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 } ∧
            ((a = .Held ∧ Nonempty (V6HeldStoredData mem c e4 e6 g4 g6 s' { q with held := some k } storedProtocol)) ∨
             (a = .Done ∧ ∃ ev q', Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
               (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
               ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
                (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now.val) ∧
               IpInv mem c e4 e6 g4 g6 s' q' ∧ ReasmV6Stored storedProtocol q'.reasm ∧ q'.sent4 = q.sent4)) := by
        intro hno58 hrun
        have hstep_c6 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
            (.completeReasm6 k (wire unit1.val) (sl.cast != .Unicast) .none) { q with reasm := qrRest } :=
          ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
            hfull_eq, hlg_cast, hrecv6_none, hno58, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
        exact ⟨.Done, { host := s.host, reasm := r2 }, hrun, hostSameCore_refl s.host,
          Or.inr ⟨rfl, _, { q with reasm := qrRest }, IpLayerRuns.step_completeReasm6_held hinv.heldNone hstep_c6,
            rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r2 hr2, hinv6_rest, rfl⟩⟩
      obtain ⟨dec, hdec_ok, hdec_spec⟩ := ok_of_spec (Ipv6Walk.ipv6_packet_decode unit1)
      cases dec with
      | Ok h1 =>
        obtain ⟨m1, hmean1, hmtail1, hend1_eq, hsrc1_eq, hdst1_eq⟩ := hdec_spec
        have hcond1 : (wire unit1.val).length ≥ 40 ∧ (wire unit1.val).length ≥ 40 + v6PacketPayloadLength (wire unit1.val) ∧
            v6Version (wire unit1.val) = 6 := by
          unfold ipv6Meaning at hmean1
          by_contra hc
          have hneg : ¬ ((List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6) := hc
          rw [v6_if_f hneg] at hmean1; cases hmean1
        have hno_mj1 : ¬ (v6PayloadLength (wire unit1.val) = 0 ∧ v6NextHeader (wire unit1.val) = nhHopByHop ∧
            v6ValidJumboField (wire unit1.val) = none) := by
          intro hmj
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6 := hcond1
          have hmj' : v6PayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 0 ∧
              v6NextHeader (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = nhHopByHop ∧
              v6ValidJumboField (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = none := hmj
          unfold ipv6Meaning ipv6Walk at hmean1; rw [v6_if_t hcond', v6_if_t hmj'] at hmean1
          by_cases h48 : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
              48 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 41
          · rw [v6_if_t h48] at hmean1; dsimp only at hmean1
            cases hws : (walkOptions { recognizesOption := fun _ => false, recognizesUpper := fun _ => true, upperHeaderLen := fun _ => 0 }
                true 40 0 42 (slice (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 42
                (6 + 8 * byteAt (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) 41))).stop <;>
              (rw [hws] at hmean1; cases hmean1)
          · rw [v6_if_f h48] at hmean1; cases hmean1
        have hcw1_eq : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok m1.tail := by
          unfold ipv6Meaning at hmean1
          have hcond' : (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥ 40 ∧
              (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val).length ≥
                40 + v6PacketPayloadLength (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) ∧
              v6Version (List.map (fun x : U8 => UInt8.ofBitVec x.bv) unit1.val) = 6 := hcond1
          rw [v6_if_t hcond'] at hmean1
          cases hw : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with
          | error _ =>
            change (match (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m1 at hmean1
            rw [hw] at hmean1; cases hmean1
          | ok t =>
            change (match (ipv6Walk Ipv6Walk.C (wire unit1.val)).result with | Except.ok _ => _ | Except.error _ => none) = some m1 at hmean1
            rw [hw] at hmean1; simp only [Option.some.injEq] at hmean1; rw [← hmean1]
        have hto_wf1 := walkChain_to_walkFrom c e4 e6 g4 g6 (wire unit1.val) hcond1.1 hcond1.2.1 hno_mj1
        cases htl1 : h1.tail with
        | Ipsec pr_i at_i =>
          have hcw_i : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.ipsec pr_i.val at_i.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          obtain ⟨h5051, hwk⟩ := hto_wf1.2.1 pr_i.val at_i.val hcw_i
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; injection hw with hp _; rcases h5051 with h5051 | h5051 <;> omega) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | NoNext at_n =>
          have hcw_n : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.noNext at_n.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          have hwk := hto_wf1.2.2.1 at_n.val hcw_n
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | Fragment at_f =>
          have hcw_f : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.fragmentData (at_f.val + 8)) := by
            rw [hcw1_eq, hmtail1, htl1]
          obtain ⟨_, _, hwk⟩ := hto_wf1.2.2.2.1 (at_f.val + 8) hcw_f
          exact hcomp6_none (by rintro ⟨_, ha⟩; have hw := ha.2.2; rw [hwk] at hw; cases hw) (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, htl1, r_mut, hfree])
        | Upper pr1 at1 =>
          have hcw1 : (ipv6Walk Ipv6Walk.C (wire unit1.val)).result = .ok (.upper pr1.val at1.val) := by
            rw [hcw1_eq, hmtail1, htl1]
          have hwf1 := hto_wf1.1 pr1.val at1.val hcw1
          by_cases h58 : pr1 = 58#u8
          · subst h58
            have hacc1 : Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 at1.val := ⟨⟨hcond1.1, hcond1.2.2, hcond1.2.1⟩, haddr1, hwf1⟩
            have hcu1 := chainUpperAt_of_walkChain_upper (v6PacketPayloadLength (wire unit1.val))
              (v6PayloadLength (wire unit1.val)) (v6Payload (wire unit1.val)) (v6NextHeader (wire unit1.val)) 6 40 true
              58 at1.val (by unfold ipv6Walk at hcw1; rw [v6_if_f hno_mj1] at hcw1; exact hcw1)
            have h40_at1 : 40 ≤ at1.val := (chainUpperAt_bounds _ _ _ _ _ hcu1).1
            have hend1_le : h1.end.val ≤ unit1.length := by rw [hend1_eq]; simpa [wire, wire_length] using hcond1.2.1
            have hle1 : at1.val ≤ h1.end.val := by
              have hbd := (chainUpperAt_bounds _ _ _ _ _ hcu1).2
              have hwl : (wire unit1.val).length = unit1.val.length := wire_length unit1.val
              have hpl_l : (v6Payload (wire unit1.val)).length = v6PacketPayloadLength (wire unit1.val) := by
                unfold v6Payload slice; simp [List.length_take, List.length_drop]; omega
              have hu1l : unit1.val.length = unit1.length := rfl
              rw [hend1_eq]; show at1.val ≤ 40 + v6PacketPayloadLength (wire unit1.val); omega
            have hend1_32 : h1.end.val ≤ U32.max := by
              have : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
              omega
            obtain ⟨h', paths', hew_ok, hcore', _, hres_ew⟩ :=
              v6_echo_whole_spec mem c e4 e6 g4 g6 { s with reasm := r2 } { q with reasm := qrRest } now (hinv_drop r2 hr2)
                h1 at1 unit1 (by omega) h40_at1 hle1 hend1_le hend1_32 hend1_eq hsrc1_eq hdst1_eq haddr1
                (hicmp6_none at1.val hacc1)
            have hrun_ew : v6.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r2 }) := by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hdec_ok, bind_ok, htl1, hew_ok, r_mut, hfree]
              exact v6_step_bind (by rfl) rfl
            rcases hres_ew with ⟨act, owe, hans, hrec_match, hinv'⟩ | ⟨hfull, _, hinv'⟩
            · have hstep_ic : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                  (.completeReasmIcmp6 now.val k (wire unit1.val) (sl.cast != .Unicast) .none act owe)
                  { q with owed := q.owed ++ owe, reasm := qrRest, paths := paths' } :=
                ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
                  hfull_eq, hlg_cast, by cases act with | toUpperLayer _ _ => exact hrec_match | _ => rfl,
                  at1.val, paths', q.sent6Frag, hacc1, hans, by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
              exact ⟨.Done, { host := h', reasm := r2 }, hrun_ew, hcore',
                Or.inr ⟨rfl, _, _, IpLayerRuns.step_completeReasmIcmp6_held hinv.heldNone hstep_ic, rfl, rfl, rfl, rfl, Or.inr rfl, hinv', hinv6_rest, rfl⟩⟩
            · have hq_ne : q.ring ≤ q.owed.length := by
                have h1 := hinv.frozen.2.1; have h2 := hinv.owed.2.2.2.2.2.1
                have h3 := hfull; dsimp only at h1 h2 h3 ⊢; omega
              have hstep_full : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
                ⟨r, hmem, hk_v6, Or.inl ⟨sl.total.val, z, hfin,
                  Or.inr ⟨hq_ne, body, code.val, hreasm, hcode_rfc, Or.inl ⟨at1.val, by rw [← hfull_eq]; exact hacc1⟩⟩⟩,
                  by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
              exact ⟨.Done, { host := h', reasm := r2 }, hrun_ew, hcore',
                Or.inr ⟨rfl, .dropReasm6 k, { q with reasm := qrRest }, IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_full,
                  rfl, rfl, rfl, rfl, Or.inl rfl, hinv', hinv6_rest, rfl⟩⟩
          · have hrun_oth : v6.reassembled mem s now atIdx = ok (.Done, { host := s.host, reasm := r2 }) := by
              rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
                hdec_ok, bind_ok, htl1, r_mut]
              have hm_ne : ∀ (x : U8), x ≠ 58#u8 →
                  (match x with
                   | UScalar.mk (58#8) => v6.echo_whole mem s.host now h1 at1 unit1
                   | _ => ok s.host) = ok s.host := by
                rintro ⟨bv⟩ hne
                by_cases hbv : bv = 58#8
                · subst hbv; exact absurd rfl hne
                · simp [hbv]
              rw [hm_ne pr1 h58, bind_ok, hfree, bind_ok]
            exact hcomp6_none (by
              rintro ⟨pos', ha'⟩; have hw := ha'.2.2; rw [hwf1] at hw; injection hw with hp _
              exact h58 (UScalar.eq_of_val_eq (by change pr1.val = 58; exact hp))) hrun_oth
      | Err refusal =>
        have herr_host : Ipv6HasError (protocolConfig6 (hostOf c e4 e6 g4 g6)) (wire unit1.val) (Ipv6Walk.spec6 refusal) :=
          (ipv6HasError_hostOf c e4 e6 g4 g6 (wire unit1.val) (Ipv6Walk.spec6 refusal)).mpr (by cases refusal <;> exact hdec_spec)
        have hpo_spec : ∃ op, v6.problem_of refusal = ok op ∧
            match op with
            | none => True
            | some prob =>
              prob.code.val ≤ 3 ∧
              (Ipv6Walk.spec6 refusal).report = .parameterProblem prob.code.val prob.pointer.val ∧
              (prob.group = true ↔ ∃ pos, Ipv6Walk.spec6 refusal = .optionUnrecognized pos 2) := by
          have hcast32 : ∀ (u : Usize), ¬ (u > UScalar.cast .Usize core.num.U32.MAX) → (UScalar.cast .U32 u : U32).val = u.val := by
            intro u hle
            have hmax32 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by
              rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
            have hu : u.val ≤ U32.max := by have : ¬ (UScalar.cast .Usize core.num.U32.MAX : Usize).val < u.val := fun h => hle h; omega
            rw [UScalar.cast_val_eq]
            have : U32.max < 2 ^ UScalarTy.U32.numBits := by simp [U32.max, U32.numBits]
            exact Nat.mod_eq_of_lt (by omega)
          cases refusal with
          | Truncated | BadVersion | ExtOverrun _ | OptionOverrun _ | IpsecMalformed _ =>
            exact ⟨none, by unfold v6.problem_of; rfl, trivial⟩
          | OptionUnrecognized pos act =>
            by_cases hlt2 : act < 2#u8
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_t hlt2], trivial⟩
            · by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
              · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
              · have hge2 : 2 ≤ act.val := by scalar_tac
                refine ⟨some { code := 2#u8, pointer := UScalar.cast .U32 pos, group := decide (act = 2#u8) }, ?_, by dsimp only; decide,
                  by simp [Ipv6Walk.spec6, Ipv6Error.report, hge2, hcast32 pos hgt], ?_⟩
                · unfold v6.problem_of; dsimp only; rw [v6_if_f hlt2, show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
                · simp only [Ipv6Walk.spec6, Ipv6Error.optionUnrecognized.injEq, decide_eq_true_eq]
                  exact ⟨fun h2 => ⟨pos.val, rfl, by rw [h2]; rfl⟩, fun ⟨_, _, h2⟩ => UScalar.eq_of_val_eq h2⟩
          | HopByHopMisplaced pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 1#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          | RoutingUnrecognized pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          | FragmentMisaligned =>
            have hng : ¬ (4#usize > UScalar.cast .Usize core.num.U32.MAX) := by
              have h1 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val = U32.max := by rw [U32.cast_Usize_val_eq]; simp [U32.max, U32.numBits]; rfl
              intro h; have h2 : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < (4#usize : Usize).val := h
              have h3 : (4#usize : Usize).val = 4 := rfl
              have h4 : (4 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
              omega
            refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 4#usize, group := false }, ?_, by dsimp only; decide,
              by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 4#usize hng], by simp [Ipv6Walk.spec6]⟩
            unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
          | FragmentTooLong pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
          | FirstFragmentIncomplete =>
            have hng : ¬ (0#usize > UScalar.cast .Usize core.num.U32.MAX) := by intro h; have : (UScalar.cast .Usize core.num.U32.MAX : Usize).val < 0 := h; omega
            refine ⟨some { code := 3#u8, pointer := UScalar.cast .U32 0#usize, group := false }, ?_, by dsimp only; decide,
              by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 0#usize hng], by simp [Ipv6Walk.spec6]⟩
            unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hng]; simp [lift, bind_ok]
          | JumboMalformed pos =>
            by_cases hgt : pos > UScalar.cast .Usize core.num.U32.MAX
            · exact ⟨none, by unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_t hgt], trivial⟩
            · refine ⟨some { code := 0#u8, pointer := UScalar.cast .U32 pos, group := false }, ?_, by dsimp only; decide,
                by simp [Ipv6Walk.spec6, Ipv6Error.report, hcast32 pos hgt], by simp [Ipv6Walk.spec6]⟩
              unfold v6.problem_of; dsimp only; rw [show lift _ = ok _ from rfl, bind_ok, v6_if_f hgt]; simp [lift, bind_ok]
        obtain ⟨op, hop_ok, hop_spec⟩ := hpo_spec
        cases op with
        | none =>
          have hno58_err : ¬ ∃ pos, Accepted6 (hostOf c e4 e6 g4 g6) (wire unit1.val) 58 pos := by
            rintro ⟨pos, ha⟩
            have hnot_acc := reasm_not_acc_of_decode_err c e4 e6 g4 g6 (wire unit1.val) refusal (by cases refusal <;> exact hdec_spec)
            rcases hnot_acc 58 pos ha with h | h <;> omega
          exact hcomp6_none hno58_err (by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, hop_ok, r_mut, hfree])
        | some prob =>
          obtain ⟨hcle, hrep_eq, hgrp_iff⟩ := hop_spec
          have hv6_u1 : v6Version (wire unit1.val) = 6 := by
            rw [hfull_eq]; unfold rebuildEcn6 rebuild v6Version byteAt
            rw [List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide), List.getElem?_set_ne (by decide),
              List.getElem?_append_left (by have := hzok.head40; omega)]
            exact hzok.headerV6
          obtain ⟨h', hpar_ok, hcore', hpar_res⟩ :=
            v6_parameter_spec mem c e4 e6 g4 g6 { s with reasm := r2 } { q with reasm := qrRest } now sl.cast unit1 prob
              (Ipv6Walk.spec6 refusal) (hinv_drop r2 hr2) hnow_eq (by omega) hv6_u1 haddr1 herr_host hcle hrep_eq hgrp_iff
          have hrun_par : v6.reassembled mem s now atIdx = ok (.Done, { host := h', reasm := r2 }) := by
            rw [hprefix]; simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
              hdec_ok, bind_ok, hop_ok, hpar_ok, r_mut, hfree]
          rcases hpar_res with ⟨owe, q', hstep_p, hinv'⟩ | ⟨rfl, hfull⟩
          · obtain ⟨hrej_or, hq'_eq⟩ := hstep_p
            have hstep_cr : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q
                (.completeReasmReject6 now.val k (wire unit1.val) (sl.cast != .Unicast) (Ipv6Walk.spec6 refusal) owe) q' := by
              refine ⟨r, sl.total.val, z, body, code.val, hmem, hk_v6, hr_nab, hnot_tl, hfin, hreasm, hcode_rfc,
                hfull_eq, hlg_cast, hrej_or, ?_⟩
              rw [hq'_eq]; have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [Whole.State.owe, qrRest, hhn]
            exact ⟨.Done, { host := h', reasm := r2 }, hrun_par, hostSameCore_pmtu hcore',
              Or.inr ⟨rfl, _, q', IpLayerRuns.step_completeReasmReject6_held hinv.heldNone hstep_cr, rfl, rfl, rfl, rfl, Or.inr rfl, hinv',
                by rw [hq'_eq]; exact hinv6_rest, by rw [hq'_eq]; rfl⟩⟩
          · have hq_ne : q.ring ≤ q.owed.length := by
              have h1 := hinv.frozen.2.1; have h2 := hinv.owed.2.2.2.2.2.1
              have h3 := hfull; dsimp only at h1 h2 h3 ⊢; omega
            have hstep_full : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
              ⟨r, hmem, hk_v6, Or.inl ⟨sl.total.val, z, hfin,
                Or.inr ⟨hq_ne, body, code.val, hreasm, hcode_rfc, Or.inr ⟨Ipv6Walk.spec6 refusal, by rw [← hfull_eq]; exact herr_host⟩⟩⟩,
                by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
            exact ⟨.Done, { host := s.host, reasm := r2 }, hrun_par, hcore',
              Or.inr ⟨rfl, .dropReasm6 k, { q with reasm := qrRest }, IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_full,
                rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r2 hr2, hinv6_rest, rfl⟩⟩
  · -- `unit.length - 40 > 65535`: `ipv6.rejoin` returns `(false, unit)` -> `reasm.free` -> `dropReasm6 k`!
    obtain ⟨⟨rb, unit1⟩, hrej_ok, hrb_iff, hrb_f, _⟩ := ok_of_spec (Ipv6Write.ipv6_rejoin unit sl.field sl.next code)
    have hrb_false : rb = false := by
      cases rb with
      | false => rfl
      | true => exfalso; exact hfit65 (hrb_iff.mp rfl).2.1
    subst hrb_false
    have hu1_eq : unit1 = unit := hrb_f rfl
    rw [hu1_eq] at hrej_ok
    obtain ⟨r1, hfree, hr1⟩ := hfree_after unit rfl
    have hrun : v6.reassembled mem s now atIdx = ok (.Done, { s with reasm := r1 }) := by
      unfold v6.reassembled
      refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
      change (if false = true then _ else _) = _; simp only [Bool.false_eq_true, ↓reduceIte]
      exact v6_step_bind hfree rfl
    have hgt65 : z.header.length - 40 + sl.total.val > 65535 := by
      have : unit.length = sl.head.val + sl.total.val := hu_len
      have := hzok.head40; omega
    have hstep_ov6 : Whole.Step (hostOf c e4 e6 g4 g6) ipChoices q (.dropReasm6 k) { q with reasm := qrRest } :=
      ⟨r, hmem, hk_v6, Or.inl ⟨sl.total.val, z, hfin, Or.inl ⟨rfl, hgt65⟩⟩,
        by have hhn := hinv.heldNone; cases q; dsimp at hhn; simp [qrRest, hhn]⟩
    exact ⟨.Done, { s with reasm := r1 }, hrun, hostSameCore_refl s.host,
      Or.inr ⟨rfl, .dropReasm6 k, { q with reasm := qrRest }, IpLayerRuns.step_dropReasm6_held hinv.heldNone hstep_ov6,
        rfl, rfl, rfl, rfl, Or.inl rfl, hinv_drop r1 hr1, hinv6_rest, rfl⟩⟩

/-! ## Direct RFC 8200 / RFC 3168 IPv6 reassembly delivery (`reasm6_delivers_rfc`) -/

/-- Internal RFC 8200 / RFC 3168 IPv6 reassembly delivery theorem (wrapped by
`IpLayerTop.reasm6_delivers_rfc` with zero `layers/ip/verification` terms in the statement). -/
theorem reasm6_delivers_internal {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (now : U64) (atIdx : Usize)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (fs : List Ipv6Fragment) (first last : Ipv6Fragment)
    (hok : ConfigOk c e4 e6 g4 g6)
    (hSl : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_SlotsSliceSlotInst
      mem.coreconvertAsMutSelf_SlotsSliceSlotInst)
    (hRe : Machines.Storage.SliceLawful mem.coreconvertAsRefSelf_ReassemblySliceU8Inst
      mem.coreconvertAsMutSelf_ReassemblySliceU8Inst)
    (hdm_le : s.reasm.data_max.val ≤ 65472)
    (hdm_mod : s.reasm.data_max.val % 8 = 0)
    (hhold_none : s.reasm.holding = s.reasm.count)
    (hat : atIdx.val < s.reasm.count.val)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hcnt_le : s.reasm.count.val ≤ ss.length)
    (hblen : s.reasm.count.val * (128 + s.reasm.data_max.val + s.reasm.data_max.val / 8) ≤ bs.length)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6 : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hhd_128 : (ss.val[atIdx.val]'hvl).head.val ≤ 128)
    (htot_le : (ss.val[atIdx.val]'hvl).total.val ≤ s.reasm.data_max.val)
    (h40 : 40 ≤ first.perFragment.length)
    (hhead_eq : (ss.val[atIdx.val]'hvl).head.val = first.perFragment.length)
    (hhdr_eq : wire (slotHeadBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).head.val) =
      first.perFragment)
    (hfield_eq : (ss.val[atIdx.val]'hvl).field.val = first.nhField)
    (hfield_pos : first.nhField = 6 ∨ (40 ≤ first.nhField ∧ first.nhField < first.perFragment.length))
    (hnext_eq : (ss.val[atIdx.val]'hvl).next.val = first.nextHeader)
    (hpl_fit : first.perFragment.length - 40 + last.stop ≤ U16.max)
    (hecn_fold : (ss.val[atIdx.val]'hvl).ecn.val =
      (fs.map (fun f => v6TrafficClass f.perFragment % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0)
    (hecn_nomix : ¬ (0 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4) ∧
      3 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4)))
    (hfirst_in : first ∈ fs) (hfirst0 : first.offset = 0)
    (hlast_in : last ∈ fs) (hlast_more : last.more = false)
    (hlast_stop : last.stop = (ss.val[atIdx.val]'hvl).total.val)
    (hfs_same : ∀ a ∈ fs, ∀ b ∈ fs, SameIpv6Packet a b)
    (hfs_no_ov : ∀ (i j : Nat) (a b : Ipv6Fragment), i ≠ j → fs[i]? = some a → fs[j]? = some b →
      ¬ Ipv6Overlap false a b)
    (hfs_le : ∀ f ∈ fs, f.stop ≤ last.stop)
    (hfs_last_eq : ∀ f ∈ fs, f.more = false → f.stop = last.stop)
    (hfs_cov : ∀ k < last.stop, ∃ f ∈ fs, f.start ≤ k ∧ k < f.stop)
    (hfs_win : ∀ a ∈ fs, ∀ b ∈ fs, b.arrival ≤ a.arrival + 60)
    (hbody_match : ∀ f ∈ fs,
      slice (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))
        f.start f.data.length = f.data)
    (hdeliver : ∀ code < 4,
      let plOrig := first.perFragment.length - 40 + last.stop
      let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
        (natBytes 2 plOrig)
      let hdr := overwrite base 1
        [UInt8.ofNat (byteAt base 1 / 64 * 64 + code * 16 + byteAt base 1 % 16)]
      let full := hdr ++ wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)
      ∃ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) full pr pos ∧
        pr ≠ 58 ∧ pr ≠ 50 ∧ pr ≠ 51 ∧ (hostOf c e4 e6 g4 g6).upper6 pr = true) :
    ∃ s' pr dg,
      v6.reassembled mem s now atIdx = ok (.Held, s') ∧
      Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held mem s' =
        ok (some (.Upward (.Transport pr dg))) ∧
      Ipv6Reassembly false fs (wire dg.packet.val) := by
  let sl := ss.val[atIdx.val]'hvl
  have hhead_sl : sl.head.val = first.perFragment.length := hhead_eq
  have hfield_sl : sl.field.val = first.nhField := hfield_eq
  have hnext_sl : sl.next.val = first.nextHeader := hnext_eq
  have htot_last : last.stop = sl.total.val := hlast_stop
  have htot_le_sl : sl.total.val ≤ s.reasm.data_max.val := htot_le
  have hhd_128_sl : sl.head.val ≤ 128 := hhd_128
  have hecn_sl : sl.ecn.val =
      (fs.map (fun f => v6TrafficClass f.perFragment % 4)).foldl (fun acc x => acc ||| 2 ^ x) 0 := hecn_fold
  obtain ⟨unit, backU, hslot, humut, hu_val, hu_len, hbackU⟩ :=
    reasm_unit_mut_local mem s.reasm atIdx ss bs hRe hdm_le hdm_mod hat hss hbs hcnt_le hblen hvl
      hhd_128 htot_ne htot_le
  have hceil : ceilDiv8 s.reasm.data_max.val = s.reasm.data_max.val / 8 := by unfold ceilDiv8; omega
  have hsb : (atIdx.val + 1) * slotBytesNat s.reasm.data_max.val ≤ bs.length := by
    unfold slotBytesNat; rw [hceil]; exact Nat.le_trans (Nat.mul_le_mul_right _ hat) hblen
  have hlen_bs : slotBase s.reasm.data_max.val atIdx.val + 128 + sl.total.val ≤ bs.val.length := by
    unfold slotBase slotBytesNat at hsb ⊢; rw [Nat.add_mul, Nat.one_mul, hceil] at hsb; rw [hceil]
    simpa [Slice.length] using (show _ ≤ bs.length by omega)
  let body := wire (slotDataBytes bs s.reasm.data_max.val atIdx.val sl.total.val)
  have hunit_app : wire unit.val = first.perFragment ++ body := by
    rw [hu_val, slotUnitBytes_eq_append bs s.reasm.data_max.val atIdx.val sl.head.val sl.total.val hhd_128_sl hlen_bs,
      wire_append, hhdr_eq]
  have hbody_len : body.length = sl.total.val := by
    unfold body slotDataBytes; rw [wire_length, List.slice_length]; omega
  have h40_u : 40 ≤ unit.length := by omega
  obtain ⟨ecn0, hecn0_ok, hecn0_v, _⟩ := ok_of_spec (Ipv6Write.ipv6_ecn_read unit (by omega))
  have hecn0_eq : ecn0.val % 4 = v6TrafficClass first.perFragment % 4 := by
    rw [hecn0_v]; unfold ecnField v6TrafficClass be16 beNat
    rw [show List.range 2 = [0, 1] from rfl]
    simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero, ↓reduceIte]
    have hb1 : byteAt (wire unit.val) 1 = byteAt first.perFragment 1 := by
      rw [hunit_app]; unfold byteAt; rw [List.getElem?_append_left (by omega)]
    change byteAt (wire unit.val) 1 / 16 % 4 % 4 = _
    rw [hb1]; omega
  have hecn0_in : ecn0.val % 4 ∈ fs.map (fun f => v6TrafficClass f.perFragment % 4) := by
    rw [hecn0_eq]; exact List.mem_map.mpr ⟨first, hfirst_in, rfl⟩
  have hcode_ex : ∃ code, reasm.ecn_of sl.ecn ecn0 = ok code ∧
      EcnReassembly (fs.map (fun f => v6TrafficClass f.perFragment % 4)) code.val := by
    generalize hcodes : fs.map (fun f => v6TrafficClass f.perFragment % 4) = codes at hecn_sl hecn0_in hecn_nomix ⊢
    exact ecn_rfc codes sl.ecn ecn0 hecn_sl hecn0_in hecn_nomix
  obtain ⟨code, hcode_ok, hcode_rfc⟩ := hcode_ex
  have hpl_u : unit.length - 40 ≤ 65535 := by
    have : U16.max = 65535 := by simp [U16.max, U16.numBits]
    omega
  have hfld_lt_pf : first.nhField < first.perFragment.length := by
    rcases hfield_pos with h6 | ⟨_, hlt⟩ <;> omega
  have hfld_lt_u : sl.field.val < unit.length := by omega
  obtain ⟨⟨rb, unit1⟩, hrej_ok, hrb_iff, _, hrb_bytes⟩ :=
    ok_of_spec (Ipv6Write.ipv6_rejoin unit sl.field sl.next code)
  have hrb_t : rb = true := hrb_iff.mpr ⟨h40_u, hpl_u, hfld_lt_u⟩
  subst hrb_t
  let plOrig := first.perFragment.length - 40 + last.stop
  let base := overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]) 4
    (natBytes 2 plOrig)
  let hdr := overwrite base 1
    [UInt8.ofNat (byteAt base 1 / 64 * 64 + code.val * 16 + byteAt base 1 % 16)]
  have hbase_len : base.length = first.perFragment.length := by
    unfold base overwrite; simp; omega
  have hhdr_len : hdr.length = first.perFragment.length := by
    unfold hdr overwrite; simp [hbase_len]; omega
  have hfull_eq : wire unit1.val = hdr ++ body := by
    have hbytes := hrb_bytes rfl
    unfold wire; rw [hbytes]
    rw [show List.map (fun x : U8 => ({ toBitVec := x.bv } : UInt8)) unit.val = wire unit.val from rfl,
        hunit_app]
    have hulen_eq : unit.length = first.perFragment.length + last.stop := by omega
    have hpl_eq : unit.length - 40 = plOrig := by omega
    have hset_nh : overwrite (first.perFragment ++ body) sl.field.val [UInt8.ofNat sl.next.val] =
        overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] ++ body := by
      rw [hfield_sl, hnext_sl,
          overwrite_singleton_eq_set _ _ _ (by rw [List.length_append]; omega),
          overwrite_singleton_eq_set _ _ _ hfld_lt_pf,
          List.set_append_left _ _ hfld_lt_pf]
    have hov_pf_len : (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]).length =
        first.perFragment.length := by unfold overwrite; simp; omega
    have hset_pl : overwrite (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] ++ body) 4
        (natBytes 2 (unit.length - 40)) = base ++ body := by
      rw [hpl_eq]; unfold base
      generalize hpf1 : overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] = pf1
      have hpf1_len : pf1.length = first.perFragment.length := by rw [← hpf1]; exact hov_pf_len
      unfold overwrite
      rw [List.take_append_of_le_length (by omega),
          List.drop_append_of_le_length (by simp [natBytes]; omega)]
      simp only [List.append_assoc]
    have hb1_bb : byteAt (base ++ body) 1 = byteAt base 1 := by
      unfold byteAt; rw [List.getElem?_append_left (by omega)]
    rw [hset_nh, hset_pl, hb1_bb,
        overwrite_singleton_eq_set _ _ _ (by rw [List.length_append, hbase_len]; omega)]
    unfold hdr
    rw [overwrite_singleton_eq_set _ _ _ (by omega),
        List.set_append_left _ _ (by omega), Nat.mod_eq_of_lt hcode_rfc.1]
  have hlen1 : unit1.length = unit.length := by
    have hu1l : unit1.val.length = unit1.length := rfl
    have := congrArg List.length hfull_eq; rw [wire_length, List.length_append, hhdr_len, hbody_len] at this
    omega
  obtain ⟨pr_u, pos_u, hacc_u, hne58, hne50, hne51, hup6⟩ := hdeliver code.val hcode_rfc.1
  rw [← hfull_eq] at hacc_u
  let r_mut := backU unit1
  obtain ⟨hslots_m, hcnt_m, _, hhold_m, hunit_m⟩ := hbackU unit1 hlen1
  obtain ⟨ou, hheld_op, hheld_post⟩ := v6_held_spec c e4 e6 g4 g6 hok sl.cast unit1 hacc_u.2.1
  have hlim_le32 : limit6 (wire unit1.val) ≤ U32.max := by
    have hfit_w : limit6 (wire unit1.val) ≤ (wire unit1.val).length := hacc_u.1.2.2
    have hwl : (wire unit1.val).length = unit1.length := wire_length unit1.val
    have h32 : (65575 : Nat) ≤ U32.max := by simp [U32.max, U32.numBits]
    omega
  cases ou with
  | none =>
    exfalso; exact (hheld_post hlim_le32).1 ⟨pr_u, pos_u, hacc_u, hne58, hne50, hne51, hup6⟩
  | some u =>
    rcases hheld_post with ⟨pr_r, rec6, _, _, hru, htr_eq, _⟩ | ⟨pos58, _, _, _, hacc58, _⟩
    · cases u with
      | ProbeDue _ _ => exact False.elim hru
      | Upward up =>
        cases up with
        | Error _ _ => exact False.elim hru
        | Transport pr dg =>
          obtain ⟨hdg_w, _, _⟩ := htr_eq pr dg rfl
          have hlim_eq : limit6 (wire unit1.val) = (wire unit1.val).length := by
            have hnat2 : natBytes 2 plOrig = [UInt8.ofNat (plOrig / 256 % 256), UInt8.ofNat (plOrig % 256)] := by
              unfold natBytes; rw [show List.range 2 = [0, 1] from rfl]; simp
            have hb4 : byteAt (wire unit1.val) 4 = plOrig / 256 := by
              rw [hfull_eq]; unfold byteAt
              rw [List.getElem?_append_left (by omega)]
              unfold hdr; rw [overwrite_singleton_eq_set _ _ _ (by omega), List.getElem?_set_ne (by decide)]
              have hov_pf_len : (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]).length =
                  first.perFragment.length := by unfold overwrite; simp; omega
              unfold base
              generalize hpf1 : overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] = pf1
              have hpf1_len : pf1.length = first.perFragment.length := by rw [← hpf1]; exact hov_pf_len
              unfold overwrite; rw [hnat2]
              have htk4 : (pf1.take 4).length = 4 := by rw [List.length_take]; omega
              rw [List.getElem?_append_left (by simp [htk4]), List.getElem?_append_right (by omega), htk4]
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
              have : U16.max = 65535 := by simp [U16.max, U16.numBits]
              omega
            have hb5 : byteAt (wire unit1.val) 5 = plOrig % 256 := by
              rw [hfull_eq]; unfold byteAt
              rw [List.getElem?_append_left (by omega)]
              unfold hdr; rw [overwrite_singleton_eq_set _ _ _ (by omega), List.getElem?_set_ne (by decide)]
              have hov_pf_len : (overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader]).length =
                  first.perFragment.length := by unfold overwrite; simp; omega
              unfold base
              generalize hpf1 : overwrite first.perFragment first.nhField [UInt8.ofNat first.nextHeader] = pf1
              have hpf1_len : pf1.length = first.perFragment.length := by rw [← hpf1]; exact hov_pf_len
              unfold overwrite; rw [hnat2]
              have htk4 : (pf1.take 4).length = 4 := by rw [List.length_take]; omega
              rw [List.getElem?_append_left (by simp [htk4]), List.getElem?_append_right (by omega), htk4]
              simp only [show 5 - 4 = 1 from rfl, List.getElem?_cons_succ, List.getElem?_cons_zero,
                Option.map_some, Option.getD_some, UInt8.toNat_ofNat', Nat.mod_mod]
            have hpl1 : v6PayloadLength (wire unit1.val) = plOrig := by
              unfold v6PayloadLength be16 beNat
              rw [show List.range 2 = [0, 1] from rfl]
              simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
              rw [hb4, hb5]; omega
            have hpl_pkt : v6PacketPayloadLength (wire unit1.val) = plOrig := by
              unfold v6PacketPayloadLength
              by_cases h0 : v6PayloadLength (wire unit1.val) = 0
              · rw [v6_if_t h0]
                have hlen40 : (wire unit1.val).length = 40 := by
                  rw [hfull_eq, List.length_append, hhdr_len, hbody_len]; omega
                have hj_none : v6ValidJumboField (wire unit1.val) = none := by
                  unfold v6ValidJumboField v6JumboField; rw [v6_if_f (fun h => by have := h.2; omega)]; rfl
                rw [hj_none]; simp [hpl1.symm.trans h0]
              · rw [v6_if_f h0, hpl1]
            unfold limit6 payloadLength6
            rw [hpl_pkt, hfull_eq, List.length_append, hhdr_len, hbody_len]; omega
          rw [hlim_eq, List.take_length] at hdg_w
          obtain ⟨r1, ss1, hvl1', hhold_ok, hcnt1, hholding1, hss1, hk1, hcast1, hunit1⟩ :=
            reasm_hold_unit mem r_mut atIdx unit1 hSl (by rw [hcnt_m]; exact hat)
              (by rw [hhold_m, hcnt_m]; exact hhold_none) ss (by rw [hslots_m]; exact hss)
              (by rw [hcnt_m]; exact hcnt_le) hvl hunit_m
          have hrun : v6.reassembled mem s now atIdx = ok (.Held, { s with reasm := r1 }) := by
            unfold v6.reassembled
            refine v6_step_bind hslot (v6_step_bind humut (v6_step_bind hecn0_ok (v6_step_bind hcode_ok (v6_step_bind hrej_ok ?_))))
            change (if true = true then _ else _) = _; simp only [↓reduceIte]
            refine v6_step_bind hunit_m (v6_step_bind hheld_op ?_)
            simp only [core.option.Option.is_some, ↓reduceIte]
            exact v6_step_bind hhold_ok rfl
          have hidx1_ok : Slice.index_usize ss1 atIdx = ok (ss1.val[atIdx.val]'hvl1') := by
            obtain ⟨x, hx, hxv⟩ := ok_of_spec (Slice.index_usize_spec ss1 atIdx (by simpa [Slice.length] using hvl1'))
            rw [hx, hxv]
          have hheld_top :
              Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
                mem { s with reasm := r1 } = ok (some (.Upward (.Transport pr dg))) := by
            unfold Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused.held
            have hnge : ¬ (atIdx >= r1.count) := by rw [hcnt1, hcnt_m]; scalar_tac
            have hv6_1 : (ss1.val[atIdx.val]'hvl1').key.version = .V6 := by rw [hk1]; exact hv6
            have hcast_1 : (ss1.val[atIdx.val]'hvl1').cast = sl.cast := hcast1
            simp only [hholding1, hnge, ↓reduceIte, hss1, bind_ok, hidx1_ok, hunit1, hv6_1, hcast_1, hheld_op]
          have htc_eq : v6TrafficClass (wire unit1.val) % 4 = code.val := by
            rw [hfull_eq]; unfold v6TrafficClass be16 beNat
            rw [show List.range 2 = [0, 1] from rfl]
            simp only [List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
            have hb1_full : byteAt (hdr ++ body) 1 = byteAt base 1 / 64 * 64 + code.val * 16 + byteAt base 1 % 16 := by
              unfold byteAt; rw [List.getElem?_append_left (by omega)]
              unfold hdr; rw [overwrite_singleton_eq_set _ _ _ (by omega), List.getElem?_set_self (by omega)]
              have hlt256 : byteAt base 1 < 256 := by
                unfold byteAt; cases h : base[1]? with
                | none => simp
                | some b => simp; exact UInt8.toNat_lt b
              simp only [Option.map_some, Option.getD_some, UInt8.toNat_ofNat']
              exact Nat.mod_eq_of_lt (by have := hcode_rfc.1; omega)
            rw [hb1_full]; have := hcode_rfc.1; omega
          refine ⟨{ s with reasm := r1 }, pr, dg, hrun, hheld_top, ?_⟩
          refine ⟨first, last, hfirst_in, hfirst0, hlast_in, hlast_more, hfs_same, hfs_no_ov,
            hfs_le, hfs_last_eq, hfs_cov, hfs_win,
            by rw [hdg_w, htc_eq]; exact hcode_rfc,
            (by have : U16.max = 65535 := by simp [U16.max, U16.numBits]
                omega),
            ?_, ?_, ?_⟩
          · rw [hdg_w, htc_eq, hfull_eq, List.take_left' hhdr_len]
          · rw [hdg_w, hfull_eq, List.length_append, hhdr_len, hbody_len, htot_last]
          · intro f hf
            rw [hdg_w, hfull_eq]; unfold slice
            rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hhdr_len, Nat.add_sub_cancel_left]
            exact hbody_match f hf
    · exfalso; have hw := hacc_u.2.2; rw [hacc58.2.2] at hw; injection hw with hp _; exact hne58 hp.symm

#print axioms v6_reassembled_static_spec

theorem v6_reassembled_stored_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (storedCfg : HostConfig) (hinv6 : ReasmV6Inv storedCfg q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val)))
    (current : Bytes) (admitted : Addressed6 (hostOf c e4 e6 g4 g6) current)
    (currentKey : ∀ source destination ident, k = .v6 source destination ident →
      destination6 current = destination) :
    ∃ a s', v6.reassembled mem s now atIdx = ok (a, s') ∧
      HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 } ∧
      ((a = .Held ∧ Nonempty (V6HeldData mem c e4 e6 g4 g6 s' { q with held := some k } storedCfg)) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now.val) ∧
         IpInv mem c e4 e6 g4 g6 s' q' ∧ ReasmV6Inv storedCfg q'.reasm ∧ q'.sent4 = q.sent4)) := by
  obtain ⟨a, s', run, core, result⟩ := v6_reassembled_static_spec mem c e4 e6 g4 g6 s q hinv
    (protocolConfig6 storedCfg) (reasmV6Inv_stored hinv6) now hnow_eq atIdx hat ss bs hss hbs hvl
    hgath hv6_sl k r z hmem hmatch htot_ne hfin hreasm current admitted currentKey
  refine ⟨a, s', run, core, ?_⟩
  rcases result with ⟨held, ⟨data⟩⟩ | ⟨done, ev, q', step, below, above, up, down, time, inv', _, sent4⟩
  · exact Or.inl ⟨held, ⟨{ toV6HeldStoredData := data, reasm6Inv := reasmV6Inv_filter hinv6 _ }⟩⟩
  · have noFragment : ∀ t p group position field, ev ≠ .frag6 t p group position field := by
      intro t p group position field equal
      rw [equal] at below
      change [Whole.Below.input (.ipv6 p group)] = [] at below
      contradiction
    have liveAfter : ReasmV6Inv storedCfg q'.reasm :=
      reasmV6Entries_of_step step noFragment hinv6
    exact Or.inr ⟨done, ev, q', step, below, above, up, down, time, inv', liveAfter, sent4⟩

#print axioms v6_reassembled_stored_spec

theorem v6_reassembled_spec {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (q : Whole.State)
    (hinv : IpInv mem c e4 e6 g4 g6 s q)
    (hinv6 : ReasmV6Inv (hostOf c e4 e6 g4 g6) q.reasm)
    (now : U64) (hnow_eq : now.val = s.host.now.val) (atIdx : Usize)
    (hat : atIdx.val < s.reasm.count.val)
    (ss : Slice reasm.Slot) (bs : Slice U8)
    (hss : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref s.reasm.slots = ok ss)
    (hbs : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref s.reasm.memory = ok bs)
    (hvl : atIdx.val < ss.val.length)
    (hgath : (ss.val[atIdx.val]'hvl).phase = .Gathering)
    (hv6_sl : (ss.val[atIdx.val]'hvl).key.version = .V6)
    (k : FictionetSpec.Ip.Host.Key) (r : FictionetSpec.Ip.Host.Reassembly)
    (z : FictionetSpec.Ip.Host.Zero)
    (hmem : (k, r) ∈ q.reasm)
    (hmatch : SlotMatches (hostOf c e4 e6 g4 g6) s.reasm.data_max.val bs atIdx.val
      (ss.val[atIdx.val]'hvl) k r)
    (htot_ne : (ss.val[atIdx.val]'hvl).total ≠ reasm.UNKNOWN)
    (hfin : Finished r (ss.val[atIdx.val]'hvl).total.val z)
    (hreasm : Reassembles r.fragments (ss.val[atIdx.val]'hvl).total.val
      (wire (slotDataBytes bs s.reasm.data_max.val atIdx.val (ss.val[atIdx.val]'hvl).total.val))) :
    ∃ a s', v6.reassembled mem s now atIdx = ok (a, s') ∧
      HostSameCore s.host { s'.host with pmtu6 := s.host.pmtu6 } ∧
      ((a = .Held ∧ Nonempty (V6HeldData mem c e4 e6 g4 g6 s' { q with held := some k })) ∨
       (a = .Done ∧ ∃ ev q',
         Whole.Step (hostOf c e4 e6 g4 g6) ipChoices { q with held := some k } ev q' ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).below ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).above ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).up ev = [] ∧
         (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).down ev = [] ∧
         ((Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = none ∨
          (Whole.whole (hostOf c e4 e6 g4 g6) ipChoices).time ev = some now.val) ∧
         IpInv mem c e4 e6 g4 g6 s' q' ∧
         ReasmV6Inv (hostOf c e4 e6 g4 g6) q'.reasm ∧
         q'.sent4 = q.sent4)) := by
  have keyV6 : ∃ source destination ident, k = .v6 source destination ident := by
    have keyed := hmatch.keyEq
    unfold keyOf at keyed
    rw [hv6_sl] at keyed
    exact ⟨_, _, _, keyed⟩
  have zeroOk := (hinv6 k r hmem keyV6).1 z hfin.2.2
  exact v6_reassembled_stored_spec mem c e4 e6 g4 g6 s q hinv (hostOf c e4 e6 g4 g6) hinv6
    now hnow_eq atIdx hat ss bs hss hbs hvl hgath hv6_sl k r z hmem hmatch htot_ne hfin hreasm
    z.header zeroOk.headerAddr
    (fun source destination ident keyed =>
      (hinv6 k r hmem ⟨source, destination, ident, keyed⟩).2.2 z hfin.2.2 source destination ident keyed)

#print axioms v6_reassembled_spec

end IpLayerV6
