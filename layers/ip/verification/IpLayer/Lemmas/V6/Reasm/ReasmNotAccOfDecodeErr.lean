import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V6.TooBig

/-! # IPv6 reassembly (`v6.held`, `v6.timed_out`, `v6.reassembled`)

This file: `V6ZeroStored`, `casesOn`, `stored_for_host`, `ReasmV6Entries`, `ReasmV6Inv`, `ReasmV6Stored`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerReassemble IpLayerV4
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerV6

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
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

theorem reasmV6Entries_nil (zeroOk : FictionetSpec.Ip.Host.Zero → Prop) :
    ReasmV6Entries zeroOk [] := by
  intro _ _ h; cases h

private theorem reasmV6Entries_filter {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Entries zeroOk qr) (p : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Entries zeroOk (qr.filter p) := fun k r hm hv6 =>
  h k r (List.mem_filter.mp hm).1 hv6

theorem reasmV6Entries_append_v4 {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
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

theorem reasmV6Entries_append_v6 {zeroOk : FictionetSpec.Ip.Host.Zero → Prop}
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

theorem reasmV6Inv_filter {cfg : HostConfig}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Inv cfg qr) (p : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Inv cfg (qr.filter p) := reasmV6Entries_filter h p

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


theorem reasmV6Inv_stored_for_host {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (saved : ReasmV6Inv (hostOf c e4 e6 g4 g6) qr)
    (c' : Config) (e4' : List Cidr4) (e6' : List Cidr6) (g4' : List U32) (g6' : List U128) :
    ReasmV6Stored (protocolConfig6 (hostOf c' e4' e6' g4' g6')) qr :=
  reasmV6Entries_map (fun _ zero => zero.stored_for_host c' e4' e6' g4' g6') saved

theorem reasmV6Stored_filter {protocol : FictionetSpec.Ip.Ipv6Config}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Stored protocol qr) (p : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    ReasmV6Stored protocol (qr.filter p) := reasmV6Entries_filter h p

theorem reasmV6Stored_append_v6 {protocol : FictionetSpec.Ip.Ipv6Config}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : ReasmV6Stored protocol qr) {k : FictionetSpec.Ip.Host.Key} {r : FictionetSpec.Ip.Host.Reassembly}
    (hzok : ∀ z, r.zero = some z → V6ZeroStored protocol z)
    (hpos : ∀ f ∈ r.fragments, f.start < f.finish)
    (hkey : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Stored protocol (qr ++ [(k, r)]) := reasmV6Entries_append_v6 h hzok hpos hkey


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
  | discardOverlap4 _ _ _ =>
    obtain ⟨facts⟩ := step_discard_overlap4_facts hstep
    rw [facts.state_eq]; exact reasmV6Entries_filter hinv6 _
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
    obtain ⟨facts⟩ := step_drop_reasm6_facts hstep
    rw [facts.state_eq]; exact reasmV6Entries_filter hinv6 _
  | releaseHeld _ _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | expireReasm6 _ _ _ =>
    obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep
    rw [hq']; exact reasmV6Entries_filter hinv6 _
  | recv4 _ _ _ =>
    rw [(step_recv4_facts hstep).state_eq]
    exact hinv6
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


/-! ## `v6.held` specification on a rejoined IPv6 datagram -/

theorem v6_held_icmp_dispatch (h : fictionet_proto_ip.ipv6.Packet) (at_ : Usize)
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
  ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State), IpInv0 mem c e4 e6 g4 g6 s q →
    ∃ t : Pmtu6Snapshot P6,
      v6.released mem s.host unit = ok { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned } ∧
      Pmtu6Related mem { s.host with pmtu6 := t.arena, has_pmtu6 := t.learned }
        q.pmtu6Slots c.mtu.val (IpLayerPmtu.pmtuPaths t.val) ∧
      (match x with
       | .packetTooBig mtu' q0 => ∀ sent,
           cachedTooBig6 q.pmtu6Slots (q.cfg6 (hostOf c e4 e6 g4 g6)) q.paths s.host.now.val (Whole.key6 q0) mtu'.toNat sent
             { q.paths with paths := IpLayerPmtu.pmtuPaths t.val }
       | _ => t.arena = s.host.pmtu6 ∧ t.learned = s.host.has_pmtu6 ∧
           IpLayerPmtu.pmtuPaths t.val = q.paths.paths)

/-- `v6.released` leaves every host as it is for `unit` (a datagram for a
transport). -/
def V6ReleasedKeeps (unit : Slice U8) : Prop :=
  ∀ {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6), v6.released mem host unit = ok host

/-- The `ICMPv6` message at `pos` of the packet `p` has no error and reads as
`x` (RFC 4443 2.3, 2.4). -/
def Icmp6Reads (p : Bytes) (pos : Nat) (x : Icmp6Message) : Prop :=
  icmp6Meaning (slice p pos (limit6 p - pos)) = some x ∧
  ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p pos (limit6 p - pos)) e

/-- `v6.released` on a unit whose `ICMPv6` message at `at_` reads as `om`: a
Packet Too Big goes to `v6.too_big` with the host's clock, anything else
leaves the host as it is. -/
theorem v6_released_icmp_dispatch
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
theorem v6_released_transport
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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

theorem reasm_not_acc_of_decode_err (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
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
  have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 b hfitw hno_mj
  cases hcw : (ipv6Walk Ipv6Walk.C b).result with
  | error errs => exact hto_wf.error errs hcw pr pos hwf_u
  | ok tl =>
    cases tl with
    | ipsec pr' at' =>
      obtain ⟨h5051, hwk⟩ := hto_wf.ipsec pr' at' hcw
      rw [hwk] at hwf_u; injection hwf_u with h1 _; rw [← h1]; exact h5051
    | noNext at' => have hwk := hto_wf.no_next at' hcw; rw [hwk] at hwf_u; cases hwf_u
    | fragmentData at' => obtain ⟨_, _, hwk⟩ := hto_wf.fragment at' hcw; rw [hwk] at hwf_u; cases hwf_u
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

end IpLayerV6
