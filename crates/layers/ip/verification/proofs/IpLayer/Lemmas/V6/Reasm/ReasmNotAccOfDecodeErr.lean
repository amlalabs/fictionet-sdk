import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.FragEvent4
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V6.TooBig
import IpLayer.Top.HostSettings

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
    chainUpperBy true (v6NextHeader z.invoking) 40 (slice z.invoking 40 (v6ErrorInspectLength z.invoking - 40)) =
      (chainUpperBy true z.nextHeader 0 (z.invoking.drop (z.header.length + 8))).map
        (fun pr => (pr.1, pr.2 + z.header.length + 8))

/-- The existing live-admission certificate extends the stored packet facts. -/
structure V6ZeroOk (cfg : HostConfig) (z : FictionetSpec.Ip.Host.Zero) : Prop
    extends V6ZeroStored (protocolConfig6 cfg) z where
  headerAddr : Addressed6 cfg z.header
  invAddr : Addressed6 cfg z.invoking

/-- The native host's protocol profile is independent of its configured
addresses, routes and groups. Stored facts survive those changes without
asserting that either old packet is still addressed to the current host. -/
theorem V6ZeroOk.stored_for_host {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128} {z : FictionetSpec.Ip.Host.Zero}
    (saved : V6ZeroOk (hostOf c e4 e6 g4 g6) z)
    (c' : Config) (e4' : List Cidr4) (e6' : Addresses6) (g4' : List U32) (g6' : List U128) :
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

abbrev ReasmV6Stored (protocol : FictionetSpec.Ip.Ipv6Config) :=
  ReasmV6Entries (V6ZeroStored protocol)

/-- What holds of the IPv6 reassemblies in every state: the stored packet facts, not that the
first fragment is still addressed to the host (`V6ZeroOk`). The link's reports may take that
address away while the reassembly waits: `Whole.Reconfigured` keeps the reassemblies. -/
abbrev ReasmV6Inv (cfg : HostConfig) := ReasmV6Stored (protocolConfig6 cfg)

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
  h

/-- Retained packet facts are unconditional. Live admission is preserved
only when it held for the original table. -/
abbrev ReasmV6Carried (cfg : HostConfig) (live : Prop)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) : Prop :=
  ReasmV6Stored (protocolConfig6 cfg) qr ∧ (live → ReasmV6Inv cfg qr)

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
    (admitted : live → ∀ z, r.zero = some z → V6ZeroStored (protocolConfig6 cfg) z)
    (positive : ∀ f ∈ r.fragments, f.start < f.finish)
    (keyed : ∀ z, r.zero = some z → ∀ source destination ident,
      k = .v6 source destination ident → destination6 z.header = destination) :
    ReasmV6Carried cfg live (qr ++ [(k, r)]) :=
  ⟨reasmV6Entries_append_v6 entries.1 stored positive keyed,
    fun input => reasmV6Entries_append_v6 (entries.2 input) (admitted input) positive keyed⟩


theorem reasmV6Inv_stored_for_host {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
    {g4 : List U32} {g6 : List U128}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (saved : ReasmV6Inv (hostOf c e4 e6 g4 g6) qr)
    (c' : Config) (e4' : List Cidr4) (e6' : Addresses6) (g4' : List U32) (g6' : List U128) :
    ReasmV6Stored (protocolConfig6 (hostOf c' e4' e6' g4' g6')) qr :=
  saved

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
    (hnotWhole : ∀ t k p g pos fld, ev ≠ .completeReasmFrag6 t k p g pos fld)
    (hinv6 : ReasmV6Entries zeroOk q.reasm) :
    ReasmV6Entries zeroOk q'.reasm := by
  cases ev with
  | frag6 t p g pos fld => exact absurd rfl (hnot6 t p g pos fld)
  | completeReasmFrag6 t k p g pos fld => exact absurd rfl (hnotWhole t k p g pos fld)
  | frag4 now p link =>
    obtain ⟨_, _, _, _, _, _, r', _, hq'⟩ := hstep
    rcases hq' with ⟨_, hq'⟩ | ⟨_, hq'⟩ <;> (
      rw [hq']; intro k0 r0 hm hv6
      rcases Whole.mem_keep hm with hm | hpair
      · exact hinv6 k0 r0 hm hv6
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        obtain ⟨_, _, _, hk6⟩ := hv6
        cases hk6)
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
    obtain ⟨facts⟩ := step_complete_reasm6_facts hstep
    rw [facts.state_eq]; exact reasmV6Entries_filter hinv6 _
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
  | refused => exact hstep.elim
  | send4Unsent _ _ _ _ _ _ _ => obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send4Refused _ _ _ _ => obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send6Unsent _ _ _ _ _ _ => obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send6Refused _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | errorBack _ _ => rw [hstep]; exact hinv6
  | maxSizes _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | reject6 _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | icmp4 _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | icmp6 _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | handBack4 _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | handBack6 _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send4 _ _ _ _ _ _ => obtain ⟨_, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send6 _ _ _ _ => obtain ⟨_, _, _, _, _, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | out _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hq'⟩ := hstep
    have hqr : q'.reasm = q.reasm := by
      split at hq'
      · rw [hq']
      · obtain ⟨_, _, _, rfl⟩ := hq'; rfl
    rw [hqr]; exact hinv6
  | outUnsent _ _ => obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | outTooBig _ _ => obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | linkUnreachable _ _ => obtain ⟨-, _, -, hq'⟩ := hstep; rw [hq']; exact hinv6
  | linkMtu _ | linkAddress _ | setAcquiring4 _ => rw [hstep]; exact hinv6
  | setLoopback _ | setAnyIp _ | setGateway4 _ _ => rw [hstep]; exact hinv6
  | setReassemblyTimeout _ _ => rw [FictionetSpec.Ip.Host.Whole.step_setReassemblyTimeout hstep]; exact hinv6
  | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
    obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | pathTooBig _ _ =>
    obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | age _ _ _ =>
    obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6

/-- So does the loss of a message. -/
theorem reasmV6Entries_of_lossy {zeroOk : FictionetSpec.Ip.Host.Zero → Prop} {grows : Prop}
    {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.LossyStep grows cfg ch q ev q') (fragment : ∀ t p g pos fld, ev ≠ .frag6 t p g pos fld)
    (whole : ∀ t k p g pos fld, ev ≠ .completeReasmFrag6 t k p g pos fld) (entries : ReasmV6Entries zeroOk q.reasm) :
    ReasmV6Entries zeroOk q'.reasm := by
  obtain step | ⟨lost, _, rfl, -, loses⟩ := step
  · exact reasmV6Entries_of_step step fragment whole entries
  · cases lost with
    | answer => rw [loses.2.2.2]; exact entries
    | handedBack => rw [loses.2.2]; exact entries
    | completed =>
      obtain step | step := loses.1
      all_goals exact (reasmV6Entries_of_step (q := q.full) step nofun nofun entries :)
    | ended => rw [loses.2.2]; exact reasmV6Entries_filter entries _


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

/-- The `ICMPv6` message at `pos` of the packet `p` has no error and reads as
`x` (RFC 4443 2.3, 2.4). -/
def Icmp6Reads (p : Bytes) (pos : Nat) (x : Icmp6Message) : Prop :=
  icmp6Meaning (slice p pos (limit6 p - pos)) = some x ∧
  ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p pos (limit6 p - pos)) e

end IpLayerV6
