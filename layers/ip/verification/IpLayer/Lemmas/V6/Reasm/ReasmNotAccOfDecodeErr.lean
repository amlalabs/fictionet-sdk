import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.V6.ProblemReport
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


theorem reasmV6Inv_stored_for_host {c : Config} {e4 : List Cidr4} {e6 : List Cidr6}
    {g4 : List U32} {g6 : List U128}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (saved : ReasmV6Inv (hostOf c e4 e6 g4 g6) qr)
    (c' : Config) (e4' : List Cidr4) (e6' : List Cidr6) (g4' : List U32) (g6' : List U128) :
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
    (hinv6 : ReasmV6Entries zeroOk q.reasm) :
    ReasmV6Entries zeroOk q'.reasm := by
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
  | dropFull4 _ _ _ =>
    rw [(step_drop_full4_facts hstep).state_eq]
    exact hinv6
  | dropFull6 _ _ _ =>
    obtain ⟨_, facts⟩ := step_drop_full6_facts hstep
    rw [facts.state_eq]; exact hinv6
  | recv6 _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send4Unsent _ _ _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send4Refused _ _ _ _ => obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | send6Unsent _ _ _ _ _ _ => obtain ⟨_, hq'⟩ := hstep; rw [hq']; exact hinv6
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
    obtain ⟨_, _, _, _, _, _, _, hq'⟩ := hstep
    have hqr : q'.reasm = q.reasm := by
      split_ifs at hq' <;> [rw [hq']; (obtain ⟨_, _, _, hq''⟩ := hq'; rw [hq''])]
    rw [hqr]; exact hinv6
  | outUnsent _ _ => obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | outTooBig _ _ => obtain ⟨_, _, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | linkUnreachable _ | linkMtu _ | linkAddress _ | setAcquiring4 _ => rw [hstep]; exact hinv6
  | setLoopback _ | setAnyIp _ | setGateway4 _ _ => rw [hstep]; exact hinv6
  | setReassemblyTimeout _ _ => rw [FictionetSpec.Ip.Host.Whole.step_setReassemblyTimeout hstep]; exact hinv6
  | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
    obtain ⟨_, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | pathTooBig _ _ =>
    obtain ⟨_, _, _, hq'⟩ := hstep; rw [hq']; exact hinv6
  | age _ _ _ =>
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

/-- The `ICMPv6` message at `pos` of the packet `p` has no error and reads as
`x` (RFC 4443 2.3, 2.4). -/
def Icmp6Reads (p : Bytes) (pos : Nat) (x : Icmp6Message) : Prop :=
  icmp6Meaning (slice p pos (limit6 p - pos)) = some x ∧
  ∀ e, ¬ Icmp6HasError (addr6 (source6 p)) (addr6 (destination6 p)) (slice p pos (limit6 p - pos)) e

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
            · exact walkOptions_soft_only cfg (decide (nh = nhHopByHop)) pos basePl _ (pos + 2) _ (le_refl _) e he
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

/-- When the walk ends at an upper layer, the errors beside it are ones the host passes over. -/
theorem soft_of_upper (b : Bytes) (pr at_ : Nat) (upper : (ipv6Walk Ipv6Walk.C b).result = .ok (.upper pr at_)) :
    ∀ e ∈ (ipv6Walk Ipv6Walk.C b).soft, PassedOver e := by
  unfold ipv6Walk at upper ⊢
  split_ifs at upper ⊢
  · dsimp only at upper
    split at upper <;> cases upper
  · exact reasm_walkChain_upper_soft_only _ _ _ _ _ _ _ _ _ _ _ (le_refl _) upper

/-- A packet whose Hop-by-Hop header should carry its Payload Length and does not: the RFC walk ends in
an error or a discard. -/
theorem walk_of_missing_jumbo (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128) (b : Bytes)
    (hmj : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) :
    let wk := walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true
    (∀ pr pos, wk ≠ .upper pr pos) ∧ ∀ pos field, wk ≠ .fragment pos field := by
  constructor <;> intro x y hwf_u
  all_goals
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
    · rw [v6_if_t h48] at hwalk_u; split at hwalk_u <;> cases hwalk_u
    · rw [v6_if_f h48, v6_if_f hne43] at hwalk_u
      cases ho : options (hostOf c e4 e6 g4 g6) b (multicast6 (destination6 b))
          (byteAt b 6 == 0) (8 + 8 * byteAt b (40 + 1) - 2) (40 + 2)
          (40 + (8 + 8 * byteAt b (40 + 1))) <;>
        (rw [ho] at hwalk_u; cases hwalk_u)

theorem reasm_not_acc_of_decode_err (c : Config) (e4 : List Cidr4) (e6 : List Cidr6)
    (g4 : List U32) (g6 : List U128) (b : Bytes) (refusal : fictionet_proto_ip.ipv6.Error)
    (herr_c : match refusal with
      | .OptionLimit q => ipv6OptionLimitAt Ipv6Walk.C 8 b = some q.val
      | _ => match Ipv6Walk.spec6 refusal with | some err => Ipv6HasError Ipv6Walk.C b err | none => False) :
    ∀ pr pos, Accepted6 (hostOf c e4 e6 g4 g6) b pr pos → pr = 50 ∨ pr = 51 := by
  intro pr pos ⟨⟨h40w, hv6w, hfitw⟩, _, hwf_u⟩
  by_cases hopt : ∃ q, refusal = .OptionLimit q
  · obtain ⟨q, rfl⟩ := hopt
    exact (walkFrom_not_reached_of_optionLimit c e4 e6 g4 g6 b hfitw h40w hv6w herr_c (by rw [hwf_u]; trivial)).elim
  have herr_ex : ∃ err, Ipv6Walk.spec6 refusal = some err ∧ Ipv6HasError Ipv6Walk.C b err := by
    cases refusal with
    | OptionLimit q => exact absurd ⟨q, rfl⟩ hopt
    | Truncated | BadVersion | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ | JumboMalformed _ => exact ⟨_, rfl, herr_c⟩
  obtain ⟨err, hspec, herr_c⟩ := herr_ex
  have hrest : v6EarlyHbhError Ipv6Walk.C b = some err ∨
      (b.length ≥ 40 + v6PacketPayloadLength b ∧
       (err ∈ (ipv6Walk Ipv6Walk.C b).soft ∨
        ∃ es, (ipv6Walk Ipv6Walk.C b).result = .error es ∧ err ∈ es)) := by
    cases refusal with
    | OptionLimit q => exact absurd ⟨q, rfl⟩ hopt
    | Truncated =>
      simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec; subst hspec
      exfalso; unfold Ipv6HasError at herr_c
      have hfitw' : 40 + v6PacketPayloadLength b ≤ b.length := hfitw
      rcases herr_c with hlt | ⟨_, _, hlt⟩ <;> omega
    | BadVersion =>
      simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec; subst hspec
      exfalso; unfold Ipv6HasError at herr_c; exact herr_c.2 hv6w
    | ExtOverrun _ | FragmentCut _ | OptionOverrun _
    | OptionUnrecognized _ _ | HopByHopMisplaced _ | RoutingUnrecognized _
    | FragmentMisaligned | FragmentTooLong _ | FirstFragmentIncomplete
    | IpsecMalformed _ | JumboMalformed _ =>
      simp only [Ipv6Walk.spec6, Option.some.injEq] at hspec; subst hspec
      exact herr_c.2.2
  have hno_mj : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) :=
    fun hmj => (walk_of_missing_jumbo c e4 e6 g4 g6 b hmj).1 _ _ hwf_u
  cases hlim_at : ipv6OptionLimitAt Ipv6Walk.C 8 b with
  | some q => exact (walkFrom_not_reached_of_optionLimit c e4 e6 g4 g6 b hfitw h40w hv6w hlim_at (by rw [hwf_u]; trivial)).elim
  | none =>
  have hto_wf := walkChain_to_walkFrom c e4 e6 g4 g6 b hfitw hno_mj h40w hv6w hlim_at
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
          rcases hsoft with ⟨_, h⟩ | ⟨_, h⟩ <;> (subst h; cases refusal <;> simp [Ipv6Walk.spec6] at hspec)
        · rw [hcw] at heq; cases heq

/-- The errors of a packet whose walk ends at a Fragment header. -/
theorem fragment_error_of_decode (c : Config) (e4 : List Cidr4) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (b : Bytes) (e : Ipv6Error) (herr : Ipv6HasError Ipv6Walk.C b e) (well : WellFormed6 b) {pos field : Nat}
    (hw : walkFrom (hostOf c e4 e6 g4 g6) b (limit6 b) (byteAt b 6) 40 6 true = .fragment pos field) : FragmentError e := by
  obtain ⟨h40, hv6, hfit⟩ := well
  have hno_mj : ¬ (v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ v6ValidJumboField b = none) :=
    fun hmj => (walk_of_missing_jumbo c e4 e6 g4 g6 b hmj).2 _ _ hw
  have within : ipv6OptionLimitAt Ipv6Walk.C 8 b = none := by
    cases limit : ipv6OptionLimitAt Ipv6Walk.C 8 b with
    | none => rfl
    | some _ => exact (walkFrom_not_reached_of_optionLimit c e4 e6 g4 g6 b hfit h40 hv6 limit (by rw [hw]; trivial)).elim
  have errors := (walkChain_to_walkFrom c e4 e6 g4 g6 b hfit hno_mj h40 hv6 within).fragment_error pos field hw
  have rest : v6EarlyHbhError Ipv6Walk.C b = some e ∨
      (b.length ≥ 40 + v6PacketPayloadLength b ∧ (e ∈ (ipv6Walk Ipv6Walk.C b).soft ∨
        ∃ es, (ipv6Walk Ipv6Walk.C b).result = .error es ∧ e ∈ es)) := by
    have hfit' : 40 + v6PacketPayloadLength b ≤ b.length := hfit
    cases e with
    | truncated => exfalso; unfold Ipv6HasError at herr; rcases herr with hlt | ⟨_, _, hlt⟩ <;> omega
    | badVersion => exfalso; unfold Ipv6HasError at herr; exact herr.2 hv6
    | _ => exact herr.2.2
  rcases rest with early | ⟨_, found⟩
  · unfold v6EarlyHbhError at early
    by_cases hc : v6PayloadLength b = 0 ∧ v6NextHeader b = nhHopByHop ∧ b.length ≥ 48 + 8 * byteAt b 41
    · rw [v6_if_t hc] at early
      unfold ipv6Walk at errors; rw [v6_if_f hno_mj, hc.2.1, hc.1] at errors
      unfold walkChain at errors
      have hne59 : ¬ (nhHopByHop = nhNoNext) := by decide
      have hne0f : ¬ (nhHopByHop = nhHopByHop ∧ ¬ true = true) := by decide
      have hisext : nhHopByHop = nhHopByHop ∨ nhHopByHop = nhDestination ∨ nhHopByHop = nhRouting := Or.inl rfl
      have hne43 : ¬ (nhHopByHop = nhRouting) := by decide
      rw [v6_if_f hne59, v6_if_f hne0f, v6_if_t hisext] at errors
      by_cases hl2 : (v6Payload b).length < 2
      · rw [v6_if_t hl2] at errors
        exact (errors (.extOverrun 6) (.inr ⟨_, rfl, List.mem_singleton.mpr rfl⟩)).elim
      · rw [v6_if_f hl2] at errors
        by_cases hfit8 : 8 + 8 * byteAt (v6Payload b) 1 ≤ (v6Payload b).length
        · simp only [hfit8, ↓reduceDIte] at errors; rw [v6_if_f hne43] at errors
          have hb41 : byteAt (v6Payload b) 1 = byteAt b 41 := by
            unfold v6Payload slice byteAt
            rw [List.getElem?_take_of_lt (by unfold v6Payload slice at hl2; rw [List.length_take, List.length_drop] at hl2; omega),
                List.getElem?_drop]
          have hsl42 : slice (v6Payload b) 2 (8 + 8 * byteAt (v6Payload b) 1 - 2) = slice b 42 (6 + 8 * byteAt b 41) := by
            rw [hb41]; unfold v6Payload slice
            rw [List.drop_take, List.take_take, List.drop_drop]
            have hle8 : 8 + 8 * byteAt b 41 ≤ v6PacketPayloadLength b := by
              rw [hb41] at hfit8; unfold v6Payload slice at hfit8; rw [List.length_take, List.length_drop] at hfit8; omega
            congr 1; omega
          rw [hsl42, show decide True = true from rfl, show (40 : Nat) + 2 = 42 from rfl, early] at errors
          exact errors e (.inr ⟨_, rfl, List.mem_singleton.mpr rfl⟩)
        · simp only [hfit8, ↓reduceDIte] at errors
          exact (errors (.extOverrun 41) (.inr ⟨_, rfl, List.mem_singleton.mpr rfl⟩)).elim
    · rw [v6_if_f hc] at early; cases early
  · exact errors e found

end IpLayerV6
