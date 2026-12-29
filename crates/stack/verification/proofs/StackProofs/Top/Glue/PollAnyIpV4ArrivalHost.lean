import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNativeIpAdmissionSlot
import StackProofs.Top.Glue.PollNativeRoutedLiftBase
import IpLayer.Top.Admission.Arrive4
import IpLayer.Top.Admission.Words4
import IpLayer.Top.Error4.EndReply
import IpLayer.Top.Runs.Counted4
import StackProofs.Top.Glue.PollEntryIpNativeRouted

/-! # The host and the event of an IPv4 arrival, with `any_ip` on or off

`hostTaking4` is the configured host, and beside its own addresses the datagram's destination when
the stack takes that in and accepts the datagram's source. With nothing taken in the event is the
one there was. Else it is `.taken`, with the address and the clock at which the routes take it in. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop IpLayerV4 IpLayerSix IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory} {c₀ c : Config} {e4 : List Cidr4} {e6 : Addresses6} {g4 : List U32}
  {g6 : List U128} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {s : StackDriven.IpState im} {q q' : Whole.State} {st : IpEvolvedState}

/-- What the stack takes in for the IPv4 datagram `p`. -/
def takenFor4 (host : StackDifftest.StackHost im) (p : List UInt8) : TakenAddress :=
  (ipAdmissionView host).arrivesFor4 (wireSource4 p) (wireDestination4 p)

/-- The configured host, with what the stack takes in for the IPv4 datagram `p` among its own. -/
def hostTaking4 (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (g4 : List U32) (g6 : List U128)
    (host : StackDifftest.StackHost im) (p : List UInt8) : HostConfig :=
  hostConfigTaking (hostOf c e4 e6 g4 g6) (takenFor4 host p)

/-- Only an IPv4 address is taken in for an IPv4 datagram: its destination, not held, with its
source none of the host's own unless the host talks to itself. -/
theorem takenFor4_named {host : StackDifftest.StackHost im} {p : List UInt8} :
    (takenFor4 host p).v6 = none ∧ ((takenFor4 host p).v4 = none → takenFor4 host p = {}) ∧
    ∀ d, (takenFor4 host p).v4 = some d → d = wireDestination4 p ∧
      (ipAdmissionView host).takes4 d = true ∧ (ipAdmissionView host).holds4 d = false ∧
      (host.config.loopback = true ∨ (ipAdmissionView host).holds4 (wireSource4 p) = false) := by
  unfold takenFor4 IpAdmissionView.arrivesFor4 IpAdmissionView.takenFrom4
  split
  · rename_i open_
    split
    · rename_i both
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at open_ both
      refine ⟨rfl, (fun no => by cases no), fun d named => ?_⟩
      cases named
      exact ⟨rfl, both.1, both.2, open_.2⟩
    · exact ⟨rfl, fun _ => rfl, fun _ no => by cases no⟩
  · exact ⟨rfl, fun _ => rfl, fun _ no => by cases no⟩

/-- The stack's reading under the routed invariant. -/
theorem IpNativeEvolvedInv.reading (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    IpAdmissionReads (ipMem im) s.host (ipAdmissionView s.host) ∧
    (ipAdmissionView s.host).config = c ∧
    (ipAdmissionView s.host).addresses4 = e4 ∧
    (ipAdmissionView s.host).tried4 = r4 := by
  obtain ⟨addrs, read, fits, taken⟩ := inv.addr4
  obtain rfl : addrs = s.host.v4.to_slice := (Library.ok_inj read).symm
  obtain ⟨addrs6, read6, fits6, _⟩ := inv.addr6
  obtain rfl : addrs6 = s.host.v6.to_slice := (Library.ok_inj read6).symm
  exact ⟨ipAdmissionView_reads s.host (by simpa using fits) (by simpa using fits6), inv.cfgEq,
    by simpa [ipAdmissionView] using taken, inv.routes4Take⟩

/-- The stack's reading, its routes in the order tried, is IP's own. -/
theorem IpNativeEvolvedInv.view_eq (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) :
    (ipAdmissionView s.host).inOrder = hostView c e4 e6 r4 r6 s.host := inv.routed.view_eq inv.reading.1

/-- The stack takes in for a datagram what IP does for its source and destination. -/
theorem IpNativeEvolvedInv.takenFor4_eq (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : List UInt8}
    {source destination : U32} (from_ : source.val = v4Src p) (to_ : destination.val = v4Dst p) :
    takenFor4 s.host p = (hostView c e4 e6 r4 r6 s.host).arrivesFor4 source destination := by
  unfold takenFor4
  rw [← IpAdmissionView.arrivesFor4_inOrder, inv.view_eq, show wireSource4 p = source from word4_of from_, show wireDestination4 p = destination from word4_of to_]

/-- The stack takes in for a datagram what the state of the relation does at its clock. -/
theorem takenFor4_state {c₀ : Config} {st : IpEvolvedState} (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (host : st.hostConfig c₀ = hostOf c e4 e6 g4 g6) (anyIp : st.anyIp = c.any_ip)
    (addresses : st.addrs4 = e4) (routes : st.tried4 = r4) (p : List UInt8) :
    takenFor4 s.host p = st.takenFor4 s.host.now p := by
  obtain ⟨_, config, held, listed⟩ := inv.reading
  refine (IpEvolvedState.takenFor4_view (view := ipAdmissionView s.host) (by rw [config]; exact anyIp.symm)
    (held.trans addresses.symm) (listed.trans routes.symm) ?_ p).symm
  rw [config]
  exact (Bool.not_inj (congrArg HostConfig.rejectOwnSource4 host)).symm

open scoped Classical in
/-- The native address class of a datagram is the RFC one at the wider host. -/
theorem class4_words (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : List UInt8} (long : 20 ≤ p.length)
    {source destination : U32} (from_ : source.val = v4Src p) (to_ : destination.val = v4Dst p)
    (link : fictionet_interface_packets.LinkCast) :
    let cfg := hostTaking4 c e4 e6 g4 g6 s.host p
    ∃ cast, v4.Host.addressed4 (ipMem im) s.host source destination link = ok cast ∧
      cast ≠ .Acquiring ∧ (cast ≠ .Not ↔ Addressed4 cfg p (castOf link)) ∧
      (cast = .Ours ↔ Addressed4 cfg p (castOf link) ∧ cfg.local4 (destination4 p) = true ∧ link ≠ .Broadcast) ∧
      (cast = .Broadcast ↔ Addressed4 cfg p (castOf link) ∧ IsBcast4 e4 destination ∧ ¬ IsLocal4 e4 destination) ∧
      (cast = .Multicast ↔ Addressed4 cfg p (castOf link) ∧ IsGroup4 g4 destination ∧
        ¬ IsLocal4 e4 destination ∧ ¬ IsBcast4 e4 destination) := by
  obtain ⟨reads, config, held, _⟩ := inv.reading
  have found := addressed4_taking (mtu := 1280#usize) (timeout := c.reassembly_timeout_ms) (e6 := e6) (g4 := g4) (g6 := g6) reads
    (by rw [config, held]; exact inv.cfgOk.at1280) inv.groups4Len inv.groups4Take long from_ to_ link
  rw [config, held] at found
  unfold hostTaking4 takenFor4
  rw [show wireSource4 p = source from word4_of from_, show wireDestination4 p = destination from word4_of to_]
  exact found

/-- The native address class of a parsed datagram is the RFC one at the wider host. -/
theorem class4_hostTaking4 (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Slice U8}
    {header : fictionet_proto_ip.ipv4.Header} (info : TakenPost p header)
    (link : fictionet_interface_packets.LinkCast) :
    let cfg := hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)
    ∃ cast, v4.Host.addressed4 (ipMem im) s.host header.source header.destination link = ok cast ∧
      cast ≠ .Acquiring ∧ (cast ≠ .Not ↔ Addressed4 cfg (wire p.val) (castOf link)) ∧
      (cast = .Ours ↔ Addressed4 cfg (wire p.val) (castOf link) ∧
        cfg.local4 (destination4 (wire p.val)) = true ∧ link ≠ .Broadcast) ∧
      (cast = .Broadcast ↔ Addressed4 cfg (wire p.val) (castOf link) ∧
        IsBcast4 e4 header.destination ∧ ¬ IsLocal4 e4 header.destination) ∧
      (cast = .Multicast ↔ Addressed4 cfg (wire p.val) (castOf link) ∧ IsGroup4 g4 header.destination ∧
        ¬ IsLocal4 e4 header.destination ∧ ¬ IsBcast4 e4 header.destination) := class4_words inv info.well_formed.1 info.source_eq info.destination_eq link

/-- What the configured host accepts the wider one accepts. -/
theorem addressed4_wider {cfg : HostConfig} {address : TakenAddress} {p : List UInt8}
    {link : StackBoundary.LinkCast} (addressed : Addressed4 cfg p link) :
    Addressed4 (hostConfigTaking cfg address) p link := by
  obtain ⟨destined, source, broadcast⟩ := addressed
  refine ⟨?_, ?_, broadcast⟩
  · unfold destined4 at destined ⊢
    simp only [Bool.and_eq_true, Bool.or_eq_true] at destined ⊢
    refine ⟨destined.1, ?_⟩
    rcases destined.2 with (own | wide) | group
    · exact .inl (.inl (by show (_ || _) = true; rw [own]; rfl))
    · exact .inl (.inr wide)
    · exact .inr group
  · unfold validSource4InProfile at source ⊢
    simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff] at source ⊢
    refine ⟨source.1, ?_⟩
    cases named : address.v4 with
    | none =>
      rcases source.2 with open_ | other
      · left; show (_ && _) = false; rw [open_]; rfl
      · right
        show (_ || address.names4 _) = false
        rw [other, TakenAddress.names4, named]; rfl
    | some d => left; show (_ && address.v4.isNone) = false; rw [named]; simp

/-- The event of the model step `ev` at the clock `t`, with `address` taken in and the static IPv4
router `sg4` selected. -/
def arrivalEv4 (ev : Whole.Ev) (t : U64) (address : TakenAddress) (sg4 : Option U32) :
    IpNativeRoutedEv :=
  match address.v4, sg4 with
  | some _, _ => .evolved (.taken ev t address sg4 none)
  | none, some _ => .evolved (.routed ev t.val sg4 none)
  | none, none => .evolved (.normal ev)

/-- The event shows what the model step shows, whatever was taken in. -/
theorem arrivalEv4_reads (ev : Whole.Ev) (t : U64) (address : TakenAddress) (sg4 : Option U32) :
    ipNativeRoutedBelow c₀ (arrivalEv4 ev t address sg4) =
        ipNativeRoutedBelow c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedAbove c₀ (arrivalEv4 ev t address sg4) =
        ipNativeRoutedAbove c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedUp c₀ (arrivalEv4 ev t address sg4) =
        ipNativeRoutedUp c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedDown c₀ (arrivalEv4 ev t address sg4) =
        ipNativeRoutedDown c₀ (.evolved (.normal ev)) ∧
      ipNativeRoutedTime c₀ (arrivalEv4 ev t address sg4) =
        ipNativeRoutedTime c₀ (.evolved (.normal ev)) := by
  unfold arrivalEv4
  cases address.v4 <;> cases sg4 <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- The event does to the Identification counters what the model step does. -/
theorem arrivalEv4_ids {ev : Whole.Ev} {st' : IpEvolvedState} {i i' : Whole.Ids4} (t : U64) (address : TakenAddress)
    (sg4 : Option U32) (ids : IpLayerId4.IdsStep c₀ st.q i ev st'.q i') :
    RoutedIds c₀ st i (arrivalEv4 ev t address sg4) st' i' := by
  unfold arrivalEv4
  cases address.v4 <;> cases sg4 <;> exact ids

/-- What the stack takes in for a datagram, the state of the relation may take in at its clock. -/
theorem takenFor4_taking (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (host : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (anyIp : st.anyIp = c.any_ip) (addresses : st.addrs4 = e4) (routes : st.tried4 = r4)
    {p : List UInt8} (datagram : Option (List UInt8))
    (about : ∀ d, datagram = some d → d = p ∧ 20 ≤ p.length) :
    ({ st with q := q } : IpEvolvedState).Taking c₀ s.host.now (takenFor4 s.host p) datagram := by
  obtain ⟨_, config, held, listed⟩ := inv.reading
  obtain ⟨no6, _, named⟩ := takenFor4_named (host := s.host) (p := p)
  have own (d : U32) : (hostOf c e4 e6 g4 g6).local4 (natBytes 4 d.val) = (ipAdmissionView s.host).holds4 d := by
    rw [hostOf_local4, IpAdmissionView.holds4, held]
    congr 1
    funext cidr
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
    exact ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h.symm), fun h => by rw [h]⟩
  refine ⟨fun d is => ?_, fun d is => (by rw [no6] at is; cases is), fun some_ d is => ?_⟩
  · obtain ⟨_, takes, free, _⟩ := named d is
    refine ⟨?_, by rw [host, own]; exact free⟩
    rw [← takes]
    exact IpEvolvedState.takes4_view (st := { st with q := q }) (view := ipAdmissionView s.host)
      (by rw [config]; exact anyIp.symm) (held.trans addresses.symm) (listed.trans routes.symm) d
  · obtain ⟨d4, is4⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨_, _, _, accepted⟩ := named d4 is4
    obtain ⟨same, long⟩ := about d is
    rw [same, host]
    have loop : (hostOf c e4 e6 g4 g6).rejectOwnSource4 = !c.loopback := rfl
    rw [loop, Bool.and_eq_false_iff]
    rcases accepted with on | none_
    · left; rw [inv.cfgEq] at on; change c.loopback = true at on; rw [on]; rfl
    · right
      have word : (wireSource4 p).val = be32 p 12 := by
        show (BitVec.ofNat 32 (be32 p 12)).toNat = _
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
        have len : (slice p 12 4).length = 4 := by simp [slice]; omega
        rw [← beNat_slice4]
        have small := beNat_lt (slice p 12 4) 0 4
        simpa using small
      have octets : source4 p = natBytes 4 (wireSource4 p).val := slice4_word (by omega) word
      rw [octets, own]; exact none_

/-- A step of the wider host is this event of the relation. -/
theorem arrivalEv4_step {ev : Whole.Ev} {t : U64} {address : TakenAddress} {sg4 : Option U32}
    (host : ({ st with q := q } : IpEvolvedState).hostConfig c₀ = hostOf c e4 e6 g4 g6)
    (ordinary : ¬ ev.Reconfig)
    (clock : t.val = q.aged ∨ ipEvolvedTime c₀ (.normal ev) = some t.val)
    (none_ : address.v4 = none → address = {})
    (taking : ({ st with q := q } : IpEvolvedState).Taking c₀ t address (arrivingDatagram ev))
    (selected : ∀ gw, sg4 = some gw →
      ∃ dst, LongestPrefixRoute4 (st.routes4.map toSpecRoute4) dst t.val (some gw.bv))
    (step : TakenStep (hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) address)
        (hostConfigWithStatic (hostOf c e4 e6 g4 g6) sg4 none) ipChoices q ev q')
    (other : endsReasm4 ev = false := by rfl)
    (quiet : ¬ ev.SetsHost := by not_sets_host)
    (stays : ({ st with q := q } : IpEvolvedState).after ev q' = { st with q := q' } := by rfl) :
    IpNativeRoutedStep c₀ { st with q := q } (arrivalEv4 ev t address sg4) { st with q := q' } := by
  rw [← stays]
  unfold arrivalEv4
  cases named : address.v4 with
  | some d =>
    refine ⟨⟨quiet, ordinary, clock, taking, selected, (fun _ no => by cases no), q', ?_, rfl⟩, IpEvolvedEv.noEnd4 other⟩
    rw [host]; exact .of_taken step
  | none =>
    rw [none_ named, hostConfigTaking_none, takenStep_self] at step
    cases sg4 with
    | none =>
      refine ⟨(IpEvolvedStep.normal quiet q' ordinary ?_), IpEvolvedEv.noEnd4 other⟩
      change Whole.Step (({ st with q := q } : IpEvolvedState).hostConfig c₀) ipChoices q ev q'
      rw [host]; exact step
    | some gw =>
      refine ⟨⟨quiet, ordinary, clock, selected, (fun _ no => by cases no), q', ?_, rfl⟩, IpEvolvedEv.noEnd4 other⟩
      rw [host]; exact .of_step step

/-- With `any_ip` off nothing is taken in. -/
theorem takenFor4_off {host : StackDifftest.StackHost im} (off : host.config.any_ip = false)
    (p : List UInt8) : takenFor4 host p = {} := by
  refine takenFor4_named.2.1 (Option.eq_none_iff_forall_ne_some.mpr fun d named => ?_)
  obtain ⟨_, takes, _, _⟩ := takenFor4_named.2.2 d named
  rw [IpAdmissionView.takes4_off off] at takes
  cases takes

/-- What is known of an address taken in for a datagram: it is the datagram's destination, a
unicast address, not held, and no broadcast address of the host. -/
theorem takenFor4_unicast {host : StackDifftest.StackHost im} {p : List UInt8} {d : U32}
    (named : (takenFor4 host p).v4 = some d) :
    d = wireDestination4 p ∧ unicastSource4 d = true ∧
      bcast4 (ipAdmissionView host).addresses4 d = false := by
  obtain ⟨is, takes, _, _⟩ := takenFor4_named.2.2 d named
  refine ⟨is, ?_, ?_⟩
  · unfold IpAdmissionView.takes4 at takes
    simp only [Bool.and_eq_true] at takes
    exact takes.1.2
  · unfold takenFor4 IpAdmissionView.arrivesFor4 at named
    split at named
    · rename_i open_
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at open_
      rw [is]; exact open_.1
    · cases named

/-- The host sends from it, too, as long as its clock and its routes stay. -/
theorem takenFor4_sent {s1 : StackDriven.IpState im} {q1 : Whole.State}
    (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q)
    (inv1 : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s1 q1)
    (still : r4 = [] ∨ s1.host.now = s.host.now) {p : List UInt8} {d : U32}
    (named : (takenFor4 s.host p).v4 = some d) :
    (ipAdmissionView s1.host).holds4 d = false ∧ (ipAdmissionView s1.host).sends4 d = true := by
  obtain ⟨_, cfg0, addrs0, routes0⟩ := inv.reading
  obtain ⟨_, cfg1, addrs1, routes1⟩ := inv1.reading
  obtain ⟨_, takes, free, _⟩ := takenFor4_named.2.2 d named
  obtain ⟨_, _, quiet⟩ := takenFor4_unicast named
  have holdsSame : (ipAdmissionView s1.host).holds4 = (ipAdmissionView s.host).holds4 := by
    funext a; unfold IpAdmissionView.holds4; rw [addrs0, addrs1]
  have takesSame : (ipAdmissionView s1.host).takes4 d = true := by
    unfold IpAdmissionView.takes4 at takes ⊢
    rw [holdsSame, cfg1, routes1]
    rw [cfg0, routes0] at takes
    rcases still with none_ | same
    · subst none_; simp [selectRoute4] at takes
    · rw [show (ipAdmissionView s1.host).stored = (ipAdmissionView s.host).stored from same]; exact takes
  refine ⟨by rw [holdsSame]; exact free, ?_⟩
  unfold IpAdmissionView.sends4
  rw [takesSame, addrs1, ← addrs0, quiet]
  simp

/-- It is no broadcast address of the host's networks, and one host's. -/
theorem takenFor4_single (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : List UInt8} {d : U32}
    (named : (takenFor4 s.host p).v4 = some d) :
    ¬ IsBcast4 e4 d ∧ d.val / 268435456 < 14 ∧ d.val / 16777216 ≠ 0 ∧ d.val / 16777216 ≠ 127 := by
  obtain ⟨_, unicast, quiet⟩ := takenFor4_unicast named
  rw [inv.reading.2.2.1] at quiet
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
  obtain ⟨⟨notZero, notLoop⟩, low⟩ := unicast
  refine ⟨?_, low, notZero, notLoop⟩
  unfold bcast4 at quiet
  rw [Bool.or_eq_false_iff, List.any_eq_false] at quiet
  rintro (top | zero | ⟨cidr, inside, short, same⟩)
  · omega
  · exact notZero (by rw [zero]; rfl)
  · exact quiet.2 cidr inside (decide_eq_true ⟨short, same⟩)

/-- A datagram the wider host accepts for an address taken in is natively the host's own. -/
theorem class4_taken (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : Slice U8}
    {header : fictionet_proto_ip.ipv4.Header} (info : TakenPost p header)
    {link : fictionet_interface_packets.LinkCast} {d : U32}
    (named : (takenFor4 s.host (wire p.val)).v4 = some d)
    (addressed : Addressed4 (hostTaking4 c e4 e6 g4 g6 s.host (wire p.val)) (wire p.val) (castOf link)) :
    v4.Host.addressed4 (ipMem im) s.host header.source header.destination link = ok .Ours ∧
      link ≠ .Broadcast := by
  obtain ⟨cast, run, nonAcquiring, accepted, ours, broadcast, multicast⟩ := class4_hostTaking4 inv info link
  obtain ⟨is, _, _, _⟩ := takenFor4_named.2.2 d named
  have to_ : header.destination = d := by rw [is]; exact (word4_of info.destination_eq).symm
  obtain ⟨narrow, low, _⟩ := takenFor4_single inv named
  rw [← to_] at narrow
  have noGroup : ¬ IsGroup4 g4 header.destination := by
    rw [to_]
    rintro (all | joined)
    · omega
    · have := (inv.cfgOk.groups4_ok d joined).1; omega
  have isOurs : cast = .Ours := by
    cases cast with
    | Ours => rfl
    | Not => exact absurd rfl (accepted.mpr addressed)
    | Acquiring => exact absurd rfl nonAcquiring
    | Broadcast => exact absurd (broadcast.mp rfl).2.1 narrow
    | Multicast => exact absurd (multicast.mp rfl).2.1 noGroup
  subst isOurs
  exact ⟨run, (ours.mp rfl).2.2⟩

/-- A destination that is the wider host's own is unicast, whether held or taken in. -/
theorem hostTaking4_local (inv : IpNativeEvolvedInv c e4 e6 r4 r6 g4 g6 s q) {p : List UInt8}
    (long : 20 ≤ p.length)
    (own : (hostTaking4 c e4 e6 g4 g6 s.host p).local4 (destination4 p) = true) :
    ¬ IsBcast4 e4 (wireDestination4 p) ∧ (wireDestination4 p).val / 2 ^ 28 < 14 ∧
      (wireDestination4 p).val / 2 ^ 24 ≠ 0 ∧ (wireDestination4 p).val / 2 ^ 24 ≠ 127 := by
  have word : (wireDestination4 p).val = be32 p 16 := by
    show (BitVec.ofNat 32 (be32 p 16)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    rw [← beNat_slice4]
    have small := beNat_lt (slice p 16 4) 0 4
    simpa using small
  have octets : destination4 p = natBytes 4 (wireDestination4 p).val := slice4_word (by omega) word
  have either : (hostOf c e4 e6 g4 g6).local4 (destination4 p) = true ∨
      (takenFor4 s.host p).names4 (destination4 p) = true := by
    have both : ((hostOf c e4 e6 g4 g6).local4 (destination4 p) ||
      (takenFor4 s.host p).names4 (destination4 p)) = true := own
    simpa using both
  rcases either with held | named
  · rw [octets, local4_hostOf_iff] at held
    exact local4_facts { c with mtu := 1280#usize, any_ip := false } e4 e6 g4 g6 inv.cfgOk.at1280 _ held
  · obtain ⟨d, is, _⟩ := (Option.any_eq_true _ _).mp (show (takenFor4 s.host p).v4.any _ = true from named)
    obtain ⟨rfl, _, _, _⟩ := takenFor4_named.2.2 d is
    exact takenFor4_single inv is

#print axioms class4_taken
#print axioms hostTaking4_local
#print axioms class4_hostTaking4
#print axioms addressed4_wider
#print axioms takenFor4_taking
#print axioms arrivalEv4_reads
#print axioms arrivalEv4_step

end StackGlue.Poll
