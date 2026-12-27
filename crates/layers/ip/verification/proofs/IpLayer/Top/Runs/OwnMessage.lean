import IpLayer.Top.Form.Draws4
import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Multicast.WriteMldPacket
import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Top.Runs.Routed

/-! # What a host owes that no packet asked for

With no packet from the link a host opens no reassembly and hands up no datagram and no error. While none
is handed back either, it owes only its group messages: IGMPv2 ones of 32 octets and MLDv2 reports of one
record, 76 octets. So a longer owed message says that a packet came, or that the layer above handed back
one it never got. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- No packet and no failure of the link is among `below`. If `kept`, no packet handed back is among
`above`. -/
structure NoPacket (kept : Prop) (below : List Whole.Below) (above : List Whole.FromTransport) : Prop where
  input : ∀ i, .input i ∉ below
  handBack : kept → ∀ p link why, .handBack p link why ∉ above

/-- The host has no reassembly open. If `kept`, it owes no message longer than an MLDv2 report of one
record. -/
structure OwesOwn (kept : Prop) (q : Whole.State) : Prop where
  reasm : q.reasm = []
  short : kept → ∀ f ∈ q.owed, f.bytes.length ≤ 76

/-- The octets of the messages owed. -/
private abbrev octets (owed : List StackBoundary.Frame) : List (List UInt8) := owed.map (·.bytes)

private theorem OwesOwn.same {kept : Prop} {q q' : Whole.State} (own : OwesOwn kept q) (reasm : q'.reasm = q.reasm)
    (same : octets q'.owed ⊆ octets q.owed) : OwesOwn kept q' where
  reasm := reasm.trans own.reasm
  short := fun kept f member => by
    obtain ⟨g, old, bytes⟩ := List.mem_map.mp (same (List.mem_map_of_mem member))
    exact bytes ▸ own.short kept g old

/-- The first message left, and nothing else changed. -/
private theorem OwesOwn.tail {kept : Prop} {q q' : Whole.State} {f : StackBoundary.Frame} (own : OwesOwn kept q)
    (front : q.owed = f :: q'.owed) (reasm : q'.reasm = q.reasm) : OwesOwn kept q' :=
  own.same reasm (by rw [front]; exact List.subset_cons_self _ _)

private theorem revalidated6_octets {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Revalidated6 cfg st owed owed') : octets owed' ⊆ octets owed := by
  induction kept with
  | nil => exact List.Subset.refl _
  | keep4 _ _ ih | keep6 _ _ _ _ _ ih => exact List.cons_subset_cons _ ih
  | drop6 _ _ _ ih => exact List.subset_cons_of_subset _ ih

private theorem revalidated4_octets {cfg : HostConfig} {st : HostPaths} {owed owed' : List StackBoundary.Frame}
    (kept : Revalidated4 cfg st owed owed') : octets owed' ⊆ octets owed := by
  induction kept with
  | nil => exact List.Subset.refl _
  | keep6 _ _ ih | keep4 _ _ _ _ ih => exact List.cons_subset_cons _ ih
  | drop4 _ _ _ ih => exact List.subset_cons_of_subset _ ih

/-- A check that keeps the octets of what it keeps. -/
private theorem filterMap_octets {check : StackBoundary.Frame → Option StackBoundary.Frame}
    (keeps : ∀ f f', check f = some f' → f'.bytes = f.bytes) (owed : List StackBoundary.Frame) :
    octets (owed.filterMap check) ⊆ octets owed := by
  intro _ member
  obtain ⟨f', kept, rfl⟩ := List.mem_map.mp member
  obtain ⟨f, old, checked⟩ := List.mem_filterMap.mp kept
  exact List.mem_map.mpr ⟨f, old, (keeps f f' checked).symm⟩

private theorem recheck_octets (view : IpAdmissionView) (version : reasm.Version) (clock : U64) (f f' : StackBoundary.Frame)
    (kept : view.recheck version clock f = some f') : f'.bytes = f.bytes := by
  cases version <;> grind [IpAdmissionView.recheck, IpAdmissionView.recheck4, IpAdmissionView.recheck6, Option.map_eq_some_iff]

private theorem recheckBoth_octets (view : IpAdmissionView) (clock : U64) (f f' : StackBoundary.Frame)
    (kept : view.recheckBoth clock f = some f') : f'.bytes = f.bytes := by
  grind [IpAdmissionView.recheckBoth, IpAdmissionView.recheck4, IpAdmissionView.recheck6, Option.map_eq_some_iff]

/-- The message of a group call has at most 76 octets. -/
private theorem MulticastCall.frameFrom_short (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    (call.frameFrom addrs4 addrs6).bytes.length ≤ 76 := by
  cases call <;>
    simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.igmpPacket_length,
      IpLayerMulticast.mldPacket_length]

variable {H : Whole.Hosts} {kept : Prop}

private abbrev rules (H : Whole.Hosts) := Whole.whole H ipChoices

private theorem step_owesOwn {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.Step cfg ipChoices q ev q')
    (none_ : NoPacket kept ((rules H).below ev) ((rules H).above ev)) (own : OwesOwn kept q) :
    OwesOwn kept q' ∧ ∀ u, .upward u ∉ (rules H).up ev := by
  have reasm := own.reasm
  cases ev
  case out =>
    obtain ⟨rest, _, front, _, _, _, _, after⟩ := step
    refine ⟨?_, fun _ => List.not_mem_nil⟩
    split at after
    · subst after; exact own.tail front rfl
    · obtain ⟨_, _, _, rfl⟩ := after; exact own.tail front rfl
  case outUnsent =>
    obtain ⟨rest, front, _, rfl⟩ := step
    exact ⟨own.tail front rfl, fun _ => List.not_mem_nil⟩
  case outTooBig =>
    obtain ⟨rest, front, _, _, rfl⟩ := step
    exact ⟨own.tail front rfl, fun _ => List.not_mem_nil⟩
  case linkUnreachable =>
    obtain ⟨_, _, rfl⟩ := step
    exact ⟨own.same rfl (List.map_subset _ fun _ member => (List.mem_filter.mp member).1), fun _ => List.not_mem_nil⟩
  case releaseHeld =>
    obtain ⟨_, _, _, _, _, _, member, _⟩ := step
    rw [reasm] at member
    cases member
  case handBack4 =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨⟨reasm, fun kept => (none_.handBack kept _ _ _ (List.mem_singleton_self _)).elim⟩,
      fun _ => List.not_mem_nil⟩
  case handBack6 owe =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨⟨by cases owe <;> exact reasm, fun kept => (none_.handBack kept _ _ _ (List.mem_singleton_self _)).elim⟩,
      fun _ => List.not_mem_nil⟩
  all_goals first
    | exact (none_.input _ (List.mem_singleton_self _)).elim
    | (simp only [Whole.Step, reasm, List.not_mem_nil, false_and, exists_false] at step; done)
    | (refine ⟨?_, ?_⟩
       · simp only [Whole.Step, Aged] at step
         repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | (rcases step with step | step))
         all_goals first
           | exact ⟨own.reasm, own.short⟩
           | (rename_i branch; rw [branch.2]; exact ⟨own.reasm, own.short⟩)
       · intro u member
         simp only [rules, Whole.whole, Rfc.ofSteps] at member
         first
           | simp at member
           | (split at member <;> contradiction))

private theorem hostStep_owesOwn {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.HostStep H ipChoices q ev q')
    (none_ : NoPacket kept ((rules H).below ev) ((rules H).above ev)) (own : OwesOwn kept q) :
    OwesOwn kept q' ∧ ∀ u, .upward u ∉ (rules H).up ev := by
  cases ev
  case linkMtu =>
    refine ⟨?_, fun _ => List.not_mem_nil⟩
    rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
    · exact ⟨own.reasm, own.short⟩
    · exact own.same rfl (revalidated6_octets kept)
  case linkAddress =>
    refine ⟨?_, fun _ => List.not_mem_nil⟩
    rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
    · exact own
    · exact own.same rfl (revalidated6_octets kept)
  case setGateway4 =>
    obtain ⟨_, _, _, kept, rfl⟩ := step
    exact ⟨own.same rfl (revalidated4_octets kept), fun _ => List.not_mem_nil⟩
  all_goals exact step_owesOwn (cfg := H.now q) step none_ own

private theorem takenStep_owesOwn {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipChoices q ev q')
    (none_ : NoPacket kept ((rules H).below ev) ((rules H).above ev)) (own : OwesOwn kept q) :
    OwesOwn kept q' ∧ ∀ u, .upward u ∉ (rules H).up ev := by
  cases ev
  case reject6 => exact (none_.input _ (List.mem_singleton_self _)).elim
  case handBack6 owe =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨⟨by cases owe <;> exact own.reasm,
      fun kept => (none_.handBack kept _ _ _ (List.mem_singleton_self _)).elim⟩, fun _ => List.not_mem_nil⟩
  case completeReasmReject6 =>
    simp only [TakenStep, own.reasm, List.not_mem_nil, false_and, exists_false] at step
  all_goals exact step_owesOwn (cfg := wide) step none_ own

/-- The rule for the IPv4 Identifications reads neither the reassemblies nor the messages owed. -/
private theorem anyIds4_owesOwn {move : Whole.State → Whole.Ev → Whole.State → Prop} {P : Prop}
    {q q' : Whole.State} {ev : Whole.Ev}
    (moves : ∀ {q q'}, move q ev q' → OwesOwn kept q → OwesOwn kept q' ∧ P)
    (step : AnyIds4 move q ev q') (own : OwesOwn kept q) : OwesOwn kept q' ∧ P := by
  obtain ⟨_, one, rfl⟩ := step
  exact (moves one ⟨own.reasm, own.short⟩).imp_left fun next => ⟨next.reasm, next.short⟩

/-- An event with no packet leaves the host owing only messages of its own while none is handed back, and
hands up no datagram and no error. -/
private theorem ipNativeRoutedStep_owesOwn {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv}
    (step : IpNativeRoutedStep c₀ st e st')
    (none_ : NoPacket kept (ipNativeRoutedBelow c₀ e) (ipNativeRoutedAbove c₀ e)) (own : OwesOwn kept st.q) :
    OwesOwn kept st'.q ∧ ∀ u, .upward u ∉ ipNativeRoutedUp c₀ e := by
  have reasm := own.reasm
  cases e with
  | orderedExpire4 =>
    simp only [IpNativeRoutedStep, RoutedOver, reasm, List.not_mem_nil, false_and, exists_false] at step
  | routedRedirect4 now k =>
    cases k with
    | none => exact (none_.input _ (List.mem_singleton_self _)).elim
    | some k => simp only [IpNativeRoutedStep, RoutedOver, reasm, List.not_mem_nil, false_and, exists_false] at step
  | evolved ev =>
    obtain ⟨step, -, -⟩ := step
    cases ev with
    | normal ev =>
      obtain ⟨⟨-, q', step, rfl⟩, -⟩ := step
      exact anyIds4_owesOwn (hostStep_owesOwn (H := st.hosts c₀) · none_) step own
    | routed ev =>
      obtain ⟨-, -, -, -, -, q', step, rfl⟩ := step
      exact anyIds4_owesOwn (step_owesOwn (H := st.hosts c₀) · none_) step own
    | taken ev =>
      obtain ⟨-, -, -, -, -, -, q', step, rfl⟩ := step
      exact anyIds4_owesOwn (takenStep_owesOwn (H := st.hosts c₀) · none_) step own
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨transient, step, rfl⟩, rfl⟩ := step
      obtain ⟨next, up⟩ := anyIds4_owesOwn (step_owesOwn (H := st.hosts c₀) · none_) step ⟨own.reasm, own.short⟩
      exact ⟨⟨next.reasm, next.short⟩, up⟩
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, step, rfl⟩, rfl⟩ := step
      obtain ⟨next, up⟩ := step_owesOwn (H := st.hosts c₀) step none_ ⟨own.reasm, own.short⟩
      exact ⟨⟨next.reasm, next.short⟩, up⟩
    | commit =>
      obtain ⟨_, rfl⟩ := step
      exact ⟨own.same rfl (filterMap_octets (recheckBoth_octets _ _) _), fun _ => List.not_mem_nil⟩
    | setting ev =>
      cases ev with
      | anyIp =>
        obtain ⟨_, rfl⟩ := step
        exact ⟨own.same rfl (filterMap_octets (recheckBoth_octets _ _) _), fun _ => List.not_mem_nil⟩
      | group change =>
        obtain ⟨_, _, _, rfl⟩ := step
        refine ⟨⟨own.reasm, fun kept f member => ?_⟩, fun _ => List.not_mem_nil⟩
        rcases List.mem_append.mp member with old | new
        · exact own.short kept f old
        · split at new
          · rw [List.mem_singleton.mp new]; exact change.call.frameFrom_short _ _
          · cases new
      | timeout ms ok =>
        obtain ⟨q', step, rfl⟩ := step
        obtain ⟨next, up⟩ := hostStep_owesOwn (H := st.hosts c₀) step none_ own
        exact ⟨next, by cases ok <;> exact up⟩
    | configuredOut =>
      obtain ⟨rest, front, _, _, _, rfl⟩ := step
      exact ⟨own.tail front rfl, fun _ => List.not_mem_nil⟩
    | configuredOutUnsent =>
      obtain ⟨rest, front, _, _, rfl⟩ := step
      exact ⟨own.tail front rfl, fun _ => List.not_mem_nil⟩
    | configuredExpire4 =>
      obtain ⟨_, member, _⟩ := step
      rw [reasm] at member
      cases member
    | configuredReconfig6 =>
      obtain ⟨-, -, -, -, step⟩ := step
      rcases step with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
        exact ⟨own.same rfl (filterMap_octets (recheck_octets _ _ _) _), fun _ => List.not_mem_nil⟩

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}

/-- A run with no packet leaves the host owing only messages of its own while none is handed back, and hands
up no datagram and no error. -/
theorem ipNativeRoutedRuns_owesOwn {l : List IpNativeRoutedEv} {st : IpEvolvedState}
    (run : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (none_ : NoPacket kept (l.flatMap (ipNativeRoutedBelow c₀)) (l.flatMap (ipNativeRoutedAbove c₀))) :
    OwesOwn kept st.q ∧ ∀ u, .upward u ∉ l.flatMap (ipNativeRoutedUp c₀) := by
  induction run with
  | nil start =>
    have initial := start.2.2.2.2.2.2.1.fields
    exact ⟨⟨initial.reasm_nil, by rw [start.2.2.2.2.2.2.1.2.1]; exact fun _ _ member => absurd member List.not_mem_nil⟩,
      fun _ => List.not_mem_nil⟩
  | @snoc log st e st' run step ih =>
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at none_ ⊢
    obtain ⟨own, before⟩ := ih ⟨fun i member => none_.input i (List.mem_append_left _ member),
      fun kept p link why member => none_.handBack kept p link why (List.mem_append_left _ member)⟩
    obtain ⟨next, up⟩ := ipNativeRoutedStep_owesOwn step
      ⟨fun i member => none_.input i (List.mem_append_right _ member),
        fun kept p link why member => none_.handBack kept p link why (List.mem_append_right _ member)⟩ own
    exact ⟨next, fun u member => (List.mem_append.mp member).elim (before u) (up u)⟩

/-- A packet refused by the layer above: its datagram had no transport, or no port. -/
def RefusesDatagram : fictionet_core.layer.PairRefusal
    (fictionet_interface_datagrams.Up (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.PortUnreachable (fictionet_interface_datagrams.Datagram (Slice U8))) → Prop
  | .Neither (.Upward (.Transport _ _)) => True
  | .Refused _ => True
  | _ => False

private theorem tookBelow_packet {h : List IpEv} {i : StackBoundary.IpInput (List UInt8)} : ∀ {done : List IpEv},
    .input i ∈ tookBelow RfcFormIpReading.ipReading done h → ∃ p, .below (.Packet p) ∈ h := by
  induction h with
  | nil => intro _ member; cases member
  | cons e rest ih =>
    intro done member
    rcases List.mem_append.mp member with first | later
    · cases e with
      | below b =>
        cases b with
        | Packet p => exact ⟨p, List.mem_cons_self⟩
        | _ => simp [RfcFormIpReading.ipReading] at first
      | _ => simp [RfcFormIpReading.ipReading] at first
    · obtain ⟨p, inside⟩ := ih later
      exact ⟨p, List.mem_cons_of_mem _ inside⟩

private theorem tookAbove_refused {h : List IpEv} {p : List UInt8} {link : StackBoundary.LinkCast}
    {why : Whole.HandBack} : ∀ {done : List IpEv},
    .handBack p link why ∈ tookAbove RfcFormIpReading.ipReading done h →
      ∃ r, .above (.refusal r) ∈ h ∧ RefusesDatagram r := by
  induction h with
  | nil => intro _ member; cases member
  | cons e rest ih =>
    intro done member
    rcases List.mem_append.mp member with first | later
    · cases e with
      | above w =>
        cases w with
        | refusal r =>
          refine ⟨r, List.mem_cons_self, ?_⟩
          rcases r with (_ | _) | _
          · rename_i up; cases up <;> simp_all [RfcFormIpReading.ipReading, RefusesDatagram]
          all_goals simp_all [RfcFormIpReading.ipReading, RefusesDatagram]
        | call q => cases q <;> simp [RfcFormIpReading.ipReading] at first
        | _ => simp [RfcFormIpReading.ipReading] at first
      | _ => simp [RfcFormIpReading.ipReading] at first
    · obtain ⟨r, inside, refuses⟩ := ih later
      exact ⟨r, List.mem_cons_of_mem _ inside, refuses⟩

private theorem reads_record {x : fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8)) (fictionet_interface_datagrams.Errored (Slice U8))}
    {u : Whole.Up} (reads : RfcFormIpReading.ipReading.up (.record x) u) : ∃ v, u = .upward v := by
  cases u with
  | upward v => exact ⟨v, rfl⟩
  | _ => rcases x with (_ | _) | _ <;> exact reads.elim

/-- A host that owes a message longer than its own took a packet from the link. Or the layer above handed
back a datagram though IP had handed it nothing. -/
theorem packet_of_long_owed {l : List IpNativeRoutedEv} {st : IpEvolvedState} {h : List IpEv}
    (run : IpNativeRoutedRuns c₀ e4₀ g4 g6 six₀ l st)
    (kept : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    {f : StackBoundary.Frame} (owed : f ∈ st.q.owed) (long : 76 < f.bytes.length) :
    (∃ p, .below (.Packet p) ∈ h) ∨
      (∃ r, .above (.refusal r) ∈ h ∧ RefusesDatagram r) ∧ ∀ x, .up (.record x) ∉ h := by
  by_cases came : ∃ p, .below (.Packet p) ∈ h
  · exact .inl came
  obtain ⟨own, up⟩ := ipNativeRoutedRuns_owesOwn (kept := ¬ ∃ r, .above (.refusal r) ∈ h ∧ RefusesDatagram r) run
    ⟨fun i member => came (tookBelow_packet (kept.below ▸ member)),
      fun none_ p link why member => none_ (tookAbove_refused (kept.above ▸ member))⟩
  refine .inr ⟨by_contra fun none_ => absurd (own.short none_ f owed) (by omega), fun x member => ?_⟩
  obtain ⟨u, made, reads⟩ := forall₂_left_mem kept.up (List.mem_filterMap.mpr ⟨_, member, rfl⟩)
  obtain ⟨v, rfl⟩ := reads_record reads
  exact up v made

end IpLayerTop
