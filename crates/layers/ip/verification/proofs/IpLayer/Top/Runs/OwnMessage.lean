import IpLayer.Top.Form.Draws4
import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Multicast.WriteMldPacket
import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Top.Runs.Places4
import RfcFormIpHostOwedFirst

/-! # What a host owes that no packet from the link asked for

With no packet from the link a host opens no reassembly. While no datagram is handed back either, it owes only its group messages:
IGMPv2 ones of 32 octets and MLDv2 reports of one record, 76 octets. So a longer owed message says that a packet came from the link,
or that it is about a datagram that stayed inside the host (`OwnUntilCame`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace IpLayerTop

/-- No packet is among `below`, what was taken in, and none handed back is among `above`. -/
structure NoPacket (below : List Whole.Below) (above : List Whole.FromTransport) : Prop where
  input : ∀ i, .input i ∉ below
  handBack : ∀ p link why, .handBack p link why ∉ above

/-- The message is no longer than an MLDv2 report of one record, and no later fragment. -/
structure Report (f : StackBoundary.Frame) : Prop where
  short : f.bytes.length ≤ 76
  whole : laterFragment f = false

/-- The host has no reassembly open, and owes only such messages and those with the octets `but`. None has begun to leave. -/
structure OwesOwn (but : List UInt8 → Prop) (q : Whole.State) : Prop where
  reasm : q.reasm = []
  owed : ∀ f ∈ q.owed, but f.bytes ∨ Report f
  front : q.owed.takeWhile laterFragment = []

/-- The same with no other message. -/
private abbrev OwesReports (q : Whole.State) : Prop := OwesOwn (fun _ => False) q

private theorem owesReports {q : Whole.State} (reasm : q.reasm = []) (owed : ∀ f ∈ q.owed, Report f) : OwesReports q where
  reasm
  owed f inside := .inr (owed f inside)
  front := by
    cases is : q.owed with
    | nil => rfl
    | cons f _ => exact List.takeWhile_cons_of_neg (by simp [(owed f (is ▸ List.mem_cons_self)).whole])

private theorem OwesOwn.reports {q : Whole.State} (own : OwesReports q) : ∀ f ∈ q.owed, Report f :=
  fun f inside => (own.owed f inside).resolve_left id

/-- The octets of the messages owed. -/
private abbrev octets (owed : List StackBoundary.Frame) : List (List UInt8) := owed.map (·.bytes)

variable {but : List UInt8 → Prop}

private theorem OwesOwn.same {q q' : Whole.State} (own : OwesReports q) (reasm : q'.reasm = q.reasm)
    (same : octets q'.owed ⊆ octets q.owed) : OwesReports q' :=
  owesReports (reasm.trans own.reasm) fun f member => by
    obtain ⟨g, old, bytes⟩ := List.mem_map.mp (same (List.mem_map_of_mem member))
    have report := own.reports g old
    exact ⟨bytes ▸ report.short, (laterFragment_bytes bytes.symm).trans report.whole⟩

private theorem octets_of_wire {owed owed' : List StackBoundary.Frame}
    (same : (owed'.map owedWire).Sublist (owed.map owedWire)) : octets owed' ⊆ octets owed := by
  simpa [octets, List.map_map, Function.comp_def, owedWire] using (same.map Prod.fst).subset

/-- The first message left, and nothing else changed. -/
private theorem OwesOwn.tail {q q' : Whole.State} {f : StackBoundary.Frame} (own : OwesReports q)
    (front : q.owed = f :: q'.owed) (reasm : q'.reasm = q.reasm) : OwesReports q' :=
  own.same reasm (by rw [front]; exact List.subset_cons_self _ _)

/-- The first message went, with the rest of its datagram. -/
private theorem OwesOwn.dropped {q q' : Whole.State} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (own : OwesReports q)
    (front : q.owed = f :: rest) (left : q'.owed = rest.dropWhile laterFragment) (reasm : q'.reasm = q.reasm) : OwesReports q' :=
  own.same reasm (by rw [front, left]; exact (((List.dropWhile_sublist _).cons _).map _).subset)

/-- The message of a group call is no later fragment. -/
theorem MulticastCall.frameFrom_whole (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    laterFragment (call.frameFrom addrs4 addrs6) = false := by
  cases call with
  | join4 | leave4 =>
    rw [laterFragment, frameKey4 (IpLayerMulticast.igmpPacket_version ..)]
    simp only [Whole.key4, Bool.false_eq_true, ↓reduceIte, MulticastCall.frameFrom, MulticastCall.octetsFrom]
    rw [IpLayerMulticast.igmpPacket_eq, v4FragmentOffset, Ipv4Decode.be16_eq, show byteAt _ 6 = 64 from rfl, show byteAt _ (6 + 1) =
        0 from rfl]
    rfl
  | join6 | leave6 =>
    rw [laterFragment, frameKey6 (by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.mldPacket_length])
      (by simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt])]
    simp [Whole.key6, MulticastCall.frameFrom, MulticastCall.octetsFrom, mldPacket, byteAt, v6NextHeader]

/-- The message of a group call is a report. -/
private theorem MulticastCall.frameFrom_report (call : MulticastCall) (addrs4 : List Cidr4) (addrs6 : List Cidr6) :
    Report (call.frameFrom addrs4 addrs6) where
  short := by
    cases call <;>
      simp [MulticastCall.frameFrom, MulticastCall.octetsFrom, IpLayerMulticast.igmpPacket_length,
        IpLayerMulticast.mldPacket_length]
  whole := call.frameFrom_whole addrs4 addrs6

variable {H : Whole.Hosts}

private abbrev rules (H : Whole.Hosts) := Whole.whole H ipChoices

private theorem step_owesOwn {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.Step cfg ipChoices q ev q')
    (none_ : NoPacket ((rules H).below ev) ((rules H).above ev)) (own : OwesReports q) : OwesReports q' := by
  have reasm := own.reasm
  cases ev
  case out =>
    obtain ⟨rest, _, front, _, _, _, _, _, after⟩ := step
    split at after
    · subst after; exact own.tail front rfl
    · obtain ⟨_, _, _, rfl⟩ := after; exact own.tail front rfl
  case outUnsent =>
    obtain ⟨rest, front, _, rfl⟩ := step
    exact own.dropped front rfl rfl
  case outTooBig =>
    obtain ⟨rest, front, _, _, rfl⟩ := step
    exact own.dropped front rfl rfl
  case linkUnreachable =>
    obtain ⟨-, _, -, rfl⟩ := step
    exact own.same rfl (List.map_subset _ fun _ member => (List.mem_filter.mp member).1)
  case releaseHeld =>
    obtain ⟨_, _, _, _, _, _, member, _⟩ := step
    rw [reasm] at member
    cases member
  case handBack4 | handBack6 => exact (none_.handBack _ _ _ (List.mem_singleton_self _)).elim
  all_goals first
    | exact (none_.input _ (List.mem_singleton_self _)).elim
    | (simp only [Whole.Step, reasm, List.not_mem_nil, false_and, exists_false] at step; done)
    | (simp only [Whole.Step, Aged] at step
       repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | (rcases step with step | step))
       all_goals first
         | exact ⟨own.reasm, own.owed, own.front⟩
         | (rename_i branch; rw [branch.2]; exact ⟨own.reasm, own.owed, own.front⟩))

private theorem hostStep_owesOwn {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.HostStep H ipChoices q ev q')
    (none_ : NoPacket ((rules H).below ev) ((rules H).above ev)) (own : OwesReports q) : OwesReports q' := by
  cases ev
  case linkMtu =>
    rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
    · exact ⟨own.reasm, own.owed, own.front⟩
    · exact own.same rfl (octets_of_wire (eachOwed_owedWire revalidated6_owedWire kept))
  case linkAddress =>
    rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
    · exact own
    · exact own.same rfl (octets_of_wire (eachOwed_owedWire revalidated6_owedWire kept))
  case setGateway4 =>
    obtain ⟨_, _, _, kept, rfl⟩ := step
    exact own.same rfl (octets_of_wire (eachOwed_owedWire revalidated4_owedWire kept))
  all_goals (refine step_owesOwn (cfg := H.now q) (H := H) ?_ none_ own; exact step)

private theorem takenStep_owesOwn {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipChoices q ev q')
    (none_ : NoPacket ((rules H).below ev) ((rules H).above ev)) (own : OwesReports q) : OwesReports q' := by
  cases ev
  case reject6 => exact (none_.input _ (List.mem_singleton_self _)).elim
  case handBack6 => exact (none_.handBack _ _ _ (List.mem_singleton_self _)).elim
  case completeReasmReject6 =>
    simp only [TakenStep, own.reasm, List.not_mem_nil, false_and, exists_false] at step
  all_goals (refine step_owesOwn (cfg := wide) (H := H) ?_ none_ own; exact step)

/-- The rule for the IPv4 Identifications reads neither the reassemblies nor the messages owed. -/
private theorem anyIds4_owesOwn {move : Whole.State → Whole.Ev → Whole.State → Prop}
    {q q' : Whole.State} {ev : Whole.Ev} (moves : ∀ {q q'}, move q ev q' → OwesReports q → OwesReports q')
    (step : AnyIds4 move q ev q') (own : OwesReports q) : OwesReports q' := by
  obtain ⟨_, one, rfl⟩ := step
  have next := moves one ⟨own.reasm, own.owed, own.front⟩
  exact ⟨next.reasm, next.owed, next.front⟩

variable {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {l es : List IpNativeRoutedEv} {q : Whole.State}

/-- The event hands no datagram back. -/
def HandsNoneBack (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ p link why, .handBack p link why ∉ ipNativeRoutedAbove c₀ e

theorem handsNone_of_silent (silent : ipNativeRoutedAbove c₀ e = []) : HandsNoneBack c₀ e :=
  fun _ _ _ shown => by rw [silent] at shown; cases shown

/-- An event of the link with no packet leaves the host owing only messages of its own. -/
private theorem ipNativeRoutedStep_owesOwn (step : IpNativeRoutedStep c₀ st e st') (link : ∀ now ev taken, e ≠ .inHost now ev taken)
    (none_ : NoPacket (ipNativeRoutedBelow c₀ e) (ipNativeRoutedAbove c₀ e)) (own : OwesReports st.q) : OwesReports st'.q := by
  have reasm := own.reasm
  cases e with
  | orderedExpire4 =>
    simp only [IpNativeRoutedStep, RoutedOver, reasm, List.not_mem_nil, false_and, exists_false] at step
  | inHost => exact (link _ _ _ rfl).elim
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
      suffices next : OwesReports transient from ⟨next.reasm, next.owed, next.front⟩
      refine anyIds4_owesOwn ?_ step ⟨own.reasm, own.owed, own.front⟩
      exact (step_owesOwn (H := st.hosts c₀) · none_)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, step, rfl⟩, rfl⟩ := step
      have next := step_owesOwn (H := st.hosts c₀) step none_ ⟨own.reasm, own.owed, own.front⟩
      exact ⟨next.reasm, next.owed, next.front⟩
    | commit =>
      obtain ⟨_, rfl⟩ := step
      exact own.same rfl (octets_of_wire (recheckAll_owedWire (by exact fun _ _ _ => recheckBoth_owedWire) _))
    | setting ev =>
      cases ev with
      | anyIp =>
        obtain ⟨_, rfl⟩ := step
        exact own.same rfl (octets_of_wire (recheckAll_owedWire (by exact fun _ _ _ => recheckBoth_owedWire) _))
      | group change =>
        obtain ⟨_, _, _, rfl⟩ := step
        refine owesReports own.reasm fun f member => ?_
        rcases List.mem_append.mp member with old | new
        · exact own.reports f old
        · split at new
          · rw [List.mem_singleton.mp new]; exact change.call.frameFrom_report _ _
          · cases new
      | timeout =>
        obtain ⟨q', step, rfl⟩ := step
        exact hostStep_owesOwn (H := st.hosts c₀) step none_ own
    | configuredOut =>
      obtain ⟨rest, front, _, _, _, _, rfl⟩ := step
      exact own.tail front rfl
    | configuredOutUnsent =>
      obtain ⟨rest, front, _, _, rfl⟩ := step
      exact own.dropped front rfl rfl
    | configuredExpire4 =>
      obtain ⟨_, member, _⟩ := step
      rw [reasm] at member
      cases member
    | configuredReconfig6 =>
      obtain ⟨-, -, -, -, step⟩ := step
      rcases step with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> exact own.same rfl
          (octets_of_wire (recheckAll_owedWire (by exact fun _ _ _ => recheck_six_owedWire) _))

/-- A packet came from the link. -/
def Came (c₀ : Config) (l : List IpNativeRoutedEv) : Prop := ∃ i, .input i ∈ l.flatMap (ipNativeRoutedBelow c₀)

theorem Came.grow (came : Came c₀ l) : Came c₀ (l ++ es) := by
  obtain ⟨i, member⟩ := came
  exact ⟨i, by rw [List.flatMap_append]; exact List.mem_append_left _ member⟩

theorem Came.behind (came : Came c₀ es) : Came c₀ (l ++ es) := by
  obtain ⟨i, member⟩ := came
  exact ⟨i, by rw [List.flatMap_append]; exact List.mem_append_right _ member⟩

/-- While no packet came from the link, the host owes only messages of its own and those with the octets `but`. -/
def OwnUntilCame (c₀ : Config) (l : List IpNativeRoutedEv) (q : Whole.State) (but : List UInt8 → Prop) : Prop :=
  Came c₀ l ∨ OwesOwn but q

/-- A run of the link's events keeps that, when nothing owed is for the host itself and none of them hands a datagram back before a
packet came. -/
theorem OwnUntilCame.run (before : OwnUntilCame c₀ l st.q fun _ => False)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (link : ∀ e ∈ es, ∀ now ev taken, e ≠ .inHost now ev taken)
    (back : (∀ e ∈ es, HandsNoneBack c₀ e) ∨ Came c₀ (l ++ es)) : OwnUntilCame c₀ (l ++ es) st'.q fun _ => False := by
  refine or_iff_not_imp_left.mpr fun none_ => ?_
  have own := before.resolve_left fun came => none_ came.grow
  replace back := back.resolve_right none_
  replace none_ : ∀ e ∈ es, ∀ i, .input i ∉ ipNativeRoutedBelow c₀ e :=
    fun e inside i takes => none_ (.behind ⟨i, List.mem_flatMap_of_mem inside takes⟩)
  clear before
  induction run with
  | nil same => exact same ▸ own
  | snoc _ step ih =>
    obtain ⟨links, link⟩ := List.forall_mem_append.mp link
    obtain ⟨backs, back⟩ := List.forall_mem_append.mp back
    obtain ⟨nones, none_⟩ := List.forall_mem_append.mp none_
    exact ipNativeRoutedStep_owesOwn step (link _ (.head _)) ⟨none_ _ (.head _), back _ (.head _)⟩ (ih links backs nones)

/-- An event that opens no reassembly keeps that, when the messages it makes have the octets `but`. -/
theorem OwnUntilCame.next (before : OwnUntilCame c₀ l st.q but) (step : IpNativeRoutedStep c₀ st e st')
    (reasm : st'.q.reasm = st.q.reasm) (made : ∀ f ∈ owedMade e, but f.bytes)
    (front : st.q.owed.takeWhile laterFragment = [] → st'.q.owed.takeWhile laterFragment = []) :
    OwnUntilCame c₀ (l ++ [e]) st'.q but :=
  before.imp (·.grow) fun own => ⟨reasm.trans own.reasm, fun f inside => by
    obtain ⟨g, member, wire⟩ := List.mem_map.mp ((ipNativeRoutedStep_stays step).subset (List.mem_map_of_mem inside))
    have bytes : g.bytes = f.bytes := congrArg Prod.fst wire
    rcases List.mem_append.mp member with old | new
    · exact bytes ▸ (own.owed g old).imp_right fun report => ⟨bytes ▸ report.short, (laterFragment_bytes bytes.symm).trans
          report.whole⟩
    · exact .inl (bytes ▸ made g new), front own.front⟩

/-- Events that open no reassembly and make no message keep that. -/
theorem OwnUntilCame.still {q' : Whole.State} (before : OwnUntilCame c₀ l q but) (reasm : q'.reasm = q.reasm := by rfl)
    (owed : q'.owed ⊆ q.owed := by exact List.Subset.refl _)
    (front : q.owed.takeWhile laterFragment = [] → q'.owed.takeWhile laterFragment = [] := by exact id) :
    OwnUntilCame c₀ (l ++ es) q' but :=
  before.imp (·.grow) fun own => ⟨reasm.trans own.reasm, fun f member => own.owed f (owed member), front own.front⟩

theorem OwnUntilCame.imp {but' : List UInt8 → Prop} (before : OwnUntilCame c₀ l q but)
    (more : ∀ f ∈ q.owed.dropWhile laterFragment, but f.bytes → but' f.bytes) : OwnUntilCame c₀ l q but' :=
  before.imp_right fun own => ⟨own.reasm, fun f member => (own.owed f member).imp_left (more f (by
    rwa [← List.takeWhile_append_dropWhile (p := laterFragment) (l := q.owed), own.front] at member)), own.front⟩

/-! ## A datagram handed back inside the host -/

/-- The error about a datagram handed back comes behind what is owed, and is no later fragment. -/
theorem IpNativeRoutedStep.back4 {t now : Nat} {p link why owe} {taken : TakenAddress}
    (step : IpNativeRoutedStep c₀ st (.inHost t (.handBack4 now p link why owe) taken) st') :
    st'.q.owed = st.q.owed ++ owe ∧ FirstWhole owe := by
  obtain ⟨start, q, move, rfl⟩ := step.inside
  obtain ⟨same, none_⟩ := move.arrives rfl
  obtain ⟨_, one, -⟩ := (StepAnyIds4.of_empty (q := start.state st.q) (takenStep_plain rfl move.step)).hostFixed id
  refine ⟨?_, owes_first one⟩
  obtain ⟨-, rfl⟩ := move.step
  dsimp only
  rw [none_, List.append_nil, ← show start.owed = st.q.owed from congrArg Whole.State.owed same]

theorem IpNativeRoutedStep.back6 {t now : Nat} {p link why owe} {taken : TakenAddress}
    (step : IpNativeRoutedStep c₀ st (.inHost t (.handBack6 now p link why owe) taken) st') :
    st'.q.owed = st.q.owed ++ owe.toList ∧ FirstWhole owe.toList := by
  obtain ⟨start, q, move, rfl⟩ := step.inside
  obtain ⟨same, none_⟩ := move.arrives rfl
  constructor
  · dsimp only
    rw [none_, List.append_nil, takenStep_error_owed rfl move.step, ← show start.owed = st.q.owed from congrArg Whole.State.owed
        same]
    rfl
  · obtain ⟨⟨_, _, _, _, _, _, _, sent, shape⟩ | ⟨rfl, _⟩, _⟩ := move.step
    · exact (reply_error6 (cfg := st.hostConfig c₀) shape sent).first
    · exact nofun

end IpLayerTop
