import IpLayer.Top.Form.Draws4
import IpLayer.Top.Join.V6UpFromBelow
import IpLayer.Top.Rfc.RunsLatestKept
import IpLayer.Top.Runs.Places4
import RfcFormIpHostOwedFirst

/-! # What a host owes that no packet from the link asked for

With no packet from the link a host opens no reassembly. While no datagram is handed back either, it owes no message. So an owed
message says that a packet came from the link, or that it is about a datagram that stayed inside the host (`OwnUntilCame`). -/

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

/-- The host has no reassembly open, and owes only messages with the octets `but`. None has begun to leave. -/
structure OwesOwn (but : List UInt8 → Prop) (q : Whole.State) : Prop where
  reasm : q.reasm = []
  owed : ∀ f ∈ q.owed, but f.bytes
  front : q.owed.takeWhile laterFragment = []

/-- The host has no reassembly open, and owes no message. -/
private structure OwesNothing (q : Whole.State) : Prop where
  reasm : q.reasm = []
  owed : q.owed = []

private theorem owesOwn_none {q : Whole.State} : OwesOwn (fun _ => False) q ↔ OwesNothing q :=
  ⟨fun own => ⟨own.reasm, List.eq_nil_iff_forall_not_mem.mpr own.owed⟩, fun own => ⟨own.reasm, by simp [own.owed], by simp [own.owed]⟩⟩

/-- The octets of the messages owed. -/
private abbrev octets (owed : List StackBoundary.Frame) : List (List UInt8) := owed.map (·.bytes)

private theorem OwesNothing.same {q q' : Whole.State} (own : OwesNothing q) (reasm : q'.reasm = q.reasm)
    (same : octets q'.owed ⊆ octets q.owed) : OwesNothing q' where
  reasm := reasm.trans own.reasm
  owed := by simpa [octets, own.owed] using same

private theorem octets_of_wire {owed owed' : List StackBoundary.Frame}
    (same : (owed'.map owedWire).Sublist (owed.map owedWire)) : octets owed' ⊆ octets owed := by
  simpa [octets, List.map_map, Function.comp_def, owedWire] using (same.map Prod.fst).subset

/-- The first message left, and nothing else changed. -/
private theorem OwesNothing.tail {q q' : Whole.State} {f : StackBoundary.Frame} (own : OwesNothing q)
    (front : q.owed = f :: q'.owed) (reasm : q'.reasm = q.reasm) : OwesNothing q' :=
  own.same reasm (by rw [front]; exact List.subset_cons_self _ _)

/-- The first message went, with the rest of its datagram. -/
private theorem OwesNothing.dropped {q q' : Whole.State} {f : StackBoundary.Frame} {rest : List StackBoundary.Frame}
    (own : OwesNothing q)
    (front : q.owed = f :: rest) (left : q'.owed = rest.dropWhile laterFragment) (reasm : q'.reasm = q.reasm) : OwesNothing q' :=
  own.same reasm (by rw [front, left]; exact (((List.dropWhile_sublist _).cons _).map _).subset)

/-- A message was lost. -/
private theorem OwesNothing.lost {q q' : Whole.State} {cfg : HostConfig} {ch : Choices} {no : Machines.Storage.Refusal} {lost : Lost}
    (own : OwesNothing q) (loses : Whole.Loses cfg ch q no lost q') : OwesNothing q' where
  reasm := List.eq_nil_of_subset_nil (own.reasm ▸ IpLayerRuns.loses_reasm loses)
  owed := by rw [Loses.frame loses]; exact own.owed

variable {H : Whole.Hosts}

private abbrev rules (H : Whole.Hosts) := Whole.whole H ipChoices

private theorem step_owesNothing {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.Step cfg ipChoices q ev q')
    (none_ : NoPacket ((rules H).below ev) ((rules H).above ev)) (own : OwesNothing q) : OwesNothing q' := by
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
         | exact ⟨own.reasm, own.owed⟩
         | (rename_i branch; rw [branch.2]; exact ⟨own.reasm, own.owed⟩))

private theorem hostStep_owesNothing {q q' : Whole.State} {ev : Whole.Ev} (step : Whole.HostStep H ipChoices q ev q')
    (none_ : NoPacket ((rules H).below ev) ((rules H).above ev)) (own : OwesNothing q) : OwesNothing q' := by
  cases ev
  case linkMtu =>
    rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
    · exact ⟨own.reasm, own.owed⟩
    · exact own.same rfl (octets_of_wire (eachOwed_owedWire revalidated6_owedWire kept))
  case linkAddress =>
    rcases step with ⟨_, rfl⟩ | ⟨_, owed', kept, rfl⟩
    · exact own
    · exact own.same rfl (octets_of_wire (eachOwed_owedWire revalidated6_owedWire kept))
  case setGateway4 =>
    obtain ⟨_, _, _, kept, rfl⟩ := step
    exact own.same rfl (octets_of_wire (eachOwed_owedWire revalidated4_owedWire kept))
  case refused => exact own.lost step.2
  all_goals (refine step_owesNothing (cfg := H.now q) (H := H) ?_ none_ own; exact step)

private theorem takenStep_owesNothing {wide cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev}
    (step : TakenStep wide cfg ipChoices q ev q')
    (none_ : NoPacket ((rules H).below ev) ((rules H).above ev)) (own : OwesNothing q) : OwesNothing q' := by
  cases ev
  case reject6 => exact (none_.input _ (List.mem_singleton_self _)).elim
  case handBack6 => exact (none_.handBack _ _ _ (List.mem_singleton_self _)).elim
  case completeReasmReject6 =>
    simp only [TakenStep, own.reasm, List.not_mem_nil, false_and, exists_false] at step
  case refused => exact own.lost step
  all_goals (refine step_owesNothing (cfg := wide) (H := H) ?_ none_ own; exact step)

/-- The rule for the IPv4 Identifications reads neither the reassemblies nor the messages owed. -/
private theorem anyIds4_owesNothing {move : Whole.State → Whole.Ev → Whole.State → Prop}
    {q q' : Whole.State} {ev : Whole.Ev} (moves : ∀ {q q'}, move q ev q' → OwesNothing q → OwesNothing q')
    (step : AnyIds4 move q ev q') (own : OwesNothing q) : OwesNothing q' := by
  obtain ⟨_, one, rfl⟩ := step
  have next := moves one ⟨own.reasm, own.owed⟩
  exact ⟨next.reasm, next.owed⟩

variable {but : List UInt8 → Prop} {c₀ : Config} {st st' : IpEvolvedState} {e : IpNativeRoutedEv} {l es : List IpNativeRoutedEv} {q : Whole.State}

/-- The event hands no datagram back. -/
def HandsNoneBack (c₀ : Config) (e : IpNativeRoutedEv) : Prop :=
  ∀ p link why, .handBack p link why ∉ ipNativeRoutedAbove c₀ e

theorem handsNone_of_silent (silent : ipNativeRoutedAbove c₀ e = []) : HandsNoneBack c₀ e :=
  fun _ _ _ shown => by rw [silent] at shown; cases shown

/-- An event of the link with no packet leaves the host owing nothing. -/
private theorem ipNativeRoutedStep_owesNothing (step : IpNativeRoutedStep c₀ st e st') (link : ∀ now ev taken, e ≠ .inHost now ev taken)
    (none_ : NoPacket (ipNativeRoutedBelow c₀ e) (ipNativeRoutedAbove c₀ e)) (own : OwesNothing st.q) : OwesNothing st'.q := by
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
      exact anyIds4_owesNothing (hostStep_owesNothing (H := st.hosts c₀) · none_) step own
    | routed ev =>
      obtain ⟨-, -, -, -, -, q', step, rfl⟩ := step
      exact anyIds4_owesNothing (step_owesNothing (H := st.hosts c₀) · none_) step own
    | taken ev =>
      obtain ⟨-, -, -, -, -, -, q', step, rfl⟩ := step
      exact anyIds4_owesNothing (takenStep_owesNothing (H := st.hosts c₀) · none_) step own
    | routedWrap4 =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _, _, _, _, ⟨transient, step, rfl⟩, rfl⟩ := step
      suffices next : OwesNothing transient from ⟨next.reasm, next.owed⟩
      refine anyIds4_owesNothing ?_ step ⟨own.reasm, own.owed⟩
      exact (step_owesNothing (H := st.hosts c₀) · none_)
    | routedWrap6 =>
      obtain ⟨_, _, _, _, rfl, _, _, _, ⟨transient, step, rfl⟩, rfl⟩ := step
      have next := step_owesNothing (H := st.hosts c₀) step none_ ⟨own.reasm, own.owed⟩
      exact ⟨next.reasm, next.owed⟩
    | commit =>
      obtain ⟨_, rfl⟩ := step
      exact own.same rfl (octets_of_wire (recheckAll_owedWire (by exact fun _ _ _ => recheckBoth_owedWire) _))
    | setting ev =>
      cases ev with
      | anyIp =>
        obtain ⟨_, rfl⟩ := step
        exact own.same rfl (octets_of_wire (recheckAll_owedWire (by exact fun _ _ _ => recheckBoth_owedWire) _))
      | group =>
        obtain ⟨_, rfl⟩ := step
        exact own
      | timeout =>
        obtain ⟨q', step, rfl⟩ := step
        exact hostStep_owesNothing (H := st.hosts c₀) step none_ own
    | configuredOut =>
      obtain ⟨rest, front, _, _, _, _, rfl⟩ := step
      exact own.tail front rfl
    | configuredOutUnsent =>
      obtain ⟨rest, front, _, _, rfl⟩ := step
      exact own.dropped front rfl rfl
    | groupOut =>
      obtain ⟨_, _, _, rfl⟩ := step
      exact own.same rfl (List.Subset.refl _)
    | groupOutUnsent =>
      obtain ⟨_, _, rfl⟩ := step
      exact own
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

/-- While no packet came from the link, the host owes only messages with the octets `but`. -/
def OwnUntilCame (c₀ : Config) (l : List IpNativeRoutedEv) (q : Whole.State) (but : List UInt8 → Prop) : Prop :=
  Came c₀ l ∨ OwesOwn but q

/-- A run of the link's events keeps that, when nothing owed is for the host itself and none of them hands a datagram back before a
packet came. -/
theorem OwnUntilCame.run (before : OwnUntilCame c₀ l st.q fun _ => False)
    (run : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) es st') (link : ∀ e ∈ es, ∀ now ev taken, e ≠ .inHost now ev taken)
    (back : (∀ e ∈ es, HandsNoneBack c₀ e) ∨ Came c₀ (l ++ es)) : OwnUntilCame c₀ (l ++ es) st'.q fun _ => False := by
  refine or_iff_not_imp_left.mpr fun none_ => ?_
  have own := owesOwn_none.mp (before.resolve_left fun came => none_ came.grow)
  replace back := back.resolve_right none_
  replace none_ : ∀ e ∈ es, ∀ i, .input i ∉ ipNativeRoutedBelow c₀ e :=
    fun e inside i takes => none_ (.behind ⟨i, List.mem_flatMap_of_mem inside takes⟩)
  clear before
  refine owesOwn_none.mpr ?_
  induction run with
  | nil same => exact same ▸ own
  | snoc _ step ih =>
    obtain ⟨links, link⟩ := List.forall_mem_append.mp link
    obtain ⟨backs, back⟩ := List.forall_mem_append.mp back
    obtain ⟨nones, none_⟩ := List.forall_mem_append.mp none_
    exact ipNativeRoutedStep_owesNothing step (link _ (.head _)) ⟨none_ _ (.head _), back _ (.head _)⟩ (ih links backs nones)

/-- An event that opens no reassembly keeps that, when the messages it makes have the octets `but`. -/
theorem OwnUntilCame.next (before : OwnUntilCame c₀ l st.q but) (step : IpNativeRoutedStep c₀ st e st')
    (reasm : st'.q.reasm = st.q.reasm) (made : ∀ f ∈ owedMade e, but f.bytes)
    (front : st.q.owed.takeWhile laterFragment = [] → st'.q.owed.takeWhile laterFragment = []) :
    OwnUntilCame c₀ (l ++ [e]) st'.q but :=
  before.imp (·.grow) fun own => ⟨reasm.trans own.reasm, fun f inside => by
    obtain ⟨g, member, wire⟩ := List.mem_map.mp ((ipNativeRoutedStep_stays step).subset (List.mem_map_of_mem inside))
    have bytes : g.bytes = f.bytes := congrArg Prod.fst wire
    rcases List.mem_append.mp member with old | new
    · exact bytes ▸ own.owed g old
    · exact bytes ▸ made g new, front own.front⟩

/-- Events that open no reassembly and make no message keep that. -/
theorem OwnUntilCame.still {q' : Whole.State} (before : OwnUntilCame c₀ l q but) (reasm : q'.reasm = q.reasm := by rfl)
    (owed : q'.owed ⊆ q.owed := by exact List.Subset.refl _)
    (front : q.owed.takeWhile laterFragment = [] → q'.owed.takeWhile laterFragment = [] := by exact id) :
    OwnUntilCame c₀ (l ++ es) q' but :=
  before.imp (·.grow) fun own => ⟨reasm.trans own.reasm, fun f member => own.owed f (owed member), front own.front⟩

theorem OwnUntilCame.imp {but' : List UInt8 → Prop} (before : OwnUntilCame c₀ l q but)
    (more : ∀ f ∈ q.owed.dropWhile laterFragment, but f.bytes → but' f.bytes) : OwnUntilCame c₀ l q but' :=
  before.imp_right fun own => ⟨own.reasm, fun f member => more f (by
    rwa [← List.takeWhile_append_dropWhile (p := laterFragment) (l := q.owed), own.front] at member) (own.owed f member), own.front⟩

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
