import IpLayer.Top.Inside.SameHost
import StackProofs.Acceptance.Inside
import StackProofs.Top.Glue.PollNetTraceStepQuietEventCore
import StackProofs.Top.Glue.PollPublicPollJoinIpLogRead
import StackProofs.Top.Glue.PollPublicPollJoinNoUnit
import StackProofs.Top.Glue.PollWentInside
import StackProofs.Top.Glue.StaysInsideGrown

/-! # What IP's log says of a turn

In a turn no record comes up from Link and the program sets nothing (`ipOffTurn`). Then no event changes which addresses are the
host's own, and each datagram that an event has for the link is one that a transport asked for. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop StackAccept
open IpLayerWire (addrOf)

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
  {l es : List IpNativeRoutedEv} {h done more : List IpEv}

/-- No record came up from the layer below. -/
def NoRecordBelow (h : List IpEv) : Prop := ∀ record, .below record ∉ h

private theorem tookBelow_unsent (none_ : NoRecordBelow more) :
    ∀ told ∈ tookBelow RfcFormIpReading.ipReading done more, ∃ why, told = .unsent why := by
  induction more generalizing done with
  | nil => intro _ no; cases no
  | cons ev more ih =>
    intro told taken
    rcases List.mem_append.mp taken with here | there
    · cases ev with
      | below record => exact absurd List.mem_cons_self (none_ record)
      | unsent => exact ⟨_, List.mem_singleton.mp here⟩
      | _ => cases here
    · exact ih (fun record listed => none_ record (List.mem_cons_of_mem _ listed)) told there

/-- **In a turn the host keeps its addresses.** -/
theorem still_of_turn (before : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (after : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ more))
    (none_ : NoRecordBelow more) (on : ipOffTurn es = []) (sets : ∀ e ∈ es, IpEvSetsNothing e) : ∀ e ∈ es, movesHost e = false := by
  intro e here
  refine Bool.eq_false_iff.mpr fun moves => ?_
  have below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h more := by
    have whole := after.below
    rw [List.flatMap_append, before.below, tookBelow_append, List.nil_append] at whole
    exact List.append_cancel_left whole
  have unsent told (shown : told ∈ ipNativeRoutedBelow c₀ e) : ∃ why, told = .unsent why :=
    tookBelow_unsent none_ told (below ▸ List.mem_flatMap.mpr ⟨e, here, shown⟩)
  have off := List.filter_eq_nil_iff.mp on e here
  cases e with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev =>
      cases ev <;> first
        | exact Bool.noConfusion moves
        | exact off rfl
        | (obtain ⟨_, is⟩ := unsent _ (List.mem_singleton_self _); cases is)
    | setting s => exact (sets _ here).1 s rfl
    | commit c => exact (sets _ here).2 c rfl
    | configuredReconfig6 =>
      obtain ⟨_, run⟩ := after.allowed
      obtain ⟨_, _, step⟩ := runs_step (ipNativeRoutedRfcIds4_allowed run) _ (List.mem_append_right _ here)
      obtain ⟨-, -, -, -, ⟨_, rfl, -⟩ | ⟨_, rfl, -⟩⟩ := step.1 <;>
        (obtain ⟨_, is⟩ := unsent _ (List.mem_singleton_self _); cases is)
    | _ => exact Bool.noConfusion moves
  | _ => exact Bool.noConfusion moves

/-- No event of a turn or an arrival sets whether the link loops back. -/
theorem keepsLoopback_of_on_turn (on : ipOffTurn es = []) (sets : ∀ e ∈ es, IpEvSetsNothing e) : ∀ e ∈ es, KeepsLoopback c₀ e := by
  intro e here
  refine (Bool.eq_false_or_eq_true (movesHost e)).symm.imp_right fun moves => ⟨sets e here, fun loops asked => ?_⟩
  have off := List.filter_eq_nil_iff.mp on e here
  cases e with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev =>
      cases ev with
      | refused lost => cases lost <;> first | (cases asked; done) | cases List.mem_singleton.mp asked
      | _ => first | exact off rfl | (cases asked; done) | cases List.mem_singleton.mp asked
    | setting ev => exact (sets _ here).1 _ rfl
    | _ => cases asked
  | _ => exact Bool.noConfusion moves

/-- The address of the datagram that a call of a transport is about. -/
private def aimed : Whole.FromTransport → Option (List UInt8)
  | .send req => some req.destination
  | .request req => some req.destination
  | _ => none

private theorem tookAbove_asked {address : List UInt8} : ∀ asked ∈ tookAbove RfcFormIpReading.ipReading done more, aimed asked =
    some address →
    ∃ rq, RequestIn more rq ∧ addrOf rq.destination = address := by
  induction more generalizing done with
  | nil => intro _ no; cases no
  | cons ev more ih =>
    intro asked taken aims
    rcases List.mem_append.mp taken with here | there
    · cases ev with
      | above what =>
        obtain rfl := List.mem_singleton.mp here
        cases what with
        | unit rq octets => exact ⟨rq, .inl ⟨octets, List.mem_cons_self⟩, (ipAddrOf_eq _).symm.trans (Option.some.inj aims)⟩
        | request rq => exact ⟨rq, .inr List.mem_cons_self, (ipAddrOf_eq _).symm.trans (Option.some.inj aims)⟩
        | refusal why => rcases why with (⟨_ | _⟩ | _) | _ <;> cases aims
        | call what => cases what <;> cases aims
      | released => obtain rfl := List.mem_singleton.mp here; cases aims
      | _ => cases here
    · obtain ⟨rq, asked, is⟩ := ih asked there aims
      exact ⟨rq, asked.imp (fun ⟨octets, listed⟩ => ⟨octets, List.mem_cons_of_mem _ listed⟩) (List.mem_cons_of_mem _), is⟩

/-- In a turn an event is about a datagram for the link only by a call of a transport. -/
private theorem aimed_of_link (on : ipOffTurn es = []) {ev : IpEvolvedEv} (here : .evolved ev ∈ es) {address}
    (aims : address ∈ linkDestinations c₀ ev) : ∃ asked ∈ ipNativeRoutedAbove c₀ (.evolved ev), aimed asked = some address := by
  have off := List.filter_eq_nil_iff.mp on _ here
  rcases List.mem_append.mp aims with above | own
  · obtain ⟨asked, taken, is⟩ := List.mem_filterMap.mp above
    exact ⟨asked, taken, by cases asked <;> exact is⟩
  · cases ev with
    | normal ev | routed ev | taken ev => cases ev <;> first | exact (off rfl).elim | cases own
    | configuredOut | configuredOutUnsent | groupOut | groupOutUnsent => exact (off rfl).elim
    | _ => cases own

/-- **In a turn each datagram for the link is one that a transport asked for.** -/
theorem IpLogShows.asked (shows : IpLogShows c₀ es done more) (on : ipOffTurn es = []) {ev : IpEvolvedEv}
    (here : .evolved ev ∈ es) :
    ∀ address ∈ linkDestinations c₀ ev, ∃ rq, RequestIn more rq ∧ addrOf rq.destination = address := by
  intro address aims
  obtain ⟨asked, taken, is⟩ := aimed_of_link on here aims
  exact tookAbove_asked asked (shows.above ▸ List.mem_flatMap.mpr ⟨_, here, taken⟩) is

/-- **When the one packet asked for went inside the host, the link got none.** -/
theorem IpLogShows.none_beside {what} (shows : IpLogShows c₀ es done (.above what :: more)) (on : ipOffTurn es = [])
    (unasked : NoUnitAbove more) {T : U64} {rq octets packet} (went : WentInside es T rq octets packet) :
    ∀ ev, .evolved ev ∈ es → linkDestinations c₀ ev = [] := by
  refine fun ev here => List.eq_nil_iff_forall_not_mem.mpr fun address aims => ?_
  obtain ⟨asked, taken, is⟩ := aimed_of_link on here aims
  obtain ⟨_, sent, to_, inside, kind⟩ := went
  obtain ⟨own, there, owns⟩ : ∃ own ∈ ipNativeRoutedAbove c₀ (.inHost (callTime T) sent to_), (aimed own).isSome := by
    rcases kind with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> exact ⟨_, List.mem_singleton_self _, rfl⟩
  have rest : ((tookAbove RfcFormIpReading.ipReading (done ++ [.above what]) more).countP fun asked => (aimed asked).isSome) =
      0 := by
    refine List.countP_eq_zero.mpr fun asked listed some_ => ?_
    obtain ⟨_, aims⟩ := Option.isSome_iff_exists.mp some_
    obtain ⟨rq, asked, -⟩ := tookAbove_asked asked listed aims
    exact unasked.not_asked asked
  have most : ((es.flatMap (ipNativeRoutedAbove c₀)).countP fun asked => (aimed asked).isSome) ≤ 1 := by
    rw [shows.above, tookAbove, List.countP_append, rest]
    exact List.countP_le_length
  have some_ {e : IpNativeRoutedEv} {asked} (among : asked ∈ ipNativeRoutedAbove c₀ e) (aims : (aimed asked).isSome) :
      0 < (ipNativeRoutedAbove c₀ e).countP fun asked => (aimed asked).isSome := List.countP_pos_iff.mpr ⟨_, among, aims⟩
  have first := some_ taken (is ▸ rfl)
  have second := some_ there owns
  obtain ⟨a, b, rfl⟩ := List.append_of_mem here
  simp only [List.flatMap_append, List.flatMap_cons, List.countP_append] at most
  have none_ {part : List IpNativeRoutedEv} (zero : ((part.flatMap (ipNativeRoutedAbove c₀)).countP fun asked =>
      (aimed asked).isSome) = 0) :
      .inHost (callTime T) sent to_ ∉ part := fun listed =>
    List.countP_eq_zero.mp zero own (List.mem_flatMap.mpr ⟨_, listed, there⟩) owns
  rcases List.mem_append.mp inside with inside | inside
  · exact none_ (by omega) inside
  · exact none_ (by omega) ((List.mem_cons.mp inside).resolve_left nofun)

#print axioms still_of_turn
#print axioms IpLogShows.asked
#print axioms IpLogShows.none_beside

end StackGlue.Poll
