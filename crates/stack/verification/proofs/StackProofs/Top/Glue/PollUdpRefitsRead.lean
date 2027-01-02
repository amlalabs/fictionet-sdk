import StackProofs.Top.Glue.PollPublicUdpFacadeHistory
import UdpLayer.Top.Form.Sizes

/-! # The changes of queues in a run of UDP are the ones it was asked for

`UdpRefitted.of_kept`: the run and what crossed UDP's upper side have the same refits, in order. So where every refit
that was asked for left a socket without queues, the sockets it named have none after the run (`UdpRefitted.none_left`). -/

open Aeneas Aeneas.Std Result fictionet_core
open UdpLayerSim UdpLayerTop
open Machines Machines.Calls

set_option autoImplicit false

namespace StackGlue.Poll

/-- The refits of a run: the place, the octets, and whether the socket has them. -/
def refitsRan : List RetainedUdpEvent → List ((Nat × Nat) × Bool) := List.filterMap fun
  | .configured (.refit slot size done) => some ((slot, size.octets), done)
  | _ => none

theorem refitsRan_append (run more : List RetainedUdpEvent) : refitsRan (run ++ more) = refitsRan run ++ refitsRan more :=
  List.filterMap_append

/-- The refit an item asks for. -/
def refitAsked : PublicUdpHistoryItem → Option (Nat × Nat)
  | .above (.call (.inl (.inr (.refit slot size)))) => some (slot, size.octets)
  | _ => none

/-- The answer to one. -/
def refitAnswered : PublicUdpHistoryItem → Option Bool
  | .up (.answer (.inl (.inr (.refitted done)))) => some done
  | _ => none

private def asks : Sum Udp.Host.Call UdpAsk → Option (Nat × Nat)
  | .inr (.refit slot size) => some (slot, size.octets)
  | _ => none

private def answers : Sum (Udp.Host.Up Msg) UdpSaid → Option Bool
  | .inr (.refitted done) => some done
  | _ => none

variable {facts : Udp.Host.Facts} {c : UdpLayerSim.Cfg} {run : List RetainedUdpEvent} {h : List PublicUdpHistoryItem}

private theorem ran_asks (run : List RetainedUdpEvent) :
    (run.flatMap (retainedUdpForm facts c).above).filterMap asks = (refitsRan run).map Prod.fst := by
  induction run with
  | nil => rfl
  | cons e run ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, ← List.singleton_append (l := run), refitsRan_append, List.map_append]
    congr 1
    rcases e with (⟨_ | _⟩ | _ | _ | _) | _ | _ | _ <;>
      simp [refitsRan, retainedUdpForm, Rfc.ofSteps, RetainedUdpEvent.above, udpConfiguredForm, udpPullForm, asks, List.filterMap_map, Function.comp_def]

private theorem ran_answers (run : List RetainedUdpEvent) :
    ((retainedUdpForm facts c).madeUp run).filterMap answers = (refitsRan run).map Prod.snd := by
  unfold Rfc.madeUp
  induction run with
  | nil => rfl
  | cons e run ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih, ← List.singleton_append (l := run), refitsRan_append, List.map_append]
    congr 1
    rcases e with (⟨_ | _⟩ | _ | _ | _) | _ | _ | _ <;>
      simp [refitsRan, retainedUdpForm, Rfc.ofSteps, RetainedUdpEvent.up, udpConfiguredForm, udpPullForm, answers, List.filterMap_map, Function.comp_def]

private theorem took_asks (done h : List PublicUdpHistoryItem) :
    (tookAbove publicUdpReading done h).filterMap asks = h.filterMap refitAsked := by
  induction h generalizing done with
  | nil => rfl
  | cons e h ih =>
    unfold tookAbove
    rw [List.filterMap_append, ih, ← List.singleton_append (l := h), List.filterMap_append (l := [e])]
    congr 1
    cases e <;> try rfl
    rename_i asked
    rcases asked with _ | _ | ((_ | _ | _) | _) | _ <;> first | rfl | cases ‹fictionet_core.layer.NoUnit›

private theorem up_answers {told} {output : Sum (Udp.Host.Up Msg) UdpSaid} (reads : publicUdpReading.up told output) :
    answers output = refitAnswered (.up told) := by
  rcases told with _ | ((_ | (_ | _ | _) | _) | _) | _ <;> rcases output with _ | _ | _ <;>
    first | rfl | (cases reads; done) | (cases reads; rfl)

private theorem made_answers {made : List (Sum (Udp.Host.Up Msg) UdpSaid)} (up : List.Forall₂ publicUdpReading.up (ups h) made) :
    made.filterMap answers = h.filterMap refitAnswered := by
  have told : h.filterMap refitAnswered = (ups h).filterMap (refitAnswered ∘ .up) := by
    rw [ups, List.filterMap_filterMap]
    exact List.filterMap_congr fun item _ => by cases item <;> rfl
  rw [told]
  generalize ups h = heard at up
  induction up with
  | nil => rfl
  | cons one _ ih => rw [List.filterMap_cons, List.filterMap_cons, ih, up_answers one]; rfl

/-- The run and the items have the same refits. -/
structure UdpRefitted (run : List RetainedUdpEvent) (h : List PublicUdpHistoryItem) : Prop where
  asked : h.filterMap refitAsked = (refitsRan run).map Prod.fst
  answered : h.filterMap refitAnswered = (refitsRan run).map Prod.snd

theorem UdpRefitted.of_kept (kept : Kept (retainedUdpForm facts c) publicUdpReading run h) : UdpRefitted run h where
  asked := by rw [← ran_asks (facts := facts) (c := c), kept.above, took_asks]
  answered := by rw [← ran_answers (facts := facts) (c := c), made_answers kept.up]

variable {before more : List RetainedUdpEvent} {items : List PublicUdpHistoryItem}

/-- What a part of the run was asked for is what the items of that part ask for. -/
theorem UdpRefitted.since (first : UdpRefitted before h) (all : UdpRefitted (before ++ more) (h ++ items)) :
    UdpRefitted more items where
  asked := by
    have asked := all.asked
    rw [List.filterMap_append, refitsRan_append, List.map_append, first.asked] at asked
    exact List.append_cancel_left asked
  answered := by
    have answered := all.answered
    rw [List.filterMap_append, refitsRan_append, List.map_append, first.answered] at answered
    exact List.append_cancel_left answered

/-- A refit that left a socket without queues stands until the next one that gives it some. -/
theorem UdpRefitted.none_left (refits : UdpRefitted more items) (none_ : ∀ item ∈ items, ∀ slot octets,
      refitAsked item = some (slot, octets) → octets = 0) (done : ∀ item ∈ items, refitAnswered item ≠ some false)
    {item : PublicUdpHistoryItem} (here : item ∈ items) {slot octets : Nat} (asks_ : refitAsked item = some (slot, octets))
    {start : Udp.Host.Sockets} {size : Nat} (after : (octetsNow start (before ++ more))[slot]? = some size) : size = 0 := by
  have none_ : ∀ x ∈ refitsRan more, x.1.2 = 0 ∧ x.2 = true := fun x there => by
    have asked := refits.asked ▸ List.mem_map_of_mem (f := Prod.fst) there
    have answered := refits.answered ▸ List.mem_map_of_mem (f := Prod.snd) there
    obtain ⟨a, inside, is⟩ := List.mem_filterMap.mp asked
    obtain ⟨b, inside', is'⟩ := List.mem_filterMap.mp answered
    refine ⟨none_ a inside _ _ is, ?_⟩
    by_contra no
    exact done b inside' (is'.trans (congrArg some (Bool.eq_false_of_not_eq_true no)))
  have here : ∃ x ∈ refitsRan more, x.1.1 = slot := by
    obtain ⟨x, there, is⟩ := List.mem_map.mp (refits.asked ▸ List.mem_filterMap.mpr ⟨item, here, asks_⟩)
    exact ⟨x, there, by rw [is]⟩
  clear refits done asks_
  rw [octetsNow, List.foldl_append] at after
  generalize List.foldl octetsAfter (start.map (·.octets)) before = octets at after
  induction more using List.reverseRecOn generalizing size with
  | nil => simp [refitsRan] at here
  | append_singleton more e ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil] at after
    simp only [refitsRan_append, List.mem_append] at none_ here
    have before_ := fun size => ih (size := size) fun x there => none_ x (.inl there)
    generalize List.foldl octetsAfter octets more = now at after before_
    by_cases last : ∃ x ∈ refitsRan [e], x.1.1 = slot
    · obtain ⟨⟨⟨_, _⟩, _⟩, there, rfl⟩ := last
      obtain ⟨rfl, rfl⟩ := none_ _ (.inr there)
      obtain ⟨_, is, made⟩ := List.mem_filterMap.mp there
      obtain rfl := List.mem_singleton.mp is
      split at made
      · obtain ⟨rfl, none_, rfl⟩ := by simpa using made
        simp only [octetsAfter, List.getElem?_set] at after
        grind
      · cases made
    · have before_ := fun size => before_ size (here.elim fun x there => there.1.elim (⟨x, ·, there.2⟩) fun new => (last ⟨x, new, there.2⟩).elim)
      unfold octetsAfter at after
      split at after
      · grind
      · rw [List.getElem?_set_ne fun is => last ⟨_, List.mem_singleton_self _, is⟩] at after
        exact before_ _ after
      · exact before_ _ after


end StackGlue.Poll
