import StackProofs.Top.Glue.PollPublicPollJoinIpLog

/-! What IP's log sends of its owed messages, read off the history.

A frame the log hands down is one IP handed down, in the same order. A frame of an owed message
belongs to no request from above, and an allowed SEND that was not refused has a frame of its
own. So the events a call adds send an owed message exactly when the call hands down a unit that
nothing from above asked for, and then that unit is the message. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : Whole.Six}

/-- The frame of a unit handed down, as the log has it. -/
def ipUnitFrame : Item (fictionet_interface_packets.Frame U32) fictionet_interface_packets.Taken →
    Option StackBoundary.Frame
  | .unit asked octets => some ⟨RfcFormIpReading.ipAddrOf asked.next_hop, RfcFormIpReading.ipWire octets, asked.tos.val⟩
  | _ => none

/-- The frame an output down hands over. -/
def ipDownFrame : Whole.Down → Option StackBoundary.Frame
  | .frame frame => some frame
  | _ => none

/-- A SEND from above. -/
def ipSendAbove : Whole.FromTransport → Bool
  | .send _ => true
  | _ => false

private theorem owedBy_of_no_send (ev : Whole.Ev) (H : Whole.Hosts) (ch : Whole.Choices)
    (no : ∀ asked ∈ (Whole.whole H ch).above ev, ipSendAbove asked = false) :
    ipOwedOutputsBy ev = ((Whole.whole H ch).down ev).filterMap fun down =>
      (ipDownFrame down).bind fun frame => ((Whole.whole H ch).time ev).map (·, frame) := by
  cases ev <;> first
    | rfl
    | exact absurd (no _ (List.mem_singleton.mpr rfl)) (by simp [ipSendAbove])

/-- An event that takes no SEND from above sends the frames it hands down, at its time. -/
theorem ipOwedOutputsOf_of_no_send (ev : IpNativeRoutedEv)
    (no : ∀ asked ∈ ipNativeRoutedAbove c₀ ev, ipSendAbove asked = false) :
    ipOwedOutputsOf ev = (ipNativeRoutedDown c₀ ev).filterMap fun down =>
      (ipDownFrame down).bind fun frame => (ipNativeRoutedTime c₀ ev).map (·, frame) := by
  cases ev with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => exact owedBy_of_no_send ev _ _ no
    | _ => rfl
  | timed ev =>
    cases ev with
    | own ev => exact owedBy_of_no_send ev _ _ no
    | _ => rfl
  | _ => rfl

private theorem send_hands {cfg : HostConfig} {ch : Whole.Choices} {H : Whole.Hosts} {q q' : Whole.State} {ev : Whole.Ev}
    (step : Whole.Step cfg ch q ev q') {request : _}
    (asked : Whole.FromTransport.send request ∈ (Whole.whole H ch).above ev) (silent : (Whole.whole H ch).up ev = []) :
    ipOwedOutputsBy ev = [] ∧ (Whole.whole H ch).down ev ≠ [] := by
  cases ev with
  | send4 now clock req result frames told =>
    refine ⟨rfl, fun none => ?_⟩
    obtain ⟨_, _, limit, hands, up, _⟩ := step
    have empty : frames = [] := List.map_eq_nil_iff.mp none
    cases result with
    | sent hop wire =>
      have nothing : wire = [] := List.length_eq_zero_iff.mp (by rw [← hands.1, empty]; rfl)
      obtain ⟨_, _, _, _, one | one | ⟨_, _, some_, _⟩⟩ := limit
      · rw [nothing] at one; cases one.2
      · rw [nothing] at one; cases one.2.2.2.2.2
      · exact some_ nothing
    | refused => rcases up with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> cases silent
    | localError => cases up; cases silent
  | send6 now req frames told =>
    refine ⟨rfl, fun none => ?_⟩
    have empty : frames = [] := List.map_eq_nil_iff.mp none
    rcases step.2.2.1 with ⟨some_, _⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | rfl⟩
    · exact some_ empty
    all_goals cases silent
  | _ =>
    first
    | (cases asked; done)
    | (rcases List.mem_cons.mp asked with one | no
       · cases one
       · cases no)

/-- An event that hands no frame down sends no owed message. -/
theorem ipOwedOutputsOf_of_no_frame (ev : IpNativeRoutedEv)
    (none : (ipNativeRoutedDown c₀ ev).filterMap ipDownFrame = []) : ipOwedOutputsOf ev = [] := by
  cases ev with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => cases ev <;> first | rfl | cases none
    | configuredOut => cases none
    | _ => rfl
  | timed ev =>
    cases ev with
    | own ev => cases ev <;> first | rfl | cases none
    | _ => rfl
  | _ => rfl

theorem ipOwedOutputs_append (a b : List IpNativeRoutedEv) :
    ipOwedOutputs (a ++ b) = ipOwedOutputs a ++ ipOwedOutputs b := List.flatMap_append

private theorem runs_step {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop} {log : List E} {q : Q}
    (run : Rfc.Runs init step log q) : ∀ e ∈ log, ∃ a b, step a e b := by
  induction run with
  | nil => intro _ no; cases no
  | snoc _ one ih =>
    intro e listed
    rcases List.mem_append.mp listed with old | new
    · exact ih e old
    · rw [List.mem_singleton.mp new]; exact ⟨_, _, one⟩

/-- An allowed SEND that nothing above was told of hands a frame down, and sends no owed message. -/
theorem ipOwedOutputsOf_of_send {log : List IpNativeRoutedEv}
    (allowed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).Allowed log) {ev : IpNativeRoutedEv} (listed : ev ∈ log) {request : _}
    (asked : Whole.FromTransport.send request ∈ ipNativeRoutedAbove c₀ ev) (silent : ipNativeRoutedUp c₀ ev = []) :
    ipOwedOutputsOf ev = [] ∧ ipNativeRoutedDown c₀ ev ≠ [] := by
  obtain ⟨_, run⟩ := allowed
  obtain ⟨_, _, step⟩ := runs_step run ev listed
  cases ev with
  | evolved ev =>
    replace step := step.1
    cases ev with
    | normal ev =>
      obtain ⟨_, step, _⟩ := step
      cases ev <;> first | (cases asked; done) |
        (dsimp only [Whole.HostStep] at step; exact send_hands step asked silent)
    | routed ev =>
      obtain ⟨_, _, _, _, _, step, _⟩ := step
      exact send_hands step asked silent
    | taken ev =>
      obtain ⟨_, _, _, _, _, _, step, _⟩ := step
      cases ev <;> first
        | exact send_hands (cfg := hostConfigTaking _ _) (by exact step) asked silent
        | exact Whole.FromTransport.noConfusion (List.mem_singleton.mp asked)
        | cases asked
    | routedWrap4 ev =>
      obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step
      exact ⟨rfl, List.cons_ne_nil _ _⟩
    | routedWrap6 ev =>
      obtain ⟨_, _, _, _, rfl, _⟩ := step
      exact ⟨rfl, List.cons_ne_nil _ _⟩
    | _ => cases asked
  | timed ev =>
    cases ev with
    | own ev =>
      obtain ⟨⟨_, about⟩, _⟩ := step
      cases ev <;> first | (cases asked; done) | cases about
    | _ => cases asked
  | _ => cases asked

private theorem forall₂_rest {X Y : Type} {rel : X → Y → Prop} {a b : List X} {a' b' : List Y}
    (first : List.Forall₂ rel a a') (whole : List.Forall₂ rel (a ++ b) (a' ++ b')) : List.Forall₂ rel b b' := by
  induction first with
  | nil => exact whole
  | cons _ _ ih => cases whole with | cons _ rest => exact ih rest

/-- What the events `es` of a call show of the history `more` the call added. -/
structure IpLogShows (c₀ : Config) (es : List IpNativeRoutedEv) (done more : List IpEv) :
    Prop where
  sends : ∀ ev ∈ es, ∀ request, Whole.FromTransport.send request ∈ ipNativeRoutedAbove c₀ ev →
    ipNativeRoutedUp c₀ ev = [] → ipOwedOutputsOf ev = [] ∧ ipNativeRoutedDown c₀ ev ≠ []
  above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading done more
  up : List.Forall₂ RfcFormIpReading.ipReading.up (ups more) (es.flatMap (ipNativeRoutedUp c₀))
  down : List.Forall₂ RfcFormIpReading.ipReading.down (downs more) (es.flatMap (ipNativeRoutedDown c₀))

theorem IpLogShows.of_kept {l es : List IpNativeRoutedEv} {h more : List IpEv}
    (before : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading l h)
    (after : Kept (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀) RfcFormIpReading.ipReading (l ++ es) (h ++ more)) :
    IpLogShows c₀ es h more where
  sends := fun _ listed _ asked silent => ipOwedOutputsOf_of_send after.allowed (List.mem_append_right _ listed) asked silent
  above := by
    have whole := after.above
    rw [List.flatMap_append, before.above, tookAbove_append, List.nil_append] at whole
    exact List.append_cancel_left whole
  up := by
    have whole := after.up
    rw [ups_append, Rfc.madeUp, List.flatMap_append] at whole
    exact forall₂_rest before.up whole
  down := by
    have whole := after.down
    rw [downs_append, Rfc.madeDown, List.flatMap_append] at whole
    exact forall₂_rest before.down whole

private theorem tookAbove_no_send {done more : List IpEv}
    (none : ∀ asked octets, (.above (.unit asked octets) : IpEv) ∉ more) :
    ∀ asked ∈ tookAbove RfcFormIpReading.ipReading done more, ipSendAbove asked = false := by
  induction more generalizing done with
  | nil => intro _ no; cases no
  | cons ev more ih =>
    intro asked taken
    rcases List.mem_append.mp taken with here | there
    · cases ev with
      | above what =>
        obtain rfl := List.mem_singleton.mp here
        cases what with
        | unit asked octets => exact (none asked octets (List.mem_cons_self ..)).elim
        | request => rfl
        | refusal why => rcases why with (⟨_ | _⟩ | _) | _ <;> rfl
        | call what => cases what <;> rfl
      | released => obtain rfl := List.mem_singleton.mp here; rfl
      | _ => cases here
    · exact ih (fun asked octets listed => none asked octets (List.mem_cons_of_mem _ listed)) asked there

private theorem frames_at {now : Nat} (ev : IpNativeRoutedEv)
    (no : ∀ asked ∈ ipNativeRoutedAbove c₀ ev, ipSendAbove asked = false)
    (time : ∀ t, ipNativeRoutedTime c₀ ev = some t → t = now) :
    ((ipNativeRoutedDown c₀ ev).filterMap fun down =>
        (ipDownFrame down).bind fun frame => (ipNativeRoutedTime c₀ ev).map (·, frame)) =
      ((ipNativeRoutedDown c₀ ev).filterMap ipDownFrame).map (now, ·) := by
  have out (t : Nat) (frame : StackBoundary.Frame) (same : t = now) : [(t, frame)] = [(now, frame)] := by rw [same]
  cases ev with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev =>
      cases ev <;> first
        | rfl
        | exact out _ _ (time _ rfl)
        | exact absurd (no _ (List.mem_singleton.mpr rfl)) (by simp [ipSendAbove])
    | configuredOut => exact out _ _ (time _ rfl)
    | _ => rfl
  | timed ev =>
    cases ev with
    | own ev =>
      cases ev <;> first
        | rfl
        | exact out _ _ (time _ rfl)
        | exact absurd (no _ (List.mem_singleton.mpr rfl)) (by simp [ipSendAbove])
    | _ => rfl
  | _ => rfl

/-- The frames of the log are those handed down. -/
theorem IpLogShows.frames {es : List IpNativeRoutedEv} {done more : List IpEv} (shows : IpLogShows c₀ es done more) :
    (es.flatMap (ipNativeRoutedDown c₀)).filterMap ipDownFrame = (downs more).filterMap ipUnitFrame := by
  have down := shows.down
  generalize es.flatMap (ipNativeRoutedDown c₀) = made at down ⊢
  generalize downs more = given at down ⊢
  induction down with
  | nil => rfl
  | @cons item out _ _ one _ ih =>
    have same : ipDownFrame out = ipUnitFrame item := by
      cases item <;> cases out <;> first
        | exact congrArg some one
        | rfl
        | exact one.elim
    simp only [List.filterMap_cons, same, ih]

/-- **No SEND crossed.** The owed messages the call sent are the units it handed down, at its time. -/
theorem IpLogShows.no_send {es : List IpNativeRoutedEv} {done more : List IpEv} {now : Nat}
    (shows : IpLogShows c₀ es done more) (at_ : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At now es)
    (none : ∀ asked octets, (.above (.unit asked octets) : IpEv) ∉ more) :
    ipOwedOutputs es = ((downs more).filterMap ipUnitFrame).map (now, ·) := by
  have still : ∀ ev ∈ es, ∀ asked ∈ ipNativeRoutedAbove c₀ ev, ipSendAbove asked = false := by
    intro ev listed asked taken
    have there : asked ∈ tookAbove RfcFormIpReading.ipReading done more := by
      rw [← shows.above]; exact List.mem_flatMap.mpr ⟨ev, listed, taken⟩
    exact tookAbove_no_send none asked there
  rw [← shows.frames]
  clear shows
  induction es with
  | nil => rfl
  | cons ev es ih =>
    have rest := ih (fun one listed => at_ one (List.mem_cons_of_mem _ listed))
      (fun one listed => still one (List.mem_cons_of_mem _ listed))
    have own := ipOwedOutputsOf_of_no_send (c₀ := c₀) ev (still ev (List.mem_cons_self ..))
    have time := at_ ev (List.mem_cons_self ..)
    change ipOwedOutputsOf ev ++ ipOwedOutputs es = _
    rw [rest, own, List.flatMap_cons, List.filterMap_append, List.map_append]
    congr 1
    exact frames_at ev (still ev (List.mem_cons_self ..)) time

/-- **Nothing handed down.** The call sent no owed message, whatever came from above. -/
theorem IpLogShows.no_unit {es : List IpNativeRoutedEv} {done more : List IpEv}
    (shows : IpLogShows c₀ es done more) (none : (downs more).filterMap ipUnitFrame = []) :
    ipOwedOutputs es = [] := by
  rw [← shows.frames, List.filterMap_flatMap] at none
  refine List.flatMap_eq_nil_iff.mpr fun ev listed => ?_
  exact ipOwedOutputsOf_of_no_frame ev (List.flatMap_eq_nil_iff.mp none ev listed)

/-- **A SEND.** The one unit handed down is the request's own, so no owed message went out. -/
theorem IpLogShows.send {es : List IpNativeRoutedEv} {done : List IpEv} {asked : _} {payload : List U8}
    {below : fictionet_interface_packets.Frame U32} {octets : List U8}
    (shows : IpLogShows c₀ es done [.above (.unit asked payload), .down (.unit below octets)]) :
    ipOwedOutputs es = [] := by
  have up : es.flatMap (ipNativeRoutedUp c₀) = [] :=
    List.length_eq_zero_iff.mp shows.up.length_eq.symm
  have above := shows.above
  simp only [tookAbove, List.append_nil] at above
  obtain ⟨ev, listed, taken⟩ := List.mem_flatMap.mp (above ▸ List.mem_singleton.mpr rfl)
  obtain ⟨own, some_⟩ := shows.sends ev listed _ taken (List.flatMap_eq_nil_iff.mp up ev listed)
  obtain ⟨first, rest, rfl⟩ := List.append_of_mem listed
  have one : ((first ++ ev :: rest).flatMap (ipNativeRoutedDown c₀)).length = 1 := shows.down.length_eq.symm
  rw [List.flatMap_append, List.flatMap_cons, List.length_append, List.length_append] at one
  have pos := List.length_pos_iff.mpr some_
  have before : first.flatMap (ipNativeRoutedDown c₀) = [] := List.length_eq_zero_iff.mp (by omega)
  have after : rest.flatMap (ipNativeRoutedDown c₀) = [] := List.length_eq_zero_iff.mp (by omega)
  have quiet : ∀ {log : List IpNativeRoutedEv}, log.flatMap (ipNativeRoutedDown c₀) = [] → ipOwedOutputs log = [] := by
    intro log none
    exact List.flatMap_eq_nil_iff.mpr fun ev listed =>
      ipOwedOutputsOf_of_no_frame ev (by rw [List.flatMap_eq_nil_iff.mp none ev listed]; rfl)
  rw [ipOwedOutputs_append, quiet before, List.nil_append]
  change ipOwedOutputsOf ev ++ ipOwedOutputs rest = []
  rw [own, quiet after]; rfl

#print axioms IpLogShows.of_kept
#print axioms IpLogShows.no_send
#print axioms IpLogShows.no_unit
#print axioms IpLogShows.send

end StackGlue.Poll
