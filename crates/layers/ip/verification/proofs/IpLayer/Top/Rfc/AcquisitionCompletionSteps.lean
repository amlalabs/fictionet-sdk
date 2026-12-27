import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.Rfc.AcquisitionCompletion

/-! Extend the ordinary IP reading across steps that do not complete acquisition. -/

open Aeneas Aeneas.Std fictionet_layer_ip
open Machines Machines.Calls FictionetSpec.Ip.Host IpLayerHost RfcFormIpReading

set_option autoImplicit false

namespace IpLayerTop

private def liftIpTold :
    Told IpLayerUp IpAnswer fictionet_interface_datagrams.SendRefusal →
    Told IpLayerUp IpAnswerWithCompletion fictionet_interface_datagrams.SendRefusal
  | .record record => .record record
  | .never reason => .never reason
  | .answer answer => .answer (.inl answer)

private theorem forget_liftIpTold (out : Told IpLayerUp IpAnswer fictionet_interface_datagrams.SendRefusal) :
    forgetIpUnitCompletion (liftIpTold out) = some out := by
  cases out <;> rfl

/-- Embed an existing layer event, leaving its actual payload or answer unchanged. -/
def liftIpEvent : IpEv → IpEvWithCompletion
  | .below b => .below b
  | .offered b => .offered b
  | .unsent reason => .unsent reason
  | .up told => .up (liftIpTold told)
  | .above w => .above w
  | .down d => .down d
  | .deferred time => .deferred time
  | .lost told => .lost (liftIpTold told)
  | .released => .released
  | .failedUp token => .failedUp token
  | .failed token => .failed token
  | .resolving token => .resolving token
  | .waiting token => .waiting token

@[simp] theorem forget_liftIpEvent (event : IpEv) :
    forgetIpUnitEvent (liftIpEvent event) = some event := by
  cases event <;> simp [liftIpEvent, forgetIpUnitEvent, forget_liftIpTold]

theorem forgetIpUnitEvent_append_lift (history : List IpEvWithCompletion) (step : List IpEv) :
    (history ++ step.map liftIpEvent).filterMap forgetIpUnitEvent =
      history.filterMap forgetIpUnitEvent ++ step := by
  rw [List.filterMap_append]
  induction step with
  | nil => rfl
  | cons event rest ih =>
    have mapped : (rest.map liftIpEvent).filterMap forgetIpUnitEvent = rest :=
      List.append_cancel_left ih
    simp only [List.map_cons, List.filterMap_cons, forget_liftIpEvent, mapped]

theorem forgetIpUnitEvent_downs (history : List IpEvWithCompletion) :
    downs (history.filterMap forgetIpUnitEvent) = downs history := by
  have projection (event : IpEvWithCompletion) :
      (forgetIpUnitEvent event).bind Ev.asDown = event.asDown := by
    cases event <;> try rfl
    all_goals
      rename_i told
      cases told <;> try rfl
      rename_i answer
      cases answer <;> rfl
  simp only [downs, List.filterMap_filterMap, projection]

private theorem liftIpEvent_downs (events : List IpEv) :
    downs (events.map liftIpEvent) = downs events := by
  have projected := forgetIpUnitEvent_append_lift [] events
  simp only [List.nil_append, List.filterMap_nil] at projected
  rw [← forgetIpUnitEvent_downs, projected]

private theorem liftIpEvent_ups (events : List IpEv) :
    ups (events.map liftIpEvent) = (ups events).map liftIpTold := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    cases event <;> simp only [ups, List.map_cons, List.filterMap_cons, liftIpEvent, Ev.asUp] at ih ⊢ <;> rw [ih]

private theorem liftIpEvent_tookBelow (history : List IpEvWithCompletion) (events : List IpEv) :
    tookBelow ipReadingWithCompletion history (events.map liftIpEvent) =
      tookBelow ipReading (history.filterMap forgetIpUnitEvent) events := by
  induction events generalizing history with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.map_cons, tookBelow, ih, List.filterMap_append, List.filterMap_cons,
      forget_liftIpEvent, List.filterMap_nil]
    cases event with
    | below _ | unsent _ => simp only [liftIpEvent, ipReadingWithCompletion, forgetIpUnitEvent_downs]
    | _ => rfl

private theorem liftIpEvent_tookAbove (history : List IpEvWithCompletion) (events : List IpEv) :
    tookAbove ipReadingWithCompletion history (events.map liftIpEvent) =
      tookAbove ipReading (history.filterMap forgetIpUnitEvent) events := by
  induction events generalizing history with
  | nil => rfl
  | cons event rest ih =>
    simp only [List.map_cons, tookAbove, ih, List.filterMap_append, List.filterMap_cons,
      forget_liftIpEvent, List.filterMap_nil]
    cases event <;> rfl

/-- The inputs from above that set the host: acquisition, loopback, the
IPv4 reassembly timeout and `any_ip`. IP answers them with unit (or a refusal). -/
@[simp] def SetterInput : Whole.FromTransport → Prop
  | .setAcquiring4 _ | .setLoopback _ | .setReassemblyTimeout _ | .setAnyIp _ | .setGateway4 _ _ =>
    True
  | _ => False

/-- The events that take a setter input. -/
@[simp] def SetterEvent : Whole.Ev → Prop
  | .setAcquiring4 _ | .setLoopback _ | .setReassemblyTimeout _ _ | .setAnyIp _ | .setGateway4 _ _ =>
    True
  | _ => False

private theorem ipRfcWithCompletion_up_without_setters {hosts : Whole.Hosts}
    (events : List Whole.Ev) (noSetter : ∀ e ∈ events, ¬ SetterEvent e) :
    events.flatMap (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).up =
      (events.flatMap (Whole.wholeAnyIds4 hosts ipChoices).up).map Sum.inl := by
  induction events with
  | nil => rfl
  | cons event rest ih =>
    have restNo : ∀ e ∈ rest, ¬ SetterEvent e :=
      fun e member => noSetter e (List.mem_cons_of_mem _ member)
    simp only [List.flatMap_cons, List.map_append, ih restNo]
    cases event with
    | setAcquiring4 _ | setLoopback _ | setReassemblyTimeout _ _ | setAnyIp _ | setGateway4 _ _ =>
      exact (noSetter _ List.mem_cons_self trivial).elim
    | _ => rfl

private theorem liftIpTold_matches
    {observed : List (Told IpLayerUp IpAnswer fictionet_interface_datagrams.SendRefusal)}
    {expected : List Whole.Up}
    (reads : List.Forall₂ ipReading.up observed expected) :
    List.Forall₂ ipReadingWithCompletion.up (observed.map liftIpTold)
      (expected.map Sum.inl) := by
  induction reads with
  | nil => exact .nil
  | cons related _ ih =>
    refine .cons ?_ ih
    simpa only [ipReadingWithCompletion, forget_liftIpTold] using related

private theorem appendReads {α β : Type} {reads : α → β → Prop}
    {a b : List α} {c d : List β}
    (first : List.Forall₂ reads a c) (last : List.Forall₂ reads b d) :
    List.Forall₂ reads (a ++ b) (c ++ d) := by
  induction first with
  | nil => exact last
  | cons related _ ih => exact .cons related ih

/-- Replay a native suffix that logs no setter call. The old law
determines every input and ordinary output of the suffix. The extended prefix
can already contain any number of genuine unit acknowledgments. -/
theorem kept_ipCompletion_lift_step {hosts : Whole.Hosts}
    {log events : List Whole.Ev} {history : List IpEvWithCompletion} {step : List IpEv}
    (extended : Kept (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) ipReadingWithCompletion log history)
    (before : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipReading log
      (history.filterMap forgetIpUnitEvent))
    (after : Kept (Whole.wholeAnyIds4 hosts ipChoices) ipReading (log ++ events)
      (history.filterMap forgetIpUnitEvent ++ step))
    (noSetter : ∀ e ∈ events, ¬ SetterEvent e) :
    Kept (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)) ipReadingWithCompletion (log ++ events)
      (history ++ step.map liftIpEvent) := by
  obtain ⟨below, above, up, down⟩ := before.step after
  refine ⟨after.allowed, ?_, ?_, ?_, ?_⟩
  · rw [List.flatMap_append, extended.below, tookBelow_append, List.nil_append, liftIpEvent_tookBelow]
    exact congrArg _ below
  · rw [List.flatMap_append, extended.above, tookAbove_append, List.nil_append, liftIpEvent_tookAbove]
    exact congrArg _ above
  · rw [ups_append, Rfc.madeUp, List.flatMap_append, liftIpEvent_ups,
        ipRfcWithCompletion_up_without_setters events noSetter]
    exact appendReads extended.up (liftIpTold_matches up)
  · rw [downs_append, Rfc.madeDown, List.flatMap_append, liftIpEvent_downs]
    exact appendReads extended.down down

section Replay

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

abbrev ipCompletionNativeLayer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  Ip.Insts.Fictionet_coreLayerTakesAToIpSharedASliceU8UpDatagramSharedASliceU8ErroredSharedASliceU8TakenPairRefusalUpDatagramSharedASliceU8ErroredSharedASliceU8PortUnreachableDatagramSharedASliceU8IpSendU32TupleFrameU32SendRefusalOptionRefused mem

theorem ipRelHosts_kept
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log : List Whole.Ev} {calls : List IpEv}
    (live : IpRelHosts mem hosts c₀ e4 g4 g6 ct ip log calls) :
    Kept (Whole.wholeAnyIds4 hosts ipChoices) ipReading log calls := by
  obtain ⟨_, _, _, _, related⟩ := live
  exact related.kept

theorem ipRfcWithCompletion_clock (hosts : Whole.Hosts) (log : List Whole.Ev) (now : U64) :
    (ipRfcWithCompletion (Whole.wholeAnyIds4 hosts ipChoices)).clock log now =
      (Whole.wholeAnyIds4 hosts ipChoices).clock log now := by
  simp only [Rfc.clock, ipRfcWithCompletion_latest]

/-- Exact extension when the suffix takes no upper setter command.
The native readback rules out those events without an extra premise about its log. -/
theorem ipRelWithCompletion_replay
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {hosts : Whole.Hosts}
    {c₀ : Config} {e4 : List Cidr4} {g4 : List U32} {g6 : List U128}
    {ct : Whole.State → Prop} {ip written : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {log events : List Whole.Ev} {calls : List IpEvWithCompletion} {step : List IpEv}
    (live : IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct ip log calls)
    (reached : IpRelHosts mem hosts c₀ e4 g4 g6 ct written (log ++ events)
      (calls.filterMap forgetIpUnitEvent ++ step))
    (ordinary : ∀ x ∈ tookAbove ipReading (calls.filterMap forgetIpUnitEvent) step,
      ¬ SetterInput x) :
    IpRelWithCompletion mem hosts c₀ e4 g4 g6 ct written (log ++ events)
      (calls ++ step.map liftIpEvent) := by
  have before := ipRelHosts_kept live.1
  have after := ipRelHosts_kept reached
  have noSetter : ∀ e ∈ events, ¬ SetterEvent e := by
    intro e member setter
    rw [← (before.step after).2.1] at ordinary
    cases e with
    | setAcquiring4 enabled =>
      exact ordinary (.setAcquiring4 enabled : Whole.FromTransport) (List.mem_flatMap.mpr ⟨_, member, by simp [Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps]⟩) trivial
    | setLoopback b =>
      exact ordinary (.setLoopback b : Whole.FromTransport) (List.mem_flatMap.mpr ⟨_, member, by simp [Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps]⟩) trivial
    | setAnyIp on =>
      exact ordinary (.setAnyIp on : Whole.FromTransport) (List.mem_flatMap.mpr ⟨_, member, by simp [Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps]⟩) trivial
    | setGateway4 g learned =>
      exact ordinary (.setGateway4 g learned : Whole.FromTransport) (List.mem_flatMap.mpr ⟨_, member, by simp [Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps]⟩) trivial
    | setReassemblyTimeout ms ok =>
      exact ordinary (.setReassemblyTimeout ms : Whole.FromTransport) (List.mem_flatMap.mpr ⟨_, member, by simp [Whole.wholeAnyIds4, Whole.whole, Rfc.ofSteps]⟩) trivial
    | _ => exact setter
  refine ⟨?_, kept_ipCompletion_lift_step live.2 before after noSetter⟩
  rw [forgetIpUnitEvent_append_lift]
  exact reached

end Replay

end IpLayerTop
