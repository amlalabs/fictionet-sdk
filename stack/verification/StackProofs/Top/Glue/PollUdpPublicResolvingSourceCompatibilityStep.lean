import StackProofs.Top.Glue.PollUdpPublicResolvingSourceCompatibility

/-! # Old step theorems on the public source history

Two adapters, for two domains.
- `Embeds.lift`: an old theorem about whole histories, on an old history. The step
  may be any old one. What it does not say is the rows' own checks, so the caller
  gives those at the returned sockets, from native fields, and the order in which
  the added events happened.
- `PublicSourceState.step_of_old_body`: an old theorem about the table alone, after
  any public history, `Want` sends included, while every entry outside the ordinary
  run is a wildcard. The caller gives the run's step and its four boundary facts,
  as `kept_append_retained_events` asked. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

/-- `log` is a chronological order of the events the old step added. -/
structure PublicUdpLog.Orders (log : PublicUdpLog) (added : ColdWildcardEgressEvents)
    (lookupAdded : List ColdWildcardLookupEvent) : Prop where
  model : log.model = added.pulls.map PublicUdpHistoryItem.layerEvent
  sources : log.sources = added.wildcards.map .wildcard
  lookups : log.lookups = lookupAdded.map .ofWildcard

/-- `history` after an old step to `after` whose events happened in the order
`log`. -/
def PublicSourceHistory.after (history : PublicSourceHistory) (after : ColdWildcardResolvingHistory)
    (added : ColdWildcardEgressEvents) (log : PublicUdpLog) : PublicSourceHistory :=
  history.next added.ordinary log (after.base.tracked.map .wildcard) (publicSourceRefusalOf after.base.refusal)
    after.lookups

theorem PublicSourceHistory.Embeds.after {history : PublicSourceHistory} {old after : ColdWildcardResolvingHistory}
    {added : ColdWildcardEgressEvents} {lookupAdded : List ColdWildcardLookupEvent} {log : PublicUdpLog}
    (same_ : history.Embeds old) (events : after.base.events = old.base.events.append added)
    (lookupLog : after.log = old.log ++ lookupAdded) (order : log.Orders added lookupAdded) :
    (history.after after added log).Embeds after := by
  constructor
  · change history.ordinary ++ added.ordinary = _
    rw [same_.ordinary, events]; rfl
  · change PublicUdpLog.model (history.log ++ log) = _
    rw [PublicUdpLog.model_append, same_.model, order.model, events]; exact List.map_append.symm
  · change PublicUdpLog.sources (history.log ++ log) = _
    rw [PublicUdpLog.sources_append, same_.sources, order.sources, events]; exact List.map_append.symm
  · change PublicUdpLog.lookups (history.log ++ log) = _
    rw [PublicUdpLog.lookups_append, same_.lookupLog, order.lookups, lookupLog]; exact List.map_append.symm
  · rfl
  · rfl
  · rfl

section Lift

variable {TM UM TE UE B G C O U P Rows Addr : Type}
local notation "Sockets" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
variable {udp : sockets.UdpMemory UM UE U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}

/-- `step` is the old theorem, its other premises applied. -/
theorem PublicSourceHistory.Embeds.lift {history : PublicSourceHistory} {set set' : Sockets}
    {old : ColdWildcardResolvingHistory} (same_ : history.Embeds old)
    (initial : history.At udp c₀ facts₀ n set)
    (step : old.At udp c₀ facts₀ n set → old.Reaches udp c₀ facts₀ n set')
    (checks : UdpWildcardTableNative (udpMemOf udp) set'.udp.udp) :
    ∃ (after : ColdWildcardResolvingHistory) (added : ColdWildcardEgressEvents)
      (lookupAdded : List ColdWildcardLookupEvent), after.At udp c₀ facts₀ n set' ∧
      after.base.events = old.base.events.append added ∧ after.log = old.log ++ lookupAdded ∧
      ∀ log : PublicUdpLog, log.Orders added lookupAdded → allTaken added.pulls = true →
        (history.after after added log).Embeds after ∧
          (history.after after added log).At udp c₀ facts₀ n set' := by
  have old_ := same_.at_native_iff.mp initial
  obtain ⟨after, added, lookupAdded, at_, events, lookupLog⟩ := step old_.1
  refine ⟨after, added, lookupAdded, at_, events, lookupLog, fun log order taken => ?_⟩
  have next := same_.after events lookupLog order
  have all : allTaken after.base.events.pulls = true := by
    rw [events]; exact allTaken_append_of old_.2.2 taken
  exact ⟨next, next.at_native_iff.mpr ⟨at_, checks, all⟩⟩

/-- The same for the ordinary and owing stages. -/
theorem PublicSourceHistory.Embeds.lift_ordinary {history : PublicSourceHistory} {set set' : Sockets}
    {base : ColdWildcardEgressHistory}
    {past : List ColdWildcardLookupEvent} (same_ : history.Embeds ⟨base, fun _ => .none, past⟩)
    (initial : history.At udp c₀ facts₀ n set)
    (step : base.At udp c₀ facts₀ n set → base.Reaches udp c₀ facts₀ n set')
    (checks : UdpWildcardTableNative (udpMemOf udp) set'.udp.udp) :
    ∃ (after : ColdWildcardEgressHistory) (added : ColdWildcardEgressEvents),
      after.At udp c₀ facts₀ n set' ∧ after.events = base.events.append added ∧
      ∀ log : PublicUdpLog, log.Orders added [] → allTaken added.pulls = true →
        (history.after ⟨after, fun _ => .none, past⟩ added log).Embeds ⟨after, fun _ => .none, past⟩ ∧
          (history.after ⟨after, fun _ => .none, past⟩ added log).At udp c₀ facts₀ n set' := by
  have old_ := same_.at_ordinary_native_iff.mp initial
  obtain ⟨after, added, at_, events⟩ := step old_.1
  refine ⟨after, added, at_, events, fun log order taken => ?_⟩
  have next := same_.after (after := ⟨after, fun _ => .none, past⟩) events (List.append_nil past).symm order
  have all : allTaken after.events.pulls = true := by
    rw [events]; exact allTaken_append_of old_.2.2 taken
  exact ⟨next, next.at_ordinary_native_iff.mpr ⟨at_, checks, all⟩⟩

end Lift

section Body

variable {UM U P Rows Addr : Type}
variable {mem : memory.Memory UM U P Rows Addr} {c₀ : Cfg} {facts₀ : Udp.Host.Facts} {n : Usize}
variable {u u' : Udp UM U P Rows Addr}
variable {l events : List RetainedUdpEvent} {h : List PublicUdpHistoryItem} {step : List UdpPullHistoryItem}
variable {q q' : RunWithConfig} {tagged tagged' : List (Usize × Udp.Host.PendingSend)}
variable {tracked tracked' : List ColdWildcardTracked} {lookups lookups' : ColdWildcardLookups}
variable {refusal refusal' : Option (ColdWildcardOccurrence × fictionet_interface_datagrams.SendRefusal)}

/-- The table an old theorem asks for, after any public history. -/
theorem PublicSourceState.old_body
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (tracked.map .wildcard) lookups
      (publicSourceRefusalOf refusal)) :
    ColdWildcardManyResolvingBody mem (cfgWithLive c₀ q.live) u q.res
      (ups (projectUdpHistory (publicUdpLayerItems h))) n tagged tracked lookups refusal :=
  publicUdpPortHistory_eq h ▸ (publicSourceBody_wildcards_iff.mp st.body).1

theorem PublicSourceState.step_of_old_body
    (st : PublicSourceState mem c₀ facts₀ n u l h q tagged (tracked.map .wildcard) lookups
      (publicSourceRefusalOf refusal))
    (run : Rfc.Runs (udpConfiguredInit facts₀) (RetainedUdpEvent.step facts₀ c₀) (l ++ events) q')
    (below : events.flatMap (retainedUdpForm facts₀ c₀).below =
      tookBelow udpPullReading (publicUdpLayerItems h) step)
    (above : events.flatMap (retainedUdpForm facts₀ c₀).above =
      tookAbove udpPullReading (publicUdpLayerItems h) step)
    (up : List.Forall₂ udpPullReading.up (ups step) ((retainedUdpForm facts₀ c₀).madeUp events))
    (down : List.Forall₂ udpPullReading.down (downs step) ((retainedUdpForm facts₀ c₀).madeDown events))
    (body : ColdWildcardManyResolvingBody mem (cfgWithLive c₀ q'.live) u' q'.res
      (ups (projectUdpHistory (publicUdpLayerItems h ++ step))) n tagged' tracked' lookups' refusal')
    (notUnfit : u'.send_error = none ∨ u'.send_error_at ≠ UNFIT)
    (slotSound : u'.send_error = none → q'.res.ReportSlotSound)
    (lookupSound : u'.send_error = none → ∀ i hop, lookups' i ≠ .failed hop)
    (checks : UdpWildcardTableNative mem u') (taken : allTaken step = true := by udp_all_taken) :
    PublicSourceState mem c₀ facts₀ n u' (l ++ events) (h ++ step.map PublicUdpHistoryItem.layerEvent) q' tagged'
      (tracked'.map .wildcard) lookups' (publicSourceRefusalOf refusal') :=
  ⟨run, publicUdpReading_append_layer st.kept ⟨q', run⟩ below above up down taken, notUnfit,
    (publicUdpPortHistory_append_layer h step).symm ▸ publicSourceBody_wildcards_iff.mpr ⟨body, checks.2⟩, slotSound, lookupSound,
    (udpTableChecks_native_iff body.config body.bootstrapMode).mpr checks.1⟩

end Body

#print axioms PublicSourceHistory.Embeds.lift
#print axioms PublicSourceHistory.Embeds.lift_ordinary
#print axioms PublicSourceState.old_body
#print axioms PublicSourceState.step_of_old_body

end StackGlue.Poll
