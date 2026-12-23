import StackProofs.Top.Glue.PollPublicUdpFacadeHistory

/-! # UDP leaves no record alone

An item `.offered b` of what crossed a layer says that the record `b` was handed to it from below and
that it left it alone. Native UDP never does: its `arrive` never answers `Held`
(`RetainedUdpBundleState.arrive`, `PublicSourceState.arrive`: `a ≠ .Held`). `allTaken h` says it of a
whole list of items, and `PublicUdpKept` is `Kept` of UDP's run and of its public items together with
`allTaken`. Every step that adds items to the public history adds ones written out, so
`allTaken step = true` is closed by `rfl` there. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

section Items

variable {Bl Ab Rq Ur Rd Rf Q A N : Type}

/-- The item is not a record that was handed to the layer and left alone. -/
def itemTaken : Ev Bl Ab Rq Ur Rd Rf Q A N → Bool
  | .offered _ => false
  | _ => true

/-- No item is a record that was left alone. -/
def allTaken (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) : Bool := h.all itemTaken

theorem allTaken_cons (e : Ev Bl Ab Rq Ur Rd Rf Q A N) (h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    allTaken (e :: h) = (itemTaken e && allTaken h) := rfl

theorem allTaken_append (a b : List (Ev Bl Ab Rq Ur Rd Rf Q A N)) :
    allTaken (a ++ b) = (allTaken a && allTaken b) := by
  induction a with
  | nil => rfl
  | cons e rest ih => rw [List.cons_append, allTaken_cons, allTaken_cons, ih, Bool.and_assoc]

/-- Both parts have none, so the whole has none. -/
theorem allTaken_append_of {a b : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (first : allTaken a = true)
    (then_ : allTaken b = true) : allTaken (a ++ b) = true := by
  rw [allTaken_append, first, then_]; rfl

/-- No record of the list was left alone. -/
theorem not_left_of_allTaken {h : List (Ev Bl Ab Rq Ur Rd Rf Q A N)} (all : allTaken h = true) (b : Bl) :
    Ev.offered b ∉ h := by
  intro here
  have taken : false = true := List.all_eq_true.mp all _ here
  cases taken

end Items

/-- An item of the layer's own history is left alone in the public history only if it was there. -/
theorem itemTaken_layer (e : UdpPullHistoryItem) : itemTaken (PublicUdpHistoryItem.layerEvent e) = itemTaken e := by
  cases e with
  | above w =>
    cases w with
    | unit asked _ => cases asked
    | request asked => cases asked
    | call _ => rfl
    | refusal _ => rfl
  | _ => rfl

theorem allTaken_layer (step : List UdpPullHistoryItem) :
    allTaken (step.map PublicUdpHistoryItem.layerEvent) = allTaken step := by
  induction step with
  | nil => rfl
  | cons e rest ih => rw [List.map_cons, allTaken_cons, allTaken_cons, ih, itemTaken_layer]

/-- UDP's run and what crossed its sides agree, and UDP left no record alone. -/
structure PublicUdpKept (facts₀ : Udp.Host.Facts) (c₀ : Cfg) (l : List RetainedUdpEvent)
    (h : List PublicUdpHistoryItem) : Prop
    extends Kept (retainedUdpForm facts₀ c₀) publicUdpReading l h where
  /-- "UDP takes every packet." -/
  tookAll : allTaken h = true

/-- Closes `allTaken step = true` for a step whose items are written out. -/
macro "udp_all_taken" : tactic => `(tactic| first | rfl | assumption)

/-- More of the run with more items, none of them a record left alone. -/
theorem PublicUdpKept.grow {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l l' : List RetainedUdpEvent}
    {h more : List PublicUdpHistoryItem} (before : PublicUdpKept facts₀ c₀ l h)
    (kept : Kept (retainedUdpForm facts₀ c₀) publicUdpReading l' (h ++ more))
    (taken : allTaken more = true := by udp_all_taken) : PublicUdpKept facts₀ c₀ l' (h ++ more) :=
  ⟨kept, allTaken_append_of before.tookAll taken⟩

/-- A layer history with no record left alone, read at the public boundary. -/
theorem PublicUdpKept.of_layer {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent}
    {h : List UdpPullHistoryItem} (kept : Kept (retainedUdpForm facts₀ c₀) udpPullReading l h)
    (taken : allTaken h = true := by udp_all_taken) :
    PublicUdpKept facts₀ c₀ l (h.map PublicUdpHistoryItem.layerEvent) :=
  ⟨publicUdpReading_keep_layer kept, (allTaken_layer h).trans taken⟩

/-- `publicUdpReading_keep_ready_send`, with the items of a ready send: a call and its answer. -/
theorem PublicUdpKept.ready_send {facts : Udp.Host.Facts} {cfg : Cfg} {q next : RunWithConfig}
    {packet : Udp.Host.PendingSend} {events : List RetainedUdpEvent} {history : List PublicUdpHistoryItem}
    (kept : PublicUdpKept facts cfg events history)
    (run : Rfc.Runs (udpConfiguredInit facts) (RetainedUdpEvent.step facts cfg) events q)
    (take : RetainedUdpEvent.step facts cfg q (nativeReadyTake facts cfg q packet) next) :
    PublicUdpKept facts cfg (events ++ [nativeReadyTake facts cfg q packet])
      (history ++ publicUdpReadySendItems packet) :=
  kept.grow (publicUdpReading_keep_ready_send kept.toKept run take) rfl

#print axioms not_left_of_allTaken
#print axioms allTaken_layer
#print axioms PublicUdpKept.ready_send

end StackGlue.Poll
