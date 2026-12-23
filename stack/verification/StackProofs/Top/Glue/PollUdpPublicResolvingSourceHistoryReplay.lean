import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryState

/-! # Old layer steps on the public history

The old steps extend a layer history `h` by items `step`, read after `h`. On a
public history the same step is read after `publicUdpLayerItems history`, which
leaves out only the ordinary public SENDs. So an old step's four boundary facts
extend `publicUdpReading`, whatever DF modes were sent before. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private def layerTold : Told Ab PublicUdpAnswer Nr → Option (Told Ab UdpPullAnswer Nr)
  | .record record => some (.record record)
  | .answer (.inl answer) => some (.answer answer)
  | .answer (.inr _) => none
  | .never refusal => some (.never refusal)

/-- The layer item a public item is, if it is one. -/
def publicUdpLayerItem : PublicUdpHistoryItem → Option UdpPullHistoryItem
  | .below record => some (.below record)
  | .up report => (layerTold report).map .up
  | .above (.call (.inl q)) => some (.above (.call q))
  | .above (.call (.inr _)) => none
  | .above (.refusal why) => some (.above (.refusal why))
  | .above (.unit q _) | .above (.request q) => nomatch q
  | .down item => some (.down item)
  | .unsent why => some (.unsent why)
  | .lost report => (layerTold report).map .lost
  | .released => some .released
  | .deferred now => some (.deferred now)
  | .waiting token => some (.waiting token)
  | .resolving token => some (.resolving token)
  | .failed token => some (.failed token)
  | .failedUp token => some (.failedUp token)
  | .offered record => some (.offered record)

def publicUdpLayerItems (history : List PublicUdpHistoryItem) : List UdpPullHistoryItem :=
  history.filterMap publicUdpLayerItem

private def publicTold : Told Ab UdpPullAnswer Nr → Told Ab PublicUdpAnswer Nr
  | .record record => .record record
  | .answer answer => .answer (.inl answer)
  | .never refusal => .never refusal

private theorem layerItem_layer (e : UdpPullHistoryItem) :
    publicUdpLayerItem (PublicUdpHistoryItem.layerEvent e) = some e := by
  cases e with
  | up t | lost t => cases t <;> rfl
  | above q => cases q with
    | unit q _ | request q => cases q
    | call _ | refusal _ => rfl
  | _ => rfl

@[simp] theorem publicUdpLayerItems_layer (h : List UdpPullHistoryItem) :
    publicUdpLayerItems (h.map PublicUdpHistoryItem.layerEvent) = h := by
  simp [publicUdpLayerItems, layerItem_layer]

@[simp] theorem publicUdpLayerItems_append (a b : List PublicUdpHistoryItem) :
    publicUdpLayerItems (a ++ b) = publicUdpLayerItems a ++ publicUdpLayerItems b := List.filterMap_append

/-- What went up, without the ordinary public SENDs. -/
private theorem ups_items (history : List PublicUdpHistoryItem) :
    (ups history).filterMap layerTold = ups (publicUdpLayerItems history) := by
  induction history with
  | nil => rfl
  | cons e rest ih =>
    have first : (ups [e]).filterMap layerTold = ups (publicUdpLayerItems [e]) := by
      cases e with
      | up t => rcases t with _ | (_ | _) | _ <;> rfl
      | lost t => rcases t with _ | (_ | _) | _ <;> rfl
      | above q => cases q with
        | unit q _ | request q => cases q
        | call q => cases q <;> rfl
        | refusal _ => rfl
      | _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, ups_append, List.filterMap_append, publicUdpLayerItems_append,
      ups_append, first, ih]

theorem publicUdpPortHistory_eq (history : List PublicUdpHistoryItem) :
    publicUdpPortHistory history = ups (projectUdpHistory (publicUdpLayerItems history)) := by
  have same_ : ∀ h : List UdpPullHistoryItem,
      ups (projectUdpHistory ((ups h).map Ev.up)) = ups (projectUdpHistory h) := by
    intro h
    induction h with
    | nil => rfl
    | cons e rest ih =>
      have first : ups (projectUdpHistory ((ups [e]).map Ev.up)) = ups (projectUdpHistory [e]) := by
        cases e with
        | above q => cases q with
          | unit q _ | request q => cases q
          | call q => rcases q with _ | ⟨⟩ <;> rfl
          | refusal _ => rfl
        | lost t => rcases t with _ | (_ | (_ | _ | _)) | _ <;> rfl
        | _ => rfl
      rw [show e :: rest = [e] ++ rest from rfl, ups_append, List.map_append, projectUdpHistory_append,
        projectUdpHistory_append, ups_append, ups_append, first, ih]
  rw [← same_, ← ups_items]
  rfl

theorem publicUdpPortHistory_append_layer (history : List PublicUdpHistoryItem) (step : List UdpPullHistoryItem) :
    publicUdpPortHistory (history ++ step.map PublicUdpHistoryItem.layerEvent) =
      ups (projectUdpHistory (publicUdpLayerItems history ++ step)) := by
  rw [publicUdpPortHistory_eq, publicUdpLayerItems_append, publicUdpLayerItems_layer]

theorem publicUdpReading_below_layer (history : List PublicUdpHistoryItem) (step : List UdpPullHistoryItem) :
    tookBelow publicUdpReading history (step.map PublicUdpHistoryItem.layerEvent) =
      tookBelow udpPullReading (publicUdpLayerItems history) step := by
  induction step generalizing history with
  | nil => rfl
  | cons e rest ih =>
    have first : tookBelow publicUdpReading history [PublicUdpHistoryItem.layerEvent e] =
        tookBelow udpPullReading (publicUdpLayerItems history) [e] := by
      cases e with
      | above q => cases q with
        | unit q _ | request q => cases q
        | call _ | refusal _ => rfl
      | _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append, tookBelow_append, tookBelow_append, ih,
      publicUdpLayerItems_append, publicUdpLayerItems_layer]
    exact congrArg (· ++ _) first

theorem publicUdpReading_above_layer (history : List PublicUdpHistoryItem) (step : List UdpPullHistoryItem) :
    tookAbove publicUdpReading history (step.map PublicUdpHistoryItem.layerEvent) =
      tookAbove udpPullReading (publicUdpLayerItems history) step := by
  induction step generalizing history with
  | nil => rfl
  | cons e rest ih =>
    have first : tookAbove publicUdpReading history [PublicUdpHistoryItem.layerEvent e] =
        tookAbove udpPullReading (publicUdpLayerItems history) [e] := by
      cases e with
      | above q => cases q with
        | unit q _ | request q => cases q
        | call q =>
          change [udpPullReading.above ((ups history).filterMap layerTold) (.call q)] = _
          rw [ups_items]; rfl
        | refusal why =>
          change [udpPullReading.above ((ups history).filterMap layerTold) (.refusal why)] = _
          rw [ups_items]; rfl
      | _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append, tookAbove_append, tookAbove_append, ih,
      publicUdpLayerItems_append, publicUdpLayerItems_layer]
    exact congrArg (· ++ _) first

private theorem ups_layer (h : List UdpPullHistoryItem) :
    ups (h.map PublicUdpHistoryItem.layerEvent) = (ups h).map publicTold := by
  induction h with
  | nil => rfl
  | cons e rest ih =>
    have first : ups [PublicUdpHistoryItem.layerEvent e] = (ups [e]).map publicTold := by
      cases e with
      | above q => cases q with
        | unit q _ | request q => cases q
        | call _ | refusal _ => rfl
      | _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append, ups_append, ups_append, List.map_append, ih]
    exact congrArg (· ++ _) first

theorem publicUdpReading_up_layer {h : List UdpPullHistoryItem} {made : List (Sum (Udp.Host.Up Msg) Bool)} :
    List.Forall₂ publicUdpReading.up (ups (h.map PublicUdpHistoryItem.layerEvent)) made ↔
      List.Forall₂ udpPullReading.up (ups h) made := by
  rw [ups_layer, List.forall₂_map_left_iff]
  exact iff_of_eq (congrArg (List.Forall₂ · _ _) (funext fun t => funext fun m => by cases t <;> rfl))

theorem downs_layer (h : List UdpPullHistoryItem) : downs (h.map PublicUdpHistoryItem.layerEvent) = downs h := by
  induction h with
  | nil => rfl
  | cons e rest ih =>
    have first : downs [PublicUdpHistoryItem.layerEvent e] = downs [e] := by
      cases e with
      | above q => cases q with
        | unit q _ | request q => cases q
        | call _ | refusal _ => rfl
      | _ => rfl
    rw [show e :: rest = [e] ++ rest from rfl, List.map_append, downs_append, downs_append, ih]
    exact congrArg (· ++ _) first

/-- `kept_append_retained_events` on the public history, from the same four
facts. -/
theorem publicUdpReading_append_layer {facts₀ : Udp.Host.Facts} {c₀ : Cfg}
    {l events : List RetainedUdpEvent} {history : List PublicUdpHistoryItem} {step : List UdpPullHistoryItem}
    (before : PublicUdpKept facts₀ c₀ l history)
    (allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ events))
    (below : events.flatMap (retainedUdpForm facts₀ c₀).below =
      tookBelow udpPullReading (publicUdpLayerItems history) step)
    (above : events.flatMap (retainedUdpForm facts₀ c₀).above =
      tookAbove udpPullReading (publicUdpLayerItems history) step)
    (up : List.Forall₂ udpPullReading.up (ups step) ((retainedUdpForm facts₀ c₀).madeUp events))
    (down : List.Forall₂ udpPullReading.down (downs step) ((retainedUdpForm facts₀ c₀).madeDown events))
    (taken : allTaken step = true := by udp_all_taken) :
    PublicUdpKept facts₀ c₀ (l ++ events) (history ++ step.map PublicUdpHistoryItem.layerEvent) := by
  refine ⟨⟨allowed, ?_, ?_, ?_, ?_⟩, allTaken_append_of before.tookAll ((allTaken_layer step).trans taken)⟩
  · rw [List.flatMap_append, before.below, below, tookBelow_append, List.nil_append, publicUdpReading_below_layer]
  · rw [List.flatMap_append, before.above, above, tookAbove_append, List.nil_append, publicUdpReading_above_layer]
  · rw [Rfc.madeUp, List.flatMap_append, ups_append]
    exact forall₂_append before.up (publicUdpReading_up_layer.mpr up)
  · rw [Rfc.madeDown, List.flatMap_append, downs_append, downs_layer]
    exact forall₂_append before.down down

#print axioms publicUdpPortHistory_append_layer
#print axioms publicUdpReading_append_layer

end StackGlue.Poll
