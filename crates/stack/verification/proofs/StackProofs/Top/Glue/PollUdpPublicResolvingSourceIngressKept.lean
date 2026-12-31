import StackProofs.Top.Glue.PollUdpPublicResolvingSourceHistoryReplay

/-! # Ordinary events added to the public reading

The lemmas for the layer's own history, read after `publicUdpLayerItems history`. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

private theorem flatMap_of_map {A B C : Type} (xs : List A) (f : A → List B) (g : B → C) :
    xs.flatMap (fun a => (f a).map g) = (xs.flatMap f).map g := by
  induction xs <;> simp_all

theorem publicUdp_append_base_events {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {step : List UdpPullHistoryItem} {events : List (Udp.Host.ResolutionEvent Msg)}
    (before : PublicUdpKept facts₀ c₀ l h)
    (allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ events.map (fun e => .configured (.pull (.base e)))))
    (below : events.flatMap Udp.Host.ResolutionEvent.below = tookBelow udpPullReading (publicUdpLayerItems h) step)
    (above : (events.flatMap Udp.Host.ResolutionEvent.above).map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call UdpAsk) =
      tookAbove udpPullReading (publicUdpLayerItems h) step)
    (up : List.Forall₂ udpPullReading.up (ups step)
      ((events.flatMap Udp.Host.ResolutionEvent.up).map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) UdpSaid)))
    (down : List.Forall₂ udpPullReading.down (downs step) (events.flatMap Udp.Host.ResolutionEvent.down))
    (taken : allTaken step = true := by udp_all_taken) :
    PublicUdpKept facts₀ c₀ (l ++ events.map (fun e => .configured (.pull (.base e))))
      (h ++ step.map PublicUdpHistoryItem.layerEvent) := by
  refine publicUdpReading_append_layer before allowed ?_ ?_ ?_ ?_ taken
  · rw [List.flatMap_map]; exact below
  · rw [List.flatMap_map]
    change (events.flatMap fun e => e.above.map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call UdpAsk)) = _
    rw [flatMap_of_map]; exact above
  · unfold Machines.Rfc.madeUp
    rw [List.flatMap_map]
    change List.Forall₂ udpPullReading.up (ups step)
      (events.flatMap fun e => e.up.map (Sum.inl : Udp.Host.Up Msg → Sum (Udp.Host.Up Msg) UdpSaid))
    rw [flatMap_of_map]; exact up
  · unfold Machines.Rfc.madeDown
    rw [List.flatMap_map]; exact down

/-- One arrival: the event takes the record `b` and gives the answer `a`. -/
theorem publicUdp_append_arrival {facts₀ : Udp.Host.Facts} {c₀ : Cfg} {l : List RetainedUdpEvent}
    {h : List PublicUdpHistoryItem} {ev : Udp.Host.Ev Msg} {b : Bl} {a : UdpEffect.TakeArrival}
    (before : PublicUdpKept facts₀ c₀ l h)
    (allowed : (retainedUdpForm facts₀ c₀).Allowed (l ++ [.configured (.pull (.base (.ordinary ev)))]))
    (below : ev.below = [belowOf (.record b)]) (above : ev.above = [])
    (up : List.Forall₂ upRel (match (generalizing := false) a with | .Up x => [.record x] | _ => []) ev.up)
    (down : List.Forall₂ downRel
      (match (generalizing := false) a with | .Refused f => [.refusal f] | _ => []) ev.down) :
    PublicUdpKept facts₀ c₀ (l ++ [.configured (.pull (.base (.ordinary ev)))])
      (h ++ (.below b :: answer a).map PublicUdpHistoryItem.layerEvent) := by
  -- The arrival is taken, and none of the four answers adds a record left alone.
  have taken : allTaken (.below b :: answer a : List UdpPullHistoryItem) = true := by cases a <;> rfl
  let xs : List UdpPullHistoryItem := .below b :: answer a
  generalize past : publicUdpLayerItems h = old
  refine publicUdp_append_base_events (events := [.ordinary ev]) (step := xs) before allowed ?_ ?_ ?_ ?_ taken
  · rw [past]
    have rest : tookBelow udpPullReading (old ++ [.below b]) (answer a) = [] := by cases a <;> rfl
    change ev.below.map Sum.inl ++ [] = _
    rw [below]
    change [Sum.inl (belowOf (.record b))] ++ [] =
      [Sum.inl (Udp.Host.udpReading.below (downs old) (.record b))] ++
        tookBelow udpPullReading (old ++ [.below b]) (answer a)
    rw [rest, udpReading_below_eq]
  · rw [past]
    have rest : tookAbove udpPullReading (old ++ [.below b]) (answer a) = [] := by cases a <;> rfl
    change (ev.above ++ []).map (Sum.inl : Udp.Host.Call → Sum Udp.Host.Call UdpAsk) = _
    rw [above]
    simp only [xs, tookAbove, rest, List.append_nil]; rfl
  · have records : ups xs = match (generalizing := false) a with | .Up x => [.record x] | _ => [] := by
      cases a <;> rfl
    change List.Forall₂ udpPullReading.up (ups xs) ((ev.up ++ []).map Sum.inl)
    rw [records, List.append_nil, List.forall₂_map_right_iff]
    have hup := up
    generalize hus : ev.up = us at hup ⊢
    cases a with
    | Up x => cases hup with | cons h1 h2 => cases h2; exact .cons ((udpReading_up_iff (.record x) _).2 h1) .nil
    | Done | Held | Refused _ => cases hup; exact .nil
  · have refusals : downs xs =
        match (generalizing := false) a with | .Refused reason => [.refusal reason] | _ => [] := by
      cases a <;> rfl
    change List.Forall₂ udpPullReading.down (downs xs) (ev.down ++ [])
    rw [refusals, List.append_nil]
    exact down.imp (fun x y read => (udpReading_down_iff x y).2 read)

#print axioms publicUdp_append_base_events
#print axioms publicUdp_append_arrival

end StackGlue.Poll
