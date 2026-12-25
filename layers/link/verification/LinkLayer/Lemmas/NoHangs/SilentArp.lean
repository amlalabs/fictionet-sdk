import LinkLayer.Lemmas.Nd.Core.NeighbourTimerSpec
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank

/-! # The timers and the prune keep the ARP replies owed

`arpOwedCount s` counts the ARP replies in the ring of frames owed. The
invariant ties them to the RFC state's replies owed (`owed_arp_rel`), and
no silent event of the RFC state changes those: an ARP packet comes from
below and a reply goes down (`silent_step_arp_owed`). The timers and the
prune run silent events only, so they keep the count (`timers_arp_count`,
`prune_arp_count`). With the ND messages owed (`knownNdCount`) it makes up
the ring (`knownNd_add_arps`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace LinkNoHangs

/-- The ARP replies in the ring of frames owed. -/
def arpOwedCount (s : ArrayLink) : Nat :=
  (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).length

theorem arpOwedCount_eq {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) : arpOwedCount s = q.arp.owed.length :=
  inv.owed_arp_rel.length_eq

theorem arpOwedCount_congr {s s' : ArrayLink} (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    arpOwedCount s' = arpOwedCount s := by
  unfold arpOwedCount; rw [owed, start, len]

theorem knownNdCount_congr {s s' : ArrayLink} (owed : s'.owed = s.owed)
    (start : s'.owed_start = s.owed_start) (len : s'.owed_len = s.owed_len) :
    knownNdCount s' = knownNdCount s := by
  unfold knownNdCount; rw [owed, start, len]

theorem countP_add_arps (p : Owed → Bool) (ha : ∀ a, p (.Arp a) = false)
    (hn : ∀ m, p (.Nd m) = true) :
    ∀ l : List Owed, l.countP p + (owedArps l).length = l.length
  | [] => rfl
  | x :: xs => by
    have ih := countP_add_arps p ha hn xs
    cases x with
    | Arp a =>
      simp [ha, owedArps] at ih ⊢
      omega
    | Nd m =>
      simp [hn, owedArps] at ih ⊢
      omega

/-- **The ND messages and the ARP replies owed make up the ring.** -/
theorem knownNd_add_arps (s : ArrayLink) : knownNdCount s + arpOwedCount s = s.owed_len.val := by
  have h := countP_add_arps (fun | .Arp _ => false | .Nd _ => true) (fun _ => rfl) (fun _ => rfl)
    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
  have len : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
    simp [ringElems]
  unfold knownNdCount arpOwedCount
  rw [len] at h
  exact h

/-- Silent events keep the owed replies and prior request times, and only remove ARP pairs. -/
theorem silent_step_arp_record {c : _root_.Link.Calls.Config} {at' : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (sil : LinkSilentAt c at' e) (st : _root_.Link.Calls.Step c q e q') :
    q'.arp.owed = q.arp.owed ∧ q'.arp.asked = q.arp.asked ∧ q'.arp.table.Sublist q.arp.table := by
  have hb := sil.below_nil
  have ha := sil.above_nil
  have hu := sil.up_nil
  have hd := sil.down_nil
  simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hb ha hu hd
  cases e
  case station e =>
    obtain ⟨arp', m, hst, -, rfl, -⟩ := st
    cases e
    case flush =>
      simp only [_root_.Link.Station.Step] at hst
      obtain ⟨-, -, -, rfl⟩ := hst
      exact ⟨rfl, rfl, List.erase_sublist⟩
    case forget =>
      simp only [_root_.Link.Station.Step] at hst
      obtain ⟨-, rfl⟩ := hst
      exact ⟨rfl, rfl, List.erase_sublist⟩
    case taken =>
      simp only [_root_.Link.Station.Step] at hst
      subst hst
      exact ⟨rfl, rfl, .refl _⟩
    all_goals simp at hb ha hu hd
  case evict at'' claim a =>
    obtain ⟨-, -, -, -, m, -, hr⟩ := st
    cases claim <;> simp only [_root_.Link.Calls.EvictClaim.Removes] at hr <;>
      simp only [_root_.Link.Calls.State.at] at hr <;> aesop (add safe List.Sublist.refl)
  all_goals first
    | (simp at hb ha hu hd; done)
    | (dsimp only [_root_.Link.Calls.Step, _root_.Link.Calls.State.at] at st; aesop (add safe List.Sublist.refl))

private theorem station_arp_record_without_receive {c : _root_.Link.Station.Config}
    {q q' : _root_.Link.Station.State} {e : _root_.Link.Station.Ev}
    (notReceiving : ∀ b f t checks packet, e ≠ .arp b f t checks packet)
    (step : _root_.Link.Station.Step c q e q') :
    q'.table.Sublist q.table ∧ q.asked ⊆ q'.asked ∧
      (q.unanswered ⊆ q.asked → q'.unanswered ⊆ q'.asked) := by
  cases e with
  | arp b f t checks packet => exact (notReceiving b f t checks packet rfl).elim
  | request _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, rfl⟩ := step
    refine ⟨.refl _, (fun _ member => List.mem_append_left _ member), ?_⟩
    intro prior attempt member
    rcases List.mem_append.mp member with remembered | added
    · exact List.mem_append_left _ (prior remembered)
    · exact List.mem_append_right _ added
  | flush _ _ _ =>
    obtain ⟨_, _, _, rfl⟩ := step
    exact ⟨List.erase_sublist, (fun _ member => member), id⟩
  | forget _ _ =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨List.erase_sublist, (fun _ member => member), id⟩
  | reply _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := step
    exact ⟨.refl _, (fun _ member => member), id⟩
  | bad _ _ | send _ _ =>
    obtain ⟨_, rfl⟩ := step
    exact ⟨.refl _, (fun _ member => member), id⟩
  | ip _ _ _ | arpBad _ _ _ | arpIgnored _ _ =>
    obtain ⟨_, _, _, rfl⟩ := step
    exact ⟨.refl _, (fun _ member => member), id⟩
  | taken => subst step; exact ⟨.refl _, (fun _ member => member), id⟩

/-- A non-ARP arrival or a transmit-side event adds no pair and keeps earlier requests. -/
private theorem step_arp_record_without_receive_sound {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (notReceiving : ∀ b f t checks packet, e ≠ .station (.arp b f t checks packet))
    (step : _root_.Link.Calls.Step c q e q') :
    q'.arp.table.Sublist q.arp.table ∧ q.arp.asked ⊆ q'.arp.asked ∧
      (q.arp.unanswered ⊆ q.arp.asked → q'.arp.unanswered ⊆ q'.arp.asked) := by
  cases e
  case station e =>
    obtain ⟨arp', m, native, -, rfl, -⟩ := step
    exact station_arp_record_without_receive
      (fun b f t checks packet eq => notReceiving b f t checks packet (congrArg _root_.Link.Calls.Ev.station eq)) native
  case deviceRefusedOwn f dropped =>
    change _root_.Link.Calls.StepOwn c q dropped q' at step
    cases dropped with
    | reply _ _ | request _ _ _ _ _ =>
      obtain ⟨_, _, native, _, rfl, _⟩ := step
      exact station_arp_record_without_receive (by intros; nofun) native
    | _ =>
      repeat first | subst q' | obtain ⟨_, step⟩ := step
      exact ⟨.refl _, (fun _ member => member), id⟩
  case evict _ claim _ =>
    obtain ⟨-, -, -, -, _, -, returned⟩ := step
    cases claim
    · rcases returned with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact ⟨.refl _, (fun _ member => member), id⟩
    · rcases returned with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact ⟨.refl _, (fun _ member => member), id⟩
    · rcases returned with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
        exact ⟨.refl _, (fun _ member => member), id⟩
  case nd _ _ _ _ _ outcome _ declined _ =>
    obtain ⟨_, _, _, _, _, _, _, returned⟩ := step
    cases outcome
    · cases declined
      · obtain ⟨_, rfl⟩ := returned
        exact ⟨.refl _, (fun _ member => member), id⟩
      · contradiction
    · obtain ⟨_, _, _, rfl⟩ := returned
      exact ⟨.refl _, (fun _ member => member), id⟩
    · contradiction
  case send6 _ _ hop _ _ =>
    obtain ⟨_, _, _, _, _, _, _, _, _, _, chosen⟩ := step
    by_cases group : _root_.Link.Nd.isMulticast hop = true
    · simp only [group, ↓reduceIte] at chosen
      rw [chosen]
      split <;> exact ⟨.refl _, (fun _ member => member), id⟩
    · simp only [group] at chosen
      obtain ⟨_, _, _, _, _, _, rfl⟩ := chosen
      split <;> exact ⟨.refl _, (fun _ member => member), id⟩
  case address4 rq =>
    cases rq with
    | install _ =>
      obtain rfl := step
      split <;> exact ⟨.refl _, (fun _ member => member), id⟩
    | withdraw _ =>
      obtain rfl := step
      exact ⟨.refl _, (fun _ member => member), id⟩
  case request =>
    obtain ⟨_, _, _, branches⟩ := step
    rcases branches with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      exact ⟨.refl _, (fun _ member => member), id⟩
  case confirm =>
    obtain ⟨_, _, _, branches⟩ := step
    rcases branches with ⟨_, _, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨.refl _, (fun _ member => member), id⟩
  case up =>
    obtain ⟨_, _, _, chosen⟩ := step
    split at chosen
    · obtain ⟨_, rfl⟩ := chosen
      exact ⟨.refl _, (fun _ member => member), id⟩
    · obtain rfl := chosen
      exact ⟨.refl _, (fun _ member => member), id⟩
  case bareIpIn =>
    obtain ⟨_, rfl, _⟩ := step
    exact ⟨.refl _, (fun _ member => member), id⟩
  case bareIpOut =>
    obtain ⟨_, rfl, _⟩ := step
    exact ⟨.refl _, (fun _ member => member), id⟩
  all_goals
    repeat first | subst q' | obtain ⟨_, step⟩ := step
    exact ⟨.refl _, (fun _ member => member), id⟩

/-- A non-ARP arrival or a transmit-side event adds no pair and keeps earlier requests. -/
theorem step_arp_record_without_receive {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (notReceiving : ∀ b f t checks packet, e ≠ .station (.arp b f t checks packet))
    (step : _root_.Link.Calls.Step c q e q') :
    q'.arp.table.Sublist q.arp.table ∧ q.arp.asked ⊆ q'.arp.asked :=
  let effect := step_arp_record_without_receive_sound notReceiving step
  ⟨effect.1, effect.2.1⟩

/-- An unanswered attempt is one of the actual recorded requests. -/
theorem step_arp_unanswered_in_asked {c : _root_.Link.Calls.Config}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (prior : q.arp.unanswered ⊆ q.arp.asked) (step : _root_.Link.Calls.Step c q e q') :
    q'.arp.unanswered ⊆ q'.arp.asked := by
  by_cases arrival : ∃ raw frame at_ checks packet, e = .station (.arp raw frame at_ checks packet)
  · obtain ⟨raw, frame, at_, checks, packet, rfl⟩ := arrival
    obtain ⟨_, _, receive, _, rfl, _⟩ := step
    obtain ⟨_, _, _, _, _, _, _, rfl⟩ := receive
    intro attempt pending
    unfold _root_.Link.Station.State.unansweredAfter at pending
    split at pending
    · exact prior (List.mem_filter.mp pending).1
    · exact prior pending
  · exact (step_arp_record_without_receive_sound (fun raw frame at_ checks packet same =>
      arrival ⟨raw, frame, at_, checks, packet, same⟩) step).2.2 prior

/-- The exact suffix keeps earlier requests when none of its events takes an ARP packet. -/
theorem runs_arp_record_without_receive {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (notReceiving : ∀ b f t checks packet, .station (.arp b f t checks packet) ∉ es) :
    q'.arp.table.Sublist q.arp.table ∧ q.arp.asked ⊆ q'.arp.asked := by
  induction runs with
  | nil same => subst same; exact ⟨.refl _, fun _ member => member⟩
  | snoc earlier step ih =>
    obtain ⟨oldTable, oldRequests⟩ := ih (fun b f t checks packet member =>
      notReceiving b f t checks packet (List.mem_append_left _ member))
    obtain ⟨nextTable, nextRequests⟩ := step_arp_record_without_receive (fun b f t checks packet eq =>
      notReceiving b f t checks packet (List.mem_append_right _ (List.mem_singleton.mpr eq.symm))) step
    exact ⟨nextTable.trans oldTable, fun _ member => nextRequests (oldRequests member)⟩

/-- The exact silent run keeps request times and only removes pairs. -/
theorem runs_arp_record {c : _root_.Link.Calls.Config} {at' : Nat} {q : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (sil : ∀ e ∈ es, LinkSilentAt c at' e) : q'.arp.owed = q.arp.owed ∧ q'.arp.asked = q.arp.asked ∧ q'.arp.table.Sublist q.arp.table := by
  induction runs with
  | nil h => cases h; exact ⟨rfl, rfl, .refl _⟩
  | snoc rest step ih =>
    obtain ⟨owed, asked, table⟩ := silent_step_arp_record
      (sil _ (List.mem_append_right _ (List.mem_singleton_self _))) step
    obtain ⟨priorOwed, priorAsked, priorTable⟩ := ih (fun e he => sil e (List.mem_append_left _ he))
    exact ⟨owed.trans priorOwed, asked.trans priorAsked, table.trans priorTable⟩

/-- No silent event changes the ARP replies owed. -/
theorem silent_step_arp_owed {c : _root_.Link.Calls.Config} {at' : Nat}
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev}
    (sil : LinkSilentAt c at' e) (st : _root_.Link.Calls.Step c q e q') :
    q'.arp.owed = q.arp.owed :=
  (silent_step_arp_record sil st).1

/-- Silent runs keep the ARP replies owed. -/
theorem runs_arp_owed {c : _root_.Link.Calls.Config} {at' : Nat} {q : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} {q' : _root_.Link.Calls.State}
    (runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (sil : ∀ e ∈ es, LinkSilentAt c at' e) : q'.arp.owed = q.arp.owed :=
  (runs_arp_record runs sil).1

/-- **The timers keep the ARP replies owed.** -/
theorem timers_arp_count {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') : arpOwedCount s' = arpOwedCount s := by
  obtain ⟨s2, es, q2, post⟩ := LinkLayerNdCore.timers_spec inv hdue
  rw [post.run, ok.injEq] at htm
  subst htm
  rw [arpOwedCount_eq post.inv, arpOwedCount_eq inv, runs_arp_owed post.runs post.silent]

/-- **The prune keeps the ARP replies owed.** -/
theorem prune_arp_count {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') : arpOwedCount s' = arpOwedCount s := by
  obtain ⟨s2, es, q2, post⟩ := LinkLayerNdCore.prune_owed_spec inv
  rw [post.run, ok.injEq] at hpr
  subst hpr
  rw [arpOwedCount_eq post.inv, arpOwedCount_eq inv, runs_arp_owed post.runs post.silent]

#print axioms runs_arp_record
#print axioms runs_arp_record_without_receive
#print axioms step_arp_unanswered_in_asked

end LinkNoHangs
