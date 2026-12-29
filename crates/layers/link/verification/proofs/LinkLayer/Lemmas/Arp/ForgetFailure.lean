import LinkLayer.Effect.ForgetFailure
import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.NewTick.Step
import LinkLayer.Lemmas.Arp.NextArp

/-! # The hold after a failed lookup of an address ends

What `Link::forget_failure` leaves of the ARP table, and the invariant with that failure gone. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerArp

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem forget_failure_loop_spec (address : U32) (fuel : Nat) :
    ∀ (rows : Slice Neighbour) (at_ : Usize), rows.val.length - at_.val = fuel →
      ∃ left, Link.forget_failure_loop address rows at_ = ok left ∧
        left.val = rows.val.take at_.val ++ (rows.val.drop at_.val).map (unfailed address) := by
  induction fuel with
  | zero =>
    intro rows at_ done
    have stop : ¬ at_ < Slice.len rows := by have := Slice.len_val rows; scalar_tac
    have past : rows.val.length ≤ at_.val := by omega
    rw [Link.forget_failure_loop.eq_1, ite_eq_right stop]
    exact ⟨rows, rfl, by simp [List.take_of_length_le past, List.drop_eq_nil_iff.mpr past]⟩
  | succ fuel ih =>
    intro rows at_ more
    have inside : at_.val < rows.val.length := by omega
    have go : at_ < Slice.len rows := by have := Slice.len_val rows; scalar_tac
    obtain ⟨n, read, there⟩ := LinkStationSend.ok_of_spec (Slice.index_usize_spec rows at_ inside)
    obtain ⟨next, step, nextVal⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at_) (y := 1#usize) (by have := rows.property; scalar_tac))
    have nextIs : next.val = at_.val + 1 := by scalar_tac
    have split : rows.val.drop at_.val = n :: rows.val.drop next.val := by
      rw [nextIs, there]
      exact (List.cons_getElem_drop_succ (h := inside)).symm
    rw [Link.forget_failure_loop.eq_1, ite_eq_left go, read, Std.bind_ok]
    by_cases named : n.failed.address = address
    · obtain ⟨⟨m, put⟩, write, same, wrote⟩ := LinkStationSend.ok_of_spec (Slice.index_mut_usize_spec rows at_ inside)
      obtain rfl : m = n := same.trans there.symm
      have put_val : (put (unfailed address m)).val = rows.val.set at_.val (unfailed address m) := by
        rw [wrote]; simp
      obtain ⟨left, rest, leftVal⟩ := ih (put (unfailed address m)) next (by rw [put_val, List.length_set]; omega)
      have written : { m with failed := NO_NEIGHBOUR.failed } = unfailed address m := by
        simp [unfailed, named]
      rw [ite_eq_left named, write, Std.bind_ok]
      simp only [uncurry_apply_pair, step, Std.bind_ok, written]
      refine ⟨left, rest, ?_⟩
      rw [leftVal, put_val, split, nextIs, List.drop_set_of_lt (by omega), List.take_add_one,
        List.getElem?_set_self inside, List.take_set, List.set_eq_of_length_le (by simp), List.append_assoc]
      rfl
    · have kept : unfailed address n = n := by simp [unfailed, named]
      obtain ⟨left, rest, leftVal⟩ := ih rows next (by omega)
      rw [ite_eq_right named, step, Std.bind_ok]
      refine ⟨left, rest, ?_⟩
      rw [leftVal, split, nextIs, List.take_add_one, List.map_cons, kept, List.getElem?_eq_getElem inside, ← there,
        List.append_assoc]
      rfl

/-- `s₁` is `s` with every failure of `address` forgotten. -/
structure FailureForgotten (s : lm.State) (address : U32) (s₁ : lm.State) : Prop where
  rows : s₁.neighbours.val = s.neighbours.val.map (unfailed address)
  /-- The next work is due no later than it was, and no later than any lookup has something to do. -/
  sooner : s₁.arp_due.val ≤ s.arp_due.val
  due : s.addresses_len.val > 0 → ∀ n ∈ s₁.neighbours.val, isPending n.kept → n.want = .Yes →
    s₁.arp_due.val ≤ activeAt (arpRetryAt n)
  rest : s₁ = { s with neighbours := s₁.neighbours, arp_due := s₁.arp_due }

theorem forget_failure_spec (s : lm.State) (address : U32) :
    ∃ s₁, Link.forget_failure lm.mem s address = ok s₁ ∧ FailureForgotten s address s₁ := by
  obtain ⟨left, forgets, leftVal⟩ := forget_failure_loop_spec address _ s.neighbours.to_slice 0#usize rfl
  have rows : (s.neighbours.back left).val = s.neighbours.val.map (unfailed address) := by
    have size : left.val.length = s.neighbours.val.length := by simp [leftVal]
    rw [Neighbours.back_val _ _ (by simpa using size), leftVal]
    simp [nb_slice_val]
  obtain ⟨due, next, _, addressed⟩ := next_arp_spec { s with neighbours := s.neighbours.back left }
  refine ⟨_, (forget_failure_effect lm.mem s _ address).mpr (.ran (by rw [mem_nb_mut]) forgets next),
    { rows, sooner := ?_, due := fun some_ n member pending wanted => ?_, rest := rfl }⟩
  · dsimp only
    split <;> scalar_tac
  · have bound := (addressed some_).below n member pending wanted
    dsimp only
    split <;> scalar_tac

theorem FailureForgotten.of_run {s s₁ : lm.State} {address : U32}
    (ran : Link.forget_failure lm.mem s address = ok s₁) : FailureForgotten s address s₁ := by
  obtain ⟨_, same, forgotten⟩ := forget_failure_spec s address
  cases Result.ok_injective (ran.symm.trans same)
  exact forgotten

theorem FailureForgotten.read {s s₁ : lm.State} {address : U32} (forgotten : FailureForgotten s address s₁) (i : Nat) :
    s₁.neighbours.val[i]? = (s.neighbours.val[i]?).map (unfailed address) := by
  rw [forgotten.rows, List.getElem?_map]

theorem FailureForgotten.size {s s₁ : lm.State} {address : U32} (forgotten : FailureForgotten s address s₁) :
    s₁.neighbours.val.length = s.neighbours.val.length := by
  rw [forgotten.rows, List.length_map]

/-- The places past the used ones stay free, with no failure. -/
theorem FailureForgotten.used_bound {s s₁ : lm.State} {address : U32} (forgotten : FailureForgotten s address s₁)
    (bound : s.neighbours_used.val ≤ s.neighbours.val.length ∧ ∀ j, s.neighbours_used.val ≤ j → j < s.neighbours.val.length → ∀ n, s.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.failed.until = 0#u64) :
    s₁.neighbours_used.val ≤ s₁.neighbours.val.length ∧ ∀ j, s₁.neighbours_used.val ≤ j → j < s₁.neighbours.val.length → ∀ n, s₁.neighbours.val[j]? = some n →
      n.kept = .Empty ∧ n.failed.until = 0#u64 := by
  rw [show s₁.neighbours_used = s.neighbours_used by rw [forgotten.rest], forgotten.size]
  refine ⟨bound.1, fun j past inside m at_ => ?_⟩
  rw [forgotten.read] at at_
  obtain ⟨n, there, rfl⟩ := Option.map_eq_some_iff.mp at_
  obtain ⟨empty, none_⟩ := bound.2 j past inside n there
  refine ⟨empty, ?_⟩
  dsimp only [unfailed]
  split
  · simp [no_neighbour_eq]
  · exact none_

/-- The hint still reads its row. -/
theorem FailureForgotten.hint {s s₁ : lm.State} {address : U32} (forgotten : FailureForgotten s address s₁)
    (valid : s.neighbour_hint.until ≠ 0#u64 → s.neighbour_hint.at.val < s.neighbours_used.val ∧
      ∃ n, s.neighbours.val[s.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s.neighbour_hint.address ∧ n.link = s.neighbour_hint.link ∧ n.until = s.neighbour_hint.until) :
    s₁.neighbour_hint.until ≠ 0#u64 → s₁.neighbour_hint.at.val < s₁.neighbours_used.val ∧
      ∃ n, s₁.neighbours.val[s₁.neighbour_hint.at.val]? = some n ∧ n.kept = .Resolved ∧
        n.address = s₁.neighbour_hint.address ∧ n.link = s₁.neighbour_hint.link ∧ n.until = s₁.neighbour_hint.until := by
  rw [show s₁.neighbours_used = s.neighbours_used by rw [forgotten.rest],
    show s₁.neighbour_hint = s.neighbour_hint by rw [forgotten.rest]]
  intro set_
  obtain ⟨inside, n, at_, facts⟩ := valid set_
  exact ⟨inside, unfailed address n, by rw [forgotten.read, at_]; rfl, facts⟩

/-- The rules' state without the failure of `address` that is in force at `now`, nor the requests before it. -/
def withoutHold (q : _root_.Link.Calls.State) (address : U32) (now : U64) : _root_.Link.Calls.State :=
  { q with
    arp := { q.arp with
      unanswered := q.arp.unanswered.filter fun e =>
        decide (¬ (e.1 = bytes4 address ∧ ∃ failure ∈ q.failed4, failure.1 = bytes4 address ∧ now.val < failure.2)) }
    failed4 := q.failed4.filter fun e => decide (¬ (e.1 = bytes4 address ∧ now.val < e.2)) }

/-- With the hold on `address` over, a lookup of it goes on as before: none was in force for it. -/
theorem FailureForgotten.inv {c : _root_.Link.Calls.Config} {s s₁ : lm.State} {q : _root_.Link.Calls.State}
    {address : U32} (forgotten : FailureForgotten s address s₁) (inv : StateInv c s q) :
    StateInv c s₁ (withoutHold q address s.now) := by
  have rest := forgotten.rest
  have row {m : Neighbour} (member : m ∈ s₁.neighbours.val) : ∃ n ∈ s.neighbours.val, unfailed address n = m := by
    rw [forgotten.rows] at member
    exact List.mem_map.mp member
  have read {i : Nat} {m : Neighbour} (at_ : s₁.neighbours.val[i]? = some m) :
      ∃ n, s.neighbours.val[i]? = some n ∧ unfailed address n = m := by
    rw [forgotten.read] at at_
    exact Option.map_eq_some_iff.mp at_
  have now : s₁.now = s.now := by rw [rest]
  have keep : s₁.keep_ms = s.keep_ms := by rw [rest]
  have asks {host : U32} (free : ¬ (host = address ∧ ∃ failure ∈ q.failed4, failure.1 = bytes4 address ∧ s.now.val < failure.2)) :
      ofHop (withoutHold q address s.now).arp.unanswered (bytes4 host) = ofHop q.arp.unanswered (bytes4 host) :=
    ofHop_filter _ fun e _ named => decide_eq_true fun held => free ⟨bytes4_inj (named.symm.trans held.1), held.2⟩
  have fails {host : U32} (free : ¬ (host = address ∧ ∃ failure ∈ q.failed4, failure.1 = bytes4 address ∧ s.now.val < failure.2)) :
      ofHop (withoutHold q address s.now).failed4 (bytes4 host) = ofHop q.failed4 (bytes4 host) :=
    ofHop_filter _ fun e found named => decide_eq_true fun held =>
      free ⟨bytes4_inj (named.symm.trans held.1), e, found, held⟩
  refine LinkStateFrame.inv_frame inv [.neighbours, .arpDue] [.arpUnanswered, .failed4] (by frame_same [rest]) (by frame_same) ?_
  state_frame_rest
  case nbNodup =>
    intro i j hi hj apart _ _ hn hm
    obtain ⟨n, atI, rfl⟩ := read hn
    obtain ⟨m, atJ, rfl⟩ := read hm
    rw [forgotten.size] at hi hj
    exact inv.nb_nodup i j hi hj apart n m atI atJ
  case noticePlaces => exact inv.notice_places.same (tablePlaces_eq.mpr ⟨forgotten.size, by rw [rest], by rw [rest]⟩) (by rw [rest])
  case nbUnfailed =>
    intro _ member nonempty expiry found
    obtain ⟨n, there, rfl⟩ := row member
    rw [now]
    exact inv.nb_unfailed n there nonempty expiry (List.mem_filter.mp found).1
  case nbResolvedInTable =>
    intro _ member resolved live
    obtain ⟨n, there, rfl⟩ := row member
    rw [now] at live
    obtain ⟨t, held⟩ := inv.nb_resolved_in_table n there resolved live
    exact ⟨t, { held with until_eq := by rw [keep]; exact held.until_eq }⟩
  case askedBound =>
    intro p asked
    rw [now]
    refine (inv.asked_bound p asked).imp_left fun ⟨n, there, facts⟩ => ⟨unfailed address n, ?_, facts⟩
    rw [forgotten.rows]
    exact List.mem_map_of_mem there
  case nbAskedLe =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    rw [now]
    exact inv.nb_asked_le n there
  case nbEmptyCleared =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    exact inv.nb_empty_cleared n there
  case arpDueBound => exact fun some_ => forgotten.due (by rw [rest] at some_; exact some_)
  case nbWantUnicast =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    exact inv.nb_want_unicast n there
  case nbArpUnresolvedWanted =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    exact inv.nb_arp_unresolved_wanted n there
  case nbTold =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    exact inv.nb_told n there
  case nbArpAttempts =>
    intro _ member pending
    obtain ⟨n, there, rfl⟩ := row member
    obtain ⟨few, history⟩ := inv.nb_arp_attempts n there pending
    have free : ¬ (n.address = address ∧ ∃ failure ∈ q.failed4, failure.1 = bytes4 address ∧ s.now.val < failure.2) := by
      rintro ⟨rfl, failure, found, named, live⟩
      exact absurd (inv.nb_unfailed n there (isPending_ne_empty pending) failure.2 (named ▸ found)) (Nat.not_le.mpr live)
    exact ⟨few, fun counted => (history counted).imp_right fun history => history.congr (asks free) (fails free)⟩
  case nbArpCounted =>
    refine inv.nb_arp_counted.kept fun host => ?_
    by_cases held : host = address ∧ ∃ failure ∈ q.failed4, failure.1 = bytes4 address ∧ s.now.val < failure.2
    · refine .inl (arpAttempts_nil fun e member named => ?_)
      exact of_decide_eq_true (List.mem_filter.mp member).2 ⟨held.1 ▸ named, held.2⟩
    · refine .inr ⟨arpAttempts_congr (asks held) (fails held), fun n member _ _ => ⟨unfailed address n, ?_, rfl, rfl, rfl, rfl⟩⟩
      rw [forgotten.rows]
      exact List.mem_map_of_mem member
  case nbHoldEnds =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    rw [now, show s₁.unreachable_ms = s.unreachable_ms by rw [rest]]
    have less : (unfailed address n).failed.until.val ≤ n.failed.until.val := by
      dsimp only [unfailed]
      split
      · simp [no_neighbour_eq]
      · exact le_refl _
    exact (inv.nb_hold_ends n there).imp less.trans fun spaced pending counted last asked =>
      (Nat.add_le_add_right less _).trans (spaced pending counted last asked)
  case nbArpWaiting =>
    intro _ member
    obtain ⟨n, there, rfl⟩ := row member
    rw [now, keep]
    exact inv.nb_arp_waiting n there
  case nbArpCooldown =>
    intro host expiry live
    rw [now] at live
    rw [withoutHold, List.mem_filter, inv.nb_arp_cooldown host expiry live, forgotten.rows]
    simp only [List.mem_map, exists_exists_and_eq_and, unfailed, decide_eq_true_eq]
    have none_ : NO_NEIGHBOUR.failed.until.val = 0 := by simp [no_neighbour_eq]
    constructor
    · rintro ⟨⟨n, there, rfl, rfl⟩, other⟩
      refine ⟨n, there, ?_⟩
      rw [ite_eq_right fun named => other ⟨by rw [named], live⟩]
      exact ⟨rfl, rfl⟩
    · rintro ⟨n, there, named, until_⟩
      by_cases own : n.failed.address = address
      · rw [ite_eq_left own] at until_
        omega
      · rw [ite_eq_right own] at named until_
        exact ⟨⟨n, there, named, until_⟩, fun held => own (named.trans (bytes4_inj held.1))⟩
  case nbUsedBound => exact forgotten.used_bound inv.nb_used_bound
  case nbHintValid => exact forgotten.hint inv.nb_hint_valid

/-- No place remembers a failure of `address`. -/
theorem FailureForgotten.none_in_force {s s₁ : lm.State} {address : U32} (forgotten : FailureForgotten s address s₁) :
    ∀ n ∈ s₁.neighbours.val, n.failed.address = address → n.failed.until.val ≤ s₁.now.val := by
  intro m member named
  rw [forgotten.rows] at member
  obtain ⟨n, _, rfl⟩ := List.mem_map.mp member
  dsimp only [unfailed] at named ⊢
  split
  · simp [no_neighbour_eq]
  · rename_i other
    rw [ite_eq_right other] at named
    exact absurd named other

/-- The times of the requests stay on record. -/
theorem FailureForgotten.requests_recorded {s s₁ : lm.State} {address : U32} {q : _root_.Link.Calls.State}
    (forgotten : FailureForgotten s address s₁) (recorded : ArpRequestsRecorded s q) : ArpRequestsRecorded s₁ q := by
  intro row member at_ asked
  rw [forgotten.rows] at member
  obtain ⟨n, there, rfl⟩ := List.mem_map.mp member
  exact recorded n there at_ asked

/-- Taking all failures of `address` away takes the one in force with them. -/
theorem withoutHold_filter (q : _root_.Link.Calls.State) (address : U32) (now : U64) :
    (withoutHold q address now).failed4.filter (fun row => row.1 != bytes4 address) =
      q.failed4.filter (fun row => row.1 != bytes4 address) := by
  rw [withoutHold, List.filter_filter]
  refine List.filter_congr fun row _ => ?_
  by_cases named : row.1 = bytes4 address <;> simp [named]

/-- And all requests for it, those before that failure. -/
theorem withoutHold_asks (q : _root_.Link.Calls.State) (address : U32) (now : U64) :
    (withoutHold q address now).arp.unanswered.filter (fun row => row.1 != bytes4 address) =
      q.arp.unanswered.filter (fun row => row.1 != bytes4 address) := by
  rw [withoutHold, List.filter_filter]
  refine List.filter_congr fun row _ => ?_
  by_cases named : row.1 = bytes4 address <;> simp [named]

end LinkLayerArp
