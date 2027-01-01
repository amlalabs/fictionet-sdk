import LinkLayer.Top.ClockBound
import LinkLayer.Top.Form.Ethernet.Calls
import LinkLayer.Top.ReachedClock
import LinkLayer.Top.ReceiveLimit
import LinkLayer.Top.SettledPull

/-! # After the pulls of a poll no wait of Link's is over

A pull that hands nothing up ran every timer that was due. So Link is settled at the time of the pull (`LinkCalm.of_pull`), also
where it still has frames to send, and every call of the sending side at that time keeps it so. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerForm LinkLayerNdCore LinkLayerReady LinkLayerState
open LinkReceiveLimit (unboundedReceive unboundedReceive_pull)

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory} {a b : lm.State} {now : U64}

/-- Once its clock is at `now`, the link is settled. -/
def LinkCalm (now : U64) (b : lm.State) : Prop := ∃ start, LinkSettled now start (advancedLink b now)

namespace LinkCalm

/-- The link itself is, once a call moved its clock. -/
private theorem at_ (reached : min now.val (U64.max - 1) ≤ b.now.val) : LinkCalm now b ↔ ∃ start, LinkSettled now start b := by
  rw [LinkCalm, advancedLink_at reached]

/-- A call that may move the hint of the ARP table, or changes the receive limit, and writes nothing else. -/
private theorem of_frame (calm : LinkCalm now a)
    (frame : b = { a with neighbour_hint := b.neighbour_hint, receive_limit := b.receive_limit })
    (coherent : LinkCoherent a → LinkCoherent b) : LinkCalm now b := by
  obtain ⟨start, kept⟩ := calm
  generalize b.neighbour_hint = hint, b.receive_limit = limit at frame
  subst frame
  exact ⟨start, kept.of_frame rfl fun held => { coherent { held with } with }⟩

theorem any_limit {limit : Usize} (calm : LinkCalm now a) : LinkCalm now (limited limit a) := by
  rw [limited]
  exact calm.of_frame rfl (LinkCoherent.of_unchanged · ⟨rfl, rfl, rfl⟩)

/-- **Every call of the sending side** keeps it. -/
theorem keeper : SendKeeper (lm := lm) now (LinkCalm now) where
  advance {s} calm := by
    rw [LinkCalm, advancedLink_at (advancedLink_reaches s now)]
    exact calm
  dfs calm ran := by
    refine calm.of_frame ?_ fun held => (destination_for_send_preserves_coherent held ran)
    cases (destination_for_send_effect lm.mem _ _ _).mp ran with
    | kept => rfl
    | remembered _ _ remember => cases (remember_neighbour_effect lm.mem _ _ _).mp remember; rfl
  step reached calm step := by
    obtain ⟨start, kept⟩ := (at_ reached).mp calm
    have kept := LinkSettled.keeper.step reached kept step
    exact (at_ kept.reached).mpr ⟨start, kept⟩

theorem header {request answer} (calm : LinkCalm now a) (run : lm.layer.header a request = ok (answer, b)) : LinkCalm now b :=
  calm.of_frame (by rw [header_frame lm.mem run]) fun held => (header_preserves_coherent held run).2

theorem send_to {request answer} (calm : LinkCalm now a) (run : Link.send_to lm.mem a request = ok (answer, b)) : LinkCalm now b :=
  have ⟨_, header⟩ := header_of_send_to lm.mem _ _ _ _ run
  calm.header header

theorem pull {answer} (calm : LinkCalm now a) (run : lm.takes.pull a now = ok (answer, b)) : LinkCalm now b := by
  by_cases quiet : Quiet a now
  · exact (Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)).2 ▸ calm
  obtain ⟨start, kept⟩ := calm
  have clock : (advancedLink a now).now.val = max (min now.val (U64.max - 1)) a.now.val := advancedNow_val ..
  have busy : lm.takes.pull a now = lm.takes.pull (advancedLink a now) now := by
    refine (LinkEffect.pull_busy lm.mem quiet).trans (.trans ?_ (LinkEffect.pull_busy lm.mem (s := advancedLink a now) quiet).symm)
    unfold Link.pull_owed
    rw [advance_eq, advance_eq, advancedLink_at (advancedLink_reaches a now)]
  have kept := (kept.pull (busy.symm.trans run)).1
  exact (at_ kept.reached).mpr ⟨start, kept⟩

end LinkCalm

/-- A link on Ethernet with IPv6 is in order, at a time that `now` has reached. -/
structure InOrder (now : U64) (a : lm.State) : Prop where
  ready : LinkReady a
  soon : now.val + 1 < U64.max
  room : 2 < a.upward_notices.val
  rel : ∃ clock c l h, LinkConfigRel c { LinkLayerTop.limited core.num.Usize.MAX a with now := clock } l h ∧
    a.now.val ≤ clock.val ∧ clock.val ≤ now.val

private theorem limited_whole (a : lm.State) : LinkLayerTop.limited core.num.Usize.MAX a = unboundedReceive a := by
  rw [LinkLayerTop.limited, unboundedReceive]

theorem InOrder.pull {answer} (order : InOrder now a) (run : lm.takes.pull a now = ok (answer, b)) : InOrder now b := by
  obtain ⟨ready, soon, room, clock, c, _, _, ⟨cs, body⟩, behind, reached⟩ := order
  rw [limited_whole] at body
  have at_ : clock.val ≤ min now.val (U64.max - 1) := by omega
  have late := ClockBound.pull (behind.trans reached) le_rfl run
  have places : 2 < b.upward_notices.val :=
    pull_preserves (heldKeeper (R := fun s => 2 < s.upward_notices.val)
      fun same old => old.trans_eq (congrArg (·.1.2.2.1.val) same).symm)
      room run
  replace run := (unboundedReceive_pull run).1
  refine ⟨(TestsRest.of_pull (a := unboundedReceive a) ready.unread body.inv behind at_ run).ready.unread, soon, places, ?_⟩
  rw [limited_whole]
  rcases ReachedClock.pull (s := unboundedReceive a) behind (at_.trans_eq (Machines.callNow_val now).symm) with quiet | busy
  · have same := (Library.ok_pair_inj (quiet.symm.trans run)).2
    have rel : LinkConfigRel c _ _ _ := ⟨cs, body⟩
    rw [same] at rel
    exact ⟨clock, c, _, _, rel, (congrArg (·.now.val) same).symm.trans_le behind, reached⟩
  · obtain ⟨_, _, _, ran, rel, -⟩ := linkConfigRel_pull_spec now ⟨cs, body⟩
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (ran.symm.trans (busy.symm.trans run))
    exact ⟨b.now, c, _, _, rel, le_rfl, late⟩

/-- What a pull that hands nothing up did: it ran the timers that were due, and left no lookup of ARP that was over. -/
private theorem passes_of_nothing (ready : LinkReady a) (behind : a.now.val ≤ now.val)
    (run : lm.takes.pull a now = ok (.Nothing, b)) :
    (if (advancedLink a now).now ≥ (advancedLink a now).due then
      discovery.Link.timers lm.mem (advancedLink a now) (advancedLink a now).now
      else ok (advancedLink a now)) = ok (advancedLink b now) ∧
      ((advancedLink b now).now.val < b.arp_due.val ∨ NoSpent (advancedLink b now) (advancedLink b now).now) := by
  have moved := advancedNow_val a.now now
  by_cases quiet : Quiet a now
  · obtain ⟨-, rfl⟩ := Library.ok_pair_inj ((pull_quiet lm.mem quiet).symm.trans run)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at quiet
    have due : now.val < a.due.val := quiet.1.2
    have arp : now.val < a.arp_due.val := quiet.2
    exact ⟨ite_eq_right (show ¬ a.due.val ≤ (advancedNow a.now now).val by omega),
      .inl (show (advancedNow a.now now).val < _ by omega)⟩
  cases (pull_owed_effect lm.mem _ _ _ _).mp ((pull_busy lm.mem quiet).symm.trans run) with
  | @nothing timed _ passes empty =>
    have ⟨ready, clock⟩ : LinkReady timed ∧ timed.now = (advancedLink a now).now := by
      have timers := passes.timers
      split at timers
      · have kept := timers_step_kept timers
        exact ⟨kept.ready ready.unread, kept.clock⟩
      · exact Library.ok_inj timers ▸ ⟨ready.unread, rfl⟩
    have ⟨same, arp⟩ : b = timed ∧ (timed.now.val < timed.arp_due.val ∨ NoSpent timed timed.now) := by
      have arp := passes.arp
      split at arp
      · obtain ⟨_, _, read, scan⟩ := fail_due_arp_read timed (advancedLink a now).now ready.owed_up_start ready.owed_up_len
        obtain rfl := Library.ok_inj (arp.symm.trans read)
        have none_ : b.owed_up_len.val = 0 := congrArg (·.val) empty
        have same := (arp_scan_keeps_upper_queue scan).2.2 none_
        refine ⟨same, .inr fun row member spent => ?_⟩
        obtain ⟨j, inside, there⟩ := List.getElem_of_mem (same ▸ member)
        have full := scan.spent j (Nat.zero_le _) row (List.getElem?_eq_some_iff.mpr ⟨inside, there⟩) (clock ▸ spent)
        have := ready.owed_up_start
        rw [← same] at this
        omega
      · rename_i early
        exact ⟨(Library.ok_inj arp).symm, .inl (clock ▸ Nat.lt_of_not_le early)⟩
    subst same
    rw [advancedLink_at (s := b) (clock ▸ advancedLink_reaches a now)]
    exact ⟨passes.timers, arp⟩

/-- **After a pull that handed nothing up**, Link is settled. -/
theorem LinkCalm.of_pull (order : InOrder now a) (run : lm.takes.pull a now = ok (.Nothing, b)) :
    LinkCalm now b := by
  obtain ⟨after, -, room, clock', c', _, _, ⟨cs', body'⟩, behind', reached'⟩ := order.pull run
  obtain ⟨ready, soon, -, clock, c, _, _, ⟨cs, body⟩, behind, reached⟩ := order
  rw [limited_whole] at body body'
  have empty : b.owed_up_len.val = 0 := congrArg (·.val) (pulled_empty run)
  replace run := (unboundedReceive_pull run).1
  suffices calm : LinkCalm now (unboundedReceive b) by
    have back := calm.any_limit (limit := b.receive_limit)
    rwa [limited] at back
  have places := PlacesRest.of_pull (a := unboundedReceive a) ready.unread body.inv behind (by omega) run
  obtain ⟨timers, arp⟩ := passes_of_nothing (a := unboundedReceive a) ready.unread (behind.trans reached) run
  have start : (advancedNow a.now now).val = now.val := by rw [advancedNow_val]; omega
  have at_ : (advancedNow b.now now).val = now.val := by rw [advancedNow_val]; omega
  have inv := body'.inv.tick (advancedNow b.now now) (reached'.trans_eq at_.symm)
  have eth : EthernetAt (advancedLink (unboundedReceive b) now) := by
    rw [EthernetAt, LinkLayerTop.limited]; exact .inl ⟨_, _, inv, body'.solicit_at⟩
  have rows : RowsRest (advancedNow b.now now) (advancedLink (unboundedReceive b) now) :=
    places.rows.same rfl rfl (fun _ e => e.of_same rfl rfl rfl) id
  have ⟨cache, cold⟩ : NoneEnds (advancedNow b.now now) (advancedLink (unboundedReceive b) now)
      (advancedLink (unboundedReceive b) now) ∧
      ∀ row ∈ b.nd.cache.val, row.address ≠ 0#u128 → row.failed = true → (advancedNow b.now now).val < row.deadline.val := by
    split at timers
    · obtain ⟨_, _, _, post⟩ := LinkLayerNdBridge.timers_quiescent_full
        (body.inv.tick (advancedNow a.now now) (reached.trans_eq start.symm))
      obtain rfl := Library.ok_inj (post.run.symm.trans timers)
      exact ⟨.of_timers post empty rows, (post.failed_live (show (advancedNow a.now now).val + 1 < _ by omega)).1⟩
    · rename_i early
      have same := Library.ok_inj timers
      have early : (advancedNow b.now now).val < b.due.val := by
        rw [at_, ← start]
        exact (Nat.lt_of_not_le early).trans_eq (congrArg (·.due.val) same)
      exact ⟨.of_early inv early empty, fun row member some_ _ => early.trans_le (inv.due_bound.2.2.1 row member some_).1⟩
  have coherent := LinkCoherent.of_stateInv inv
  exact ⟨_, .refl _, advancedLink_reaches _ now, places.tests.advance, cache,
    .refl ⟨{ coherent with }, inv.nb_nodup⟩ (arp.elim (.of_early eth.rows_due ·) .inl), .refl _,
    ⟨after.unread, fun _ => eth, cold, room⟩⟩

end LinkLayerTop
