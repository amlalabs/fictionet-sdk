import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Lemmas.Nd.Bridge.Base.TimersQuiet
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Top.Called
import LinkLayer.Top.LookupOwed
import LinkLayer.Top.TellsNone
import LinkLayer.Top.WantRetry

/-! # After a `pull`, no test of an address ends at the same time

`TestsRest now owed s`: at `now` no test of an address of the host is over in the link `s`, and Link has a report that an
address is assigned queued for IP only if `owed`. A `pull` at `now` leaves the first (`TestsRest.of_pull`), and every call
to send at `now` keeps both (`testsRestKeeper`): a test that starts then takes a retransmission interval. So once a `pull`
at `now` handed nothing up, no such report is queued before the clock moves on or a frame comes. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {now : U64} {owed : Prop}

/-- At the time `t` no test of an address of the host is over. -/
def Tested (link : ArrayLink) (t : Nat) : Prop :=
  ∀ i < link.nd.own_len.val, ∀ own, link.nd.own.val[i]? = some own → own.state = .Tentative → own.dad.sent.val = 1 →
    t < own.last.val + link.nd.retrans_ms.val

/-- The clock of the link in a call at `now`. -/
def callClock (now : U64) (link : ArrayLink) : Nat := max (min now.val (U64.max - 1)) link.now.val

/-- At `now` no test of an address is over, and a report that one is assigned waits for IP only if `owed`. -/
structure TestsRest (now : U64) (owed : Prop) (link : ArrayLink) : Prop where
  ready : LinkReady link
  tested : Tested link (callClock now link)
  told : ∀ address, AssignedOwed link address → owed

namespace TestsRest

/-- A step that leaves the tests and queues no such report. -/
theorem step (rests : TestsRest now owed a) (step : TellsNone a b) : TestsRest now owed b := by
  have same := step.tests
  simp only [testParts, Prod.mk.injEq] at same
  obtain ⟨clock, rows, count, retrans, -⟩ := same
  refine ⟨step.kept.ready rests.ready, ?_, fun address told => rests.told address (step.told rests.ready address told)⟩
  unfold Tested callClock
  rw [clock, rows, count, retrans]
  exact rests.tested

theorem advance (rests : TestsRest now owed a) : TestsRest now owed (advancedLink a now) where
  ready := rests.ready.unread
  tested := by
    have clock : callClock now (advancedLink a now) = callClock now a := by
      unfold callClock advancedLink
      rw [advancedNow_val]
      omega
    rw [clock]
    exact rests.tested
  told := rests.told

/-- The timers that are due, in a call at `now`. -/
theorem timers (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (run : discovery.Link.timers Mem a a.now = ok b) : TestsRest now owed b :=
  rests.step (.timers rests.ready (by
    have tested := rests.tested
    rwa [callClock, Nat.max_eq_right reached] at tested) run)

theorem due_timers (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (run : (if a.now ≥ a.due then discovery.Link.timers Mem a a.now else ok a) = ok b) : TestsRest now owed b := by
  split at run
  · exact rests.timers reached run
  · exact Library.ok_inj run ▸ rests

/-- One address of the host written, whose test is not over. -/
theorem own_written {i : Nat} {own new : nd.Own} (rests : TestsRest now owed a) (kept : StepKept a b)
    (keeps : LinkRecord.Keeps [.ndOwn, .due] a b) (read : a.nd.own.val[i]? = some own)
    (write : b.nd.own.val = a.nd.own.val.set i new)
    (waits : (own.state = .Tentative → own.dad.sent.val = 1 → callClock now a < own.last.val + a.nd.retrans_ms.val) →
      new.state = .Tentative → new.dad.sent.val = 1 → callClock now a < new.last.val + a.nd.retrans_ms.val) :
    TestsRest now owed b where
  ready := kept.ready rests.ready
  tested := by
    intro j inside row there
    unfold callClock
    rw [keeps.now, keeps.nd_retrans_ms]
    rw [keeps.nd_own_len] at inside
    rw [write] at there
    by_cases this : i = j
    · subst this
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at there
      exact there ▸ waits (rests.tested _ inside _ read)
    · exact rests.tested _ inside _ ((List.getElem?_set_ne this).symm.trans there)
  told address told := rests.told address (.of_keeps keeps (by decide) told)

theorem quiet_step (rests : TestsRest now owed a) (reached : min now.val (U64.max - 1) ≤ a.now.val)
    (step : QuietStep a b) : TestsRest now owed b := by
  cases step with
  | medium | due => exact rests.step (.same rfl rfl)
  | timers run => exact rests.timers reached run
  | prune run =>
    rw [prune_owed_eq] at run
    obtain ⟨_, timers, expire⟩ := Library.bind_ok_inv run
    exact (rests.due_timers reached timers).step
      (.of_keeps (expire_anycast_owed_step_kept expire) (expire_anycast_owed_keeps_parts Mem expire))
  | sending6 run => exact rests.step (.sending6 run)
  | resolve6 run =>
    rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
    · exact rests
    refine (rests.due_timers reached timers).step ?_
    cases (resolve6_now_effect Mem _ _ _ _).mp look with
    | stays => exact .same rfl rfl
    | asks _ _ _ _ _ run => exact .apply6 run
  | writeNd run =>
    have kept := write_nd_ready_step_kept run
    cases write_nd_ready_steps run with
    | dad run =>
      obtain ⟨_, _, _, _, _, index, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
      obtain ⟨_, read, write⟩ := LinkLayerResCap.slice_index_mut_ok_bounds _ _ _ _ index
      refine rests.own_written kept (by frame_same) read (write _) fun _ _ _ => ?_
      have := rests.ready.retrans
      unfold callClock
      dsimp only
      omega
    | ns run =>
      obtain ⟨_, _, _, _, _, keeps⟩ := emit_ns_row run
      exact rests.step (.of_keeps kept keeps)
    | rs run => exact rests.step (.of_keeps kept (emit_rs_keeps_parts run))
    | none => exact rests
  | popOwed run => exact rests.step (.of_keeps (pop_owed_step_kept run) (pop_owed_keeps_parts Mem run))
  | dadRefused run =>
    obtain ⟨_, _, read, write, keeps⟩ := dad_refused_row run
    exact rests.own_written (dad_refused_step_kept run) keeps read write id

/-- The lookups of ARP report only that a station is unreachable. -/
theorem fail_due_arp {t : U64} (rests : TestsRest now owed a) (run : Link.fail_due_arp Mem a t = ok b) :
    TestsRest now owed b :=
  fail_due_arp_preserves (P := TestsRest now owed)
    (fun {_ _ _ _ _ places} rests queued => rests.step (.queue_up queued (fun _ => up_capacity_places places) nofun))
    (fun rests _ _ _ => ⟨rests.ready.unread, rests.tested, rests.told⟩) rests run

end TestsRest

/-- Every step of the sending side keeps it. -/
theorem testsRestKeeper : SendKeeper now (TestsRest now owed) where
  advance := .advance
  medium _ rests := rests.step (.same rfl rfl)
  dfs rests ran := by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact rests
    | remembered _ _ remember =>
      cases (remember_neighbour_effect Mem _ _ _).mp remember
      exact ⟨rests.ready.unread, rests.tested, rests.told⟩
  step reached rests step := by
    cases step with
    | quiet step => exact rests.quiet_step reached step
    | resolve4 run =>
      have keeps := resolve4_keeps_parts run
      refine ⟨rests.ready.unread ?_, ?_, fun address told => rests.told address (.of_keeps keeps (by decide) told)⟩
      · simp only [readyParts, keeps.nd, keeps.owed_start, keeps.owed_len, keeps.owed_up_start, keeps.owed_up_len,
          keeps.upward_notices]
      · unfold Tested callClock
        rw [keeps.nd, keeps.now]
        exact rests.tested
    | requestHeader run =>
      cases (request_header_effect Mem _ _ _).mp run with
      | early => exact rests
      | scanned _ failed scan =>
        have rests := rests.fail_due_arp failed
        rw [scan.frame]
        exact ⟨rests.ready.unread, rests.tested, rests.told⟩
    | writeRequest run =>
      obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect Mem run
      by_cases last : at_ = count
      · exact same last ▸ rests
      have keeps := (other last).keeps
      refine ⟨rests.ready.unread ?_, ?_, fun address told => rests.told address (.of_keeps keeps (by decide) told)⟩
      · simp only [readyParts, keeps.nd, keeps.owed_start, keeps.owed_len, keeps.owed_up_start, keeps.owed_up_len,
          keeps.upward_notices]
      · unfold Tested callClock
        rw [keeps.nd, keeps.now]
        exact rests.tested
    | failDueArp _ run => exact rests.fail_due_arp run

end LinkLayerTop
