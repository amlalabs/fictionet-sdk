import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.Discovery.Install
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Step.Driven.Notices.Neighbour

/-! # Which steps report no address of the host as assigned

`TellsNone a b`: the step from `a` to `b` leaves the tests of the host's addresses, and queues no report that one is
assigned. Every step of Neighbor Discovery is one, but the end of a test (`dad_timer`) and what a solicitation of a
test does to its row. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

/-- Link has queued for IP that `address` is assigned. -/
def AssignedOwed (link : ArrayLink) (address : U128) : Prop := .Address (.Assigned address) ∈ toldUp link

/-- What the tests of the host's addresses read. -/
def testParts (link : ArrayLink) :=
  (link.now, link.nd.own, link.nd.own_len, link.nd.retrans_ms, link.nd.dad_transmits)

/-- A step that writes no part of the queue to IP. -/
theorem AssignedOwed.of_keeps {a b : ArrayLink} {changed : List LinkRecord.Part} (keeps : LinkRecord.Keeps changed a b)
    (apart : ∀ part ∈ [LinkRecord.Part.owedUp, .owedUpStart, .owedUpLen], part ∉ changed := by decide)
    {address : U128} (owed : AssignedOwed b address) : AssignedOwed a address := by
  unfold AssignedOwed toldUp at owed ⊢
  rwa [keeps.owed_up (apart _ (by decide)), keeps.owed_up_start (apart _ (by decide)),
    keeps.owed_up_len (apart _ (by decide))] at owed

/-- A step that leaves the tests, and queues no report of an assigned address. -/
structure TellsNone (a b : ArrayLink) : Prop where
  kept : StepKept a b
  tests : testParts b = testParts a
  told : LinkReady a → ∀ address, AssignedOwed b address → AssignedOwed a address

namespace TellsNone

variable {a b c : ArrayLink} {now : U64}

theorem refl (a : ArrayLink) : TellsNone a a := ⟨.refl a, rfl, fun _ _ => id⟩

theorem trans (first : TellsNone a b) (next : TellsNone b c) : TellsNone a c :=
  ⟨first.kept.trans next.kept, next.tests.trans first.tests,
    fun ready address owed => first.told ready address (next.told (first.kept.ready ready) address owed)⟩

/-- A step that changes neither what `StepKept` reads nor the queue to IP. -/
theorem same (parts : keptParts b = keptParts a) (queue : b.owed_up = a.owed_up) : TellsNone a b := by
  have kept := StepKept.kept parts
  simp only [keptParts, readyParts, Prod.mk.injEq] at parts
  refine ⟨kept, by simp only [testParts, parts], fun _ _ => ?_⟩
  unfold AssignedOwed toldUp
  simp only [queue, parts]
  exact id

/-- `step`, after a change to other parts. -/
theorem after (step : TellsNone b c) (parts : keptParts b = keptParts a := by exact rfl)
    (queue : b.owed_up = a.owed_up := by exact rfl) : TellsNone a c := (same parts queue).trans step

/-- `step`, before a change to other parts. -/
theorem before (step : TellsNone a b) (parts : keptParts c = keptParts b := by exact rfl)
    (queue : c.owed_up = b.owed_up := by exact rfl) : TellsNone a c := step.trans (same parts queue)

/-- A step known to be one of `StepKept` that writes neither the tests nor the queue to IP. -/
theorem of_keeps {changed : List LinkRecord.Part} (kept : StepKept a b) (keeps : LinkRecord.Keeps changed a b)
    (apart : ∀ part ∈ [LinkRecord.Part.now, .ndOwn, .ndOwnLen, .ndRetransMs, .ndDadTransmits, .owedUp, .owedUpStart,
      .owedUpLen], part ∉ changed := by decide) : TellsNone a b := by
  refine ⟨kept, ?_, fun _ _ => .of_keeps keeps fun part here => apart part (by revert part; decide)⟩
  simp only [testParts, keeps.now (apart _ (by decide)), keeps.nd_own (apart _ (by decide)),
    keeps.nd_own_len (apart _ (by decide)), keeps.nd_retrans_ms (apart _ (by decide)),
    keeps.nd_dad_transmits (apart _ (by decide))]

/-- Any other report queued. -/
theorem queue_up {item : OwedUp} {limit : Usize} {queued : Bool} (run : Link.queue_up Mem a item limit = ok (queued, b))
    (places : LinkReady a → limit.val ≤ 32) (other : ∀ address, item ≠ .Address (.Assigned address)) :
    TellsNone a b := by
  have keeps := queue_up_keeps_parts Mem run
  refine ⟨queue_up_step_kept run places, by simp only [testParts, keeps.now, keeps.nd], fun ready address owed => ?_⟩
  by_cases room : a.owed_up_len.val < limit.val
  · obtain ⟨_, post⟩ := queue_up_spec a item limit ready.owed_up_start (places ready) room
    obtain ⟨-, rfl⟩ := Library.ok_pair_inj (post.run.symm.trans run)
    unfold AssignedOwed toldUp at owed
    rw [post.ring, List.mem_append, List.mem_singleton] at owed
    exact owed.resolve_right (other address).symm
  · cases (queue_up_effect Mem _ _ _ _ _).mp run with
    | full => exact owed
    | queued fits => exact absurd fits room

theorem owe_parameters (run : discovery.Link.owe_parameters Mem a = ok b) : TellsNone a b := by
  cases (owe_parameters_effect Mem _ _).mp run with
  | full => exact .refl a
  | told _ queued =>
    exact (queue_up ((queue_up_effect Mem _ _ _ _ _).mpr queued)
      (fun ready => ready.upward_notices.trans (by decide)) nofun).before

theorem routers_changed {count : U64} (run : discovery.Link.routers_changed Mem a count = ok b) : TellsNone a b := by
  cases (routers_changed_effect Mem _ _ _).mp run with
  | same => exact .same rfl rfl
  | moved _ _ told => exact (owe_parameters ((owe_parameters_effect Mem _ _).mpr told)).after

theorem pass_router {router : U128} (run : discovery.Link.pass_router Mem a router = ok b) : TellsNone a b := by
  cases (pass_router_effect Mem _ _ _).mp run with
  | absent => exact .refl a
  | passed _ _ _ _ _ changed => exact (routers_changed ((routers_changed_effect Mem _ _ _).mpr changed)).after

theorem remove_router {router : U128} (run : discovery.Link.remove_router Mem a router = ok b) : TellsNone a b := by
  cases (remove_router_effect Mem _ _ _).mp run with
  | none => exact .refl a
  | removed _ _ _ dropped changed =>
    exact (routers_changed ((routers_changed_effect Mem _ _ _).mpr changed)).after
      (by rw [drop_router_frame Mem dropped]; rfl)

theorem give_up_place {row : nd.Neighbour6} {given : Bool}
    (run : discovery.Link.give_up_place Mem a row = ok (given, b)) : TellsNone a b := by
  cases (give_up_place_effect Mem _ _ _ _).mp run with
  | resolving _ _ capacity queue => exact queue_up queue (fun _ => up_capacity_places capacity) nofun
  | idle => exact .refl a

theorem forget6 {place : Usize} (run : discovery.Link.forget6 Mem a place = ok b) : TellsNone a b :=
  have ⟨_, _, _, keeps⟩ := LinkLayerResCap.forget6_fields run
  of_keeps (forget6_step_kept run) keeps

/-- A failed lookup queues that its address is unreachable. -/
theorem fail_resolution6 {address : U128} (run : discovery.Link.fail_resolution6 Mem a now address = ok b) :
    TellsNone a b := by
  unfold discovery.Link.fail_resolution6 at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨readNd, _, read, run⟩ := bind_pair_ok_elim run
  obtain rfl : readNd = a.nd := by
    split at read
    · obtain ⟨_, -, read⟩ := bind_ok_elim read
      obtain ⟨_, -, read⟩ := bind_ok_elim read
      exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    · exact (Prod.mk.inj (Library.ok_inj read)).1.symm
  obtain ⟨_, places, run⟩ := bind_ok_elim run
  obtain ⟨queued, _, queue, run⟩ := bind_pair_ok_elim run
  have told := queue_up queue (fun _ => up_capacity_places places) nofun
  cases queued with
  | false => rw [ite_eq_right Bool.false_ne_true] at run; exact Library.ok_inj run ▸ told
  | true =>
    rw [ite_eq_left rfl] at run
    obtain ⟨_, drop, run⟩ := bind_ok_elim run
    obtain ⟨_, -, run⟩ := bind_ok_elim run
    obtain ⟨_, marked, pass⟩ := bind_ok_elim run
    refine (told.trans (of_keeps (drop_owed_na_to_step_kept drop) (drop_owed_na_to_keeps_parts Mem drop))).trans
      (.trans ?_ (pass_router pass))
    split at marked
    · obtain ⟨_, -, marked⟩ := bind_ok_elim marked
      obtain ⟨_, -, marked⟩ := bind_ok_elim marked
      obtain ⟨_, _, -, marked⟩ := bind_pair_ok_elim marked
      obtain ⟨_, _, -, marked⟩ := bind_pair_ok_elim marked
      exact (of_keeps (schedule_step_kept marked) (schedule_keeps_parts Mem marked)).after
    · exact Library.ok_inj marked ▸ .refl _

theorem apply6 {address : U128} {entry : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (run : discovery.Link.apply6 Mem a now address entry actions confirmed = ok b) : TellsNone a b := by
  have routed {mid : ArrayLink} (routers : Apply6Routers Mem a address actions.routers mid) : TellsNone a mid := by
    cases routers with
    | keep => exact .refl a
    | remove _ run => exact remove_router run
  have evicted {mid next : ArrayLink} {fresh : Bool} {row : nd.Neighbour6} (evict : Apply6Evict Mem mid fresh row next) :
      TellsNone mid next := by
    cases evict with
    | keep => exact .refl mid
    | note _ _ giveUp note =>
      unfold discovery.Link.note_ns_evicted at note
      obtain ⟨_, -, note⟩ := bind_ok_elim note
      obtain rfl := Library.ok_inj note
      exact (give_up_place giveUp).before
  cases (apply6_effect Mem _ _ _ _ _ _ _).mp run with
  | unreachable routers _ fail => exact (routed routers).trans (fail_resolution6 fail)
  | kept settle rest =>
    have routers := routed settle.routers
    cases rest with
    | absent | full | exhaustedFresh | exhaustedUpdate => exact routers
    | forget _ forgotten => exact routers.trans (forget6 forgotten)
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact routers.trans (give_up_place giveUp)
    | fresh _ _ _ _ place | update _ place =>
      have finished := of_keeps (finish_apply6_step_kept place.finish) (finish_apply6_keeps_parts Mem place.finish)
      rw [resolution_for_state Mem place.allocation] at finished
      exact (routers.trans (evicted place.evict)).trans finished.after

theorem unsendable6 {place : Usize} (run : discovery.Link.unsendable6 Mem a now place = ok b) : TellsNone a b := by
  obtain ⟨_, -, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact .refl a
  | ends _ giveUp forget => exact (give_up_place giveUp).trans (forget6 forget)

theorem neighbour_timer {row : nd.Neighbour6} (run : discovery.Link.neighbour_timer Mem a now row = ok b) :
    TellsNone a b := by
  rcases LinkDriven.neighbour_timer_quiet run with rfl | ⟨_, _, -, run⟩
  exacts [.refl _, apply6 run]

theorem sending6 {hop destination : U128} (run : discovery.Link.sending6 Mem a now hop destination = ok b) :
    TellsNone a b := by
  obtain ⟨mid, dest, steps⟩ := sending6_steps run
  have first : TellsNone a mid := by
    cases dest with
    | remembered set => exact .same (by rw [set_dest_frame Mem set]; rfl) rfl
    | passed => exact .refl a
  refine first.trans ?_
  cases steps with
  | unheld => exact .refl _
  | @held _ _ _ used _ _ _ timer _ use =>
    have timed : TellsNone mid used := by
      cases timer with
      | reachable _ _ run => exact neighbour_timer run
      | passed => exact .refl _
    refine timed.trans ?_
    cases use with
    | stale _ _ run => exact apply6 run
    | passed => exact .refl _

/-- The timers, while no test of an address is over at `now`. -/
theorem timers (ready : LinkReady a)
    (tested : ∀ i < a.nd.own_len.val, ∀ own, a.nd.own.val[i]? = some own → own.state = .Tentative → own.dad.sent.val = 1 →
      now.val < own.last.val + a.nd.retrans_ms.val)
    (run : discovery.Link.timers Mem a now = ok b) : TellsNone a b := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact .refl a
  | @tail timed next _ step before =>
    refine before.trans ?_
    have same := before.tests
    simp only [testParts, Prod.mk.injEq] at same
    obtain ⟨-, rows, count, retrans, -⟩ := same
    cases step with
    | dad inside read tentative run =>
      cases (dad_timer_effect read).mp run with
      | waits => exact .refl _
      | ends test =>
        obtain ⟨verdict, ran, over⟩ := LinkNdHostRfc.dad_done_once timed.nd.retrans_ms _ now _
        rw [(before.kept.ready ready).dad_transmits] at test
        obtain ⟨sent, past⟩ := over.mp (Library.ok_inj (ran.symm.trans test))
        have waits := tested _ (count ▸ inside) _ (rows ▸ read) tentative sent
        rw [← retrans] at waits
        omega
    | neighbour _ _ timer run =>
      refine .trans ?_ (unsendable6 run)
      rcases timer with rfl | timer
      exacts [.refl _, neighbour_timer timer]
    | router _ _ _ _ drop run => exact (routers_changed run).after (by rw [drop_router_frame Mem drop]; rfl)
    | due => exact .same rfl rfl

end TellsNone

end LinkLayerTop
