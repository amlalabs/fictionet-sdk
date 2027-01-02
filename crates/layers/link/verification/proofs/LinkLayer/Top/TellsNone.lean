import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.Discovery.Install
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Step.Driven.Notices.Neighbour

/-! # Which steps report no address of the host as assigned

`TellsNone a b`: the step from `a` to `b` leaves the tests of the host's addresses, takes no report from the queue to IP,
and queues none that an address is assigned. Every step of Neighbor Discovery is one, but the end of a test (`dad_timer`) and what a solicitation of a
test does to its row. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerArp LinkLayerReady LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Link has queued for IP that `address` is assigned. -/
def AssignedOwed (link : lm.State) (address : U128) : Prop := .Address (.Assigned address) ∈ toldUp link

/-- An entry of the Neighbor Cache lasts as long where the two times are the same. -/
theorem lasts_same {n m : lm.NdState} (retrans : m.retrans_ms = n.retrans_ms) (reachable : m.reachable_ms = n.reachable_ms) :
    LinkDriven.lasts m = LinkDriven.lasts n := by
  funext reach
  simp only [LinkDriven.lasts, retrans, reachable]

/-- What the tests of the host's addresses read. -/
def testParts (link : lm.State) :=
  (link.now, link.nd.own, link.nd.own_len, link.nd.retrans_ms, link.nd.dad_transmits)

/-- What else the Neighbor Cache and the frames over IPv6 read of a router's advertisements. -/
def routerParts (link : lm.State) := (link.nd.link_mtu, link.nd.reachable_ms)

/-- `item` tells IP that `address` is unreachable: it did not answer, or its lookup was given up. -/
def ToldFailed (address : U128) (item : OwedUp) : Prop :=
  item = .Unreachable address ∨ item = .NoSource address ∨ item = .GivenUp address

/-- Link has queued for IP that `address` is unreachable. -/
def FailureOwed (link : lm.State) (address : U128) : Prop := ∃ item ∈ toldUp link, ToldFailed address item

theorem FailureOwed.mono {a b : lm.State} {address : U128} (told : ∀ item ∈ toldUp a, item ∈ toldUp b)
    (owed : FailureOwed a address) : FailureOwed b address :=
  owed.imp fun _ => .imp_left (told _)

theorem FailureOwed.owed {link : lm.State} {address : U128} (owed : FailureOwed link address) :
    0 < link.owed_up_len.val := by
  obtain ⟨_, here, -⟩ := owed
  obtain ⟨_, inside, -⟩ := List.mem_map.mp here
  exact Nat.zero_lt_of_lt (List.mem_range.mp inside)

/-- A step that writes no part of the queue to IP. -/
theorem told_of_keeps {a b : lm.State} {changed : List LinkRecord.Part} (keeps : LinkRecord.Keeps changed a b)
    (apart : ∀ part ∈ [LinkRecord.Part.owedUp, .owedUpStart, .owedUpLen], part ∉ changed := by decide) :
    toldUp b = toldUp a := by
  unfold toldUp
  rw [keeps.owed_up (apart _ (by decide)), keeps.owed_up_start (apart _ (by decide)),
    keeps.owed_up_len (apart _ (by decide))]

/-- A report queued goes behind the others. -/
theorem told_of_queue {a b : lm.State} (start : a.owed_up_start.val < a.owed_up.val.length) {item : OwedUp} {limit : Usize} (places : limit.val ≤ a.owed_up.val.length)
    (run : Link.queue_up lm.mem a item limit = ok (true, b)) : toldUp b = toldUp a ++ [item] := by
  cases (queue_up_effect lm.mem _ _ _ _ _).mp run with
  | queued room =>
    obtain ⟨_, post⟩ := queue_up_spec a item limit start places room
    obtain ⟨-, same⟩ := Library.ok_pair_inj (post.run.symm.trans run)
    exact same ▸ post.ring

theorem told_stays {a b : lm.State} (start : a.owed_up_start.val < a.owed_up.val.length) {item kept : OwedUp} {limit : Usize}
    {queued : Bool} (places : limit.val ≤ a.owed_up.val.length) (run : Link.queue_up lm.mem a item limit = ok (queued, b))
    (told : kept ∈ toldUp a) : kept ∈ toldUp b := by
  cases queued with
  | true => exact told_of_queue start places run ▸ List.mem_append_left _ told
  | false => cases (queue_up_effect lm.mem _ _ _ _ _).mp run; exact told

/-- A step that leaves the tests, what is queued and what routers advertised, and queues no report of an assigned address. -/
structure TellsNone (a b : lm.State) : Prop where
  kept : StepKept a b
  tests : testParts b = testParts a
  advertised : routerParts b = routerParts a
  told : LinkReady a → ∃ more, toldUp b = toldUp a ++ more ∧ ∀ address, .Address (.Assigned address) ∉ more

namespace TellsNone

variable {a b c : lm.State} {now : U64}

/-- An entry of the Neighbor Cache lasts as long as before. -/
theorem lasts (step : TellsNone a b) : LinkDriven.lasts b.nd = LinkDriven.lasts a.nd := by
  have tests := step.tests
  have told := step.advertised
  simp only [testParts, routerParts, Prod.mk.injEq] at tests told
  exact lasts_same tests.2.2.2.1 told.2

/-- A report of an assigned address was queued before the step. -/
theorem assigned (step : TellsNone a b) (ready : LinkReady a) {address : U128} (owed : AssignedOwed b address) :
    AssignedOwed a address := by
  obtain ⟨more, told, none_⟩ := step.told ready
  exact (List.mem_append.mp (told ▸ owed)).resolve_right (none_ address)

/-- The report of a failed lookup stays queued. -/
theorem failure (step : TellsNone a b) (ready : LinkReady a) {address : U128} (owed : FailureOwed a address) :
    FailureOwed b address := by
  obtain ⟨more, told, -⟩ := step.told ready
  exact owed.imp fun _ => .imp_left fun here => told ▸ List.mem_append_left more here

private theorem silent (kept : StepKept a b) (tests : testParts b = testParts a)
    (advertised : routerParts b = routerParts a) (told : toldUp b = toldUp a) : TellsNone a b :=
  ⟨kept, tests, advertised, fun _ => ⟨[], by simp [told], by simp⟩⟩

theorem refl (a : lm.State) : TellsNone a a := silent (.refl a) rfl rfl rfl

theorem trans (first : TellsNone a b) (next : TellsNone b c) : TellsNone a c := by
  refine ⟨first.kept.trans next.kept, next.tests.trans first.tests, next.advertised.trans first.advertised, fun ready => ?_⟩
  obtain ⟨more, told, none_⟩ := first.told ready
  obtain ⟨rest, told', none'⟩ := next.told (first.kept.ready ready)
  exact ⟨more ++ rest, by rw [told', told, List.append_assoc], fun address => by simp [none_, none']⟩

/-- A step that changes neither what `StepKept` reads nor the queue to IP. -/
theorem same (parts : keptParts b = keptParts a) (queue : b.owed_up = a.owed_up)
    (advertised : routerParts b = routerParts a := by exact rfl) : TellsNone a b := by
  have kept := StepKept.kept parts
  simp only [keptParts, readyParts, Prod.mk.injEq, tablePlaces] at parts
  exact silent kept (by simp only [testParts, parts]) advertised (by simp only [toldUp, queue, parts])

/-- `step`, after a change to other parts. -/
theorem after (step : TellsNone b c) (parts : keptParts b = keptParts a := by exact rfl)
    (queue : b.owed_up = a.owed_up := by exact rfl) (advertised : routerParts b = routerParts a := by exact rfl) : TellsNone a c :=
  (same parts queue advertised).trans step

/-- `step`, before a change to other parts. -/
theorem before (step : TellsNone a b) (parts : keptParts c = keptParts b := by exact rfl)
    (queue : c.owed_up = b.owed_up := by exact rfl) (advertised : routerParts c = routerParts b := by exact rfl) : TellsNone a c :=
  step.trans (same parts queue advertised)

/-- A step known to be one of `StepKept` that writes neither the tests nor the queue to IP. -/
theorem of_keeps {changed : List LinkRecord.Part} (kept : StepKept a b) (keeps : LinkRecord.Keeps changed a b)
    (apart : ∀ part ∈ [LinkRecord.Part.now, .ndOwn, .ndOwnLen, .ndRetransMs, .ndDadTransmits, .ndLinkMtu, .ndReachableMs,
      .owedUp, .owedUpStart, .owedUpLen], part ∉ changed := by decide) : TellsNone a b := by
  refine silent kept ?_ (by
    simp only [routerParts, keeps.nd_link_mtu (apart _ (by decide)), keeps.nd_reachable_ms (apart _ (by decide))])
    (told_of_keeps keeps fun part here => apart part (by revert part; decide))
  simp only [testParts, keeps.now (apart _ (by decide)), keeps.nd_own (apart _ (by decide)),
    keeps.nd_own_len (apart _ (by decide)), keeps.nd_retrans_ms (apart _ (by decide)),
    keeps.nd_dad_transmits (apart _ (by decide))]

/-- Any other report queued. -/
theorem queue_up {item : OwedUp} {limit : Usize} {queued : Bool} (run : Link.queue_up lm.mem a item limit = ok (queued, b))
    (places : LinkReady a → limit.val ≤ a.owed_up.val.length) (other : ∀ address, item ≠ .Address (.Assigned address)) :
    TellsNone a b := by
  have keeps := queue_up_keeps_parts lm.mem run
  refine ⟨queue_up_step_kept run places, by simp only [testParts, keeps.now, keeps.nd],
    by simp only [routerParts, keeps.nd], fun ready => ?_⟩
  cases queued with
  | true => exact ⟨_, told_of_queue ready.owed_up_start (places ready) run, fun address => by simp [(other address).symm]⟩
  | false =>
    cases (queue_up_effect lm.mem _ _ _ _ _).mp run
    exact (refl a).told ready

theorem owe_parameters (run : discovery.Link.owe_parameters lm.mem a = ok b) : TellsNone a b := by
  cases (owe_parameters_effect lm.mem _ _).mp run with
  | full => exact .same rfl rfl
  | told _ queued =>
    exact (queue_up ((queue_up_effect lm.mem _ _ _ _ _).mpr queued)
      (fun ready => ready.enough_places.notices) nofun).before

theorem routers_changed {count : U64} (run : discovery.Link.routers_changed lm.mem a count = ok b) : TellsNone a b := by
  cases (routers_changed_effect lm.mem _ _ _).mp run with
  | same => exact .same rfl rfl
  | moved _ _ told => exact (owe_parameters ((owe_parameters_effect lm.mem _ _).mpr told)).after

theorem pass_router {router : U128} (run : discovery.Link.pass_router lm.mem a router = ok b) : TellsNone a b := by
  cases (pass_router_effect lm.mem _ _ _).mp run with
  | absent => exact .refl a
  | passed _ _ _ _ _ changed => exact (routers_changed ((routers_changed_effect lm.mem _ _ _).mpr changed)).after

theorem remove_router {router : U128} (run : discovery.Link.remove_router lm.mem a router = ok b) : TellsNone a b := by
  cases (remove_router_effect lm.mem _ _ _).mp run with
  | none => exact .refl a
  | removed _ _ _ dropped changed =>
    exact (routers_changed ((routers_changed_effect lm.mem _ _ _).mpr changed)).after
      (by rw [drop_router_frame lm.mem dropped]; rfl) rfl (by rw [drop_router_frame lm.mem dropped]; rfl)

theorem give_up_place {row : nd.Neighbour6} {given : Bool}
    (run : discovery.Link.give_up_place lm.mem a row = ok (given, b)) : TellsNone a b := by
  cases (give_up_place_effect lm.mem _ _ _ _).mp run with
  | resolving _ _ capacity queue => exact queue_up queue (fun _ => up_capacity_places capacity) nofun
  | idle => exact .refl a

theorem no_source_place {row : nd.Neighbour6} {given : Bool}
    (run : discovery.Link.no_source_place lm.mem a row = ok (given, b)) : TellsNone a b := by
  cases (no_source_place_effect lm.mem _ _ _ _).mp run with
  | resolving _ _ capacity queue => exact queue_up queue (fun _ => up_capacity_places capacity) nofun
  | idle => exact .refl a

theorem forget6 {place : Usize} (run : discovery.Link.forget6 lm.mem a place = ok b) : TellsNone a b :=
  have ⟨_, _, _, keeps⟩ := LinkLayerResCap.forget6_fields run
  of_keeps (forget6_step_kept run) keeps

/-- A failed lookup queues that its address is unreachable, or the queue is full. -/
private theorem fail_resolution6_queue {address : U128}
    (run : discovery.Link.fail_resolution6 lm.mem a now address = ok b) :
    ∃ mid limit queued, Link.queue_up lm.mem a (.Unreachable address) limit = ok (queued, mid) ∧ limit.val ≤ a.owed_up.val.length ∧
      if queued then TellsNone mid b else b = mid := by
  unfold discovery.Link.fail_resolution6 at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, places, run⟩ := bind_ok_elim run
  obtain ⟨queued, _, queue, run⟩ := bind_pair_ok_elim run
  refine ⟨_, _, queued, queue, up_capacity_places places, ?_⟩
  cases queued with
  | false => rw [ite_eq_right Bool.false_ne_true] at run ⊢; exact (Library.ok_inj run).symm
  | true =>
    rw [ite_eq_left rfl] at run ⊢
    obtain ⟨_, drop, run⟩ := bind_ok_elim run
    obtain ⟨_, -, run⟩ := bind_ok_elim run
    obtain ⟨_, marked, pass⟩ := bind_ok_elim run
    refine (of_keeps (drop_owed_na_to_step_kept drop) (drop_owed_na_to_keeps_parts lm.mem drop)).trans
      (.trans ?_ (pass_router pass))
    split at marked
    · obtain ⟨_, -, marked⟩ := bind_ok_elim marked
      obtain ⟨_, -, marked⟩ := bind_ok_elim marked
      obtain ⟨_, _, asMut, marked⟩ := bind_pair_ok_elim marked
      obtain ⟨_, _, lent, marked⟩ := bind_pair_ok_elim marked
      exact (of_keeps (changed := [.ndCache]) (cache_row_step_kept asMut lent) (by frame_same)).trans
        (of_keeps (schedule_step_kept marked) (schedule_keeps_parts lm.mem marked))
    · exact Library.ok_inj marked ▸ .refl _

theorem fail_resolution6 {address : U128} (run : discovery.Link.fail_resolution6 lm.mem a now address = ok b) :
    TellsNone a b := by
  obtain ⟨_, _, queued, queue, places, rest⟩ := fail_resolution6_queue run
  have told := queue_up queue (fun _ => places) nofun
  cases queued with
  | false => exact rest ▸ told
  | true => exact told.trans rest

/-- A lookup that failed is reported, or the queue is full and nothing changes. -/
theorem _root_.LinkLayerTop.FailureOwed.of_failed {address : U128} (ready : LinkReady a)
    (run : discovery.Link.fail_resolution6 lm.mem a now address = ok b) : b = a ∨ FailureOwed b address := by
  obtain ⟨_, _, queued, queue, places, rest⟩ := fail_resolution6_queue run
  cases queued with
  | false => cases (queue_up_effect lm.mem _ _ _ _ _).mp queue; exact .inl rest
  | true =>
    refine .inr (TellsNone.failure rest ((queue_up_step_kept queue fun _ => places).ready ready) ?_)
    exact ⟨_, by rw [told_of_queue ready.owed_up_start places queue]; simp, .inl rfl⟩

/-- So is one whose place is given up. -/
theorem _root_.LinkLayerTop.FailureOwed.of_given_up {row : nd.Neighbour6} (ready : LinkReady a)
    (looks : LinkDriven.LooksUp row) (run : discovery.Link.give_up_place lm.mem a row = ok (true, b)) :
    FailureOwed b row.address := by
  cases (give_up_place_effect lm.mem _ _ _ _).mp run with
  | resolving _ _ capacity queue =>
    exact ⟨_, by rw [told_of_queue ready.owed_up_start (up_capacity_places capacity) queue]; simp, .inr (.inr rfl)⟩
  | idle not => exact absurd looks not

/-- So is one ended for lack of a usable IPv6 source. -/
theorem _root_.LinkLayerTop.FailureOwed.of_no_source {row : nd.Neighbour6} (ready : LinkReady a)
    (looks : LinkDriven.LooksUp row) (run : discovery.Link.no_source_place lm.mem a row = ok (true, b)) :
    FailureOwed b row.address := by
  cases (no_source_place_effect lm.mem _ _ _ _).mp run with
  | resolving _ _ capacity queue =>
    exact ⟨_, by rw [told_of_queue ready.owed_up_start (up_capacity_places capacity) queue]; simp, .inr (.inl rfl)⟩
  | idle not => exact absurd looks not

/-- The entry whose place a new lookup takes. -/
theorem evicted {fresh : Bool} {row : nd.Neighbour6} (evict : Apply6Evict lm.mem a fresh row b) : TellsNone a b := by
  cases evict with
  | keep => exact .refl a
  | note _ _ giveUp note =>
    unfold discovery.Link.note_ns_evicted at note
    obtain ⟨_, -, note⟩ := bind_ok_elim note
    obtain rfl := Library.ok_inj note
    exact (give_up_place giveUp).before

/-- An entry written. -/
theorem placed {address : U128} {en : nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    {fresh same : Bool} {slot : Usize} {rows : Slice nd.Neighbour6} {row : nd.Neighbour6} {since deadline : U64} {sent : U8}
    {spaced : When} (place : Apply6Place lm.mem a now address en actions confirmed fresh slot rows row b same since deadline sent
      spaced c) : TellsNone b c :=
  (of_keeps (finish_apply6_step_kept place.finish) (finish_apply6_keeps_parts lm.mem place.finish)).after

theorem apply6 {address : U128} {entry : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (run : discovery.Link.apply6 lm.mem a now address entry actions confirmed = ok b) : TellsNone a b := by
  have routed {mid : lm.State} (routers : Apply6Routers lm.mem a address actions.routers mid) : TellsNone a mid := by
    cases routers with
    | keep => exact .refl a
    | remove _ run => exact remove_router run
  cases (apply6_effect lm.mem _ _ _ _ _ _ _).mp run with
  | unreachable routers _ fail => exact (routed routers).trans (fail_resolution6 fail)
  | kept settle rest =>
    have routers := routed settle.routers
    cases rest with
    | absent | full => exact routers
    | forget _ forgotten => exact routers.trans (forget6 forgotten)
    | evictRefused _ _ _ _ _ _ _ _ giveUp => exact routers.trans (give_up_place giveUp)
    | fresh _ _ _ _ place | update _ place => exact (routers.trans (evicted place.evict)).trans (placed place)

theorem unsendable6 {place : Usize} (run : discovery.Link.unsendable6 lm.mem a now place = ok b) : TellsNone a b := by
  obtain ⟨_, -, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact .refl a
  | ends _ giveUp forget => exact (no_source_place giveUp).trans (forget6 forget)

theorem neighbour_timer {row : nd.Neighbour6} (run : discovery.Link.neighbour_timer lm.mem a now row = ok b) :
    TellsNone a b := by
  rcases neighbour_timer_applies run with rfl | ⟨-, _, -, run⟩ | ⟨-, _, _, run⟩
  exacts [.refl _, forget6 run, apply6 run]

theorem sending6 {hop destination : U128} (run : discovery.Link.sending6 lm.mem a now hop destination = ok b) :
    TellsNone a b := by
  obtain ⟨mid, dest, steps⟩ := sending6_steps run
  have first : TellsNone a mid := by
    cases dest with
    | remembered set => exact .same (by rw [set_dest_frame lm.mem set]; rfl) rfl (by rw [set_dest_frame lm.mem set]; rfl)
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

/-- The timer of a test that is not over at `now` changes nothing. -/
theorem _root_.LinkLayerTop.dad_waits (ready : LinkReady a) {place : Usize} {own : nd.Own} (read : a.nd.own.val[place.val]? = some own)
    (waits : own.dad.sent.val = 1 → now.val < own.last.val + a.nd.retrans_ms.val)
    (run : discovery.Link.dad_timer lm.mem a now place = ok b) : b = a := by
  cases (dad_timer_effect read).mp run with
  | waits => rfl
  | ends test =>
    obtain ⟨_, ran, over⟩ := LinkNdHostRfc.dad_done_once a.nd.retrans_ms _ now _
    rw [ready.dad_transmits] at test
    obtain ⟨sent, past⟩ := over.mp (Library.ok_inj (ran.symm.trans test))
    have := waits sent
    omega

/-- The timers, while no test of an address is over at `now`. -/
theorem timers (ready : LinkReady a)
    (tested : ∀ i < a.nd.own_len.val, ∀ own, a.nd.own.val[i]? = some own → own.state = .Tentative → own.dad.sent.val = 1 →
      now.val < own.last.val + a.nd.retrans_ms.val)
    (run : discovery.Link.timers lm.mem a now = ok b) : TellsNone a b := by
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
      exact dad_waits (before.kept.ready ready) read
        (retrans ▸ tested _ (count ▸ inside) _ (rows ▸ read) tentative) run ▸ .refl _
    | neighbour _ _ timer run =>
      refine .trans ?_ (unsendable6 run)
      rcases timer with rfl | ⟨-, timer⟩
      exacts [.refl _, neighbour_timer timer]
    | router _ _ _ _ drop run =>
      exact (routers_changed run).after (by rw [drop_router_frame lm.mem drop]; rfl) rfl
        (by rw [drop_router_frame lm.mem drop]; rfl)
    | due => exact .same rfl rfl

end TellsNone

end LinkLayerTop
