import LinkLayer.Step.Driven.Notices.TimerRuns
import LinkLayer.Top.CalledTables
import LinkLayer.Top.SettledPull
import LinkLayer.Top.WaitsAfterPrepare

/-! # Link looks an IPv6 hop up

Link answers `Later` for an IPv6 hop and is asked to look it up. Then the lookup goes on, or it waits for an address to
ask from, or Link owes IP a notice, or no entry of the Neighbor Cache gives its place to it. So Link refuses the hop as
long as the clock stands (`LinkCalled.still_asks6`), and where it had nothing to do until its timer
(`LinkCalled.asked_waits6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b link headed asked : lm.State} {address : U128} {now t : U64}

/-- The Default Router List is shorter than the Neighbor Cache: with no place left, an entry is looked up. -/
private theorem looked_up_among (distinct : CacheNodup a)
    (more : 2 < a.nd.cache.val.length)
    (rows : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 ∧ (row.entry.reach = .Incomplete ∨ Listed a.nd row.address)) :
    ∃ row ∈ a.nd.cache.val, row.entry.reach = .Incomplete := by
  by_contra none_
  exact not_all_listed distinct more fun row member => by
    rw [is_router_spec, ok.injEq, decide_eq_true_eq]
    exact (rows row member).2.resolve_left fun looks => none_ ⟨row, member, looks⟩

/-- Link may look `address` up, or looks it up, and does not know it. It finds no place for it only if there is none now. -/
private structure MayAsk6 (link : lm.State) (address : U128) : Prop where
  specified : address ≠ 0#u128
  notLoopback : address ≠ 1#u128
  unicast : nd.is_multicast address = ok false
  width : link.nd.own_len.val ≤ 4
  unasked : noSource link.nd = true → NoSource6 link link.now
  unknown : ∀ row ∈ link.nd.cache.val, row.address = address → LooksUp row
  full : noSource link.nd = false → (∀ row ∈ link.nd.cache.val, row.address ≠ address) → ∀ {claim},
    discovery.Link.claim_of lm.mem link address .Multicast = ok claim →
      nd.Nd.victim lm.mem link.nd claim = ok link.nd.cache.to_slice.len →
      NoPlace6 link link.now address

/-- What a lookup of `address` comes to: Link owes IP a notice, or the wait goes on, in an entry of `address` or with the link
as it was. -/
private def Asked6 (a b : lm.State) (address : U128) : Prop :=
  0 < b.owed_up_len.val ∨ WaitsUntil6 b address a.now ∧ (RowOpen6 b address ∨ b = a)

private theorem MayAsk6.looked_up (ask : MayAsk6 a address) (distinct : CacheNodup a) (ready : LinkReady a)
    (notices : 0 < a.upward_notices.val) (run : discovery.Link.resolve6_now lm.mem a a.now address = ok b) :
    Asked6 a b address := by
  have stays waits : Asked6 a a address := .inr ⟨⟨distinct, ready, waits⟩, .inr rfl⟩
  have lacks {len claim} (allowed : Resolve6Allowed lm.mem a address len)
      (claimed : discovery.Link.claim_of lm.mem a address .Multicast = ok claim)
      (victim : nd.Nd.victim lm.mem a.nd claim = ok a.nd.cache.to_slice.len) : Asked6 a a address := by
    obtain ⟨_, source, some_⟩ := allowed.source
    obtain rfl := Library.ok_inj ((assigned_source_eq a.nd ask.width).symm.trans source)
    exact stays fun _ => .inr (.inr (.inr (ask.full (decide_eq_false some_)
      (absent_of_place ask.specified (wanted_absent allowed.wanted)) claimed victim)))
  cases (resolve6_now_effect lm.mem _ _ _ _).mp run with
  | stays why =>
    cases why with
    | unaskable group no =>
      rcases no with zero | one | many
      · exact absurd zero ask.specified
      · exact absurd one ask.notLoopback
      · exact absurd (Library.ok_inj ((many ▸ group).symm.trans ask.unicast)) (by decide)
    | held _ place size found =>
      obtain ⟨i, post⟩ := place_spec a.nd address
      obtain rfl := Library.ok_inj (place.symm.trans post.run)
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans size)
      obtain ⟨-, row, read, named⟩ := post.found (by simpa using found)
      have member := List.mem_of_getElem? read
      exact stays fun _ => .inr (.inl ⟨ask.specified, row, member, ask.unknown row member named, named⟩)
    | owed _ _ _ _ _ _ owes => exact .inl (LinkLayerOwesFailure.owes_failure_waits owes)
    | noSource _ none_ =>
      have none_ := Library.ok_inj ((assigned_source_eq a.nd ask.width).symm.trans none_)
      exact stays fun _ => .inr (.inr (.inl (ask.unasked (decide_eq_true none_))))
    | noCredit _ _ _ denied => exact .inl (denied_resolution_has_upward_work ready.owed_up_len ready.enough_places
        (.inr notices) denied)
    | full allowed claim full =>
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans allowed.wanted.size)
      exact lacks allowed claim full
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full _ claim full => exact lacks allowed claim full
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp =>
      cases (give_up_place_effect lm.mem _ _ _ _).mp giveUp with
      | resolving _ _ capacity queue =>
        obtain rfl := Library.ok_inj ((up_capacity_spec _).symm.trans capacity)
        cases (queue_up_effect lm.mem _ _ _ _ _).mp queue with
        | full full => exact .inl (ready.enough_places.notice.trans_le (by simpa using full))
    | fresh _ _ _ _ new =>
      have opened := WaitsAt.opened (t := a.now) rfl distinct ready ask.specified (absent_of_place ask.specified absent) rfl new
      exact .inr ⟨opened.1.until, .inl opened.2⟩

/-- **What `a` answers `Later` for, a link settled since may look up.** -/
private theorem LinkSettled.may_ask6 (kept : LinkSettled now a b) (eth : EthernetAt a)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize} (to_ : request.next_hop = .V6 hop)
    (later : lm.layer.header a request = ok (.Later, headed)) :
    a.medium = .Ethernet ∧ Link.ipv6_disabled lm.mem a = ok false ∧ MayAsk6 b (core.num.U128.from_be_bytes hop) := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have single := later_no_group to_ later
  have unresolved := kept.learns.unresolved (later_unresolved eth to_ later)
  have ready := kept.ready
  have cache := kept.cache
  have tested : Tested b b.now.val := by simpa only [callClock, Nat.max_eq_right kept.reached] using kept.tests.tested
  cases (header_effect lm.mem a request _).mp (header_answer_of_ok lm.mem a headed request _ later) with
  | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
  | v6 enabled _ ethernet hop6 send =>
    obtain rfl := fictionet_core.addresses.Address.V6.inj (to_.symm.trans hop6)
    cases send with
    | waiting usable unknown warm =>
      obtain ⟨specified, notLoopback⟩ := not_or.mp usable
      refine ⟨ethernet, ipv6_disabled_false lm.mem a (by rw [min_link_mtu_eq] at enabled; scalar_tac), specified, notLoopback, ?_,
        ready.own_len, fun source => ⟨source, tested, fun _ _ _ _ _ => Nat.lt_add_of_pos_right ready.retrans⟩,
        fun row member named => ⟨by_contra fun known => unresolved.2 ⟨specified, row, member, named, known⟩, ?_⟩,
        fun source absent claim claimed victim => ?_⟩
      · rw [(is_multicast_spec _).1, (is_multicast_spec _).2]
        exact congrArg ok (Bool.eq_false_iff.mpr (mt (isMulticast_from_be_bytes _).mp single))
      · refine Bool.eq_false_iff.mpr fun failed => ?_
        obtain ⟨-, lasts, there⟩ := cache.failed row member (named ▸ specified) failed
        obtain ⟨_, run, cools⟩ := resolution_failed6_lookup inv hop specified
        obtain rfl := Library.ok_inj (warm.symm.trans run)
        exact Bool.false_ne_true (cools.mpr ⟨row, there, named, failed, kept.host.clock ▸ lasts⟩)
      · obtain ⟨_, post⟩ := victim_spec b.nd claim
        obtain rfl := Library.ok_inj (post.run.symm.trans victim)
        have full := post.full (by simp)
        cases (claim_of_effect lm.mem _ _ _ _).mp claimed with
        | peer _ idle => cases idle
        | router => exact absurd (victim_router_has_place cache.rows.distinct ready.enough_places.neighbour6 post) (by simp)
        | send unlisted =>
          rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at unlisted
          refine ⟨fun row member => ?_, unlisted, cache.lives, Nat.lt_add_of_pos_right ready.retrans, ready.own_len, source,
            kept.host.used inv.own_used⟩
          obtain ⟨some_, held⟩ := full row member
          rw [is_router_spec, ok.injEq, decide_eq_true_eq] at held
          have live : row.failed = false := held.elim (·.2) fun shut => Bool.eq_false_iff.mpr fun failed => by
            simp [mayTake, placeRankValue, failed] at shut
          have unspent {most : U8} (last : ranOut b.nd b.now row = true → row.sent < most) :
              ranOut b.nd b.now row = false ∨ row.sent < most :=
            (Bool.eq_false_or_eq_true _).symm.imp_right last
          refine ⟨some_, absent row member, live, held.symm.imp (fun shut => ?_) (·.1),
            fun looks => unspent fun out => by_contra fun last => cache.asks row member ⟨some_, ⟨looks, live⟩, out, last⟩,
            fun probe => unspent (cache.rows.probes row member some_ probe)⟩
          cases reach : row.entry.reach <;> cases wants : row.want_ns <;>
            simp [mayTake, placeRankValue, live, reach, wants] at shut ⊢

/-- With nothing owed to IP, what waits waits until Link's timer. -/
private theorem WaitsUntil6.until_timer (waits : WaitsUntil6 a address a.now) (eth : EthernetAt a) (upTo : a.now.val ≤ t.val)
    (early : t.val < a.due.val) : WaitsUntil6 a address t := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  refine ⟨waits.distinct, waits.ready, fun _ => (waits.waits le_rfl).imp_right (.imp_right (.imp
    (fun none_ => ⟨none_.source, tested_of_early inv early, fun i inside own read tentative =>
      test_ends_soon inv upTo early inside read tentative⟩) fun none_ => ?_))⟩
  have runs {row} member some_ live := timer_runs (row := row) inv none_.source early member some_ live
  refine { none_ with
    rows := fun row member =>
      have held := none_.rows row member
      have runs := runs member held.specified held.live
      { held with lookup := fun _ => .inl runs, probe := fun _ => .inl runs }
    routers := fun router member => ?_
    soon := ?_ }
  · by_cases some_ : router.address = 0#u128
    · simp [lifetimeOver, some_]
    · have lasts := (inv.routers_fields router member some_).2
      have due := early.trans_le (inv.due_bound.2.2.2 router member some_)
      have := due.trans_le (lasts.le.trans (activeAt_le _))
      simpa [lifetimeOver, some_] using this
  · obtain ⟨row, member, looks⟩ := looked_up_among waits.distinct waits.ready.enough_places.neighbour6 fun row member =>
      ⟨(none_.rows row member).specified, (none_.rows row member).keeps⟩
    have held := none_.rows row member
    have := runs member held.specified held.live
    have := (inv.cache_fields row member held.specified).since_le
    simp only [ranOut, lasts, looks, Option.any_some, decide_eq_false_iff_not] at *
    omega

/-- A link that is settled unless it owes IP a notice answers `Later` for an IPv6 hop and is asked to look it up. Its timers
run first if they are due. -/
private theorem LinkCalled.asked6 {defers : Prop} (called : LinkCalled .DEFAULT defers a) (eth : EthernetAt a)
    (settled : a.owed_up_len.val = 0 → LinkSettled a.now a a)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header a request = ok (.Later, headed))
    (ran : lm.layer.want a a.now request = ok asked) :
    ∃ timed, timed.now = a.now ∧ (a.now.val < a.due.val → timed = a) ∧ Asked6 timed asked (core.num.U128.from_be_bytes hop) := by
  rcases Nat.eq_zero_or_pos a.owed_up_len.val with none_ | owed
  swap
  · exact ⟨a, rfl, fun _ => rfl, .inl (want_preserves noticeKeeper owed ran)⟩
  have settled := settled none_
  obtain ⟨ethernet, enabled, ask⟩ := settled.may_ask6 eth to_ later
  rw [want_v6_eq ethernet to_, show advancedNow a.now a.now = a.now from
    UScalar.eq_of_val_eq (by rw [advancedNow_val]; omega)] at ran
  rcases resolve6_run ran with ⟨-, off | zero | one | many⟩ | ⟨timed, timers, look⟩
  · exact absurd (Library.ok_inj (off.symm.trans enabled)) (by decide)
  · exact absurd zero ask.specified
  · exact absurd one ask.notLoopback
  · exact absurd (Library.ok_inj (many.symm.trans ask.unicast)) (by decide)
  · have kept : LinkSettled a.now a timed := by
      split at timers
      · exact LinkSettled.keeper.step settled.reached settled (.quiet (.timers timers))
      · exact Library.ok_inj timers ▸ settled
    have clock := kept.host.clock
    have places : timed.upward_notices = a.upward_notices := congrArg (·.2.2.1) kept.host.held
    refine ⟨timed, clock, fun early => ?_, (kept.may_ask6 eth to_ later).2.2.looked_up kept.cache.rows.distinct kept.ready
      (places ▸ called.notices) (clock ▸ look)⟩
    rw [ite_eq_right (show ¬ a.now ≥ a.due from Nat.not_le.mpr early)] at timers
    exact (Library.ok_inj timers).symm

/-- Where Link is settled at its clock, it answered `Later` for an IPv6 hop and was asked to look it up. -/
theorem LinkCalled.still_asks6 {defers : Prop} (called : LinkCalled .DEFAULT defers link) (eth : EthernetAt headed)
    (settled : LinkSettled link.now link link)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header link request = ok (.Later, headed))
    (ran : lm.layer.want headed link.now request = ok asked) :
    StillAsks6 asked (core.num.U128.from_be_bytes hop) link.now := by
  have settled := (settled.header later).here fun _ => eth
  have clock : headed.now = link.now := by rw [header_frame lm.mem later]
  rw [← clock] at settled ran ⊢
  obtain ⟨_, clock, -, asked⟩ := (called.header later).asked6 eth (fun _ => settled) to_ (called.later_again later) ran
  exact asked.imp_right fun waits => clock ▸ waits.1

/-- Link had nothing to do, answered `Later` for an IPv6 hop, looked the hop up and prepared its next frame. Up to the time
Link named, the lookup waits. Where Link named none, it owes IP a notice, or the lookup waits however long; and it waits
until Link's wake. -/
theorem LinkCalled.asked_waits6 {defers : Prop} (called : LinkCalled .DEFAULT defers link) (never : link.deferred = .Never)
    (idle : Idle link) {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : lm.layer.header link request = ok (.Later, headed))
    {first : fictionet_core.layer.Retry} {waiting next : lm.State}
    (wanted : lm.layer.want_retry headed link.now request = ok (some first, waiting)) {o}
    (again : lm.layer.prepare waiting link.now = ok (o, next)) (eth : EthernetAt headed) :
    (∀ w, first = .At w → ∀ t : U64, t.val < w.val → WaitsUntil6 next (core.num.U128.from_be_bytes hop) t) ∧
      (first = .OnLowerProgress →
        (0 < next.owed_up_len.val ∨ ∀ t : U64, t.val < U64.max → WaitsUntil6 next (core.num.U128.from_be_bytes hop) t) ∧
          ∀ w, lm.layer.wake next = ok w → ∀ t : U64, t.val < w.val → WaitsUntil6 next (core.num.U128.from_be_bytes hop) t) := by
  have want := want_of_want_retry lm.mem wanted
  have kept := LookupsKept.prepare again
  have marked : waiting.deferred = .Never :=
    (LinkMarkKept.want_retry_mark lm.mem wanted).trans ((LinkMarkKept.header_mark lm.mem later).trans never)
  have free : waiting.deferred ≠ .At waiting.now := by simp [marked]
  have markedNext : next.deferred = .Never := (LinkMarkKept.prepare_mark lm.mem again).trans marked
  have wakes := wake_plain lm.mem waiting (Bool.eq_false_iff.mpr (mt deferredAt_true.mp free))
  obtain rfl : retryAt waiting.now (plainWake waiting) = first :=
    Option.some.inj (Library.ok_pair_inj ((want_retry_of_want lm.mem want wakes).symm.trans wanted)).1
  have frame := header_frame lm.mem later
  have due : headed.due = link.due := by rw [frame]
  have clock : headed.now = link.now := by rw [frame]
  have idle' : Idle headed := by rw [frame]; exact ⟨idle.frames, idle.timers⟩
  have calledHeaded := called.header later
  rw [← clock] at want
  obtain ⟨_, clockTimed, early', asked⟩ := calledHeaded.asked6 eth (fun none_ =>
    .of_start eth calledHeaded.ready.1 (by rw [calledHeaded.notices_val]; decide) (Nat.min_le_left _ _) idle' none_) to_
    (called.later_again later) want
  have asked : 0 < waiting.owed_up_len.val ∨ WaitsUntil6 waiting (core.num.U128.from_be_bytes hop) headed.now ∧
      (RowOpen6 waiting (core.num.U128.from_be_bytes hop) ∨ waiting = headed) := by
    refine or_iff_not_imp_left.mpr fun told => ?_
    have none_ : headed.owed_up_len.val = 0 := by
      by_contra owed
      exact told (want_preserves noticeKeeper (Nat.pos_of_ne_zero owed) want)
    obtain rfl := early' (idle'.timers none_).2
    exact asked.resolve_left told
  have still (same : waiting = headed) (told : waiting.owed_up_len.val = 0) {t : U64} (early : t.val < headed.due.val) :
      WaitsUntil6 waiting (core.num.U128.from_be_bytes hop) t := by
    have now_ := (asked.resolve_left (by omega)).1
    subst same
    rcases Nat.lt_or_ge t.val waiting.now.val with past | upTo
    · exact ⟨now_.distinct, now_.ready, fun le => by omega⟩
    · exact now_.until_timer eth upTo early
  have open_ (row : RowOpen6 waiting (core.num.U128.from_be_bytes hop)) (told : waiting.owed_up_len.val = 0) (t : U64) :
      WaitsUntil6 waiting (core.num.U128.from_be_bytes hop) t :=
    have now_ := (asked.resolve_left (by omega)).1
    ⟨now_.distinct, now_.ready, fun _ => .inr (.inl row)⟩
  refine ⟨fun w is t soon => ?_, fun is => ?_⟩
  · obtain rfl : plainWake waiting = w := by
      unfold retryAt at is
      split at is <;> cases is
      rfl
    obtain ⟨-, told, -, early⟩ := link_quiet free wakes soon
    exact kept.waits6 ((asked.resolve_left (by omega)).2.elim (open_ · told t) fun same => still same told (same ▸ early))
  · suffices rests : 0 < next.owed_up_len.val ∨
        ∀ t : U64, t.val < U64.max → WaitsUntil6 next (core.num.U128.from_be_bytes hop) t from
      ⟨rests, fun w wakes t soon => rests.resolve_left (by have := (link_quiet (by simp [markedNext]) wakes soon).2.1; omega) t
        (by clear * - soon; scalar_tac)⟩
    rcases Nat.eq_zero_or_pos waiting.owed_up_len.val with told | owed
    · refine .inr fun t small => kept.waits6 ((asked.resolve_left (by omega)).2.elim (open_ · told t) fun same =>
        still same told ?_)
      subst same
      have wake := plainWake_val idle'.frames told
      have := idle'.timers told
      unfold retryAt at is
      split at is
      · cases is
      · omega
    · exact .inl (kept.notices owed)

end LinkLayerTop
