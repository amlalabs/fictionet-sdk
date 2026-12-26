import LinkLayer.Lemmas.Nd.Wire.OwnPlace
import LinkLayer.Step.Driven.Notices.TimerRuns
import LinkLayer.Top.CalledTables
import LinkLayer.Top.StillAsks6
import LinkLayer.Top.WaitsAfterPrepare

/-! # Link looks an IPv6 hop up

Link answers `Later` for an IPv6 hop and is asked to look it up. Then the lookup goes on, or it waits for an address to
ask from, or Link owes IP a notice, or no entry of the Neighbor Cache gives its place to it before Link's timer
(`LinkCalled.still_asks6`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerReady LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b link headed asked : ArrayLink} {address : U128} {t : U64}

/-- An address has one entry. -/
private theorem one_row (distinct : CacheNodup a) {row other : nd.Neighbour6} (member : row ∈ a.nd.cache.val)
    (there : other ∈ a.nd.cache.val) (some_ : row.address ≠ 0#u128) (same : row.address = other.address) : row = other := by
  obtain ⟨i, inside, rfl⟩ := List.getElem_of_mem member
  obtain ⟨j, inside', rfl⟩ := List.getElem_of_mem there
  by_cases is : i = j
  · subst is; rfl
  · exact absurd same (distinct i j (by simpa using inside) (by simpa using inside') is _ _
      (List.getElem?_eq_getElem inside) (List.getElem?_eq_getElem inside') some_ (same ▸ some_))

/-- The Default Router List is shorter than the Neighbor Cache: with no place left, an entry is looked up. -/
private theorem looked_up_among (distinct : CacheNodup a)
    (rows : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 ∧ (row.entry.reach = .Incomplete ∨ Listed a.nd row.address)) :
    ∃ row ∈ a.nd.cache.val, row.entry.reach = .Incomplete := by
  by_contra none_
  have eight : a.nd.cache.val.length = 8 := a.nd.cache.property
  have two : a.nd.routers.val.length = 2 := a.nd.routers.property
  have once : (a.nd.cache.val.map (·.address)).Nodup :=
    List.pairwise_map.mpr (List.pairwise_iff_getElem.mpr fun i j first second lt same =>
      distinct i j (eight ▸ first) (eight ▸ second) lt.ne _ _ (List.getElem?_eq_getElem first)
        (List.getElem?_eq_getElem second) (rows _ (List.getElem_mem _)).1 (rows _ (List.getElem_mem _)).1 same)
  have fits := (once.subperm (l₂ := a.nd.routers.val.map (·.address)) fun x member => by
    obtain ⟨row, there, rfl⟩ := List.mem_map.mp member
    obtain ⟨-, router, listed, same⟩ := (rows row there).2.resolve_left fun looks => none_ ⟨row, there, looks⟩
    exact same ▸ List.mem_map_of_mem listed).length_le
  simp [eight, two] at fits

/-- Link may look `address` up, or looks it up, and does not know it. It finds no place for it only if there is none up to `t`. -/
private structure MayAsk6 (link : ArrayLink) (address : U128) (t : U64) : Prop where
  specified : address ≠ 0#u128
  notLoopback : address ≠ 1#u128
  unicast : nd.is_multicast address = ok false
  width : link.nd.own_len.val ≤ 4
  unasked : noSource link.nd = true → NoSource6 link t
  unknown : ∀ row ∈ link.nd.cache.val, row.address = address → LooksUp row
  full : noSource link.nd = false → (∀ row ∈ link.nd.cache.val, row.address ≠ address) → ∀ {claim},
    discovery.Link.claim_of Mem link address .Multicast = ok claim → nd.Nd.victim Mem link.nd claim = ok 8#usize →
      NoPlace6 link t address

private theorem MayAsk6.looked_up (ask : MayAsk6 a address t) (distinct : CacheNodup a) (ready : LinkReady a)
    (run : discovery.Link.resolve6_now Mem a a.now address = ok b) : StillAsks6 b address t := by
  have lacks {len claim} (allowed : Resolve6Allowed Mem a address len)
      (claimed : discovery.Link.claim_of Mem a address .Multicast = ok claim)
      (victim : nd.Nd.victim Mem a.nd claim = ok 8#usize) : StillAsks6 a address t := by
    obtain ⟨_, source, some_⟩ := allowed.source
    obtain rfl := Library.ok_inj ((assigned_source_eq a.nd ask.width).symm.trans source)
    exact .inr ⟨distinct, ready, fun _ => .inr (.inr (.inr (ask.full (decide_eq_false some_)
      (absent_of_place ask.specified (wanted_absent allowed.wanted)) claimed victim)))⟩
  cases (resolve6_now_effect Mem _ _ _ _).mp run with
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
      exact .inr ⟨distinct, ready, fun _ => .inr (.inl ⟨ask.specified, row, member, ask.unknown row member named, named⟩)⟩
    | owed _ _ _ _ _ _ owes => exact .inl (LinkLayerOwesFailure.owes_failure_waits owes)
    | noSource _ none_ =>
      have none_ := Library.ok_inj ((assigned_source_eq a.nd ask.width).symm.trans none_)
      exact .inr ⟨distinct, ready, fun _ => .inr (.inr (.inl (ask.unasked (decide_eq_true none_))))⟩
    | noCredit _ _ _ denied => exact .inl (denied_resolution_has_upward_work ready.owed_up_len denied)
    | full allowed claim full =>
      obtain rfl := Library.ok_inj ((cache_len_eq _).symm.trans allowed.wanted.size)
      exact lacks allowed claim full
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full _ claim full => exact lacks allowed claim full
    | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ giveUp =>
      cases (give_up_place_effect Mem _ _ _ _).mp giveUp with
      | resolving _ _ capacity queue =>
        obtain rfl := Library.ok_inj ((up_capacity_spec _).symm.trans capacity)
        cases (queue_up_effect Mem _ _ _ _ _).mp queue with
        | full full => exact .inl (Nat.lt_of_lt_of_le (by decide) full)
    | fresh _ _ _ _ new =>
      exact .inr (WaitsAt.opened rfl distinct ready ask.specified (absent_of_place ask.specified absent) rfl new).until

/-- Link answers `Later` for an IPv6 hop before its timer, which is past `t`. -/
private theorem may_ask6 (eth : EthernetAt a) (upTo : a.now.val ≤ t.val) (early : t.val < a.due.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize} (to_ : request.next_hop = .V6 hop)
    (later : linkLayer.header a request = ok (.Later, headed)) :
    a.medium = .Ethernet ∧ Link.ipv6_disabled Mem a = ok false ∧ MayAsk6 a (core.num.U128.from_be_bytes hop) t := by
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  cases (header_effect Mem a request _).mp (header_answer_of_ok Mem a headed request _ later) with
  | v4 _ _ hop4 => rw [to_] at hop4; cases hop4
  | v6 enabled _ ethernet hop6 send =>
    obtain rfl := fictionet_core.addresses.Address.V6.inj (to_.symm.trans hop6)
    have mtu : 1280 ≤ a.device_mtu.val := by rw [min_link_mtu_eq] at enabled; scalar_tac
    cases send with
    | waiting usable unknown warm =>
      obtain ⟨specified, notLoopback⟩ := not_or.mp usable
      obtain ⟨_, dest, group, host⟩ := destination_v6_spec a _ mtu
      obtain rfl := Library.ok_inj (dest.symm.trans unknown)
      have single : ¬ _ = 255#u8 := fun is => by obtain ⟨_, some_, -⟩ := group is; cases some_
      have unresolved := (host single).symm.trans unknown
      refine ⟨ethernet, ipv6_disabled_false Mem a mtu, specified, notLoopback, ?_, inv.own_len_le,
        fun source => ⟨source, tested_of_early inv early, fun i inside own read tentative =>
          test_ends_soon inv upTo early inside read tentative⟩,
        fun row member named => ?_, fun source absent claim claimed victim => ?_⟩
      · rw [(is_multicast_spec _).1, (is_multicast_spec _).2]
        exact congrArg ok (Bool.eq_false_iff.mpr (mt (isMulticast_from_be_bytes _).mp single))
      · have some_ : row.address ≠ 0#u128 := named ▸ specified
        have live : row.failed = false := Bool.eq_false_iff.mpr fun failed => by
          obtain ⟨_, run, cools⟩ := resolution_failed6_lookup inv hop specified
          obtain rfl := Library.ok_inj (warm.symm.trans run)
          exact Bool.false_ne_true (cools.mpr ⟨row, member, named, failed, (upTo.trans_lt early).trans_le (inv.due_bound.2.2.1 row member some_).1⟩)
        obtain ⟨_, run, value⟩ := resolved_spec a.nd (core.num.U128.from_be_bytes hop)
        obtain rfl := Library.ok_inj (unresolved.symm.trans run)
        cases first : a.nd.cache.val.find? (fun nb => nb.address != 0#u128 &&
            decide (ip6Of nb.address = ip6Of (core.num.U128.from_be_bytes hop))) with
        | none => exact absurd (List.find?_eq_none.mp first row member) (by simp [named, specified])
        | some other =>
          have found := List.find?_some first
          simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at found
          obtain rfl := one_row inv.cache_nodup member (List.mem_of_find?_eq_some first) some_ (named.trans (ip6Of_inj found.2).symm)
          rw [first] at value
          by_contra known
          simp [live, show row.entry.reach ≠ .Incomplete from fun looks => known ⟨looks, live⟩] at value
      · obtain ⟨_, post⟩ := victim_spec a.nd claim
        obtain rfl := Library.ok_inj (post.run.symm.trans victim)
        have full := post.full rfl
        cases (claim_of_effect Mem _ _ _ _).mp claimed with
        | peer _ idle => cases idle
        | router =>
          obtain ⟨_, other⟩ := victim_spec _ .Router
          have inside := victim_router_has_place inv other
          obtain ⟨row, read, free⟩ := other.found inside
          obtain ⟨some_, kept⟩ := full row (List.mem_of_getElem? read)
          obtain ⟨listed, live⟩ := kept.resolve_right (by simp [mayTake])
          have unlisted := (free.resolve_left some_).1.resolve_right (by simp [live])
          rw [is_router_spec] at listed unlisted
          exact absurd (listed.symm.trans unlisted) (by simp)
        | send unlisted =>
          rw [is_router_spec, ok.injEq, decide_eq_false_iff_not] at unlisted
          have runs {row} member some_ live := timer_runs (row := row) inv source early member some_ live
          have kept : ∀ row ∈ a.nd.cache.val, row.address ≠ 0#u128 ∧ row.failed = false ∧
              (row.entry.reach = .Incomplete ∨ Listed a.nd row.address) := fun row member => by
            obtain ⟨some_, kept⟩ := full row member
            rw [is_router_spec, ok.injEq, decide_eq_true_eq] at kept
            have live : row.failed = false := kept.elim (·.2) fun shut => Bool.eq_false_iff.mpr fun failed => by
              simp [mayTake, placeRankValue, failed] at shut
            refine ⟨some_, live, kept.symm.imp (fun shut => ?_) (·.1)⟩
            cases reach : row.entry.reach <;> cases wants : row.want_ns <;>
              simp [mayTake, placeRankValue, live, reach, wants] at shut ⊢
          refine ⟨fun row member => ?_, unlisted, fun router member => ?_, ?_, inv.own_len_le⟩
          · obtain ⟨some_, live, keeps⟩ := kept row member
            exact ⟨some_, absent row member, live, keeps, fun _ => runs member some_ live⟩
          · by_cases some_ : router.address = 0#u128
            · simp [lifetimeOver, some_]
            · have lasts := (inv.routers_fields router member some_).2
              have due := early.trans_le (inv.due_bound.2.2.2 router member some_)
              have := due.trans_le (lasts.le.trans (activeAt_le _))
              simpa [lifetimeOver, some_] using this
          · obtain ⟨row, member, looks⟩ := looked_up_among inv.cache_nodup fun row member =>
              have ⟨some_, _, keeps⟩ := kept row member
              ⟨some_, keeps⟩
            obtain ⟨some_, live, -⟩ := kept row member
            have := runs member some_ live
            have := (inv.cache_fields row member some_).since_le
            simp only [ranOut, lasts, looks, Option.any_some, decide_eq_false_iff_not] at *
            omega

/-- Link had nothing to do up to `t`, answered `Later` for an IPv6 hop and was asked to look it up. -/
theorem LinkCalled.still_asks6 {defers : Prop} (called : LinkCalled .DEFAULT defers link) (eth : EthernetAt headed)
    (idle : Idle link) (upTo : link.now.val ≤ t.val) (rests : link.owed_up_len.val = 0 → t.val < link.due.val)
    {request : fictionet_interface_packets.Frame U32} {hop : Std.Array U8 16#usize}
    (to_ : request.next_hop = .V6 hop) (later : linkLayer.header link request = ok (.Later, headed))
    (ran : linkLayer.want headed link.now request = ok asked) :
    StillAsks6 asked (core.num.U128.from_be_bytes hop) t := by
  have frame := header_frame Mem later
  have clock : headed.now = link.now := by rw [frame]
  have idle : Idle headed := by rw [frame]; exact ⟨idle.frames, idle.timers⟩
  have rests : headed.owed_up_len.val = 0 → t.val < headed.due.val := by rw [frame]; exact rests
  have again := called.later_again later
  have called := called.header later
  obtain ⟨_, _, _, _, inv⟩ := eth.compared
  have distinct : CacheNodup headed := inv.cache_nodup
  rcases Nat.eq_zero_or_pos headed.owed_up_len.val with none_ | owed
  · have early := (idle.timers none_).2
    obtain ⟨ethernet, enabled, ask⟩ := may_ask6 eth (clock ▸ upTo) (rests none_) to_ again
    rw [want_v6_eq ethernet to_, ← clock, show advancedNow headed.now headed.now = headed.now from
      UScalar.eq_of_val_eq (by rw [advancedNow_val]; omega)] at ran
    rcases resolve6_run ran with ⟨-, off | zero | one | many⟩ | ⟨timed, timers, look⟩
    · exact absurd (Library.ok_inj (off.symm.trans enabled)) (by decide)
    · exact absurd zero ask.specified
    · exact absurd one ask.notLoopback
    · exact absurd (Library.ok_inj (many.symm.trans ask.unicast)) (by decide)
    · split at timers
      · rename_i late
        exact absurd (show headed.due.val ≤ headed.now.val from late) (Nat.not_le.mpr early)
      · obtain rfl := Library.ok_inj timers
        exact ask.looked_up distinct called.ready.1 look
  · exact .inl (want_preserves noticeKeeper owed ran)

#print axioms LinkCalled.still_asks6

end LinkLayerTop
