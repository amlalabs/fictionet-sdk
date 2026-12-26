import LinkLayer.Effect.Discovery.Emit
import LinkLayer.Effect.Discovery.Sending6
import LinkLayer.Effect.Discovery.TimersWalk
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Step.Driven.Notices.Lookup
import LinkLayer.Step.Driven.Notices.Neighbour
import LinkLayer.Top.LookupOwed

/-! # A lookup of an IPv6 next hop whose end IP hears of

`LookupOwed6 link address`: the entry of `address` is looked up, or no address of the host is assigned to ask from, or
Link owes IP a notice. The timers and the sends keep it (`lookupOwed6Keeper`): a lookup ends, and an address is
assigned, only with a notice queued. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkDriven LinkEffect LinkLayerArp LinkLayerNdCore LinkLayerResCap LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {a b : ArrayLink} {address : U128} {now : U64} {slot : Nat} {old row : nd.Neighbour6}

/-- The entry of `address` is looked up. -/
def RowOpen6 (link : ArrayLink) (address : U128) : Prop :=
  address ≠ 0#u128 ∧ ∃ row ∈ link.nd.cache.val, LooksUp row ∧ row.address = address

/-- No address of the host is assigned. -/
def NoSource6 (link : ArrayLink) : Prop :=
  ∀ i < link.nd.own_len.val, ∀ own, link.nd.own.val[i]? = some own → own.state ≠ .Assigned

/-- An address has one entry, Link has a place for a notice, and the lookup of `address` goes on, or waits for an address
to ask from, or Link owes IP a notice. -/
structure LookupOwed6 (link : ArrayLink) (address : U128) : Prop where
  distinct : CacheNodup link
  places : 0 < link.upward_notices.val
  owed : 0 < link.owed_up_len.val ∨ RowOpen6 link address ∨ NoSource6 link

namespace LookupOwed6

/-- A step that leaves the IPv6 state, and takes no notice. -/
theorem same (owes : LookupOwed6 a address) (nd : b.nd = a.nd) (places : b.upward_notices = a.upward_notices)
    (notices : a.owed_up_len.val ≤ b.owed_up_len.val) : LookupOwed6 b address where
  distinct := by unfold CacheNodup; rw [nd]; exact owes.distinct
  places := places ▸ owes.places
  owed := by unfold RowOpen6 NoSource6; rw [nd]; exact owes.owed.imp_left (·.trans_le notices)

/-- A step that leaves the entries and the host's addresses, and takes no notice. -/
theorem unread {changed : List LinkRecord.Part} (owes : LookupOwed6 a address) (kept : LinkRecord.Keeps changed a b)
    (notices : a.owed_up_len.val ≤ b.owed_up_len.val)
    (apart : ∀ part ∈ [LinkRecord.Part.ndCache, .ndOwn, .ndOwnLen, .upwardNotices], part ∉ changed := by decide) :
    LookupOwed6 b address where
  distinct := by unfold CacheNodup; rw [kept.nd_cache (apart _ (by decide))]; exact owes.distinct
  places := by rw [kept.upward_notices (apart _ (by decide))]; exact owes.places
  owed := by
    unfold RowOpen6 NoSource6
    rw [kept.nd_cache (apart _ (by decide)), kept.nd_own (apart _ (by decide)), kept.nd_own_len (apart _ (by decide))]
    exact owes.owed.imp_left (·.trans_le notices)

/-- One address of the host written that is assigned only if it was. -/
theorem own_written {i : Nat} {own new : nd.Own} (owes : LookupOwed6 a address) (kept : LinkRecord.Keeps [.ndOwn, .due] a b)
    (read : a.nd.own.val[i]? = some own) (write : b.nd.own.val = a.nd.own.val.set i new) (state : new.state = own.state) :
    LookupOwed6 b address where
  distinct := by unfold CacheNodup; rw [kept.nd_cache]; exact owes.distinct
  places := kept.upward_notices ▸ owes.places
  owed := by
    unfold RowOpen6 NoSource6
    rw [kept.owed_up_len, kept.nd_cache, kept.nd_own_len, write]
    refine owes.owed.imp_right (.imp_right fun none_ j inside other there => ?_)
    by_cases this : i = j
    · subst this
      rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1, Option.some.injEq] at there
      rw [← there, state]
      exact none_ _ inside _ read
    · exact none_ _ inside _ ((List.getElem?_set_ne this).symm.trans there)

/-- One entry written: one that is looked up still is, for its address, or its notice is queued. -/
theorem written (owes : LookupOwed6 a address) (w : RowWritten a b slot old row) (distinct : CacheNodup b)
    (goes_on : old.address ≠ 0#u128 → LooksUp old →
      0 < a.owed_up_len.val ∨ LooksUp row ∧ row.address = old.address) : LookupOwed6 b address := by
  refine ⟨distinct, w.kept.upward_notices ▸ owes.places, ?_⟩
  unfold NoSource6
  rw [w.kept.owed_up_len, w.kept.nd_own, w.kept.nd_own_len]
  rcases owes.owed with owed | ⟨some_, other, member, looks, named⟩ | none_
  · exact .inl owed
  · obtain ⟨j, inside, at_⟩ := List.getElem_of_mem member
    have there : a.nd.cache.val[j]? = some other := List.getElem?_eq_some_iff.mpr ⟨inside, at_⟩
    by_cases this : slot = j
    · subst this
      obtain rfl := Option.some.inj (there.symm.trans w.read)
      exact (goes_on (named ▸ some_) looks).imp_right fun ⟨looks, same⟩ =>
        .inl ⟨some_, row, w.write ▸ List.mem_set inside row, looks, same.trans named⟩
    · exact .inr (.inl ⟨some_, other, List.mem_of_getElem? (w.write ▸ (List.getElem?_set_ne this).trans there), looks, named⟩)
  · exact .inr (.inr none_)

/-- A step of the state machine for an entry that no message came for. -/
theorem row_step (owes : LookupOwed6 a address) (read : a.nd.cache.val[slot]? = some row) (held : row.address ≠ 0#u128)
    (step : RowStep a now slot row b) : LookupOwed6 b address := by
  cases step with
  | same is => exact is ▸ owes
  | fails _ _ run =>
    rcases fail_resolution6_steps owes.distinct (by simpa using (List.getElem?_eq_some_iff.mp read).1) read rfl held run with
      rfl | ⟨s1, s2, mid, deadline, queue, drop, marked, write, pass⟩
    · exact owes
    have cache : s2.nd.cache = a.nd.cache := by
      rw [(drop_owed_na_to_keeps_parts Mem drop).nd, (queue_up_keeps_parts Mem queue).nd]
    refine ⟨cacheNodup_set_same_addr (rep := failedRow row deadline) owes.distinct read ?_ rfl, ?_, .inl ?_⟩
    · rw [(pass_router_keeps_parts Mem pass).nd_cache, write, cache]
    · have kept := (((queue_up_keeps_parts Mem queue).trans (drop_owed_na_to_keeps_parts Mem drop)).trans marked).trans
        (pass_router_keeps_parts Mem pass)
      exact kept.upward_notices ▸ owes.places
    · have first := (drop_owed_na_to_step_kept drop).notices
      have last := (pass_router_step_kept pass).notices
      rw [marked.owed_up_len] at last
      cases (queue_up_effect Mem _ _ _ _ _).mp queue with
      | queued _ _ _ _ _ _ count => simp only at first; omega
  | forgets w idle _ => exact owes.written w (cacheNodup_set_zero owes.distinct w.write) fun _ looks => absurd looks idle
  | restarts w named live _ known =>
    exact owes.written w (cacheNodup_set_same_addr owes.distinct w.read w.write named)
      fun _ looks => .inr ⟨⟨known.mp looks.1, live⟩, named⟩

theorem neighbour_timer (owes : LookupOwed6 a address) (read : a.nd.cache.val[slot]? = some row)
    (held : row.address ≠ 0#u128)
    (run : discovery.Link.neighbour_timer Mem a now row = ok b) : LookupOwed6 b address := by
  rcases neighbour_timer_quiet run with rfl | ⟨_, _, quiet, run⟩
  · exact owes
  · exact owes.row_step read held (apply6_held owes.distinct read held quiet run)

/-- A lookup that no address can ask for ends with its notice. -/
theorem unsendable {place : Usize} (owes : LookupOwed6 a address)
    (run : discovery.Link.unsendable6 Mem a now place = ok b) : LookupOwed6 b address := by
  obtain ⟨row, read, run⟩ := unsendable6_run run
  cases run with
  | stays | full => exact owes
  | ends _ giveUp forget =>
    obtain ⟨-, same, -, -, -, count⟩ := give_up_place_fields giveUp
    obtain ⟨_, read', emptied, kept⟩ := forget6_fields forget
    obtain rfl := Option.some.inj ((same ▸ read').symm.trans read)
    have told := owes.unread (give_up_told giveUp).1 ((Nat.le_add_right _ _).trans_eq (count rfl).symm)
    exact told.written ⟨read', emptied, kept.mono⟩ (cacheNodup_set_zero told.distinct emptied)
      fun _ looks => .inl (by rw [count rfl, looks.1, looks.2]; exact Nat.succ_pos _)

theorem timers (owes : LookupOwed6 a address) (run : discovery.Link.timers Mem a now = ok b) : LookupOwed6 b address := by
  have walk := timers_walk run
  clear run
  induction walk with
  | refl => exact owes
  | @tail timed next _ step before =>
    cases step with
    | dad _ read _ run =>
      cases (dad_timer_effect read).mp run with
      | waits => exact before
      | ends _ owe =>
        have queue := (owe_up_run Mem).mp owe
        have kept : LinkRecord.Keeps _ timed next := .trans (cs₁ := [.ndOwn, .ndGeneration, .due]) (by frame_same)
          (queue_up_keeps_parts Mem queue)
        refine ⟨by unfold CacheNodup; rw [kept.nd_cache]; exact before.distinct, kept.upward_notices ▸ before.places, .inl ?_⟩
        have places := before.places
        cases (queue_up_effect Mem _ _ _ _ _).mp queue with
        | full full => exact places.trans_le full
        | queued _ _ _ _ _ _ count => simp only; omega
    | neighbour read held timer run =>
      rcases timer with rfl | timer
      · exact before.unsendable run
      · exact (before.neighbour_timer read held timer).unsendable run
    | router _ _ _ _ drop run =>
      have kept : LinkRecord.Keeps _ timed next := .trans (cs₁ := [.ndRouters, .ndDests])
        (by frame_same [drop_router_frame Mem drop]) (routers_changed_keeps_parts Mem run)
      exact before.unread kept (routers_changed_step_kept run).notices
    | due => exact before.unread (changed := [.due]) (by frame_same) (Nat.le_refl _)

theorem due_timers (owes : LookupOwed6 a address)
    (run : (if now ≥ a.due then discovery.Link.timers Mem a now else ok a) = ok b) : LookupOwed6 b address := by
  split at run
  · exact owes.timers run
  · exact Library.ok_inj run ▸ owes

/-- The entry whose place a new lookup takes: a notice is queued if it was looked up. -/
private theorem evicted {s2 : ArrayLink} {before : nd.Neighbour6} (step : Apply6Evict Mem a true before s2) :
    LinkRecord.Keeps [.owedUp, .owedUpLen, .ndNsUnheld] a s2 ∧ a.owed_up_len.val ≤ s2.owed_up_len.val ∧
      (before.address ≠ 0#u128 → LooksUp before → 0 < s2.owed_up_len.val) := by
  cases step with
  | keep spare => exact ⟨.refl _ _, Nat.le_refl _, fun lives => absurd ⟨rfl, lives⟩ spare⟩
  | note _ _ giveUp note =>
    obtain ⟨-, -, -, -, -, count⟩ := give_up_place_fields giveUp
    have spaced := (note_ns_evicted_kept note).1
    rw [spaced.owed_up_len, count rfl]
    exact ⟨(give_up_told giveUp).1.trans spaced, Nat.le_add_right _ _, fun _ looks => by rw [looks.1, looks.2]; exact Nat.succ_pos _⟩

variable {s2 resolved : ArrayLink} {other : U128} {en : nd.Entry} {actions : nd.Actions} {place : Usize}
  {sl : Slice nd.Neighbour6} {before : nd.Neighbour6} {same : Bool} {since deadline token : U64} {sent : U8} {spaced : When}

/-- A new lookup goes on. -/
theorem opened (distinct : CacheNodup a) (places : 0 < a.upward_notices.val) (some_ : other ≠ 0#u128)
    (absent : ∀ row ∈ a.nd.cache.val, row.address ≠ other) (looks : en.reach = .Incomplete)
    (step : Apply6Place Mem a now other en actions .No true place sl before s2 same since deadline sent token
      spaced resolved b) : LookupOwed6 b other := by
  obtain ⟨kept, -⟩ := evicted step.evict
  obtain ⟨new, w, named, entry, live, -⟩ := placed step kept.nd_cache (by simp [apply6Restamp, apply6Moved])
  refine ⟨cacheNodup_set_fresh (s := s2) (by unfold CacheNodup; rw [kept.nd_cache]; exact distinct) w.write fun _ _ _ row read =>
      named ▸ absent row (kept.nd_cache ▸ List.mem_of_getElem? read), ?_,
    .inr (.inl ⟨some_, new, w.write ▸ List.mem_set (List.getElem?_eq_some_iff.mp w.read).1 new, ⟨entry ▸ looks, live⟩, named⟩)⟩
  rw [w.kept.upward_notices, kept.upward_notices]
  exact places

/-- A new lookup that takes the place of another leaves the notice of that one. -/
theorem fresh (owes : LookupOwed6 a address) (absent : ∀ row ∈ a.nd.cache.val, row.address ≠ other)
    (step : Apply6Place Mem a now other en actions .No true place sl before s2 same since deadline sent token
      spaced resolved b) : LookupOwed6 b address := by
  obtain ⟨kept, longer, told⟩ := evicted step.evict
  obtain ⟨new, w, named, -⟩ := placed step kept.nd_cache (by simp [apply6Restamp, apply6Moved])
  have after := owes.unread kept longer
  exact after.written w (cacheNodup_set_fresh after.distinct w.write fun _ _ _ row read =>
    named ▸ absent row (kept.nd_cache ▸ List.mem_of_getElem? read)) fun lives looks => .inl (told lives looks)

theorem resolve6 {other : U128} (owes : LookupOwed6 a address)
    (run : discovery.Link.resolve6 Mem a now other = ok b) : LookupOwed6 b address := by
  rcases resolve6_steps run with rfl | ⟨timed, timers, look⟩
  · exact owes
  have owes := owes.due_timers timers
  cases (resolve6_now_effect Mem _ _ _ _).mp look with
  | stays => exact owes
  | asks allowed _ _ _ _ run =>
    have absent := wanted_absent allowed.wanted
    cases lookup_steps absent run with
    | full | exhaustedFresh => exact owes
    | exhaustedUpdate found | update found => exact absurd rfl found
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact (give_up_place_fields giveUp).2.2.2.2.1 rfl ▸ owes
    | fresh _ _ _ _ new => exact owes.fresh (absent_of_place allowed.wanted.specified absent) new

theorem sending6 {hop destination : U128} (owes : LookupOwed6 a address)
    (run : discovery.Link.sending6 Mem a now hop destination = ok b) : LookupOwed6 b address := by
  obtain ⟨s1, dest, steps⟩ := sending6_steps run
  have owes : LookupOwed6 s1 address := by
    cases dest with
    | remembered set =>
      exact owes.unread (changed := [.ndDests, .ndDestNext]) (by frame_same [set_dest_frame Mem set]) (Nat.le_refl _)
    | passed => exact owes
  cases steps with
  | unheld => exact owes
  | @held at_ row used s2 _ place read timer reread use =>
    obtain ⟨i, post⟩ := place_spec s1.nd hop
    obtain rfl := Library.ok_inj (place.symm.trans post.run)
    obtain ⟨live, row', read', here⟩ := post.found (by simpa using (List.getElem?_eq_some_iff.mp read).1)
    obtain rfl := Option.some.inj (read'.symm.trans read)
    subst here
    obtain ⟨owes, named⟩ : LookupOwed6 s2 address ∧ (used.entry.reach = .Stale → used.address = row'.address) := by
      cases timer with
      | passed => exact ⟨owes, fun _ => by rw [Option.some.inj (reread.symm.trans read)]⟩
      | reachable reachable _ run =>
        refine ⟨owes.neighbour_timer read live run, fun stale => ?_⟩
        rcases neighbour_timer_quiet run with rfl | ⟨_, _, quiet, run⟩
        · rw [Option.some.inj (reread.symm.trans read)]
        · cases apply6_held owes.distinct read live quiet run with
          | same is =>
            subst is
            rw [Option.some.inj (reread.symm.trans read)]
          | fails looks => exact absurd looks.1 (by simp [reachable])
          | forgets w =>
            rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at reread
            rw [← Option.some.inj reread, no_neighbour6_eq] at stale
            cases stale
          | restarts w named =>
            rw [w.write, List.getElem?_set_self (List.getElem?_eq_some_iff.mp read).1] at reread
            rw [← Option.some.inj reread, named]
    cases use with
    | passed => exact owes
    | stale state step run =>
      rw [← named state] at live run
      exact owes.row_step reread live (apply6_held owes.distinct reread live (stale_quiet state step) run)

theorem prune_owed (owes : LookupOwed6 a address) (run : discovery.Link.prune_owed Mem a now = ok b) : LookupOwed6 b address := by
  rw [prune_owed_eq] at run
  obtain ⟨timed, timers, expire⟩ := Library.bind_ok_inv run
  have kept := expire_anycast_owed_keeps_parts Mem expire
  exact (owes.due_timers timers).unread kept kept.owed_up_len.symm.le

theorem write_nd_ready {out out' : Slice U8} {sent : Bool} (owes : LookupOwed6 a address)
    (run : discovery.Link.write_nd_ready Mem a now out = ok (sent, b, out')) : LookupOwed6 b address := by
  cases write_nd_ready_steps run with
  | dad run =>
    obtain ⟨_, _, _, _, _, index, _, rfl⟩ := LinkLayerNdWire.emit_dad_own_update run
    obtain ⟨_, read, write⟩ := slice_index_mut_ok_bounds _ _ _ _ index
    exact owes.own_written (by frame_same) read (write _) rfl
  | ns run =>
    obtain ⟨_, _, _, read, write, kept⟩ := emit_ns_row run
    exact owes.written ⟨read, write, kept.mono⟩ (cacheNodup_set_same_addr owes.distinct read write rfl)
      fun _ looks => .inr ⟨looks, rfl⟩
  | rs run =>
    have kept := emit_rs_keeps_parts run
    exact owes.unread kept kept.owed_up_len.symm.le
  | none => exact owes

theorem quiet_step (owes : LookupOwed6 a address) (step : QuietStep a b) : LookupOwed6 b address := by
  cases step with
  | medium | due => exact owes.unread (changed := [.medium, .due]) (by frame_same) (Nat.le_refl _)
  | timers run => exact owes.timers run
  | prune run => exact owes.prune_owed run
  | sending6 run => exact owes.sending6 run
  | resolve6 run => exact owes.resolve6 run
  | writeNd run => exact owes.write_nd_ready run
  | popOwed run =>
    have kept := pop_owed_keeps_parts Mem run
    exact owes.unread kept kept.owed_up_len.symm.le
  | dadRefused run =>
    obtain ⟨_, _, read, write, kept⟩ := dad_refused_row run
    exact owes.own_written kept read write rfl

theorem fail_due_arp (owes : LookupOwed6 a address) (run : Link.fail_due_arp Mem a now = ok b) : LookupOwed6 b address :=
  fail_due_arp_preserves (P := (LookupOwed6 · address))
    (fun owes queue => owes.unread (queue_up_keeps_parts Mem queue) (by
      cases (queue_up_effect Mem _ _ _ _ _).mp queue with
      | full => exact Nat.le_refl _
      | queued _ _ _ _ _ _ count => simp only; omega))
    (fun owes _ _ _ => owes.unread (changed := [.neighbours]) (by frame_same) (Nat.le_refl _)) owes run

end LookupOwed6

/-- Every step of the sending side keeps the lookup. -/
theorem lookupOwed6Keeper : SendKeeper now (LookupOwed6 · address) where
  advance owes := owes.unread (changed := [.now]) (by frame_same) (Nat.le_refl _)
  medium _ owes := owes.unread (changed := [.medium]) (by frame_same) (Nat.le_refl _)
  dfs owes ran := by
    cases (destination_for_send_effect Mem _ _ _).mp ran with
    | kept => exact owes
    | remembered _ _ remember =>
      cases (remember_neighbour_effect Mem _ _ _).mp remember
      exact owes.unread (changed := [.neighbourHint]) (by frame_same) (Nat.le_refl _)
  step _ owes step := by
    cases step with
    | quiet step => exact owes.quiet_step step
    | resolve4 run => exact owes.unread (resolve4_keeps_parts run) (resolve4_keeps_parts run).owed_up_len.symm.le
    | requestHeader run =>
      cases (request_header_effect Mem _ _ _).mp run with
      | early _ => exact owes
      | scanned _ failed scan =>
        exact (owes.fail_due_arp failed).unread (changed := [.arpDue]) (by rw [scan.frame]; frame_same) (by rw [scan.frame])
    | writeRequest run =>
      obtain ⟨at_, count, -, -, same, other⟩ := write_request_effect Mem run
      by_cases last : at_ = count
      · exact same last ▸ owes
      · exact owes.unread (other last).keeps (other last).keeps.owed_up_len.symm.le
    | failDueArp _ run => exact owes.fail_due_arp run

end LinkLayerTop
