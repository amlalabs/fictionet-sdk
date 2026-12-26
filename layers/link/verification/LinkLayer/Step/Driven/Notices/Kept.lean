import LinkLayer.Step.Driven.Notices.Row
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Lemmas.Nd.Core.Router

/-! # Steps that leave no more notices than before

`CountKept a b`: the step from `a` to `b` keeps the clock and what the count needs, and `noticesDue` does
not rise. A step that queues a notice pays for it with what the notice was about. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdCore LinkLayerResCap LinkLayerReady

set_option autoImplicit false

namespace LinkDriven

structure CountKept (a b : ArrayLink) : Prop where
  now : CacheCounted a → b.now = a.now
  counted : CacheCounted a → CacheCounted b
  due : CacheCounted a → noticesDue b ≤ noticesDue a

theorem CountKept.refl (a : ArrayLink) : CountKept a a := ⟨fun _ => rfl, id, fun _ => le_refl _⟩

theorem CountKept.trans {a b c : ArrayLink} (first : CountKept a b) (next : CountKept b c) : CountKept a c :=
  ⟨fun counted => (next.now (first.counted counted)).trans (first.now counted), next.counted ∘ first.counted,
    fun counted => (next.due (first.counted counted)).trans (first.due counted)⟩

/-- A step that keeps the cache, the times its entries last, the nonzero own addresses, and the router tried next in bounds. -/
theorem CacheCounted.carry {a b : ArrayLink} (counted : CacheCounted a) (ready : LinkReady b)
    (next : b.nd.router_next.val < 2) (cache : b.nd.cache = a.nd.cache)
    (retrans : b.nd.retrans_ms = a.nd.retrans_ms) (reachable : b.nd.reachable_ms = a.nd.reachable_ms)
    (ownNonzero : ∀ i < b.nd.own_len.val, ∀ o, b.nd.own.val[i]? = some o → o.address ≠ 0#u128) :
    CacheCounted b where
  ready := ready
  next := next
  distinct := by unfold CacheNodup; rw [cache]; exact counted.distinct
  failed := by rw [cache]; exact counted.failed
  ownNonzero := ownNonzero
  retrans := by rw [retrans]; exact counted.retrans
  reachable := by rw [reachable]; exact counted.reachable

/-- A step that writes one place of the cache. -/
theorem CacheCounted.written {a b : ArrayLink} {at' : Nat} {old new : nd.Neighbour6} (counted : CacheCounted a)
    (w : RowWritten a b at' old new) (ready : LinkReady b) (distinct : CacheNodup b)
    (failed : new.address ≠ 0#u128 → new.failed = true → new.entry.reach = .Incomplete) : CacheCounted b where
  ready := ready
  next := by rw [w.kept.nd_router_next]; exact counted.next
  distinct := distinct
  failed row member held lost := by
    rw [w.write] at member
    rcases List.mem_or_eq_of_mem_set member with old | rfl
    · exact counted.failed row old held lost
    · exact failed held lost
  ownNonzero := by rw [w.kept.nd_own, w.kept.nd_own_len]; exact counted.ownNonzero
  retrans := by rw [w.kept.nd_retrans_ms]; exact counted.retrans
  reachable := by rw [w.kept.nd_reachable_ms]; exact counted.reachable

/-- A step that changes nothing the count reads. -/
theorem CountKept.unread {a b : ArrayLink} (kept : LinkRecord.Keeps uncounted a b)
    (ready : LinkReady a → LinkReady b) : CountKept a b where
  now _ := kept.now
  counted counted := counted.carry (ready counted.ready) (by rw [kept.nd_router_next]; exact counted.next)
    kept.nd_cache kept.nd_retrans_ms kept.nd_reachable_ms
    (by rw [kept.nd_own, kept.nd_own_len]; exact counted.ownNonzero)
  due _ := (noticesDue_unread kept).le

/-- What a step that may queue one notice, or change which router IP is told of, leaves. -/
structure Told (a b : ArrayLink) (more : Nat) : Prop where
  kept : LinkRecord.Keeps (.owedUpLen :: .ndRouterTold :: .ndRouterNext :: uncounted) a b
  counted : CacheCounted a → CacheCounted b
  due : CacheCounted a → noticesDue b ≤ noticesDue a + more

theorem queue_up_told {a b : ArrayLink} {item : OwedUp} {limit : Usize} {queued : Bool}
    (run : Link.queue_up Mem a item limit = ok (queued, b)) (bound : limit.val ≤ 32) :
    Told a b (if queued then 1 else 0) := by
  have kept := LinkEffect.queue_up_keeps_parts Mem run
  refine ⟨kept.mono, fun counted => counted.carry ((LinkLayerArp.queue_up_step_kept run fun _ => bound).ready
    counted.ready) (by rw [kept.nd]; exact counted.next) (by rw [kept.nd]) (by rw [kept.nd]) (by rw [kept.nd])
    (by rw [kept.nd]; exact counted.ownNonzero),
    fun _ => ?_⟩
  have told := noticesDue_told (kept.mono (cs₂ := .owedUpLen :: .ndRouterTold :: .ndRouterNext :: uncounted))
  have left : noticesLeft b = noticesLeft a + if queued then 1 else 0 := by
    unfold noticesLeft
    rw [kept.nd]
    cases (LinkEffect.queue_up_effect Mem _ _ _ _ _).mp run with
    | full => simp
    | queued _ _ _ _ _ _ count => simp only [count, ite_true]; omega
  omega

/-- After the Default Router List changed, at most one more notice is due than when IP had been told. -/
theorem routers_changed_told {a b : ArrayLink} {count : U64}
    (run : discovery.Link.routers_changed Mem a count = ok b) (counted : CacheCounted a) :
    CacheCounted b ∧ noticesLeft b ≤ a.owed_up_len.val + 1 := by
  have kept := LinkEffect.routers_changed_keeps_parts Mem run
  refine ⟨counted.carry ((LinkLayerArp.routers_changed_step_kept run).ready counted.ready)
    (by rw [kept.nd_router_next]; exact counted.next) kept.nd_cache kept.nd_retrans_ms kept.nd_reachable_ms
    (by rw [kept.nd_own, kept.nd_own_len]; exact counted.ownNonzero), ?_⟩
  have chosen : selectedRouter b.nd = selectedRouter a.nd := by
    unfold selectedRouter routerResolved
    rw [kept.nd_routers, kept.nd_cache, kept.nd_router_next]
  cases (LinkEffect.routers_changed_effect Mem a count b).mp run with
  | same _ =>
    unfold noticesLeft
    split_ifs <;> simp
  | moved _ _ told =>
    have write := (LinkEffect.owe_parameters_effect Mem _ _).mpr told
    have ready := counted.ready
    by_cases room : a.owed_up_len.val < a.upward_notices.val
    · obtain ⟨out, wrote, longer, said⟩ := owe_parameters_with_room (LinkEffect.newGeneration a count)
        ready.owed_up_start (ready.upward_notices.trans (by decide)) room counted.next
      rw [write, ok.injEq] at wrote
      subst wrote
      unfold noticesLeft
      rw [ite_eq_left (chosen.trans said.symm), longer]
    · cases told with
      | full =>
        unfold noticesLeft
        split_ifs <;> simp
      | told _ queued =>
        cases queued with
        | queued free => exact absurd free room

theorem pass_router_told {a b : ArrayLink} {router : U128}
    (run : discovery.Link.pass_router Mem a router = ok b) :
    Told a b (if Listed a.nd router then 1 else 0) := by
  have kept := LinkEffect.pass_router_keeps_parts Mem run
  have parts := kept.mono (cs₂ := .owedUpLen :: .ndRouterTold :: .ndRouterNext :: uncounted)
  cases (LinkEffect.pass_router_effect Mem a router b).mp run with
  | absent => exact ⟨parts, id, fun _ => Nat.le_add_right _ _⟩
  | @passed size place next _ sized placed some listed after changed =>
    have ran := (LinkEffect.routers_changed_effect Mem _ _ _).mpr changed
    rw [routers_len_eq, ok.injEq] at sized
    have two : (2#usize).val = 2 := rfl
    have inTurn : next.val < 2 := by
      rw [← sized] at listed after
      split_ifs at after <;> omega
    have turned (counted : CacheCounted a) : CacheCounted { a with nd := { a.nd with router_next := next } } :=
      counted.carry (counted.ready.unread rfl) inTurn rfl rfl rfl counted.ownNonzero
    have onList : Listed a.nd router := by
      obtain ⟨at', post⟩ := router_place_spec a router
      rw [post.run, ok.injEq] at placed
      subst placed
      obtain ⟨row, read, same⟩ := post.found (by rw [← sized] at listed; exact listed)
      exact ⟨some, row, List.mem_of_getElem? read, same⟩
    refine ⟨parts, fun counted => (routers_changed_told ran (turned counted)).1, fun counted => ?_⟩
    have told := noticesDue_told parts
    have left := (routers_changed_told ran (turned counted)).2
    have held : a.owed_up_len.val ≤ noticesLeft a := Nat.le_add_right _ _
    rw [ite_eq_left onList]
    change noticesLeft b ≤ a.owed_up_len.val + 1 at left
    omega

end LinkDriven
