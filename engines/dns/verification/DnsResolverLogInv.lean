import DnsResolverLogRows

/-! # `Inv2` through the engine's functions

Each function of the engine (`engines/dns/src`) keeps `Inv2`, given the run
invariant `Inv`: the ones that end a lookup (`finish`, `cancel`), the one that
sends (`send`), the reply step's `replied`, a new lookup (`begin`), and every
other function, which changes nothing `Inv2` reads or only what `SameRow`
allows. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-! ## Lists -/

theorem mem_eraseIdx_of_ne {α : Type} {l : List α} {i : Nat} {x : α} (hx : x ∈ l)
    (hne : ∀ k (hk : k < l.length), l[k] = x → k ≠ i) :
    x ∈ l.eraseIdx i := by
  obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
  rw [List.mem_eraseIdx_iff_getElem]
  exact ⟨k, hk, hne k hk hkx, hkx⟩

theorem pairwise_ne_getElem {α β : Type} {f : α → β} {l : List α}
    (h : l.Pairwise (fun a b => f a ≠ f b)) {i k : Nat} (hi : i < l.length) (hk : k < l.length)
    (hne : k ≠ i) : f l[k] ≠ f l[i] := by
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact h k i hk hi hlt
  · exact fun he => h i k hi hk hlt he.symm

/-- In a list with distinct keys, a member other than the one at `i` has
another key. -/
theorem key_ne_of_mem_eraseIdx {α β : Type} {f : α → β} {l : List α}
    (h : l.Pairwise (fun a b => f a ≠ f b)) {i : Nat} {x y : α} (hy : l[i]? = some y)
    (hx : x ∈ l.eraseIdx i) : f x ≠ f y := by
  rw [List.mem_eraseIdx_iff_getElem] at hx
  obtain ⟨k, hk, hki, rfl⟩ := hx
  have hi := (List.getElem?_eq_some_iff.mp hy).1
  rw [← (List.getElem?_eq_some_iff.mp hy).2]
  exact pairwise_ne_getElem h hi hk hki

/-- A member of a list with distinct keys whose key is not that of the member
at `i` stays when `i` is erased. -/
theorem mem_eraseIdx_of_key {α β : Type} {f : α → β} {l : List α} {i : Nat} {x y : α}
    (hx : x ∈ l) (hy : l[i]? = some y) (hne : f x ≠ f y) : x ∈ l.eraseIdx i := by
  apply mem_eraseIdx_of_ne hx
  intro k hk hkx hki
  subst hki
  rw [List.getElem?_eq_getElem hk, hkx] at hy
  cases hy
  exact hne rfl

/-- The queued queries of every handle but `h` after the queries of `h` leave
the queue; none of `h`. -/
theorem qsend_drop_query (h h' : U64) (d : Dns.Endpoint) (now : Nat) (x : Queued) :
    (if (!queryOf x h) = true then qsendOf h' d now x else none) =
      if h' = h then none else qsendOf h' d now x := by
  cases x with
  | Query hq r id q opt =>
    cases r with
    | Udp loc rem =>
      by_cases hh : hq = h <;> by_cases hh' : h' = h <;> simp_all [queryOf, qsendOf]
    | Tcp k => by_cases hh : hq = h <;> by_cases hh' : h' = h <;> simp [queryOf, qsendOf, hh, hh']
  | _ => by_cases hh' : h' = h <;> simp [queryOf, qsendOf, hh']

/-- The queued queries of every handle but `h` after the queries of `h` leave
the queue; none of `h`. -/
theorem qsends_drop_query (h h' : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) :
    (xs.filter fun x => !queryOf x h).filterMap (qsendOf h' d now) =
      if h' = h then [] else xs.filterMap (qsendOf h' d now) := by
  induction xs with
  | nil => split <;> rfl
  | cons x xs ih =>
    have hp := qsend_drop_query h h' d now x
    rw [List.filter_cons]
    by_cases hx : (!queryOf x h) = true
    · simp only [hx, ↓reduceIte] at hp ⊢
      rw [List.filterMap_cons, List.filterMap_cons, ih, hp]
      by_cases hh : h' = h
      · simp [hh]
      · simp only [hh, ↓reduceIte]
    · simp only [hx, Bool.false_eq_true, ↓reduceIte] at hp ⊢
      rw [ih, List.filterMap_cons]
      by_cases hh : h' = h
      · simp [hh]
      · simp only [hh, ↓reduceIte] at hp ⊢
        rw [← hp]

theorem qsends_snoc_nonquery (h : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) (x : Queued)
    (hx : isQuery x = false) : (xs ++ [x]).filterMap (qsendOf h d now) = xs.filterMap (qsendOf h d now) := by
  rw [List.filterMap_append]
  cases x <;> simp_all [isQuery, qsendOf]

/-! ## A lookup ends -/

/-- `finish`: the lookup at position `at_` leaves the live rows, its queued
queries leave the queue and its result is queued. -/
theorem finish_inv2 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : Inv2 m tr s)
    (hat : at_.val < s.lookups.count.val) (hQ : ∃ xs, QueueProofs.Holds s.output xs) :
    Ok (tick.Dns.finish s at_ why) (Inv2 m tr) := by
  intro s' h'
  unfold tick.Dns.finish at h'
  ok_simp h'
  obtain ⟨slot, hslot, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp, i, -, i1, -, credits, -, sl, hsl, i2, -, q, hq, h'⟩ := h'
    obtain ⟨o, -, -, -, hrow⟩ := rowAt_slot _ _ h.slots at_ slot hat hslot
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp
    have hpl : (live s.lookups)[at_.val]? = some
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
      rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrow,
        List.getElem?_eq_getElem]
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
    obtain ⟨hok, hlive⟩ := remove_at_live _ _ _ h.slots at_ hat hsl
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, hpush, rfl⟩ := h'
    -- the queue: the old one without the lookup's queries, and its result
    have hq2 : ∀ ys, QueueProofs.Holds q2 ys → ∃ xs, QueueProofs.Holds s.output xs ∧
        ∃ zs, ys = (xs.filter fun x => !queryOf x p.request.handle) ++ zs ∧
          ∀ z ∈ zs, isQuery z = false := by
      intro ys hys
      obtain ⟨xs, hxs⟩ := hQ
      obtain ⟨q', hq', hh'⟩ := DnsEngineCancel.drop_where_spec
        table.QueryOf.Insts.Fictionet_engine_dnsTableTestQueued p.request.handle
        (fun x => queryOf x p.request.handle) (DnsEngineCancel.queryOf_test p.request.handle)
        s.output xs hxs
      rw [hq, ok_eq_ok] at hq'
      subst hq'
      refine ⟨xs, hxs, ?_⟩
      obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec q _ hh'
        (Queued.Failed p.request.handle why)
      rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
      obtain ⟨-, rfl⟩ := hpush'
      rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
      · exact ⟨[Queued.Failed p.request.handle why], QueueProofs.holds_unique _ _ _ hys h3,
          fun z hz => by simp at hz; subst hz; rfl⟩
      · subst h3
        exact ⟨[], by simpa using QueueProofs.holds_unique _ _ _ hys hh', fun z hz => by cases hz⟩
    refine ⟨hok, ?_, ?_, ?_, ?_, h.clock, ?_, ?_⟩
    · simp only; rw [hlive]; exact h.handles.sublist (List.eraseIdx_sublist _ _)
    · intro x hx; simp only at hx; rw [hlive] at hx
      exact h.begun x (List.mem_of_mem_eraseIdx hx)
    · intro x hx; simp only at hx; rw [hlive] at hx
      exact h.servers x (List.mem_of_mem_eraseIdx hx)
    · intro ys hys hh route id qq opt hm
      obtain ⟨xs, hxs, zs, rfl, hzs⟩ := hq2 ys hys
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hm, hnq⟩ := List.mem_filter.mp hm
        obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.queries xs hxs hh route id qq opt hm
        refine ⟨x, ?_, hxh, hxq, hxr⟩
        simp only; rw [hlive]
        apply mem_eraseIdx_of_key (f := fun a : Pending S A => a.request.handle) hx hpl
        intro he
        rw [hxh] at he; subst he
        unfold queryOf at hnq; simp at hnq
      · exact absurd (hzs _ hm) (by simp [isQuery])
    · intro ys hys hh d
      obtain ⟨xs, hxs, zs, rfl, hzs⟩ := hq2 ys hys
      have hb := h.backoff xs hxs hh d
      unfold recordOfServer at hb ⊢
      have hz : ((xs.filter fun x => !queryOf x p.request.handle) ++ zs).filterMap
          (qsendOf hh d s.now.val) = (xs.filter fun x => !queryOf x p.request.handle).filterMap
          (qsendOf hh d s.now.val) := by
        rw [List.filterMap_append]
        have : zs.filterMap (qsendOf hh d s.now.val) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro z hz'
          have := hzs z hz'
          cases z <;> simp_all [isQuery, qsendOf]
        rw [this, List.append_nil]
      simp only
      rw [hz, qsends_drop_query]
      split
      · rw [List.append_nil]; exact BOk.prefix hb
      · exact hb
    · intro ys hys x hx j hj hjc t0 ht0
      obtain ⟨xs, hxs, zs, rfl, hzs⟩ := hq2 ys hys
      simp only at hx; rw [hlive] at hx
      have hne := key_ne_of_mem_eraseIdx (f := fun a : Pending S A => a.request.handle)
        h.handles hpl hx
      have hz : ((xs.filter fun x => !queryOf x p.request.handle) ++ zs).filterMap
          (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) =
          xs.filterMap (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) := by
        rw [List.filterMap_append]
        have : zs.filterMap (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro z hz'
          have := hzs z hz'
          cases z <;> simp_all [isQuery, qsendOf]
        rw [this, List.append_nil, qsends_drop_query, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      unfold recordOfServer at ht0
      simp only at ht0
      rw [hz] at ht0
      exact h.armed xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc t0 ht0
  · rw [ok_eq_ok] at h'; subst h'; exact h

end DnsResolverLog
