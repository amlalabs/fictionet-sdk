import DnsEngine.Lemmas.Resolver.LogRows
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.TakeReply.Server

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

open Classical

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

/-- The queries of every handle but `h` after the queries of `h` leave the
queue; none of `h`. -/
theorem countP_drop_query (h hh : U64) (xs : List Queued) :
    (xs.filter fun x => !queryOf x h).countP (qIs hh) = if hh = h then 0 else xs.countP (qIs hh) := by
  induction xs with
  | nil => split <;> rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases x with
    | Query hq r id q opt =>
      by_cases h1 : hq = h <;> by_cases h2 : hh = h <;>
        simp_all [queryOf, qIs, List.countP_cons]
    | _ => simp_all [queryOf, qIs, List.countP_cons]

theorem countP_nonquery (hh : U64) (zs : List Queued) (hz : ∀ z ∈ zs, isQuery z = false) :
    zs.countP (qIs hh) = 0 := by
  rw [List.countP_eq_zero]
  intro z hz' hq
  have := qIs_query hq
  rw [hz z hz'] at this
  cases this

theorem qsends_snoc_nonquery (h : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) (x : Queued)
    (hx : isQuery x = false) : (xs ++ [x]).filterMap (qsendOf h d now) = xs.filterMap (qsendOf h d now) := by
  rw [List.filterMap_append]
  cases x <;> simp_all [isQuery, qsendOf]

theorem countP_qTcp_drop {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (h hh : U64)
    (d : Dns.Endpoint) (xs : List Queued) (hne : hh ≠ h) :
    (xs.filter fun x => !queryOf x h).countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d) := by
  rw [List.countP_filter]
  apply List.countP_congr
  intro x _
  cases x with
  | Query hq r id q opt =>
    by_cases h1 : hq = h
    · subst h1
      cases r <;> simp [qTcpTo, queryOf, Ne.symm hne]
    · cases r <;> simp [qTcpTo, queryOf, h1]
  | _ => simp [qTcpTo, queryOf]

theorem countP_qTcp_nonquery {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (hh : U64)
    (d : Dns.Endpoint) (zs : List Queued) (hz : ∀ z ∈ zs, isQuery z = false) :
    zs.countP (qTcpTo s hh d) = 0 := by
  rw [List.countP_eq_zero]
  intro z hz' hq
  have := hz z hz'
  cases z with
  | Query hq' r id q opt => simp [isQuery] at this
  | _ => simp [qTcpTo] at hq

/-! ## A lookup ends -/

/-- `finish`: the lookup at position `at_` leaves the live rows, its queued
queries leave the queue and its result is queued. -/
theorem finish_inv2 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : Inv2 m tr s)
    (hat : at_.val < s.lookups.count.val) (hQ : ∃ xs, QueueProofs.Holds s.output xs)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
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
          (∀ z ∈ zs, isQuery z = false) ∧ ∀ z ∈ zs, z = Queued.Failed p.request.handle why := by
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
          (fun z hz => by simp at hz; subst hz; rfl), (fun z hz => by simpa using hz)⟩
      · subst h3
        exact ⟨[], by simpa using QueueProofs.holds_unique _ _ _ hys hh', (fun z hz => by cases hz),
          (fun z hz => by cases hz)⟩
    -- each server's record: the old one, without the queued queries of the lookup
    have hrec' : ∀ ys, QueueProofs.Holds q2 ys → ∃ xs, QueueProofs.Holds s.output xs ∧
        ∀ hh d, recordOfServer tr ys s.now.val hh d = if hh = p.request.handle then
          (lifeOf tr hh).filterMap (bevOf hh d) else recordOfServer tr xs s.now.val hh d := by
      intro ys hys
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
      refine ⟨xs, hxs, fun hh d => ?_⟩
      unfold recordOfServer
      have : zs.filterMap (qsendOf hh d s.now.val) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro z hz'
        have := hzs z hz'
        cases z <;> simp_all [isQuery, qsendOf]
      rw [List.filterMap_append, this, List.append_nil, qsends_drop_query]
      split
      · rw [List.append_nil]
      · rfl
    have hnot : ∀ x ∈ (live s.lookups).eraseIdx at_.val, x.request.handle ≠ p.request.handle :=
      fun x hx => key_ne_of_mem_eraseIdx (f := fun a : Pending S A => a.request.handle)
        h.handles hpl hx
    have hwork' : ∀ ys, QueueProofs.Holds q2 ys → ∃ xs, QueueProofs.Holds s.output xs ∧
        ∀ hh, workOf tr ys hh = if hh = p.request.handle then
          (lifeOf tr hh).countP (LEv.worksFor hh) else workOf tr xs hh := by
      intro ys hys
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
      refine ⟨xs, hxs, fun hh => ?_⟩
      unfold workOf
      rw [List.countP_append, countP_nonquery hh zs hzs, countP_drop_query]
      split <;> simp
    have hRG : ∀ x ∈ live sl, RowGood s.config (lifeOf tr x.request.handle) x :=
      fun x hx => h.rowsGood x (List.mem_of_mem_eraseIdx (hlive ▸ hx))
    have hCG : ∀ ys, QueueProofs.Holds q2 ys → ∀ x ∈ live sl, ∀ j (hj : j < S.val),
        j < cntOf x.request → (x.udp_sends.val[j]'(by rw [x.udp_sends.property]; exact hj)).val ≤
          sendCount (recordOfServer tr ys s.now.val x.request.handle (serverOf x.request j hj)) := by
      intro ys hys x hx j hj hjc
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.countedGe xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc
    have hOK : ∀ ys, QueueProofs.Holds q2 ys → ∀ x ∈ live sl, x.request.edns = .Required →
        OptAll (lifeOf tr x.request.handle) x.request.handle ∧
          ∀ r id q opt, Queued.Query x.request.handle r id q opt ∈ ys → opt.isSome := by
      intro ys hys x hx hreq
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
      obtain ⟨h1, h2⟩ := h.optOk xs hxs x (List.mem_of_mem_eraseIdx (hlive ▸ hx)) hreq
      refine ⟨h1, fun r id qq opt hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact h2 r id qq opt (List.mem_filter.mp hm).1
      · exact absurd (hzs _ hm) (by simp [isQuery])
    have hFL : ∀ ys, QueueProofs.Holds q2 ys → ∀ hh w, Queued.Failed hh w ∈ ys →
        FailReason s.config tr hh w s.now.val := by
      intro ys hys hh w hm
      obtain ⟨xs, hxs, zs, rfl, -, hzf⟩ := hq2 ys hys
      rcases List.mem_append.mp hm with hm | hm
      · exact h.fails xs hxs hh w (List.mem_filter.mp hm).1
      · have := hzf _ hm
        simp only [Queued.Failed.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact hwhy p hpl
    have hTG : ∀ ys, QueueProofs.Holds q2 ys → ∀ x ∈ live sl, ∀ j (hj : j < S.val),
        j < cntOf x.request → (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
          tcpSends (lifeOf tr x.request.handle) x.request.handle (serverOf x.request j hj) +
            ys.countP (qTcpTo s x.request.handle (serverOf x.request j hj)) := by
      intro ys hys x hx j hj hjc
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
      rw [hlive] at hx
      rw [List.countP_append, countP_qTcp_nonquery s _ _ zs hzs, Nat.add_zero,
        countP_qTcp_drop s _ _ _ xs (hnot x hx)]
      exact h.tcpGe xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc
    refine ⟨hok, ?_, ?_, ?_, ?_, h.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRG, hCG, hOK, hFL,
      h.keysOk, hTG⟩
    rotate_left 10
    · intro ys hys x hx
      obtain ⟨xs, hxs, hr⟩ := hwork' ys hys
      simp only at hx ⊢; rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.worked xs hxs x (List.mem_of_mem_eraseIdx hx)
    · intro ys hys hh hnl
      obtain ⟨xs, hxs, hr⟩ := hwork' ys hys
      simp only at hnl ⊢; rw [hlive] at hnl
      rw [hr]
      split
      · rename_i hhe
        subst hhe
        have := h.worked xs hxs p (List.mem_of_getElem? hpl)
        unfold workOf at this
        omega
      · rename_i hhe
        refine h.workCap xs hxs hh (fun x hx hxh => ?_)
        by_cases hxp : x.request.handle = p.request.handle
        · exact hhe (hxh ▸ hxp)
        · exact hnl x (mem_eraseIdx_of_key (f := fun a : Pending S A => a.request.handle) hx hpl
            (fun he => hxp he)) hxh
    rotate_left 6
    · intro ys hys x hx j hj hjc
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      simp only at hx ⊢; rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.counted xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc
    · intro ys hys x hx d hd
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      simp only at hx ⊢; rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.strays xs hxs x (List.mem_of_mem_eraseIdx hx) d hd
    · intro x hx j hj hjc
      simp only at hx ⊢; rw [hlive] at hx
      exact h.sendsCap x (List.mem_of_mem_eraseIdx hx) j hj hjc
    · intro ys hys hh d hnl
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      simp only at hnl ⊢; rw [hlive] at hnl
      rw [hr]
      split
      · rename_i hhe
        subst hhe
        have := h.live_capped xs hxs p (List.mem_of_getElem? hpl) d
        unfold recordOfServer at this
        exact Nat.le_trans (sendCount_le_append _ _) this
      · rename_i hhe
        refine h.capped xs hxs hh d (fun x hx hxh => ?_)
        by_cases hxp : x.request.handle = p.request.handle
        · exact hhe (hxh ▸ hxp)
        · exact hnl x (mem_eraseIdx_of_key (f := fun a : Pending S A => a.request.handle) hx hpl
            (fun he => hxp he)) hxh
    · simp only; rw [hlive]; exact h.handles.sublist (List.eraseIdx_sublist _ _)
    · intro x hx; simp only at hx; rw [hlive] at hx
      exact h.begun x (List.mem_of_mem_eraseIdx hx)
    · intro x hx; simp only at hx; rw [hlive] at hx
      exact h.servers x (List.mem_of_mem_eraseIdx hx)
    · intro ys hys hh route id qq opt hm
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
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
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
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
      obtain ⟨xs, hxs, zs, rfl, hzs, -⟩ := hq2 ys hys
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

/-! ## A send -/

/-- The keys and remote ends of a connection table. -/
def connIds {C : Usize} (cs : Array Connection C) : List (U64 × Endpoint) :=
  cs.val.map fun c => (c.key, c.remote)

/-- What `touch` leaves as it was. -/
def TouchSame {L S A C Q P X : Usize} (s s' : Dns L S A C Q P X) : Prop :=
  s'.lookups = s.lookups ∧ s'.output = s.output ∧ s'.now = s.now ∧ s'.draw = s.draw ∧
    s'.config = s.config ∧ s'.connection_count = s.connection_count ∧
    connIds s'.connections = connIds s.connections

theorem usize_succ_ok (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- `connection_remote` reads only the keys and remote ends. -/
theorem connection_remote_loop_congr {C : Usize} (cs cs' : Array Connection C) (count : Usize)
    (key : U64) (he : connIds cs' = connIds cs) :
    ∀ (n : Nat) (found : Option Endpoint) (at_ : Usize), count.val - at_.val = n →
      reply.connection_remote_loop cs' count key found at_ =
        reply.connection_remote_loop cs count key found at_ := by
  intro n
  induction n with
  | zero =>
    intro found at_ hn
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold reply.connection_remote_loop
    simp only [hge, ↓reduceIte]
  | succ n ih =>
    intro found at_ hn
    have hlt : at_ < count := by scalar_tac
    unfold reply.connection_remote_loop
    simp only [hlt, ↓reduceIte]
    by_cases hC : at_ < C
    · have hlt' : at_.val < count.val := by scalar_tac
      have hl : at_.val < cs.val.length := by rw [cs.property]; scalar_tac
      have hl' : at_.val < cs'.val.length := by rw [cs'.property]; scalar_tac
      have hk : (cs'.val[at_.val]'hl').key = (cs.val[at_.val]'hl).key ∧
          (cs'.val[at_.val]'hl').remote = (cs.val[at_.val]'hl).remote := by
        have := congrArg (fun l => l[at_.val]?) he
        simp only [connIds, List.getElem?_map, List.getElem?_eq_getElem hl,
          List.getElem?_eq_getElem hl', Option.map_some, Option.some.injEq, Prod.mk.injEq] at this
        exact this
      have h1 : Array.index_usize cs at_ = ok (cs.val[at_.val]'hl) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
      have h2 : Array.index_usize cs' at_ = ok (cs'.val[at_.val]'hl') := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl']
      simp only [hC, ↓reduceIte, h1, h2, bind_ok, hk.1, hk.2]
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ_ok at_ (by scalar_tac)
      simp only [hat1, bind_ok]
      split <;> simp only [bind_ok] <;> exact ih _ at1 (by omega)
    · have hlt' : at_.val < count.val := by scalar_tac
      simp only [hC, ↓reduceIte]
      obtain ⟨at1, hat1, hat1v⟩ := usize_succ_ok at_ (by scalar_tac)
      simp only [hat1, bind_ok]
      exact ih _ at1 (by omega)

theorem srcOf_congr {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X}
    (hc : s'.connection_count = s.connection_count) (he : connIds s'.connections = connIds s.connections) :
    ∀ r, srcOf s' r = srcOf s r := by
  intro r
  cases r with
  | Udp loc rem => rfl
  | Tcp key =>
    simp only [srcOf, reply.connection_remote, hc]
    rw [connection_remote_loop_congr s.connections s'.connections s.connection_count key he _ none
      0#usize rfl]

theorem keys_congr {L S A C Q P X : Usize} {s s' : Dns L S A C Q P X}
    (hc : s'.connection_count = s.connection_count) (he : connIds s'.connections = connIds s.connections)
    (h : (connsOf s).Pairwise (fun a b => a.key ≠ b.key)) :
    (connsOf s').Pairwise (fun a b => a.key ≠ b.key) := by
  have hk : ∀ k : Nat, (s'.connections.val[k]?).map (fun c : Connection => c.key) =
      (s.connections.val[k]?).map (fun c : Connection => c.key) := by
    intro k
    have := congrArg (fun l => (l[k]?).map Prod.fst) he
    simpa [connIds, List.getElem?_map, Option.map_map, Function.comp_def] using this
  have hm : (connsOf s').map (fun c => c.key) = (connsOf s).map (fun c => c.key) := by
    unfold connsOf; rw [hc]
    apply List.ext_getElem?
    intro k
    simp only [List.getElem?_map, List.getElem?_take]
    split
    · exact hk k
    · rfl
  rw [← List.pairwise_map (f := fun c : Connection => c.key)] at h ⊢
  rw [hm]; exact h

theorem touch_loop_frame {L S A C Q P X : Usize} (key : U64) :
    ∀ (s : Dns L S A C Q P X) (at_ : Usize),
      Ok (tick.Dns.touch_loop s key at_)
        (fun r => ∃ s', TouchSame s s' ∧ r = loopFields' s') := by
  apply tick.Dns.touch_loop.fixpoint_induct key
    (motive := fun f => ∀ (s : Dns L S A C Q P X) at_, Ok (f s at_)
      (fun r => ∃ s', TouchSame s s' ∧ r = loopFields' s'))
  · exact Ok.admissible2 (fun (s : Dns L S A C Q P X) _ r => ∃ s', TouchSame s s' ∧ r = loopFields' s')
  · intro f ih s at_ r h
    dsimp only at h
    split at h
    · split at h
      · ok_simp h
        obtain ⟨c, -, h⟩ := h
        split at h
        · ok_simp h
          obtain ⟨c1, back, hmut, at1, -, h⟩ := h
          obtain ⟨s', ⟨e1, e2, e3, e4, e5, e6, e7⟩, rfl⟩ := ih _ at1 r h
          refine ⟨s', ⟨e1, e2, e3, e4, e5, e6, e7.trans ?_⟩, rfl⟩
          unfold Array.index_mut_usize at hmut
          ok_simp hmut
          obtain ⟨x, hx, hxe⟩ := hmut
          simp only [Prod.mk.injEq] at hxe
          obtain ⟨rfl, rfl⟩ := hxe
          have hl : at_.val < s.connections.val.length := by
            by_contra hn
            simp [Array.index_usize, Slice.index_usize,
              List.getElem?_eq_none_iff.mpr (by omega : s.connections.val.length ≤ at_.val)] at hx
          have hxv : x = s.connections.val[at_.val]'hl := by
            simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl] at hx
            exact hx.symm
          subst hxv
          apply List.ext_getElem?
          intro k
          simp only [connIds, Aeneas.Std.Array.set_val_eq, List.getElem?_map, List.getElem?_set]
          split
          · rename_i hk; subst hk; simp [List.getElem?_eq_getElem hl, hl]
          · rfl
        · ok_simp h
          obtain ⟨at1, -, h⟩ := h
          exact ih _ at1 r h
      · ok_simp h
        obtain ⟨at1, -, h⟩ := h
        exact ih _ at1 r h
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem touch_frame {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (route : Route) :
    Ok (tick.Dns.touch s route) (TouchSame s) := by
  intro s' h'
  unfold tick.Dns.touch at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · ok_simp h'
    obtain ⟨i, i1, i2, i3, o, o1, q, c, sl, s1, a, a1, hl, rfl⟩ := h'
    obtain ⟨s2, ⟨e1, e2, e3, e4, e5, e6, e7⟩, he⟩ := touch_loop_frame _ s 0#usize _ hl
    simp only [loopFields', Prod.mk.injEq] at he
    obtain ⟨rfl, hcc, -, -, rfl, -, rfl, rfl, rfl, -, rfl, -⟩ := he
    exact ⟨e1, e2, e3, e4, e5, by simp only; rw [hcc]; exact e6, e7⟩

/-- `record` counts one more send to `server` over the lookup's transport. -/
theorem record_udp {S A : Usize} (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) (hs : server.val < S.val)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    ∀ j (hj : j < S.val), (p'.udp_sends.val[j]'(by rw [p'.udp_sends.property]; exact hj)).val =
      (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val +
        (if j = server.val ∧ p.tcp = false then 1 else 0) := by
  intro j hj
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, i, -, a1, i1, hsent, p2, h2, b, -, i2, -, i3, hi3, hfin⟩ := h
  obtain ⟨sn, hfin⟩ := DnsResolverInv.arm_server_frame _ _ _ hfin
  have e3 : p'.udp_sends = p2.udp_sends := by rw [hfin]
  obtain ⟨-, -, hu1, -, -, htcp1⟩ := DnsResolverInv.rotate_frame p server retry all_in p1 h1
  obtain ⟨-, -, -, -, hcnt2⟩ := DnsResolverInv.count_send_spec _ server hs p2 h2
  simp only at hcnt2
  obtain ⟨d1, -⟩ := hcnt2 j hj
  simp only [e3, d1, hu1, htcp1]

/-- `record` counts one more TCP send to `server` for a lookup over TCP. -/
theorem record_tcp {S A : Usize} (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) (hs : server.val < S.val)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    ∀ j (hj : j < S.val), (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
      (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val +
        (if j = server.val ∧ p.tcp = true then 1 else 0) := by
  intro j hj
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, i, -, a1, i1, hsent, p2, h2, b, -, i2, -, i3, hi3, hfin⟩ := h
  obtain ⟨sn, hfin⟩ := DnsResolverInv.arm_server_frame _ _ _ hfin
  have e3 : p'.tcp_sends = p2.tcp_sends := by rw [hfin]
  obtain ⟨-, -, -, ht1, -, htcp1⟩ := DnsResolverInv.rotate_frame p server retry all_in p1 h1
  obtain ⟨-, -, -, -, hcnt2⟩ := DnsResolverInv.count_send_spec _ server hs p2 h2
  simp only at hcnt2
  obtain ⟨-, d2⟩ := hcnt2 j hj
  simp only [e3, d2, ht1, htcp1]

/-- `record` uses one unit of the lookup's work. -/
theorem record_remaining {S A : Usize} (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) (hs : server.val < S.val)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    p'.remaining.val + 1 = p.remaining.val := by
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, i, -, a1, i1, hsent, p2, h2, b, -, i2, -, i3, hi3, hfin⟩ := h
  obtain ⟨sn, hfin⟩ := DnsResolverInv.arm_server_frame _ _ _ hfin
  have e5 : p'.remaining = i3 := by rw [hfin]
  obtain ⟨-, -, -, -, hr1, -⟩ := DnsResolverInv.rotate_frame p server retry all_in p1 h1
  obtain ⟨-, -, hr2, -, -⟩ := DnsResolverInv.count_send_spec _ server hs p2 h2
  simp only at hr2
  rw [e5, DnsResolverInv.u32_pred hi3, hr2, hr1]

/-- `send` from the live lookup at list position `at_`, to its server `srv`:
the row records the send, and the query, for the lookup's handle and
question, is queued. Over UDP the route goes to the server's endpoint, the
server's own wait has passed and the retry wait is at least `m`. -/
theorem send_inv2 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot srv : Usize) (route : Route) (id : U16) (delay : U64)
    (all_in : Bool) (h : Inv2 m tr s) (hQ : ∃ xs, QueueProofs.Holds s.output xs)
    (hL : L.val < 2 ^ 16) (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hrow : ∀ p, Array.index_usize s.lookups.rows slot = ok p →
      ∃ hs : srv.val < S.val,
      (∀ loc rem, route = .Udp loc rem → srv.val < cntOf p.request ∧ p.tcp = false ∧
        epOf rem = serverOf p.request srv.val hs ∧
        (p.server_next.val[srv.val]'(by rw [p.server_next.property]; exact hs)).val ≤ s.now.val ∧
        m ≤ delay.val ∧
        (p.udp_sends.val[srv.val]'(by rw [p.udp_sends.property]; exact hs)).val <
          s.config.retry_limit.val) ∧
      (∀ key, route = .Tcp key → p.tcp = true))
    (hroom : s.output.len.val < Q.val) (hdelay : ∀ loc rem, route = .Udp loc rem → 0 < delay.val)
    (hsrcT : ∀ p, Array.index_usize s.lookups.rows slot = ok p → ∀ key (hs : srv.val < S.val),
      route = .Tcp key → srcOf s (.Tcp key) = some (serverOf p.request srv.val hs)) :
    Ok (tick.Dns.send s slot srv route id delay all_in) (Inv2 m tr) := by
  intro s' h'
  unfold tick.Dns.send at h'
  split at h'
  · ok_simp h'
    obtain ⟨p, hp, opt, hopt, p1, back, hmut, p2, hrec, i, -, s1, htouch, i1, hi1, question, hq,
      p3, hp3, h'⟩ := h'
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp
    obtain ⟨_, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
    obtain ⟨hsS, hudp, htcp⟩ := hrow p hp
    obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ h.slots at_ slot hat hslot
    have hpl : (live s.lookups)[at_.val]? = some p := by
      rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
        List.getElem?_eq_getElem]
    obtain ⟨hreq, hcur, htcp2, hun, hut⟩ := record_log p p2 srv _ delay _ _ hrec
    obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := touch_frame _ route s1 htouch
    simp only at e1 e2 e3 e4 e5 e6 e7
    -- the row the query is read from is the recorded one
    have hrows1 : s1.lookups.rows = s.lookups.rows.set slot p2 := by rw [e1]
    have hp3' : p3 = p2 := by
      rw [hrows1] at hp3
      rw [DnsEngineTakeReplyRetry.index_set _ slot p2 hsL, ok_eq_ok] at hp3
      exact hp3.symm
    subst hp3'
    have hq' : question = questionOf p3 := by
      unfold Dns.question at hq
      ok_simp hq
      obtain ⟨at1, hat1, hq⟩ := hq
      have hcast : at1 = slot := by
        apply UScalar.eq_of_val_eq
        simp only [lift, ok_eq_ok] at hi1 hat1
        subst hi1 hat1
        have : slot.val < 2 ^ 16 := by omega
        scalar_tac
      subst hcast
      split at hq
      · exfalso; scalar_tac
      · ok_simp hq
        obtain ⟨row, hrow', rfl⟩ := hq
        rw [hrows1, DnsEngineTakeReplyRetry.index_set _ at1 p3 hsL, ok_eq_ok] at hrow'
        subst hrow'
        rfl
    -- the new live rows: the recorded row in place of the old one
    have hlive' : live s1.lookups = (live s.lookups).set at_.val p3 := by
      rw [e1]
      have := set_live s.lookups h.slots slot p3 at_.val o ho hso
      simp only [hat, ↓reduceIte] at this
      exact this
    have hsl' : SlotsOk s1.lookups := by rw [e1]; exact h.slots
    have hat' : at_.val < (live s.lookups).length := by rw [live_length _ h.slots]; exact hat
    have hmem3 : p3 ∈ live s1.lookups := by rw [hlive']; exact List.mem_set hat' p3
    -- the rows other than the recorded one are the old ones, with other handles
    have hother : ∀ y ∈ live s1.lookups, y = p3 ∨ (y ∈ live s.lookups ∧
        y.request.handle ≠ p.request.handle) := by
      intro y hy
      rw [hlive'] at hy
      obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
      by_cases hka : k = at_.val
      · subst hka; left; rw [← hky]; simp
      · right
        have hk' : k < (live s.lookups).length := by simpa using hk
        have hyk : y = (live s.lookups)[k] := by
          rw [← hky, List.getElem_set]; simp [Ne.symm hka]
        refine ⟨hyk ▸ List.getElem_mem hk', ?_⟩
        rw [hyk]
        have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) h.handles hat' hk'
          hka
        have hp' : (live s.lookups)[at_.val] = p := Option.some.inj
          ((List.getElem?_eq_getElem hat').symm.trans hpl)
        rw [hp'] at this
        exact this
    have hold : ∀ x ∈ live s.lookups, ∃ y ∈ live s1.lookups, y.request = x.request ∧
        y.current = x.current := by
      intro x hx
      obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
      by_cases hka : k = at_.val
      · subst hka
        have hp' : (live s.lookups)[at_.val] = p := Option.some.inj
          ((List.getElem?_eq_getElem hk).symm.trans hpl)
        exact ⟨p3, hmem3, by rw [← hkx, hp', hreq], by rw [← hkx, hp', hcur]⟩
      · refine ⟨x, ?_, rfl, rfl⟩
        rw [hlive', ← hkx]
        have : ((live s.lookups).set at_.val p3)[k]'(by simpa using hk) = (live s.lookups)[k] := by
          rw [List.getElem_set]; simp [Ne.symm hka]
        rw [← this]; exact List.getElem_mem _
    obtain ⟨xs, hxs⟩ := hQ
    have hxs1 : QueueProofs.Holds s1.output xs := by rw [e2]; exact hxs
    unfold Dns.enqueue at h'
    ok_simp h'
    obtain ⟨res, q2, hpush, rfl⟩ := h'
    set nq := Queued.Query p3.request.handle route id question opt with hnq
    have hq2 : ∀ ys, QueueProofs.Holds q2 ys → ys = xs ++ [nq] ∨ ys = xs := by
      intro ys hys
      obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s1.output xs hxs1 nq
      rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
      obtain ⟨-, rfl⟩ := hpush'
      rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
      · exact Or.inl (QueueProofs.holds_unique _ _ _ hys h3)
      · subst h3; exact Or.inr (QueueProofs.holds_unique _ _ _ hys hxs1)
    -- what the new query adds to a server's record
    have hadd : ∀ h'' d, (xs ++ [nq]).filterMap (qsendOf h'' d s.now.val) =
        xs.filterMap (qsendOf h'' d s.now.val) ++
          (if (∃ loc rem, route = .Udp loc rem ∧ epOf rem = d) ∧ p.request.handle = h''
            then [BEv.send s.now.val] else []) := by
      intro h'' d
      rw [List.filterMap_append]
      congr 1
      rw [hnq, hreq]
      cases route with
      | Udp loc rem =>
        have hiff : ((∃ loc' rem', Route.Udp loc rem = Route.Udp loc' rem' ∧ epOf rem' = d) ∧
            p.request.handle = h'') ↔ (p.request.handle = h'' ∧ epOf rem = d) := by
          constructor
          · rintro ⟨⟨loc', rem', he, hd⟩, hh⟩
            simp only [Route.Udp.injEq] at he
            obtain ⟨rfl, rfl⟩ := he
            exact ⟨hh, hd⟩
          · rintro ⟨hh, hd⟩; exact ⟨⟨loc, rem, rfl, hd⟩, hh⟩
        simp only [List.filterMap_cons, List.filterMap_nil, qsendOf]
        by_cases hc : p.request.handle = h'' ∧ epOf rem = d
        · simp only [hc, hiff.mpr hc, and_self, ↓reduceIte]
        · have hc' : ¬ ((∃ loc' rem', Route.Udp loc rem = Route.Udp loc' rem' ∧ epOf rem' = d) ∧
              p.request.handle = h'') := fun h => hc (hiff.mp h)
          simp only [hc, hc', ↓reduceIte]
      | Tcp k =>
        have hc' : ¬ ((∃ loc' rem', Route.Tcp k = Route.Udp loc' rem' ∧ epOf rem' = d) ∧
            p.request.handle = h'') := by rintro ⟨⟨_, _, he, _⟩, _⟩; cases he
        simp only [List.filterMap_cons, List.filterMap_nil, qsendOf, hc', ↓reduceIte]
    have hnow1 : s1.now = s.now := e3
    have hpmem : p ∈ live s.lookups := List.mem_of_getElem? hpl
    have hwadd : ∀ hh, workOf tr (xs ++ [nq]) hh =
        workOf tr xs hh + (if p.request.handle = hh then 1 else 0) := by
      intro hh
      unfold workOf
      rw [List.countP_append]
      simp only [hnq, hreq, List.countP_cons, List.countP_nil, qIs]
      by_cases he : p.request.handle = hh <;> simp [he]; omega
    have hrem3 := record_remaining p p3 srv _ delay _ _ hsS hrec
    obtain ⟨hrm, hed, hpf, hatt⟩ := record_more p p3 srv _ delay _ _ hrec
    -- with room in the queue, the query is queued
    have hq2' : ∀ ys, QueueProofs.Holds q2 ys → ys = xs ++ [nq] := by
      intro ys hys
      obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s1.output xs hxs1 nq
      rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
      obtain ⟨-, rfl⟩ := hpush'
      rcases hcase with ⟨-, -, h3⟩ | ⟨hle, -, -⟩
      · exact QueueProofs.holds_unique _ _ _ hys h3
      · have := hxs.1; omega
    have hRG : ∀ y ∈ live s1.lookups, RowGood s1.config (lifeOf tr y.request.handle) y := by
      intro y hy
      rw [e5]
      rcases hother y hy with rfl | ⟨hy, -⟩
      · have hg := h.rowsGood p hpmem
        rw [hreq]
        refine ⟨fun j hj hjc hr => ?_, fun j hj hjc hu => ?_, fun k hk => ?_, fun ht a ha => ?_,
          fun a ha loc rem hr => ?_, fun hr => ?_, fun he => ?_, by rw [hreq]; exact hg.cntPos⟩
        · rw [hreq] at hjc ⊢
          exact hg.removedOk j hj hjc (by unfold RemovedBit at hr ⊢; rw [hrm] at hr; exact hr)
        · rw [hreq] at hjc hu
          have := hg.unreach j hj hjc hu
          unfold RemovedBit at this ⊢; rw [hrm]; exact this
        · rw [hpf] at hk; cases hk
        · rcases hatt a ha with ha | rfl
          · exact hg.udpOnly (htcp2 ▸ ht) a ha
          · cases hrt : route with
            | Udp loc rem => exact ⟨loc, rem, rfl⟩
            | Tcp key =>
              have := htcp key hrt
              rw [htcp2] at ht; rw [this] at ht; cases ht
        · rcases hatt a ha with ha | rfl
          · rw [hreq]; exact hg.attServers a ha loc rem hr
          · simp only at hr
            obtain ⟨hsrv, -, hre, -⟩ := hudp loc rem hr
            exact ⟨srv.val, hsS, by rw [hreq]; exact hsrv, by rw [hreq]; exact hre⟩
        · rw [hed]; exact hg.required (hreq ▸ hr)
        · rw [hreq]; exact hg.asked (hed ▸ he)
      · exact h.rowsGood y hy
    have hCG : ∀ ys, QueueProofs.Holds q2 ys → ∀ y ∈ live s1.lookups, ∀ j (hj : j < S.val),
        j < cntOf y.request → (y.udp_sends.val[j]'(by rw [y.udp_sends.property]; exact hj)).val ≤
          sendCount (recordOfServer tr ys s1.now.val y.request.handle (serverOf y.request j hj)) := by
      intro ys hys y hy j hj hjc
      rw [hq2' ys hys, hnow1]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [record_udp p y srv _ delay _ _ hsS hrec j hj]
        rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq],
          hreq]
        have hb := h.countedGe xs hxs p hpmem j hj hjc'
        unfold recordOfServer at hb ⊢
        rw [hadd, ← List.append_assoc, sendCount_append]
        by_cases hc : (∃ loc rem, route = .Udp loc rem ∧ epOf rem = serverOf p.request j hj) ∧
            p.request.handle = p.request.handle
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
          obtain ⟨⟨loc, rem, hroute, hd⟩, -⟩ := hc
          obtain ⟨hsrv, hpt, hre, -⟩ := hudp loc rem hroute
          have hjs : j = srv.val := by
            have := h.servers p hpmem j srv.val hj hsS hjc' hsrv
            have hh := hd.symm.trans hre
            unfold serverOf at hh
            exact this hh
          subst hjs
          simp only [hpt, and_self, ↓reduceIte, sendCount_send]
          omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)]
          by_cases hc2 : j = srv.val ∧ p.tcp = false
          · exfalso
            obtain ⟨hjs, hpt⟩ := hc2
            cases hrt : route with
            | Udp loc rem =>
              obtain ⟨hsrv, -, hre, -⟩ := hudp loc rem hrt
              subst hjs
              exact hc ⟨⟨loc, rem, hrt, hre⟩, rfl⟩
            | Tcp key =>
              have := htcp key hrt
              rw [hpt] at this; cases this
          · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2)]; simp only [sendCount_nil, Nat.add_zero]; exact hb
      · have hb := h.countedGe xs hxs y hy j hj hjc
        unfold recordOfServer at hb ⊢
        rw [hadd]
        simp only [Ne.symm hyne, and_false, ↓reduceIte, List.append_nil]
        exact hb
    have hOK : ∀ ys, QueueProofs.Holds q2 ys → ∀ y ∈ live s1.lookups, y.request.edns = .Required →
        OptAll (lifeOf tr y.request.handle) y.request.handle ∧
          ∀ r id q opt, Queued.Query y.request.handle r id q opt ∈ ys → opt.isSome := by
      intro ys hys y hy hreqd
      rw [hq2' ys hys]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · rw [hreq] at hreqd ⊢
        obtain ⟨h1, h2⟩ := h.optOk xs hxs p hpmem hreqd
        refine ⟨h1, fun r id' q' opt' hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h2 r id' q' opt' hm
        · simp only [List.mem_singleton, hnq, Queued.Query.injEq] at hm
          obtain ⟨-, -, -, -, rfl⟩ := hm
          have he := (h.rowsGood p hpmem).required hreqd
          rw [he] at hopt
          simp only [↓reduceIte, ok_eq_ok] at hopt
          rw [← hopt]; rfl
      · obtain ⟨h1, h2⟩ := h.optOk xs hxs y hy hreqd
        refine ⟨h1, fun r id' q' opt' hm => ?_⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h2 r id' q' opt' hm
        · simp only [List.mem_singleton, hnq, Queued.Query.injEq] at hm
          exact absurd (hm.1.trans (by rw [hreq])) hyne
    have hFL : ∀ ys, QueueProofs.Holds q2 ys → ∀ hh w, Queued.Failed hh w ∈ ys →
        FailReason s1.config tr hh w s1.now.val := by
      intro ys hys hh w hm
      rw [hq2' ys hys] at hm
      rw [e5, hnow1]
      rcases List.mem_append.mp hm with hm | hm
      · exact h.fails xs hxs hh w hm
      · simp [hnq] at hm
    have hsrc1 : ∀ r, srcOf s1 r = srcOf s r := srcOf_congr e6 e7
    have hqt : ∀ hh d, qTcpTo s1 hh d = qTcpTo s hh d := by
      intro hh d; funext x; cases x with
      | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc1]
      | _ => rfl
    have hTG : ∀ ys, QueueProofs.Holds q2 ys → ∀ y ∈ live s1.lookups, ∀ j (hj : j < S.val),
        j < cntOf y.request → (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
          tcpSends (lifeOf tr y.request.handle) y.request.handle (serverOf y.request j hj) +
            ys.countP (qTcpTo s1 y.request.handle (serverOf y.request j hj)) := by
      intro ys hys y hy j hj hjc
      rw [hq2' ys hys, hqt, List.countP_append]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [record_tcp p y srv _ delay _ _ hsS hrec j hj]
        rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq],
          hreq]
        have hb := h.tcpGe xs hxs p hpmem j hj hjc'
        by_cases hc2 : j = srv.val ∧ p.tcp = true
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hc2)]
          obtain ⟨hjs, hpt⟩ := hc2
          subst hjs
          cases hrt : route with
          | Udp loc rem =>
            obtain ⟨-, hpf, -⟩ := hudp loc rem hrt
            rw [hpt] at hpf; cases hpf
          | Tcp key =>
            have hsk := hsrcT p hp key hsS hrt
            have : [nq].countP (qTcpTo s p.request.handle (serverOf p.request srv.val hj)) = 1 := by
              simp [hnq, hrt, hreq, qTcpTo, hsk]
            rw [this]; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hc2), Nat.add_zero]
          omega
      · have hb := h.tcpGe xs hxs y hy j hj hjc
        have : [nq].countP (qTcpTo s y.request.handle (serverOf y.request j hj)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz hzt
          simp only [List.mem_singleton] at hz
          subst hz
          cases route with
          | Udp loc rem => simp [hnq, qTcpTo] at hzt
          | Tcp key =>
            simp only [hnq, qTcpTo, decide_eq_true_eq] at hzt
            exact hyne (by rw [← hzt.1, hreq])
        rw [this, Nat.add_zero]; exact hb
    refine ⟨hsl', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRG, hCG, hOK, hFL,
      keys_congr e6 e7 h.keysOk, hTG⟩
    rotate_left 11
    · intro ys hys y hy
      simp only at hy ⊢
      rw [e5]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hw := h.worked xs hxs p hpmem
        rw [hreq]
        rcases hq2 ys hys with rfl | rfl
        · rw [hwadd]; simp only [↓reduceIte]; omega
        · omega
      · rcases hq2 ys hys with rfl | rfl
        · rw [hwadd]; simp only [Ne.symm hyne, ↓reduceIte, Nat.add_zero]
          exact h.worked xs hxs y hy
        · exact h.worked ys hxs y hy
    · intro ys hys hh hnl
      simp only at hnl ⊢
      rw [e5]
      have hne : ¬ p.request.handle = hh := fun he => hnl p3 hmem3 (by rw [hreq, he])
      have hnl' : ∀ x ∈ live s.lookups, x.request.handle ≠ hh := fun x hx => by
        obtain ⟨y, hy, hyr, -⟩ := hold x hx
        rw [← hyr]
        exact hnl y hy
      rcases hq2 ys hys with rfl | rfl
      · rw [hwadd]; simp only [hne, ↓reduceIte, Nat.add_zero]
        exact h.workCap xs hxs hh hnl'
      · exact h.workCap ys hxs hh hnl'
    · -- handles
      have hmap : (live s1.lookups).map (fun a => a.request.handle) =
          (live s.lookups).map (fun a => a.request.handle) := by
        rw [hlive']
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
        split
        · rename_i hij; subst hij
          simp [hat', hreq]
          rw [Option.some.inj ((List.getElem?_eq_getElem hat').symm.trans hpl)]
        · rfl
      have := h.handles
      rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
      rwa [hmap]
    · intro y hy
      rcases hother y hy with rfl | ⟨hy, -⟩
      · rw [hreq]; exact h.begun p (List.mem_of_getElem? hpl)
      · exact h.begun y hy
    · intro y hy
      rcases hother y hy with rfl | ⟨hy, -⟩
      · rw [hreq]; exact h.servers p (List.mem_of_getElem? hpl)
      · exact h.servers y hy
    · intro ys hys hh r' id' q' opt' hm
      rcases hq2 ys hys with rfl | rfl
      · rcases List.mem_append.mp hm with hm | hm
        · obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.queries xs hxs hh r' id' q' opt' hm
          obtain ⟨y, hy, hyr, hyc⟩ := hold x hx
          refine ⟨y, hy, by rw [hyr]; exact hxh, by rw [hxq]; unfold questionOf; rw [hyr, hyc],
            fun loc rem he => ?_⟩
          obtain ⟨j, hj, hjc, hje⟩ := hxr loc rem he
          exact ⟨j, hj, by rw [hyr]; exact hjc, by rw [hyr]; exact hje⟩
        · simp only [List.mem_singleton, hnq, Queued.Query.injEq] at hm
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
          refine ⟨p3, hmem3, rfl, hq', fun loc rem he => ?_⟩
          obtain ⟨hsrv, -, hre, -⟩ := hudp loc rem he
          exact ⟨srv.val, hsS, by rw [hreq]; exact hsrv, by rw [hreq]; exact hre⟩
      · obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.queries ys hxs hh r' id' q' opt' hm
        obtain ⟨y, hy, hyr, hyc⟩ := hold x hx
        refine ⟨y, hy, by rw [hyr]; exact hxh, by rw [hxq]; unfold questionOf; rw [hyr, hyc],
          fun loc rem he => ?_⟩
        obtain ⟨j, hj, hjc, hje⟩ := hxr loc rem he
        exact ⟨j, hj, by rw [hyr]; exact hjc, by rw [hyr]; exact hje⟩
    · rw [hnow1]; exact h.clock
    · intro ys hys hh d
      rw [hnow1]
      rcases hq2 ys hys with rfl | rfl
      · have hb := h.backoff xs hxs hh d
        unfold recordOfServer at hb ⊢
        rw [hadd, ← List.append_assoc]
        split
        · rename_i hc
          obtain ⟨⟨loc, rem, rfl, hd⟩, hhd⟩ := hc
          apply BOk.snoc_send hb
          intro t0 ht0
          obtain ⟨hsrv, hpt, hre, hle, hmd⟩ := hudp loc rem rfl
          subst hhd hd
          rw [hre] at ht0
          have := h.armed xs hxs p (List.mem_of_getElem? hpl) srv.val hsS hsrv t0 ht0
          omega
        · rw [List.append_nil]; exact hb
      · exact h.backoff ys hxs hh d
    · intro ys hys y hy j hj hjc t0 ht0
      rw [hnow1] at ht0
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · -- the recorded row
        have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rcases hq2 ys hys with rfl | rfl
        · unfold recordOfServer at ht0
          rw [hadd, ← List.append_assoc, hreq] at ht0
          split at ht0
          · rename_i hc
            obtain ⟨⟨loc, rem, hroute, hd⟩, -⟩ := hc
            obtain ⟨hsrv, hpt, hre, hle, hmd⟩ := hudp loc rem hroute
            obtain ⟨hsn, hnx⟩ := hun hpt hsS
            have hjs : j = srv.val := by
              have := h.servers p (List.mem_of_getElem? hpl) j srv.val hj hsS hjc' hsrv
              have hh := hd.symm.trans hre
              unfold serverOf at hh
              exact this hh
            subst hjs
            rw [lastSend_snoc_send] at ht0
            cases ht0
            have : (y.server_next.val[srv.val]'(by rw [y.server_next.property]; exact hj)) =
                y.next := by
              simp only [hsn, List.getElem_set_self]
            rw [this, hnx]
            simp only
            omega
          · rename_i hc
            rw [List.append_nil] at ht0
            have := h.armed xs hxs p (List.mem_of_getElem? hpl) j hj hjc' t0 ht0
            cases hrt : route with
            | Tcp key =>
              rw [hut (htcp key hrt)]; exact this
            | Udp loc rem =>
              obtain ⟨hsrv, hpt, hre, hle, hmd⟩ := hudp loc rem hrt
              obtain ⟨hsn, -⟩ := hun hpt hsS
              have hjs : j ≠ srv.val := by
                intro hjs; subst hjs
                exact hc ⟨⟨loc, rem, hrt, hre⟩, rfl⟩
              simp only [hsn, List.getElem_set_ne (Ne.symm hjs)]
              exact this
        · unfold recordOfServer at ht0
          rw [hreq] at ht0
          have := h.armed ys hxs p (List.mem_of_getElem? hpl) j hj hjc' t0 ht0
          cases hrt : route with
          | Tcp key => rw [hut (htcp key hrt)]; exact this
          | Udp loc rem =>
            obtain ⟨hsrv, hpt, hre, hle, hmd⟩ := hudp loc rem hrt
            obtain ⟨hsn, hnx⟩ := hun hpt hsS
            by_cases hjs : j = srv.val
            · subst hjs
              have h1 : (y.server_next.val[srv.val]'(by rw [y.server_next.property]; exact hj)) =
                  y.next := by simp only [hsn, List.getElem_set_self]
              rw [h1, hnx]
              simp only
              omega
            · simp only [hsn, List.getElem_set_ne (Ne.symm hjs)]
              exact this
      · rcases hq2 ys hys with rfl | rfl
        · unfold recordOfServer at ht0
          rw [hadd] at ht0
          simp only [Ne.symm hyne, and_false, ↓reduceIte, List.append_nil] at ht0
          exact h.armed xs hxs y hy j hj hjc t0 ht0
        · exact h.armed ys hxs y hy j hj hjc t0 ht0
    · -- RFC 1035 7.1: the recorded row counts its new query
      intro ys hys y hy j hj hjc
      simp only at hy ⊢
      rw [hnow1]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [record_udp p y srv _ delay _ _ hsS hrec j hj]
        rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq],
          hreq]
        rcases hq2 ys hys with rfl | rfl
        · have hb := h.counted xs hxs p hpmem j hj hjc'
          unfold recordOfServer at hb ⊢
          rw [hadd, ← List.append_assoc, sendCount_append]
          split
          · rename_i hc
            obtain ⟨⟨loc, rem, hroute, hd⟩, -⟩ := hc
            obtain ⟨hsrv, hpt, hre, -⟩ := hudp loc rem hroute
            have hjs : j = srv.val := by
              have := h.servers p hpmem j srv.val hj hsS hjc' hsrv
              have hh := hd.symm.trans hre
              unfold serverOf at hh
              exact this hh
            subst hjs
            simp only [hpt, and_self, ↓reduceIte, sendCount_send]
            omega
          · simp only [sendCount_nil]
            omega
        · have hb := h.counted ys hxs p hpmem j hj hjc'
          omega
      · rcases hq2 ys hys with rfl | rfl
        · have hb := h.counted xs hxs y hy j hj hjc
          unfold recordOfServer at hb ⊢
          rw [hadd]
          simp only [Ne.symm hyne, and_false, ↓reduceIte, List.append_nil]
          exact hb
        · exact h.counted ys hxs y hy j hj hjc
    · intro ys hys y hy d hd
      simp only at hy ⊢
      rw [hnow1]
      rcases hother y hy with rfl | ⟨hy, hyne⟩
      · rw [hreq] at hd ⊢
        rcases hq2 ys hys with rfl | rfl
        · have hb := h.strays xs hxs p hpmem d hd
          unfold recordOfServer at hb ⊢
          rw [hadd, ← List.append_assoc, sendCount_append, hb]
          split
          · rename_i hc
            obtain ⟨⟨loc, rem, hroute, hdd⟩, -⟩ := hc
            obtain ⟨hsrv, -, hre, -⟩ := hudp loc rem hroute
            exact absurd (hre.symm.trans hdd) (hd srv.val hsS hsrv)
          · rfl
        · exact h.strays ys hxs p hpmem d hd
      · rcases hq2 ys hys with rfl | rfl
        · have hb := h.strays xs hxs y hy d hd
          unfold recordOfServer at hb ⊢
          rw [hadd]
          simp only [Ne.symm hyne, and_false, ↓reduceIte, List.append_nil]
          exact hb
        · exact h.strays ys hxs y hy d hd
    · intro y hy j hj hjc
      simp only at hy ⊢
      rw [e5]
      rcases hother y hy with rfl | ⟨hy, -⟩
      · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
        rw [record_udp p y srv _ delay _ _ hsS hrec j hj]
        have hc := h.sendsCap p hpmem j hj hjc'
        split
        · rename_i hc2
          obtain ⟨rfl, hpt⟩ := hc2
          cases hrt : route with
          | Udp loc rem =>
            obtain ⟨-, -, -, -, -, hlt⟩ := hudp loc rem hrt
            omega
          | Tcp key =>
            have := htcp key hrt
            rw [hpt] at this
            cases this
        · omega
      · exact h.sendsCap y hy j hj hjc
    · intro ys hys hh d hnl
      simp only at hnl ⊢
      rw [hnow1, e5]
      have hne : ¬ p.request.handle = hh := fun he => hnl p3 hmem3 (by rw [hreq, he])
      have hnl' : ∀ x ∈ live s.lookups, x.request.handle ≠ hh := fun x hx => by
        obtain ⟨y, hy, hyr, -⟩ := hold x hx
        rw [← hyr]
        exact hnl y hy
      rcases hq2 ys hys with rfl | rfl
      · have hb := h.capped xs hxs hh d hnl'
        unfold recordOfServer at hb ⊢
        rw [hadd]
        simp only [hne, and_false, ↓reduceIte, List.append_nil]
        exact hb
      · exact h.capped ys hxs hh d hnl'
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## A row write that moves a server's next-send time -/

/-- A live row replaced by one with the same request and current name keeps
`Inv2` when its servers' next-send times keep the armed bound. -/
theorem Inv2.setRow' {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hsl : SlotsOk s'.lookups) (j0 : Nat)
    (p p' : Pending S A) (hp : (live s.lookups)[j0]? = some p)
    (hreq : p'.request = p.request) (hcur : p'.current = p.current)
    (hlive : live s'.lookups = (live s.lookups).set j0 p') (hnow : s'.now = s.now)
    (hq : s'.output = s.output)
    (harm : ∀ xs, QueueProofs.Holds s.output xs → ∀ j (hj : j < S.val), j < cntOf p.request →
      ∀ t0, lastSend (recordOfServer tr xs s.now.val p.request.handle (serverOf p.request j hj)) =
        some t0 → t0 + m ≤ (p'.server_next.val[j]'(by rw [p'.server_next.property]; exact hj)).val)
    (hus : p'.udp_sends = p.udp_sends) (hrm : p'.remaining.val ≤ p.remaining.val)
    (hkeep : RowKeeps tr s p p') (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
    Inv2 m tr s' := by
  have hj0 : j0 < (live s.lookups).length := (List.getElem?_eq_some_iff.mp hp).1
  have hp0 : (live s.lookups)[j0] = p := (List.getElem?_eq_some_iff.mp hp).2
  -- the intermediate state with the row as it was but for `server_next`
  let p1 : Pending S A := { p' with server_next := p.server_next }
  have hother : ∀ y ∈ live s'.lookups, y = p' ∨ (y ∈ live s.lookups ∧
      y.request.handle ≠ p.request.handle) := by
    intro y hy
    rw [hlive] at hy
    obtain ⟨k, hk, hky⟩ := List.mem_iff_getElem.mp hy
    by_cases hka : k = j0
    · subst hka; left; rw [← hky]; simp
    · right
      have hk' : k < (live s.lookups).length := by simpa using hk
      have hyk : y = (live s.lookups)[k] := by
        rw [← hky, List.getElem_set]; simp [Ne.symm hka]
      refine ⟨hyk ▸ List.getElem_mem hk', ?_⟩
      rw [hyk]
      have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) h.handles hj0 hk' hka
      rw [hp0] at this
      exact this
  have hold : ∀ x ∈ live s.lookups, ∃ y ∈ live s'.lookups, y.request = x.request ∧
      y.current = x.current := by
    intro x hx
    obtain ⟨k, hk, hkx⟩ := List.mem_iff_getElem.mp hx
    by_cases hka : k = j0
    · subst hka
      exact ⟨p', by rw [hlive]; exact List.mem_set hj0 p', by rw [← hkx, hp0, hreq],
        by rw [← hkx, hp0, hcur]⟩
    · refine ⟨x, ?_, rfl, rfl⟩
      rw [hlive, ← hkx]
      have : ((live s.lookups).set j0 p')[k]'(by simpa using hk) = (live s.lookups)[k] := by
        rw [List.getElem_set]; simp [Ne.symm hka]
      rw [← this]; exact List.getElem_mem _
  have hpm : p ∈ live s.lookups := List.mem_of_getElem? hp
  have hRG : ∀ y ∈ live s'.lookups, RowGood s'.config (lifeOf tr y.request.handle) y := by
    intro y hy
    rw [hcfg]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact hkeep.1 (h.rowsGood p hpm)
    · exact h.rowsGood y hy
  have hCG : ∀ xs, QueueProofs.Holds s'.output xs → ∀ y ∈ live s'.lookups, ∀ j (hj : j < S.val),
      j < cntOf y.request → (y.udp_sends.val[j]'(by rw [y.udp_sends.property]; exact hj)).val ≤
        sendCount (recordOfServer tr xs s'.now.val y.request.handle (serverOf y.request j hj)) := by
    intro xs hxs y hy j hj hjc
    rw [hnow]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      have := h.countedGe xs (hq ▸ hxs) p hpm j hj hjc'
      rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq], hreq]
      simp only [hus]; exact this
    · exact h.countedGe xs (hq ▸ hxs) y hy j hj hjc
  have hOK : ∀ xs, QueueProofs.Holds s'.output xs → ∀ y ∈ live s'.lookups,
      y.request.edns = .Required → OptAll (lifeOf tr y.request.handle) y.request.handle ∧
        ∀ r id q opt, Queued.Query y.request.handle r id q opt ∈ xs → opt.isSome := by
    intro xs hxs y hy hreqd
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at hreqd ⊢; exact h.optOk xs (hq ▸ hxs) p hpm hreqd
    · exact h.optOk xs (hq ▸ hxs) y hy hreqd
  have hFL : ∀ xs, QueueProofs.Holds s'.output xs → ∀ hh w, Queued.Failed hh w ∈ xs →
      FailReason s'.config tr hh w s'.now.val := by
    intro xs hxs hh w hm
    rw [hcfg, hnow]; exact h.fails xs (hq ▸ hxs) hh w hm
  have hTG : ∀ xs, QueueProofs.Holds s'.output xs → ∀ y ∈ live s'.lookups, ∀ j (hj : j < S.val),
      j < cntOf y.request → (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
        tcpSends (lifeOf tr y.request.handle) y.request.handle (serverOf y.request j hj) +
          xs.countP (qTcpTo s' y.request.handle (serverOf y.request j hj)) := by
    have hsrc1 : ∀ r, srcOf s' r = srcOf s r := srcOf_congr hconn.2 (by rw [hconn.1])
    have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
      intro hh d; funext x; cases x with
      | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc1]
      | _ => rfl
    intro xs hxs y hy j hj hjc
    rw [hqt]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      have := h.tcpGe xs (hq ▸ hxs) p hpm j hj hjc'
      rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq], hreq]
      simp only [hkeep.2]; exact this
    · exact h.tcpGe xs (hq ▸ hxs) y hy j hj hjc
  refine ⟨hsl, ?_, ?_, ?_, ?_, hnow ▸ h.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRG, hCG, hOK, hFL,
    by unfold connsOf; rw [hconn.1, hconn.2]; exact h.keysOk, hTG⟩
  rotate_left 10
  · intro xs hxs y hy
    rw [hcfg]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]
      have := h.worked xs (hq ▸ hxs) p hpm
      omega
    · exact h.worked xs (hq ▸ hxs) y hy
  · intro xs hxs hh hnl
    rw [hcfg]
    refine h.workCap xs (hq ▸ hxs) hh (fun x hx => ?_)
    obtain ⟨y, hy, hyr, -⟩ := hold x hx
    rw [← hyr]
    exact hnl y hy
  rotate_left 6
  · intro xs hxs y hy j hj hjc
    rw [hnow]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      rw [show serverOf y.request j hj = serverOf p.request j hj by unfold serverOf; rw [hreq], hreq]
      simp only [hus]
      exact h.counted xs (hq ▸ hxs) p hpm j hj hjc'
    · exact h.counted xs (hq ▸ hxs) y hy j hj hjc
  · intro xs hxs y hy d hd
    rw [hnow]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at hd ⊢
      exact h.strays xs (hq ▸ hxs) p hpm d hd
    · exact h.strays xs (hq ▸ hxs) y hy d hd
  · intro y hy j hj hjc
    rw [hcfg]
    rcases hother y hy with rfl | ⟨hy, -⟩
    · have hjc' : j < cntOf p.request := by rw [← hreq]; exact hjc
      simp only [hus]
      exact h.sendsCap p hpm j hj hjc'
    · exact h.sendsCap y hy j hj hjc
  · intro xs hxs hh d hnl
    rw [hnow, hcfg]
    refine h.capped xs (hq ▸ hxs) hh d (fun x hx => ?_)
    obtain ⟨y, hy, hyr, -⟩ := hold x hx
    rw [← hyr]
    exact hnl y hy
  · have hmap : (live s'.lookups).map (fun a => a.request.handle) =
        (live s.lookups).map (fun a => a.request.handle) := by
      rw [hlive]
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_set]
      split
      · rename_i hij; subst hij
        simp [hj0, hreq, hp0]
      · rfl
    have := h.handles
    rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
    rwa [hmap]
  · intro y hy
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact h.begun p (List.mem_of_getElem? hp)
    · exact h.begun y hy
  · intro y hy
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq]; exact h.servers p (List.mem_of_getElem? hp)
    · exact h.servers y hy
  · intro xs hxs hh r' id' q' opt' hm
    obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.queries xs (hq ▸ hxs) hh r' id' q' opt' hm
    obtain ⟨y, hy, hyr, hyc⟩ := hold x hx
    refine ⟨y, hy, by rw [hyr]; exact hxh, by rw [hxq]; unfold questionOf; rw [hyr, hyc],
      fun loc rem he => ?_⟩
    obtain ⟨j, hj, hjc, hje⟩ := hxr loc rem he
    exact ⟨j, hj, by rw [hyr]; exact hjc, by rw [hyr]; exact hje⟩
  · intro xs hxs hh d
    rw [hnow]; exact h.backoff xs (hq ▸ hxs) hh d
  · intro xs hxs y hy j hj hjc t0 ht0
    rw [hnow] at ht0
    rcases hother y hy with rfl | ⟨hy, -⟩
    · rw [hreq] at ht0 hjc
      exact harm xs (hq ▸ hxs) j hj hjc t0 ht0
    · exact h.armed xs (hq ▸ hxs) y hy j hj hjc t0 ht0

theorem qsends_noq (h : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued)
    (hx : ∀ x ∈ xs, isQuery x = false) : xs.filterMap (qsendOf h d now) = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro x hx'
  have := hx x hx'
  cases x <;> simp_all [isQuery, qsendOf]

/-- `replied` for server `k` of the live lookup at position `at_`: with
nothing queued and a reply from that server last in its record, its
next-send time becomes the clock. -/
theorem replied_inv2 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot k : Usize) (h : Inv2 m tr s) (hnq : NoQ s)
    (hat : at_.val < s.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hrep : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ hk : k.val < S.val,
      k.val < cntOf p.request →
      lastSend ((lifeOf tr p.request.handle).filterMap
        (bevOf p.request.handle (serverOf p.request k.val hk))) = none) :
    Ok (reply.Dns.replied s slot k) (fun s' => Inv2 m tr s' ∧ NoQ s') := by
  intro s' h'
  obtain ⟨o, ho, hso, hsL, hrowAt⟩ := rowAt_slot _ _ h.slots at_ slot hat hslot
  have hl : slot.val < s.lookups.rows.val.length := by rw [s.lookups.rows.property]; exact hsL
  set p := s.lookups.rows.val[slot.val]'hl
  have hpl : (live s.lookups)[at_.val]? = some p := by
    rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem]
  obtain ⟨sn, hrs, hsn, hsn'⟩ := DnsEngineTakeReplyServer.replied_spec s slot k p
    (List.getElem?_eq_getElem hl)
  rw [hrs, ok_eq_ok] at h'
  subst h'
  refine ⟨?_, hnq⟩
  refine Inv2.setRow' h ?_ at_.val p { p with server_next := sn } hpl rfl rfl ?_ rfl rfl ?_ rfl
    (Nat.le_refl _) (RowKeeps.of_keep Keep.of) rfl
  · exact h.slots
  · have := set_live s.lookups h.slots slot { p with server_next := sn } at_.val o ho hso
    simp only [hat, ↓reduceIte] at this; exact this
  intro xs hxs j hj hjc t0 ht0
  have hq0 := qsends_noq p.request.handle (serverOf p.request j hj) s.now.val xs (hnq xs hxs)
  by_cases hjk : j = k.val
  · subst hjk
    unfold recordOfServer at ht0
    rw [hq0, List.append_nil, hrep p hpl hj hjc] at ht0
    cases ht0
  · have := h.armed xs hxs p (List.mem_of_getElem? hpl) j hj hjc t0 ht0
    by_cases hkS : k.val < S.val
    · simp only [hsn hkS, List.getElem_set_ne (Ne.symm hjk)]; exact this
    · simp only [hsn' hkS]; exact this

end DnsResolverLog
