import DnsEngine.Lemmas.Resolver.LogRows
import DnsEngine.Lemmas.Resolver.TickInv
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

variable {L S A C Q P X : Usize}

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

theorem countP_qTcp_drop (s : Dns L S A C Q P X) (h hh : U64)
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

theorem countP_qTcp_nonquery (s : Dns L S A C Q P X) (hh : U64)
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
theorem finish_inv2 {m : Nat} {tr : List (LEv S)}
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
    obtain ⟨p, hp, i, _hr37⟩ := h'; obtain ⟨_, i1, _, _hr38⟩ := _hr37
    obtain ⟨credits, _, sl, _hr39⟩ := _hr38; obtain ⟨hsl, i2, _, _hr40⟩ := _hr39
    obtain ⟨q, hq, h'⟩ := _hr40
    obtain ⟨o, _, _, _hr36⟩ := rowAt_slot _ _ h.slots at_ slot hat hslot; obtain ⟨-, hrow⟩ := _hr36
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
      obtain ⟨xs, hxs, zs, _hr35⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr35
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
      obtain ⟨xs, hxs, zs, _hr34⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr34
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
      obtain ⟨xs, hxs, zs, _hr33⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr33
      obtain ⟨h1, h2⟩ := h.optOk xs hxs x (List.mem_of_mem_eraseIdx (hlive ▸ hx)) hreq
      refine ⟨h1, fun r id qq opt hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact h2 r id qq opt (List.mem_filter.mp hm).1
      · exact absurd (hzs _ hm) (by simp [isQuery])
    have hFL : ∀ ys, QueueProofs.Holds q2 ys → ∀ hh w, Queued.Failed hh w ∈ ys →
        FailReason s.config tr hh w s.now.val := by
      intro ys hys hh w hm
      obtain ⟨xs, hxs, zs, _hr32⟩ := hq2 ys hys; obtain ⟨rfl, -, hzf⟩ := _hr32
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
      obtain ⟨xs, hxs, zs, _hr31⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr31
      rw [hlive] at hx
      rw [List.countP_append, countP_qTcp_nonquery s _ _ zs hzs, Nat.add_zero,
        countP_qTcp_drop s _ _ _ xs (hnot x hx)]
      exact h.tcpGe xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc
    refine inv2_frame h (.dns .lookups :: .live :: .dns .output :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_)
    cases f with
    | slots => exact hok
    | handles => simp only [Inv2Fld.holds]; rw [hlive]; exact h.handles.sublist (List.eraseIdx_sublist _ _)
    | begun =>
      intro x hx; simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      exact h.begun x (List.mem_of_mem_eraseIdx hx)
    | servers =>
      intro x hx; simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      exact h.servers x (List.mem_of_mem_eraseIdx hx)
    | queries =>
      intro ys hys hh route id qq opt hm
      obtain ⟨xs, hxs, zs, _hr30⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr30
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hm, hnq⟩ := List.mem_filter.mp hm
        obtain ⟨x, hx, hxh, _hr29⟩ := h.queries xs hxs hh route id qq opt hm; obtain ⟨hxq, hxr⟩ := _hr29
        refine ⟨x, ?_, hxh, ⟨hxq, hxr⟩⟩
        simp only; rw [hlive]
        apply mem_eraseIdx_of_key (f := fun a : Pending S A => a.request.handle) hx hpl
        intro he
        rw [hxh] at he; subst he
        unfold queryOf at hnq; simp at hnq
      · exact absurd (hzs _ hm) (by simp [isQuery])
    | backoff =>
      intro ys hys hh d
      obtain ⟨xs, hxs, zs, _hr28⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr28
      have hb := h.backoff xs hxs hh d
      unfold recordOfServer at hb ⊢
      have hz : ((xs.filter fun x => !queryOf x p.request.handle) ++ zs).filterMap
          (qsendOf hh d s.now.val) = (xs.filter fun x => !queryOf x p.request.handle).filterMap
          (qsendOf hh d s.now.val) := by
        rw [List.filterMap_append]
        have : zs.filterMap (qsendOf hh d s.now.val) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro z hz'
          have hzz := hzs z hz'
          cases z <;> simp [isQuery, qsendOf] at hzz ⊢
        rw [this, List.append_nil]
      simp only [Inv2Fld.holds]
      rw [hz, qsends_drop_query]
      split
      · rw [List.append_nil]; exact BOk.prefix hb
      · exact hb
    | armed =>
      intro ys hys x hx j hj hjc t0 ht0
      obtain ⟨xs, hxs, zs, _hr27⟩ := hq2 ys hys; obtain ⟨rfl, hzs, -⟩ := _hr27
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      have hne := key_ne_of_mem_eraseIdx (f := fun a : Pending S A => a.request.handle)
        h.handles hpl hx
      have hz : ((xs.filter fun x => !queryOf x p.request.handle) ++ zs).filterMap
          (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) =
          xs.filterMap (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) := by
        rw [List.filterMap_append]
        have : zs.filterMap (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro z hz'
          have hzz := hzs z hz'
          cases z <;> simp [isQuery, qsendOf] at hzz ⊢
        rw [this, List.append_nil, qsends_drop_query, ite_eq_right_of_eq_false _ _ (eq_false hne)]
      unfold recordOfServer at ht0
      simp only at ht0
      rw [hz] at ht0
      exact h.armed xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc t0 ht0
    | counted =>
      intro ys hys x hx j hj hjc
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.counted xs hxs x (List.mem_of_mem_eraseIdx hx) j hj hjc
    | strays =>
      intro ys hys x hx d hd
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.strays xs hxs x (List.mem_of_mem_eraseIdx hx) d hd
    | sendsCap =>
      intro x hx j hj hjc
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      exact h.sendsCap x (List.mem_of_mem_eraseIdx hx) j hj hjc
    | capped =>
      intro ys hys hh d hnl
      obtain ⟨xs, hxs, hr⟩ := hrec' ys hys
      simp only [Inv2Fld.holds] at hnl ⊢; rw [hlive] at hnl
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
    | worked =>
      intro ys hys x hx
      obtain ⟨xs, hxs, hr⟩ := hwork' ys hys
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hr]; simp only [hnot x hx, ↓reduceIte]
      exact h.worked xs hxs x (List.mem_of_mem_eraseIdx hx)
    | workCap =>
      intro ys hys hh hnl
      obtain ⟨xs, hxs, hr⟩ := hwork' ys hys
      simp only [Inv2Fld.holds] at hnl ⊢; rw [hlive] at hnl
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
    | rowsGood => exact hRG
    | countedGe => exact hCG
    | optOk => exact hOK
    | fails => exact hFL
    | tcpGe => exact hTG
    | _ => exact absurd hf (by decide)
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## A send -/

/-- The keys and remote ends of a connection table. -/
def connIds (cs : Array Connection C) : List (U64 × Endpoint) :=
  cs.val.map fun c => (c.key, c.remote)

/-- What `touch` leaves as it was. -/
structure TouchSame (s s' : Dns L S A C Q P X) : Prop where
  lookups : s'.lookups = s.lookups
  output : s'.output = s.output
  now : s'.now = s.now
  draw : s'.draw = s.draw
  config : s'.config = s.config
  connection_count : s'.connection_count = s.connection_count
  conn_ids : connIds s'.connections = connIds s.connections

theorem usize_succ_ok (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

/-- `connection_remote` reads only the keys and remote ends. -/
theorem connection_remote_loop_congr (cs cs' : Array Connection C) (count : Usize)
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

theorem srcOf_congr {s s' : Dns L S A C Q P X}
    (hc : s'.connection_count = s.connection_count) (he : connIds s'.connections = connIds s.connections) :
    ∀ r, srcOf s' r = srcOf s r := by
  intro r
  cases r with
  | Udp loc rem => rfl
  | Tcp key =>
    simp only [srcOf, reply.connection_remote, hc]
    rw [connection_remote_loop_congr s.connections s'.connections s.connection_count key he _ none
      0#usize rfl]

theorem keys_congr {s s' : Dns L S A C Q P X}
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

theorem touch_loop_frame (key : U64) :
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
          obtain ⟨c1, back, hmut, _hr26⟩ := h; obtain ⟨at1, -, h⟩ := _hr26
          obtain ⟨s', _hts, rfl⟩ := ih _ at1 r h
          refine ⟨s', {
            lookups := _hts.lookups,
            output := _hts.output,
            now := _hts.now,
            draw := _hts.draw,
            config := _hts.config,
            connection_count := _hts.connection_count,
            conn_ids := _hts.conn_ids.trans ?_ }, rfl⟩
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
    · rw [ok_eq_ok] at h; subst h; exact ⟨s, {
      lookups := rfl,
      output := rfl,
      now := rfl,
      draw := rfl,
      config := rfl,
      connection_count := rfl,
      conn_ids := rfl }, rfl⟩

theorem touch_frame (s : Dns L S A C Q P X) (route : Route) :
    Ok (tick.Dns.touch s route) (TouchSame s) := by
  intro s' h'
  unfold tick.Dns.touch at h'
  split at h'
  · rw [ok_eq_ok] at h'; subst h'; exact {
    lookups := rfl,
    output := rfl,
    now := rfl,
    draw := rfl,
    config := rfl,
    connection_count := rfl,
    conn_ids := rfl }
  · ok_simp h'
    obtain ⟨i, i1, i2, _hr22⟩ := h'; obtain ⟨i3, o, o1, _hr23⟩ := _hr22
    obtain ⟨q, c, sl, _hr24⟩ := _hr23; obtain ⟨s1, a, a1, _hr25⟩ := _hr24; obtain ⟨hl, rfl⟩ := _hr25
    obtain ⟨s2, _hts, he⟩ := touch_loop_frame _ s 0#usize _ hl
    simp only [loopFields', Prod.mk.injEq] at he
    obtain ⟨rfl, hcc, _, _hr19⟩ := he; obtain ⟨_, rfl, _, _hr20⟩ := _hr19
    obtain ⟨rfl, rfl, rfl, _hr21⟩ := _hr20; obtain ⟨-, rfl, -⟩ := _hr21
    exact {
      lookups := _hts.lookups,
      output := _hts.output,
      now := _hts.now,
      draw := _hts.draw,
      config := _hts.config,
      connection_count := (by simp only; rw [hcc]; exact _hts.connection_count),
      conn_ids := _hts.conn_ids }

/-- `record` counts one more send to `server` over the lookup's transport. -/
theorem record_udp (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) (hs : server.val < S.val)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    ∀ j (hj : j < S.val), (p'.udp_sends.val[j]'(by rw [p'.udp_sends.property]; exact hj)).val =
      (p.udp_sends.val[j]'(by rw [p.udp_sends.property]; exact hj)).val +
        (if j = server.val ∧ p.tcp = false then 1 else 0) := by
  intro j hj
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, _hr14⟩ := h; obtain ⟨i, _, a1, _hr15⟩ := _hr14
  obtain ⟨i1, hsent, p2, _hr16⟩ := _hr15; obtain ⟨h2, b, _, _hr17⟩ := _hr16
  obtain ⟨i2, _, i3, _hr18⟩ := _hr17; obtain ⟨hi3, hfin⟩ := _hr18
  obtain ⟨sn, hfin⟩ := DnsResolverInv.arm_server_frame _ _ _ hfin
  have e3 : p'.udp_sends = p2.udp_sends := by rw [hfin]
  obtain ⟨_, _, hu1, _hr13⟩ := DnsResolverInv.rotate_frame p server retry all_in p1 h1
  obtain ⟨-, -, htcp1⟩ := _hr13
  have hcnt2 := (DnsResolverInv.count_send_spec _ server hs p2 h2).counts
  simp only at hcnt2
  obtain ⟨d1, -⟩ := hcnt2 j hj
  simp only [e3, d1, hu1, htcp1]

/-- `record` counts one more TCP send to `server` for a lookup over TCP. -/
theorem record_tcp (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) (hs : server.val < S.val)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    ∀ j (hj : j < S.val), (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
      (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val +
        (if j = server.val ∧ p.tcp = true then 1 else 0) := by
  intro j hj
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, _hr8⟩ := h; obtain ⟨i, _, a1, _hr9⟩ := _hr8; obtain ⟨i1, hsent, p2, _hr10⟩ := _hr9
  obtain ⟨h2, b, _, _hr11⟩ := _hr10; obtain ⟨i2, _, i3, _hr12⟩ := _hr11; obtain ⟨hi3, hfin⟩ := _hr12
  obtain ⟨sn, hfin⟩ := DnsResolverInv.arm_server_frame _ _ _ hfin
  have e3 : p'.tcp_sends = p2.tcp_sends := by rw [hfin]
  obtain ⟨_, _, _, _hr7⟩ := DnsResolverInv.rotate_frame p server retry all_in p1 h1
  obtain ⟨ht1, -, htcp1⟩ := _hr7
  have hcnt2 := (DnsResolverInv.count_send_spec _ server hs p2 h2).counts
  simp only at hcnt2
  obtain ⟨-, d2⟩ := hcnt2 j hj
  simp only [e3, d2, ht1, htcp1]

/-- `record` uses one unit of the lookup's work. -/
theorem record_remaining (p p' : Pending S A) (server : Usize) (attempt : Attempt)
    (delay : U64) (retry : U32) (all_in : Bool) (hs : server.val < S.val)
    (h : lookup.record p server attempt delay retry all_in = ok p') :
    p'.remaining.val + 1 = p.remaining.val := by
  unfold lookup.record at h
  ok_simp h
  obtain ⟨p1, h1, a, _hr2⟩ := h; obtain ⟨i, _, a1, _hr3⟩ := _hr2; obtain ⟨i1, hsent, p2, _hr4⟩ := _hr3
  obtain ⟨h2, b, _, _hr5⟩ := _hr4; obtain ⟨i2, _, i3, _hr6⟩ := _hr5; obtain ⟨hi3, hfin⟩ := _hr6
  obtain ⟨sn, hfin⟩ := DnsResolverInv.arm_server_frame _ _ _ hfin
  have e5 : p'.remaining = i3 := by rw [hfin]
  obtain ⟨_, _, _, _hr1⟩ := DnsResolverInv.rotate_frame p server retry all_in p1 h1
  obtain ⟨-, hr1, -⟩ := _hr1
  have hr2 := (DnsResolverInv.count_send_spec _ server hs p2 h2).remaining
  simp only at hr2
  rw [e5, DnsResolverInv.u32_pred hi3, hr2, hr1]


end DnsResolverLog
