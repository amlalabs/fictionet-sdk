import DnsEngine.Lemmas.Resolver.LogRows
import DnsEngine.Effect.Dns.Pushed
import DnsEngine.Lemmas.Resolver.TickInv
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.TakeReply.Server
import DnsEngine.Effect.Tick.Finish
import DnsEngine.Effect.Dns.Enqueue
import DnsEngine.Effect.Reply.ConnectionRemote
import DnsEngine.Effect.Tick.Touch
import DnsEngine.Effect.Table.DropWhere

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

/-- The queue after `finish`: the old one, holding `xs`, without the lookup's
queries, then `zs`, which holds no query and only the lookup's failure. -/
structure FinishQueue (old : fictionet_core.queue.Queue Queued Q) (ys xs zs : List Queued)
    (handle : U64) (why : Failure) : Prop where
  held : QueueProofs.Holds old xs
  split : ys = (xs.filter fun x => !queryOf x handle) ++ zs
  noQuery : ∀ z ∈ zs, isQuery z = false
  failed : ∀ z ∈ zs, z = Queued.Failed handle why

/-- `finish`: the lookup at position `at_` leaves the live rows, its queued
queries leave the queue and its result is queued. -/
theorem finish_inv2 {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ : Usize) (why : Failure) (h : Inv2 m tr s)
    (hat : at_.val < s.lookups.count.val) (hQ : ∃ xs, QueueProofs.Holds s.output xs)
    (hwhy : ∀ p, (live s.lookups)[at_.val]? = some p →
      FailReason s.config tr p.request.handle why s.now.val) :
    Ok (tick.Dns.finish s at_ why) (Inv2 m tr) := by
  intro s' h'
  match (DnsEffect.Tick.finish_effect _ _ _ _).mp h' with
  | .outside .. => exact h
  | .failed (slot := slot) (row := p) (lookups := sl) (q := q) (find := hslot) (read := hp) (remove := hsl) (drop := hq) (enqueue := h') .. =>
    have hsa := rowAt_slot _ _ h.slots at_ slot hat hslot; obtain ⟨o, _, _⟩ := hsa.order; have hrow := hsa.row
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ hp
    have hpl : (live s.lookups)[at_.val]? = some
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
      rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true hat), hrow,
        List.getElem?_eq_getElem]
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
    obtain ⟨hok, hlive⟩ := remove_at_live _ _ _ h.slots at_ hat hsl
    obtain ⟨res, q2, hpush, rfl⟩ := (DnsEffect.Dns.enqueue_effect _ _ _).mp h'
    have hpush : fictionet_core.queue.Queue.push q (Queued.Failed p.request.handle why) =
        ok (res, q2) := hpush
    -- the queue: the old one without the lookup's queries, and its result
    have hq2 : ∀ ys, QueueProofs.Holds q2 ys → ∃ xs zs,
        FinishQueue s.output ys xs zs p.request.handle why := by
      intro ys hys
      obtain ⟨xs, hxs⟩ := hQ
      have hh' : QueueProofs.Holds q (xs.filter fun x => !queryOf x p.request.handle) :=
        DnsEffect.Table.DropWalk.holds ((DnsEffect.Table.drop_where_effect _ _ _ _).mp hq) hxs
          (fun x _ => DnsEngineCancel.queryOf_test p.request.handle x)
      obtain ⟨po⟩ := DnsEffect.Dns.push_named q _ hh'
        (Queued.Failed p.request.handle why)
      match po with
      | { r := b, q' := q3, run := hpush', pushed := hcase } =>
      rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
      obtain ⟨-, rfl⟩ := hpush'
      cases hcase with
      | stored _ _ h3 =>
        exact ⟨xs, [Queued.Failed p.request.handle why],
          { held := hxs, split := QueueProofs.holds_unique _ _ _ hys h3,
            noQuery := fun z hz => (by simp at hz; subst hz; rfl),
            failed := fun z hz => by simpa using hz }⟩
      | full _ _ h3 =>
        subst h3
        exact ⟨xs, [],
          { held := hxs, split := (by simpa using QueueProofs.holds_unique _ _ _ hys hh'),
            noQuery := fun z hz => (by cases hz), failed := fun z hz => (by cases hz) }⟩
    -- each server's record: the old one, without the queued queries of the lookup
    have hrec' : ∀ ys, QueueProofs.Holds q2 ys → ∃ xs, QueueProofs.Holds s.output xs ∧
        ∀ hh d, recordOfServer tr ys s.now.val hh d = if hh = p.request.handle then
          (lifeOf tr hh).filterMap (bevOf hh d) else recordOfServer tr xs s.now.val hh d := by
      intro ys hys
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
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
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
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
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
      obtain ⟨h1, h2⟩ := h.optOk xs hxs x (List.mem_of_mem_eraseIdx (hlive ▸ hx)) hreq
      refine ⟨h1, fun r id qq opt hm => ?_⟩
      rcases List.mem_append.mp hm with hm | hm
      · exact h2 r id qq opt (List.mem_filter.mp hm).1
      · exact absurd (hzs _ hm) (by simp [isQuery])
    have hFL : ∀ ys, QueueProofs.Holds q2 ys → ∀ hh w, Queued.Failed hh w ∈ ys →
        FailReason s.config tr hh w s.now.val := by
      intro ys hys hh w hm
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzf := fq.failed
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
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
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
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨hm, hnq⟩ := List.mem_filter.mp hm
        obtain ⟨x, hx, xq⟩ := h.queries xs hxs hh route id qq opt hm; have hxh := xq.handle
        refine ⟨x, ?_, ?_⟩
        · simp only; rw [hlive]
          apply mem_eraseIdx_of_key (f := fun a : Pending S A => a.request.handle) hx hpl
          intro he
          rw [hxh] at he; subst he
          unfold queryOf at hnq; simp at hnq
        · exact xq
      · exact absurd (hzs _ hm) (by simp [isQuery])
    | backoff =>
      intro ys hys hh d
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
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
      obtain ⟨xs, zs, fq⟩ := hq2 ys hys
      have hxs := fq.held
      obtain rfl := fq.split
      have hzs := fq.noQuery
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

theorem srcOf_congr {s s' : Dns L S A C Q P X}
    (hc : s'.connection_count = s.connection_count) (he : connIds s'.connections = connIds s.connections) :
    ∀ r, srcOf s' r = srcOf s r := by
  intro r
  cases r with
  | Udp loc rem => rfl
  | Tcp key =>
    simp only [srcOf, DnsEffect.Reply.connection_remote_eq, hc,
      DnsEffect.Reply.connectionRemoteOf_congr s.connection_count key he]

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

theorem touch_frame (s : Dns L S A C Q P X) (route : Route) :
    Ok (tick.Dns.touch s route) (TouchSame s) := by
  intro s' h'
  have run := (DnsEffect.Tick.touch_effect s s' route).mp h'
  have same := run.same
  exact {
    lookups := same .lookups (by decide),
    output := same .output (by decide),
    now := same .now (by decide),
    draw := same .draw (by decide),
    config := same .config (by decide),
    connection_count := same .connection_count (by decide),
    conn_ids := run.keys }

end DnsResolverLog
