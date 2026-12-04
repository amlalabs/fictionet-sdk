import DnsEngine.Top.Resolver.LogCall.Events

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
open DnsResolverInv DnsEngineCancel
open Classical

variable {B : Type} {L S A C Q P X R : Usize}

/-! ## Events that begin nothing, and the work a call spent -/

theorem eq_of_pairwise_key {α β : Type} {f : α → β} {l : List α}
    (hd : l.Pairwise (fun a b => f a ≠ f b)) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (he : f a = f b) :
    a = b := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at hd
    rcases List.mem_cons.mp ha with hax | ha'
    · rcases List.mem_cons.mp hb with hbx | hb'
      · rw [hax, hbx]
      · subst hax; exact absurd he (hd.1 _ hb')
    · rcases List.mem_cons.mp hb with hbx | hb'
      · subst hbx; exact absurd he.symm (hd.1 _ ha')
      · exact ih hd.2 ha' hb'

theorem remOf_eq (s : Dns L S A C Q P X)
    (hd : (live s.lookups).Pairwise (fun a b => a.request.handle ≠ b.request.handle))
    (p : Pending S A) (hp : p ∈ live s.lookups) : remOf s p.request.handle = p.remaining.val := by
  unfold remOf
  have hs : ((live s.lookups).find? (fun x => decide (x.request.handle = p.request.handle))).isSome :=
    List.find?_isSome.mpr ⟨p, hp, by simp⟩
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hs
  rw [hq]
  have hqm := List.mem_of_find?_eq_some hq
  have hqh : q.request.handle = p.request.handle := by simpa using List.find?_some hq
  rw [eq_of_pairwise_key (f := fun a : Pending S A => a.request.handle) hd hqm hp hqh]

theorem spends_works (s0 s : Dns L S A C Q P X) (hh : U64) :
    ∀ (l : List (Pending S A)), l.Pairwise (fun a b => a.request.handle ≠ b.request.handle) →
    (l.flatMap fun p' =>
      if ∃ p ∈ live s0.lookups, p.request.handle = p'.request.handle then
        List.replicate (wst s0 p'.request.handle - wst s p'.request.handle) (.spend p'.request.handle)
      else ([] : List (LEv S))).countP (LEv.worksFor hh) =
    if (∃ p' ∈ l, p'.request.handle = hh) ∧ (∃ p ∈ live s0.lookups, p.request.handle = hh) then
      wst s0 hh - wst s hh else 0 := by
  intro l
  induction l with
  | nil => intro _; simp
  | cons x l ih =>
    intro hd
    rw [List.pairwise_cons] at hd
    rw [List.flatMap_cons, List.countP_append, ih hd.2]
    have hrep : ∀ (n : Nat) (h' : U64), (List.replicate n (LEv.spend h' : LEv S)).countP (LEv.worksFor hh) =
        if h' = hh then n else 0 := by
      intro n h'
      rw [List.countP_replicate]
      by_cases he : h' = hh <;> simp [he, LEv.worksFor, LEv.queryOf, LEv.isSpend]
    by_cases hx : x.request.handle = hh
    · subst hx
      have hnl : ¬ ∃ p' ∈ l, p'.request.handle = x.request.handle :=
        fun ⟨p', hp', he⟩ => hd.1 p' hp' he.symm
      split
      · rename_i hc
        rw [hrep]; simp [hnl, hc]
      · rename_i hc
        simp [hnl, hc]
    · have hxc : (if ∃ p ∈ live s0.lookups, p.request.handle = x.request.handle then
          List.replicate (wst s0 x.request.handle - wst s x.request.handle) (.spend x.request.handle)
          else ([] : List (LEv S))).countP (LEv.worksFor hh) = 0 := by
        split
        · rw [hrep]; simp [hx]
        · rfl
      rw [hxc, Nat.zero_add]
      congr 1
      apply propext
      constructor
      · rintro ⟨⟨p', hp', he⟩, h2⟩; exact ⟨⟨p', List.mem_cons_of_mem _ hp', he⟩, h2⟩
      · rintro ⟨⟨p', hp', he⟩, h2⟩
        rcases List.mem_cons.mp hp' with rfl | hp'
        · exact absurd he hx
        · exact ⟨⟨p', hp', he⟩, h2⟩

theorem spends_nb {d : Dns.Endpoint} (s0 s : Dns L S A C Q P X) (hh : U64) :
    ∀ e ∈ spendsOf s0 s, e.begins hh = false ∧ bevOf hh d e = none ∧ e.time? = none ∧
      e.endsFor hh = false := by
  intro e he
  unfold spendsOf at he
  obtain ⟨p', -, he⟩ := List.mem_flatMap.mp he
  split at he
  · obtain ⟨-, rfl⟩ := List.mem_replicate.mp he
    exact ⟨rfl, rfl, rfl, rfl⟩
  · cases he

/-- Events that carry no time, begin nothing, are no record entry and no
work, and end no live lookup keep `K`. -/
theorem K.tail {m : Nat} {tr ev : List (LEv S)} {s : Dns L S A C Q P X}
    (h : K m tr s)
    (hev : ∀ e ∈ ev, e.time? = none ∧ (∀ hh, e.begins hh = false ∧ e.worksFor hh = false ∧
      ∀ d, bevOf hh d e = none) ∧ ∀ p ∈ live s.lookups, e.endsFor p.request.handle = false) :
    K m (tr ++ ev) s := by
  obtain ⟨hi, xs, hxs⟩ := h
  have hlife : ∀ hh, lifeOf (tr ++ ev) hh = lifeOf tr hh ++ ev :=
    fun hh => lifeOf_append_nb _ _ hh (fun e he => ((hev e he).2.1 hh).1)
  have hrec : ∀ ys hh d t, recordOfServer (tr ++ ev) ys t hh d = recordOfServer tr ys t hh d := by
    intro ys hh d t
    unfold recordOfServer
    rw [hlife, List.filterMap_append, List.filterMap_eq_nil_iff.mpr
      (fun e he => ((hev e he).2.1 hh).2.2 d), List.append_nil]
  have hwork : ∀ ys hh, workOf (tr ++ ev) ys hh = workOf tr ys hh := by
    intro ys hh
    have h0 : ev.countP (LEv.worksFor hh) = 0 :=
      List.countP_eq_zero.mpr (fun e he => by rw [((hev e he).2.1 hh).2.1]; decide)
    unfold workOf
    rw [hlife, List.countP_append, h0, Nat.add_zero]
  have _hext6 := hi.ext6 ev (fun e he p _ => ((hev e he).2.1 _).1)
    (fun e he => by
      have := (hev e he).1
      cases e <;> simp_all [LEv.isOut, LEv.time?])
  have e1 := _hext6.rows_good; have e2 := _hext6.udp_sends_le; have e3 := _hext6.edns_required; have e4 := _hext6.fail_reason
  have e5 := _hext6.conns_distinct; have e6 := _hext6.tcp_sends_le
  refine ⟨{
    slots := hi.slots,
    handles := hi.handles,
    begun := (fun p hp => ?_),
    servers := hi.servers,
    queries := hi.queries,
    clock := (fun e he t ht => ?_),
    backoff := (fun ys hys hh d => ?_),
    armed := (fun ys hys p hp j hj hjc t0 ht0 => ?_),
    counted := (fun ys hys p hp j hj hjc => ?_),
    strays := (fun ys hys p hp d hd => ?_),
    sendsCap := hi.sendsCap,
    capped := (fun ys hys hh d hnl => ?_),
    worked := (fun ys hys p hp => ?_),
    workCap := (fun ys hys hh hnl => ?_),
    rowsGood := e1,
    countedGe := e2,
    optOk := e3,
    fails := e4,
    keysOk := e5,
    tcpGe := e6 }, xs, hxs⟩
  · rw [lastBegin_append_nb _ _ _ (fun e he => ((hev e he).2.1 _).1)]
    refine ⟨(hi.begun p hp).1, ?_⟩
    have h0 : ev.any (LEv.endsFor p.request.handle) = false :=
      List.any_eq_false.mpr (fun e he => by rw [(hev e he).2.2 p hp]; decide)
    unfold endedIn
    rw [hlife, List.any_append, h0, Bool.or_false]
    exact (hi.begun p hp).2
  · rcases List.mem_append.mp he with he | he
    · exact hi.clock e he t ht
    · rw [(hev e he).1] at ht; cases ht
  · rw [hrec]; exact hi.backoff ys hys hh d
  · rw [hrec] at ht0; exact hi.armed ys hys p hp j hj hjc t0 ht0
  · rw [hrec]; exact hi.counted ys hys p hp j hj hjc
  · rw [hrec]; exact hi.strays ys hys p hp d hd
  · rw [hrec]; exact hi.capped ys hys hh d hnl
  · rw [hwork]; exact hi.worked ys hys p hp
  · rw [hwork]; exact hi.workCap ys hys hh hnl

theorem K.ends {m : Nat} {tr : List (LEv S)} {s0 s : Dns L S A C Q P X}
    (h : K m tr s) : K m (tr ++ endsOf s0 s) s := by
  refine K.tail h (fun e he => ?_)
  unfold endsOf at he
  obtain ⟨p, -, he⟩ := List.mem_filterMap.mp he
  split at he
  · cases he
  · rename_i hn
    cases he
    refine ⟨rfl, fun hh => ⟨rfl, rfl, fun d => rfl⟩, fun p' hp' => ?_⟩
    simp only [LEv.endsFor, decide_eq_false_iff_not]
    intro he; exact hn ⟨p', hp', he.symm⟩

/-- The work a call spent, appended after its other events, keeps `K`, when
those events began none of the lookups that lived through the call and
count no work of theirs. -/
theorem K.spends {m : Nat} {tr ev : List (LEv S)}
    {s0 s : Dns L S A C Q P X} (h0 : K m tr s0) (h : K m (tr ++ ev) s)
    (hev : ∀ hh, (∃ p ∈ live s0.lookups, p.request.handle = hh) → ∀ e ∈ ev,
      e.begins hh = false ∧ e.worksFor hh = false)
    (hcfg : s.config = s0.config) :
    K m (tr ++ ev ++ spendsOf s0 s) s := by
  obtain ⟨hi, xs, hxs⟩ := h
  have hlife : ∀ hh, lifeOf (tr ++ ev ++ spendsOf s0 s) hh = lifeOf (tr ++ ev) hh ++ spendsOf s0 s :=
    fun hh => lifeOf_append_nb _ _ hh (fun e he => (spends_nb (d := ⟨[], 0⟩) s0 s hh e he).1)
  have hrec : ∀ ys hh d t, recordOfServer (tr ++ ev ++ spendsOf s0 s) ys t hh d =
      recordOfServer (tr ++ ev) ys t hh d := by
    intro ys hh d t
    unfold recordOfServer
    rw [hlife, List.filterMap_append, List.filterMap_eq_nil_iff.mpr
      (fun e he => (spends_nb (d := d) s0 s hh e he).2.1), List.append_nil]
  have hwork : ∀ ys hh, workOf (tr ++ ev ++ spendsOf s0 s) ys hh =
      workOf (tr ++ ev) ys hh + (spendsOf s0 s).countP (LEv.worksFor hh) := by
    intro ys hh
    unfold workOf
    rw [hlife, List.countP_append]
    omega
  have hsp : ∀ hh, (spendsOf s0 s).countP (LEv.worksFor hh) =
      if (∃ p' ∈ live s.lookups, p'.request.handle = hh) ∧
        (∃ p ∈ live s0.lookups, p.request.handle = hh) then wst s0 hh - wst s hh else 0 :=
    fun hh => spends_works s0 s hh _ hi.handles
  have _hext6 := hi.ext6 (spendsOf s0 s)
    (fun e he p _ => (spends_nb (d := ⟨[], 0⟩) s0 s _ e he).1)
    (fun e he => by
      have := (spends_nb (d := ⟨[], 0⟩) s0 s 0#u64 e he).2.2.1
      cases e <;> simp_all [LEv.isOut, LEv.time?])
  have e1 := _hext6.rows_good; have e2 := _hext6.udp_sends_le; have e3 := _hext6.edns_required; have e4 := _hext6.fail_reason
  have e5 := _hext6.conns_distinct; have e6 := _hext6.tcp_sends_le
  refine ⟨{
    slots := hi.slots,
    handles := hi.handles,
    begun := (fun p hp => ?_),
    servers := hi.servers,
    queries := hi.queries,
    clock := (fun e he t ht => ?_),
    backoff := (fun ys hys hh d => ?_),
    armed := (fun ys hys p hp j hj hjc t0 ht0 => ?_),
    counted := (fun ys hys p hp j hj hjc => ?_),
    strays := (fun ys hys p hp d hd => ?_),
    sendsCap := hi.sendsCap,
    capped := (fun ys hys hh d hnl => ?_),
    worked := (fun ys hys p hp => ?_),
    workCap := (fun ys hys hh hnl => ?_),
    rowsGood := e1,
    countedGe := e2,
    optOk := e3,
    fails := e4,
    keysOk := e5,
    tcpGe := e6 }, xs, hxs⟩
  · rw [lastBegin_append_nb _ _ _ (fun e he => (spends_nb (d := ⟨[], 0⟩) s0 s _ e he).1)]
    refine ⟨(hi.begun p hp).1, ?_⟩
    have h0 : (spendsOf s0 s).any (LEv.endsFor p.request.handle) = false :=
      List.any_eq_false.mpr (fun e he => by
        obtain ⟨-, -, -, hend⟩ := spends_nb (d := ⟨[], 0⟩) s0 s p.request.handle e he
        rw [hend]; decide)
    unfold endedIn
    rw [hlife, List.any_append, h0, Bool.or_false]
    exact (hi.begun p hp).2
  · rcases List.mem_append.mp he with he | he
    · exact hi.clock e he t ht
    · rw [(spends_nb (d := ⟨[], 0⟩) s0 s 0#u64 e he).2.2.1] at ht; cases ht
  · rw [hrec]; exact hi.backoff ys hys hh d
  · rw [hrec] at ht0; exact hi.armed ys hys p hp j hj hjc t0 ht0
  · rw [hrec]; exact hi.counted ys hys p hp j hj hjc
  · rw [hrec]; exact hi.strays ys hys p hp d hd
  · rw [hrec]; exact hi.capped ys hys hh d hnl
  · rw [hwork, hsp]
    have hw1 := hi.worked ys hys p hp
    split
    · rename_i hc
      obtain ⟨-, p0, hp0, hp0h⟩ := hc
      obtain ⟨hi0, xs0, hxs0⟩ := h0
      have hw0 := hi0.worked xs0 hxs0 p0 hp0
      have hev0 : ev.countP (LEv.worksFor p.request.handle) = 0 :=
        List.countP_eq_zero.mpr (fun e he => by rw [(hev _ ⟨p0, hp0, hp0h⟩ e he).2]; decide)
      have hl0 : workOf (tr ++ ev) ys p.request.handle =
          (lifeOf tr p.request.handle).countP (LEv.worksFor p.request.handle) +
            ys.countP (qIs p.request.handle) := by
        unfold workOf
        rw [lifeOf_append_nb _ _ _ (fun e he => (hev _ ⟨p0, hp0, hp0h⟩ e he).1), List.countP_append,
          hev0, Nat.add_zero]
      have hws0 : wst s0 p.request.handle = xs0.countP (qIs p.request.handle) + p0.remaining.val := by
        unfold wst; rw [qOf_eq hxs0, ← hp0h, remOf_eq s0 hi0.handles p0 hp0]
      have hws : wst s p.request.handle = ys.countP (qIs p.request.handle) + p.remaining.val := by
        unfold wst; rw [qOf_eq hys, remOf_eq s hi.handles p hp]
      rw [hp0h] at hw0
      unfold workOf at hw0
      rw [hl0] at hw1 ⊢
      rw [hws0, hws, hcfg]
      rw [hcfg] at hw1
      omega
    · omega
  · rw [hwork, hsp, ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨⟨p, hp, he⟩, _⟩ => hnl p hp he))]
    exact hi.workCap ys hys hh hnl

/-- An admitted request whose lookup does not live keeps `K`, with its begin
event: no live lookup has its handle. -/
theorem K.begin_dead {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (req : Lookup S) (h : K m tr s)
    (hfree : ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle) :
    K m (tr ++ [.begin req]) s := by
  obtain ⟨hi, xs0, hxs0⟩ := h
  have hnoq : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, qIs req.handle x = false := by
    intro xs hxs x hx
    cases x with
    | Query h' r id q opt =>
      simp only [qIs, decide_eq_false_iff_not]
      rintro rfl
      obtain ⟨z, hz, hzh, -⟩ := hi.queries xs hxs _ _ id q opt hx
      exact hfree z hz hzh
    | _ => rfl
  have hqs : ∀ xs, QueueProofs.Holds s.output xs → ∀ d t,
      xs.filterMap (qsendOf req.handle d t) = [] := by
    intro xs hxs d t
    rw [List.filterMap_eq_nil_iff]
    intro x hx
    have := hnoq xs hxs x hx
    cases x with
    | Query h' r id q opt =>
      cases r with
      | Udp loc rem =>
        simp only [qIs, decide_eq_false_iff_not] at this
        simp [qsendOf, this]
      | Tcp k => rfl
    | _ => rfl
  have hrec : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d t,
      recordOfServer (tr ++ [.begin req]) xs t hh d =
        if hh = req.handle then [] else recordOfServer tr xs t hh d := by
    intro xs hxs hh d t
    unfold recordOfServer
    rw [lifeOf_snoc]
    by_cases hhe : hh = req.handle
    · subst hhe
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [LEv.begins])), hqs xs hxs d t]
      simp
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [LEv.begins, Ne.symm hhe])),
        List.filterMap_append]
      simp [hhe, bevOf]
  have hwork : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh,
      workOf (tr ++ [.begin req]) xs hh = if hh = req.handle then 0 else workOf tr xs hh := by
    intro xs hxs hh
    unfold workOf
    rw [lifeOf_snoc]
    by_cases hhe : hh = req.handle
    · subst hhe
      rw [ite_eq_left_of_eq_true _ _ (eq_true (by simp [LEv.begins]))]
      simp only [↓reduceIte, List.countP_nil, Nat.zero_add]
      exact List.countP_eq_zero.mpr (fun x hx => by rw [hnoq xs hxs x hx]; decide)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (by simp [LEv.begins, Ne.symm hhe]))]
      simp [hhe, List.countP_append, LEv.worksFor, LEv.queryOf, LEv.isSpend]
  have _hext6 := hi.ext6 [.begin req]
    (fun e he p hp => by simp at he; subst he; simp [LEv.begins, Ne.symm (hfree p hp)])
    (by simp [LEv.isOut])
  have e1 := _hext6.rows_good; have e2 := _hext6.udp_sends_le; have e3 := _hext6.edns_required; have e4 := _hext6.fail_reason
  have e5 := _hext6.conns_distinct; have e6 := _hext6.tcp_sends_le
  refine ⟨{
    slots := hi.slots,
    handles := hi.handles,
    begun := (fun p hp => ?_),
    servers := hi.servers,
    queries := hi.queries,
    clock := (fun e he t ht => ?_),
    backoff := (fun xs hxs hh d => ?_),
    armed := (fun xs hxs p hp j hj hjc t0 ht0 => ?_),
    counted := (fun xs hxs p hp j hj hjc => ?_),
    strays := (fun xs hxs p hp d hd => ?_),
    sendsCap := hi.sendsCap,
    capped := (fun xs hxs hh d hnl => ?_),
    worked := (fun xs hxs p hp => ?_),
    workCap := (fun xs hxs hh hnl => ?_),
    rowsGood := e1,
    countedGe := e2,
    optOk := e3,
    fails := e4,
    keysOk := e5,
    tcpGe := e6 }, xs0, hxs0⟩
  · rw [lastBegin_snoc, endedIn_snoc]
    simp only [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (hfree p hp)))]
    simp [LEv.begins, LEv.endsFor, Ne.symm (hfree p hp), (hi.begun p hp).1, (hi.begun p hp).2]
  · rcases List.mem_append.mp he with he | he
    · exact hi.clock e he t ht
    · simp at he; subst he; cases ht
  · rw [hrec xs hxs]
    split
    · intro k t hk; simp at hk
    · exact hi.backoff xs hxs hh d
  · rw [hrec xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))] at ht0
    exact hi.armed xs hxs p hp j hj hjc t0 ht0
  · rw [hrec xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))]
    exact hi.counted xs hxs p hp j hj hjc
  · rw [hrec xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))]
    exact hi.strays xs hxs p hp d hd
  · rw [hrec xs hxs]
    split
    · simp
    · exact hi.capped xs hxs hh d hnl
  · rw [hwork xs hxs, ite_eq_right_of_eq_false _ _ (eq_false (hfree p hp))]
    exact hi.worked xs hxs p hp
  · rw [hwork xs hxs]
    split
    · exact Nat.zero_le _
    · exact hi.workCap xs hxs hh hnl

theorem handle_used (s : Dns L S A C Q P X) (req : Lookup S)
    (h : ∃ p ∈ live s.lookups, p.request = req) : ∃ p ∈ live s.lookups, p.request.handle = req.handle := by
  obtain ⟨p, hp, rfl⟩ := h; exact ⟨p, hp, rfl⟩

/-- A `Lookup` input keeps `K`, with the begin event when the engine admitted
the request, and its end when its lookup does not live. -/
theorem lookup_K {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (out : Option Output) (s' : Dns L S A C Q P X)
    (h : K m tr s) (hS : S.val ≤ 64) (hl : Dns.lookup s req = ok (out, s')) :
    K m (tr ++ beginsOf s req s') s' := by
  have hdead : ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) →
      ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle := fun hn p hp he => hn ⟨p, hp, he⟩
  -- the begin and, when the lookup does not live, its end
  have hboth : ∀ s1 : Dns L S A C Q P X, K m (tr ++ [.begin req]) s1 →
      (∀ p ∈ live s1.lookups, p.request.handle ≠ req.handle) →
      K m (tr ++ (.begin req :: [.ended req.handle])) s1 := by
    intro s1 hk hn
    have := K.tail (ev := [.ended req.handle]) hk (fun e he => by
      simp at he; subst he
      exact ⟨rfl, fun hh => ⟨rfl, rfl, fun d => rfl⟩, fun p hp => by
        simp only [LEv.endsFor, decide_eq_false_iff_not]; exact fun he => hn p hp he.symm⟩)
    simpa using this
  unfold beginsOf
  unfold Dns.lookup at hl
  ok_simp hl
  obtain ⟨b, hb, hl⟩ := hl
  split at hl
  · rw [ok_eq_ok, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    split
    · rename_i hc
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p, hp, he⟩ => hc.1 ⟨p, hp, he⟩))]
      exact hboth s (K.begin_dead req h (hdead hc.1)) (hdead hc.1)
    · rw [List.append_nil]; exact h
  · rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hfree := handle_free s req.handle h.1.slots hb
    have hnb : ¬ (∃ p ∈ live s.lookups, p.request.handle = req.handle) :=
      fun ⟨p, hp, he⟩ => hfree p hp he
    ok_simp hl
    obtain ⟨b1, hb1, hl⟩ := hl
    split at hl
    · ok_simp hl
      obtain ⟨s1, hs1, hl⟩ := hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      unfold Dns.admit at hs1
      ok_simp hs1
      obtain ⟨bv, hbv, hs1⟩ := hs1
      have hroom : Dns.lookup_room s = ok true := by rw [hb1]; simp_all
      have henq : ∀ x, Dns.enqueue s x = ok s1 → live s1.lookups = live s.lookups := by
        intro x hx
        unfold Dns.enqueue at hx; ok_simp hx; obtain ⟨res, q2, -, rfl⟩ := hx; rfl
      split at hs1
      · rename_i hvt
        subst hvt
        rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hnb, hroom, hbv⟩)]
        have hK0 := K.begin_dead req h hfree
        split at hs1
        · rename_i hdl
          have hl1 := henq _ hs1
          rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p, hp, he⟩ => hfree p (hl1 ▸ hp) he))]
          -- RFC 1034 5.2.1: the client's deadline passed before the lookup began
          refine hboth s1 (K.enqueue _ _ rfl hK0 (fun hh why he => ?_) s1 hs1)
            (fun p hp => hfree p (hl1 ▸ hp))
          simp only [Queued.Failed.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          refine Or.inr ⟨tr ++ [.begin req], List.prefix_refl _, req, ⟨by
            rw [lastBegin_snoc]; simp, ?_⟩⟩
          simp only [FailOk]
          scalar_tac
        · rcases begin_inv2 s req h hbv hfree hS s1 hs1 with ⟨hK, p1, hp1, ⟨hp1r, -⟩⟩ | rfl
          · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨p1, hp1, by rw [hp1r]⟩)]
            simpa using hK
          · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p, hp, he⟩ => hfree p hp he))]
            exact hboth _ hK0 hfree
      · rename_i hvf
        have hbv' : bv = false := by simpa using hvf
        subst hbv'
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, _, hv⟩ => by rw [hbv] at hv; simp at hv)),
          List.append_nil]
        exact K.enqueue _ _ rfl h (fun hh why he => Or.inl (by
          simp only [Queued.Failed.injEq] at he; exact he.2.symm)) s1 hs1
    · rename_i hb1f
      rw [ok_eq_ok, Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      have hb1' : b1 = false := by simpa using hb1f
      subst hb1'
      rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨_, hr, _⟩ => by rw [hb1] at hr; simp at hr)),
        List.append_nil]
      exact h

/-- The server a reply's route names, as `route_server` finds it: the
endpoint the route came from. -/
theorem route_server_src (s : Dns L S A C Q P X) (hsl : SlotsOk s.lookups)
    (at_ : Usize) (hat : at_.val < s.lookups.count.val) (route : Route) (p : Pending S A)
    (hp : (live s.lookups)[at_.val]? = some p) (slot k : Usize)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot)
    (hk : reply.Dns.route_server s slot route = ok k) (hkS : k.val < S.val) (hkc : k.val < cntOf p.request) :
    srcOf s route = some (serverOf p.request k.val hkS) := by
  obtain ⟨o, _, _, _hr7⟩ := rowAt_slot _ _ hsl at_ slot hat hslot; obtain ⟨hsL, hrowAt⟩ := _hr7
  have hpe : p = s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL) := by
    rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hat), hrowAt,
      List.getElem?_eq_getElem] at hp
    exact (Option.some.inj hp).symm
  subst hpe
  have hidx : Array.index_usize s.lookups.rows slot =
      ok (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
      (show slot.val < s.lookups.rows.val.length by rw [s.lookups.rows.property]; exact hsL)]
  unfold reply.Dns.route_server at hk
  rw [hidx, bind_ok] at hk
  have hfrom : ∀ remote, reply.server_at (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)) remote = ok k →
      epOf (((s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.servers.val[k.val]'(by
        rw [(s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.servers.property];
        exact hkS))) = epOf remote := by
    intro remote hr
    obtain ⟨k', hk', _, _hr6⟩ := DnsEngineTakeReplyServer.server_at_spec _ remote
    obtain ⟨-, hat'⟩ := _hr6
    rw [hr, ok_eq_ok] at hk'
    subst hk'
    apply hat' hkS
    have : cntOf (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request =
        (if (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.server_count < S
          then (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)).request.server_count
          else S).val := by unfold cntOf; split <;> scalar_tac
    omega
  cases route with
  | Udp loc rem =>
    simp only [srcOf]
    unfold serverOf; rw [hfrom rem hk]
  | Tcp key =>
    obtain ⟨o', ho', hk⟩ := DnsResolverInv.bind_eq_ok.mp hk
    cases o' with
    | none =>
      exfalso
      have := server_count_cnt _ _ hk
      omega
    | some remote =>
      rw [srcOf_remote s key remote ho']
      unfold serverOf; rw [hfrom remote hk]


/-- A `Lookup` input: every live lookup after it was live before, or is the
one it began, with all its work left. -/
theorem lookup_live {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (out : Option Output) (s' : Dns L S A C Q P X)
    (h : K m tr s) (hS : S.val ≤ 64) (hl : Dns.lookup s req = ok (out, s')) :
    s'.config = s.config ∧ ∀ p' ∈ live s'.lookups,
      (∃ p ∈ live s.lookups, p.request.handle = p'.request.handle) ∨
        p'.remaining.val = s.config.work_limit.val := by
  have hsame : ∀ s1 : Dns L S A C Q P X, s1.lookups = s.lookups → s1.config = s.config →
      s1.config = s.config ∧ ∀ p' ∈ live s1.lookups,
        (∃ p ∈ live s.lookups, p.request.handle = p'.request.handle) ∨
          p'.remaining.val = s.config.work_limit.val :=
    fun s1 hl1 hc1 => ⟨hc1, fun p' hp' => Or.inl ⟨p', by rw [← hl1]; exact hp', rfl⟩⟩
  have henq : ∀ x s1, Dns.enqueue s x = ok s1 → s1.lookups = s.lookups ∧ s1.config = s.config := by
    intro x s1 hx
    unfold Dns.enqueue at hx; ok_simp hx; obtain ⟨res, q2, -, rfl⟩ := hx; exact ⟨rfl, rfl⟩
  unfold Dns.lookup at hl
  ok_simp hl
  obtain ⟨b, hb, hl⟩ := hl
  split at hl
  · rw [ok_eq_ok, Prod.mk.injEq] at hl
    obtain ⟨-, rfl⟩ := hl
    exact hsame s rfl rfl
  · rename_i hbf
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    have hfree := handle_free s req.handle h.1.slots hb
    ok_simp hl
    obtain ⟨b1, hb1, hl⟩ := hl
    split at hl
    · ok_simp hl
      obtain ⟨s1, hs1, hl⟩ := hl
      simp only [Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      unfold Dns.admit at hs1
      ok_simp hs1
      obtain ⟨bv, hbv, hs1⟩ := hs1
      split at hs1
      · rename_i hvt
        subst hvt
        split at hs1
        · obtain ⟨h1, h2⟩ := henq _ _ hs1; exact hsame s1 h1 h2
        · rcases begin_inv2 s req h hbv hfree hS s1 hs1 with ⟨-, p1, -, ⟨-, hlv, hrm⟩⟩ | hss
          · have hc : s1.config = s.config := by
              unfold Dns.begin at hs1
              ok_simp hs1
              obtain ⟨slot, -, hs1⟩ := hs1
              split at hs1
              · ok_simp hs1
                obtain ⟨_, _, _, _hr1⟩ := hs1; obtain ⟨_, _, _, _hr2⟩ := _hr1
                obtain ⟨_, _, _, _hr3⟩ := _hr2; obtain ⟨_, _, _, _hr4⟩ := _hr3
                obtain ⟨_, _, _, _hr5⟩ := _hr4; obtain ⟨_, -, rfl⟩ := _hr5
                rfl
              · rw [ok_eq_ok] at hs1; subst hs1; rfl
            refine ⟨hc, fun p' hp' => ?_⟩
            rw [hlv] at hp'
            rcases List.mem_append.mp hp' with hp' | hp'
            · exact Or.inl ⟨p', hp', rfl⟩
            · simp at hp'; subst hp'; exact Or.inr hrm
          · rw [hss]; exact hsame s rfl rfl
      · obtain ⟨h1, h2⟩ := henq _ _ hs1; exact hsame s1 h1 h2
    · rw [ok_eq_ok, Prod.mk.injEq] at hl
      obtain ⟨-, rfl⟩ := hl
      exact hsame s rfl rfl

/-- The driver took every queued output: nothing is queued. -/
def Drained (s : Dns L S A C Q P X) : Prop := s.output.len.val = 0

theorem drained_noq {s : Dns L S A C Q P X} (h : Drained s) : NoQ s := by
  intro xs hxs x hx
  have := hxs.1
  unfold Drained at h
  rw [h] at this
  have : xs = [] := List.eq_nil_of_length_eq_zero this.symm
  subst this; cases hx

/-- Every call the stack makes (`Dns::step`, or a reply handed in through
`reply_lookup` and `take_reply`) keeps `K`, with the events it shows, when a
tick or a reply comes with nothing queued. -/
theorem call_K (inst : message.Octets B) {m : Nat}
    {tr : List (LEv S)} {cfg : Config P X} {d : List (U16 × U16)} (s s' : Dns L S A C Q P X)
    (c : Call S B R) (a : Returned) (hi : Inv cfg d s) (h : K m tr s)
    (hm : m ≤ cfg.udp_minimum.val) (hm0 : 0 < m) (htw : 0 < cfg.tcp_wait.val) (hL : L.val < 2 ^ 16)
    (hnt : ∀ at_ r msg, c ≠ .take at_ r msg)
    (hdr : (∃ e, c = .step (.Tick e)) ∨ (∃ r msg, c = .reply r msg) → Drained s)
    (hw : (∃ e, c = .step (.Tick e)) → WF tr s)
    (hc : Called inst s c a s') (hcfg : s'.config = s.config) :
    K m (tr ++ eventsOf2 inst s c a s') s' := by
  have hspend : K m tr s' → K m (tr ++ (spendsOf s s' ++ endsOf s s')) s' := fun hk => by
    have := K.ends (s0 := s) (K.spends (ev := []) h (by simpa using hk) (fun _ _ e he => by cases he) hcfg)
    simpa using this
  cases c with
  | take at_ r msg => exact absurd rfl (hnt at_ r msg)
  | reply route msg =>
    cases a with
    | stepped _ => cases hc
    | taken _ => cases hc
    | replied at_ t =>
      obtain ⟨hrl, htake, hnone⟩ := hc
      have hn := drained_noq (hdr (Or.inr ⟨route, msg, rfl⟩))
      by_cases hat : at_.val < s.lookups.count.val
      · obtain ⟨t', -, ht'⟩ := htake hat
        have hlen : at_.val < (live s.lookups).length := by rw [live_length _ h.1.slots]; exact hat
        obtain ⟨p0, hp0⟩ : ∃ p0, (live s.lookups)[at_.val]? = some p0 :=
          ⟨_, List.getElem?_eq_getElem hlen⟩
        have hev : eventsOf2 inst s (.reply route msg : Call S B R) (.replied at_ t) s' =
            [.reply p0.request.handle s.now (srcOf s route) (factsOf inst route msg)] ++
              spendsOf s s' ++ endsOf s s' := by
          simp only [eventsOf2, hp0]
        rw [hev, ← List.append_assoc, ← List.append_assoc]
        have hJ : J m (tr ++ [.reply p0.request.handle s.now (srcOf s route) (factsOf inst route msg)]) s :=
          ⟨Inv2.snoc_reply h.1 hn _ _ _, hn, h.2⟩
        have hS := hi.dims.1
        refine K.ends (K.spends h (K.of_J (take_reply_J inst s at_ route msg hJ
          (replyLast_of_event tr s h.1.slots at_ route p0 hp0 _) hS (fun p hp => ?_)
          (fun p hp slot k hslot hk hkS hkc => route_server_src s h.1.slots at_ hat route p hp slot k
            hslot hk hkS hkc)
          (reply_lookup_att inst s route msg at_ h.1.slots hrl hat) _ ht')) ?_ hcfg)
        · rw [hp0] at hp; cases hp
          rw [lifeOf_snoc, ite_eq_right_of_eq_false _ _ (eq_false (by simp [LEv.begins]))]
          exact List.mem_append_right _ (List.mem_singleton_self _)
        intro hh _ e he
        simp at he; subst he
        simp [LEv.begins, LEv.worksFor, LEv.queryOf, LEv.isSpend]
      · obtain ⟨-, hss⟩ := hnone hat
        have hk := hspend (hss ▸ h)
        rw [hss] at hk ⊢
        have hnil : (live s.lookups)[at_.val]? = none := by
          rw [live_getElem? _ h.1.slots]; simp [hat]
        have hev : eventsOf2 inst s (.reply route msg : Call S B R) (.replied at_ t) s =
            spendsOf s s ++ endsOf s s := by
          simp only [eventsOf2, hnil, List.nil_append]
        rw [hev]; exact hk
  | step input =>
    cases a with
    | taken _ => cases hc
    | replied _ _ => cases hc
    | stepped out =>
      have hst : Dns.step s input = ok (out, s') := hc
      cases input with
      | Lookup req =>
        unfold Dns.step at hst
        have hk := lookup_K s req out s' h hi.dims.1 hst
        have hev : eventsOf2 inst s (.step (.Lookup req) : Call S B R) (.stepped out) s' =
            beginsOf s req s' ++ spendsOf s s' ++ endsOf s s' := rfl
        rw [hev, ← List.append_assoc, ← List.append_assoc]
        refine K.ends (K.spends h hk ?_ hcfg)
        intro hh ⟨p, hp, hph⟩ e he
        unfold beginsOf at he
        split at he
        · rename_i hcnd
          rcases List.mem_cons.mp he with he | he
          · subst he
            refine ⟨?_, by simp [LEv.worksFor, LEv.queryOf, LEv.isSpend]⟩
            simp only [LEv.begins, decide_eq_false_iff_not]
            intro hr; exact hcnd.1 ⟨p, hp, hph.trans hr.symm⟩
          · split at he
            · cases he
            · simp at he; subst he; exact ⟨rfl, rfl⟩
        · cases he
      | Drain =>
        have := drain_K s out s' h hst
        cases out with
        | none => simpa [eventsOf2] using this
        | some o => simpa [eventsOf2] using this
      | Tick e =>
        have hn := drained_noq (hdr (Or.inl ⟨e, rfl⟩))
        have hev : eventsOf2 inst s (.step (.Tick e) : Call S B R) (.stepped out) s' =
            spendsOf s s' ++ endsOf s s' := by
          simp [eventsOf2]
        rw [hev]
        apply hspend
        unfold Dns.step at hst
        ok_simp hst
        obtain ⟨i, -, hst⟩ := hst
        split at hst
        · ok_simp hst
          obtain ⟨s1, hs1, hst⟩ := hst
          simp only [Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst
          exact tick_K s e hi ⟨h.1, hn, h.2⟩ (hw ⟨e, rfl⟩) hm hm0 htw hL s1 hs1
        · rw [ok_eq_ok, Prod.mk.injEq] at hst
          obtain ⟨-, rfl⟩ := hst; exact h
      | _ =>
        have hev : ∀ (inp : Input S), (∀ req, inp ≠ .Lookup req) → inp ≠ .Drain →
            eventsOf2 inst s (.step inp : Call S B R) (.stepped out) s' = spendsOf s s' ++ endsOf s s' := by
          intro inp h1 h2
          cases inp <;> simp_all [eventsOf2]
        rw [hev _ (by intro _ h; cases h) (by intro h; cases h)]
        apply hspend
        unfold Dns.step at hst
        ok_simp hst
        first
        | (obtain ⟨s1, hs1, hst⟩ := hst
           simp only [Prod.mk.injEq] at hst
           obtain ⟨-, rfl⟩ := hst
           first
           | exact established_K s _ h s1 hs1
           | exact lose_connection_K s _ hi h s1 hs1
           | exact remove_opening_K s _ _ h s1 hs1
           | exact abort_K s _ hi h s1 hs1
           | exact reduce_udp_K s _ _ h s1 hs1
           | exact cancel_K s _ h s1 hs1
           | (unfold Dns.entropy at hs1
              split at hs1 <;> (rw [ok_eq_ok] at hs1; subst hs1; exact h.same rfl rfl rfl)))
        | (simp only [Prod.mk.injEq] at hst
           obtain ⟨-, rfl⟩ := hst
           exact h.same rfl rfl rfl)

end DnsResolverLog
