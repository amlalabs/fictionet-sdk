import DnsResolverLogTick

/-! # `Inv2` through the caller's inputs, and the events a call shows

`begin_inv2`: a new lookup with a free handle and a valid request; its servers
are distinct (`lookup::valid`). The events: a lookup begun, an output taken
with `Drain` (at the clock), a reply taken (at the clock, from the server the
route names). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

open Classical

/-! ## Valid requests have distinct servers -/

theorem servers_valid_loop_distinct {S : Usize} (servers : Array Endpoint S) (count : Usize)
    (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (at_ : Usize), at_.val + k = count.val →
      lookup.servers_valid_loop servers count at_ = ok true →
      ∀ i j (hi : i < S.val) (hj : j < S.val), i < j → at_.val ≤ j → j < count.val →
        epOf (servers.val[i]'(by rw [servers.property]; exact hi)) ≠
          epOf (servers.val[j]'(by rw [servers.property]; exact hj)) := by
  intro k
  induction k with
  | zero => intro at_ hk _ i j hi hj hij h1 h2; omega
  | succ k ih =>
    intro at_ hk hv i j hi hj hij h1 h2
    have hlt : at_ < count := by scalar_tac
    have hltS : at_ < S := by scalar_tac
    have hl : at_.val < servers.val.length := by rw [servers.property]; scalar_tac
    have hidx : Array.index_usize servers at_ = ok (servers.val[at_.val]'hl) := by
      simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
    unfold lookup.servers_valid_loop at hv
    simp only [hlt, hltS, ↓reduceIte, hidx, bind_ok, bind_tc_ok] at hv
    obtain ⟨bv, -, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
    split at hv
    · obtain ⟨b1, hb1, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
      split at hv
      · rw [ok_eq_ok] at hv; cases hv
      · rename_i hnb
        obtain ⟨at1, hat1, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
        have hat1v : at1.val = at_.val + 1 := by
          have := UScalar.add_equiv at_ 1#usize
          rw [hat1] at this; simp at this; omega
        by_cases hja : j = at_.val
        · subst hja
          intro heq
          obtain ⟨r, hr, hiff⟩ := DnsEngineConfig.table_any_loop_spec
            table.SameEndpoint.Insts.Fictionet_engine_dnsTableTestEndpoint servers at_
            (servers.val[at_.val]'hl)
            (fun x => epOf x = epOf (servers.val[at_.val]'hl))
            (fun x => DnsEngineTakeReplyServer.endpoint_same_iff x _) (by scalar_tac)
            at_.val 0#usize (by simp)
          have : b1 = r := by
            unfold table.any at hb1; rw [hb1] at hr; exact (ok_eq_ok.mp hr).symm ▸ rfl
          subst this
          have := hiff.mpr ⟨i, hi, by simp, hij, heq⟩
          rw [this] at hnb; exact hnb rfl
        · exact ih at1 (by omega) hv i j hi hj hij (by omega) h2
    · rw [ok_eq_ok] at hv; cases hv

/-- `lookup::valid` admits only requests with distinct servers. -/
theorem valid_servers {S : Usize} (req : Lookup S) (hv : lookup.valid req = ok true) :
    ServersOk req := by
  intro i j hi hj hic hjc he
  unfold lookup.valid at hv
  obtain ⟨b, -, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
  split at hv
  · split at hv
    · rw [ok_eq_ok] at hv; cases hv
    · obtain ⟨c, hc, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
      split at hv
      · rw [ok_eq_ok] at hv; cases hv
      · have hcc := server_count_cnt _ _ hc
        unfold lookup.servers_valid at hv
        have hcS : c.val ≤ S.val := by rw [hcc]; unfold cntOf; omega
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · exact servers_valid_loop_distinct req.servers c hcS c.val 0#usize (by simp) hv i j hi hj h
            (by simp) (by rw [hcc]; exact hjc) he
        · exact servers_valid_loop_distinct req.servers c hcS c.val 0#usize (by simp) hv j i hj hi h
            (by simp) (by rw [hcc]; exact hic) he.symm
  · rw [ok_eq_ok] at hv; cases hv

/-! ## Events -/

theorem lifeOf_snoc {S : Usize} (tr : List (LEv S)) (e : LEv S) (h : U64) :
    lifeOf (tr ++ [e]) h = if e.begins h then [] else lifeOf tr h ++ [e] := by
  unfold lifeOf
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.takeWhile_cons]
  split
  · rename_i hb
    simp only [Bool.not_eq_true'] at hb
    simp [hb]
  · rename_i hb
    simp only [Bool.not_eq_true', Bool.not_eq_false] at hb
    simp [hb]

theorem endedIn_snoc {S : Usize} (tr : List (LEv S)) (e : LEv S) (h : U64) :
    endedIn (tr ++ [e]) h = if e.begins h then false else (endedIn tr h || e.endsFor h) := by
  unfold endedIn
  rw [lifeOf_snoc]
  split <;> simp [List.any_append]

theorem lastBegin_snoc {S : Usize} (tr : List (LEv S)) (e : LEv S) (h : U64) :
    lastBegin (tr ++ [e]) h = match e with
      | .begin r => if r.handle = h then some r else lastBegin tr h
      | _ => lastBegin tr h := by
  unfold lastBegin
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  cases e with
  | begin r => by_cases hr : r.handle = h <;> simp [hr]
  | out t o pe => rfl
  | reply hh t src fs => rfl
  | spend hh => rfl
  | ended hh => rfl

/-- A lookup's handle is free when `handle_in_use` says so. -/
theorem handle_free {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (handle : U64)
    (hsl : SlotsOk s.lookups) (h : Dns.handle_in_use s handle = ok false) :
    ∀ p ∈ live s.lookups, p.request.handle ≠ handle := by
  unfold Dns.handle_in_use slots.Slots.any slots.Slots.find slots.Slots.find_from at h
  obtain ⟨at0, hf, h⟩ := DnsResolverInv.bind_eq_ok.mp h
  rw [ok_eq_ok] at h
  obtain ⟨-, hr2, hr3, -⟩ := find_from_loop_handle s.lookups handle hsl.1 s.lookups.count.val
    0#usize (by simp) at0 hf
  have hge : at0.val = s.lookups.count.val := by
    have : ¬ (at0 < s.lookups.count) := by simpa using h
    have : ¬ (at0.val < s.lookups.count.val) := by scalar_tac
    omega
  intro p hp
  rw [List.mem_iff_getElem?] at hp
  obtain ⟨i, hi⟩ := hp
  rw [live_getElem? _ hsl] at hi
  split at hi
  · exact hr3 i (by simp) (by omega) p hi
  · cases hi

/-- A begun lookup's row holds its request. -/
theorem begin_row {S A : Usize} (row : Pending S A) (req : Lookup S) (now : U64) (w : U32)
    (u : U16) (un : U64) (p1 : Pending S A) (h : lookup.begin row req now w u un = ok p1) :
    p1.request = req ∧ p1.current = req.question.name ∧ p1.udp_sends = Array.repeat S 0#u32 ∧
      p1.remaining = w := by
  unfold lookup.begin at h
  ok_simp h
  obtain ⟨em, edns, hem, rfl⟩ := h
  refine ⟨?_, rfl, rfl, rfl⟩
  simp only
  cases hr : req.edns <;> rw [hr] at hem <;> simp only [ok_eq_ok, Prod.mk.injEq] at hem <;>
    (obtain ⟨rfl, -⟩ := hem; cases req; simp_all)

/-- `begin` of a valid request with a free handle: either the table had no free
slot and nothing changed, or the lookup is live and the run shows it begun. -/
theorem begin_inv2 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : K m tr s) (hv : lookup.valid req = ok true)
    (hfree : ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle) :
    Ok (Dns.begin s req) (fun s' => (K m (tr ++ [.begin req]) s' ∧
      ∃ p ∈ live s'.lookups, p.request = req) ∨ s' = s) := by
  intro s' h'
  unfold Dns.begin at h'
  ok_simp h'
  obtain ⟨slot, hfr, h'⟩ := h'
  split at h'
  · rename_i hsL'
    ok_simp h'
    obtain ⟨unr, -, p, back, hmut, p1, hp1, sl, hsl, i, -, i1, -, i2, -, i3, -, rfl⟩ := h'
    obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hreq, -, hus, hrm⟩ := begin_row _ req _ _ _ _ p1 hp1
    -- the free slot: the order's entry at the count
    have hcL : s.lookups.count.val < L.val := by
      unfold slots.Slots.free at hfr
      split at hfr
      · scalar_tac
      · rw [ok_eq_ok] at hfr; subst hfr; exfalso; scalar_tac
    have hol : s.lookups.count.val < s.lookups.order.val.length := by
      rw [s.lookups.order.property]; exact hcL
    have hfr' : slot.val = (s.lookups.order.val[s.lookups.count.val]'hol).val := by
      have hidx : Array.index_usize s.lookups.order s.lookups.count =
          ok (s.lookups.order.val[s.lookups.count.val]'hol) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hol]
      unfold slots.Slots.free at hfr
      simp only [show s.lookups.count < L by scalar_tac, ↓reduceIte, hidx, bind_tc_ok, bind_ok,
        ok_eq_ok] at hfr
      rw [← hfr]; scalar_tac
    have hlive0 : live { s.lookups with rows := s.lookups.rows.set slot p1 } = live s.lookups := by
      have := set_live s.lookups h.1.slots slot p1 s.lookups.count.val _
        (List.getElem?_eq_getElem hol) hfr'
      simp only [lt_irrefl, ↓reduceIte] at this
      exact this
    obtain ⟨hok, -, -, -, hlive⟩ := take_free_live _
      { s.lookups with rows := s.lookups.rows.set slot p1 } sl h.1.slots hcL hsl
    have hrow : rowAt { s.lookups with rows := s.lookups.rows.set slot p1 } s.lookups.count.val =
        some p1 := by
      unfold rowAt
      simp only [List.getElem?_eq_getElem hol, Aeneas.Std.Array.set_val_eq]
      rw [← hfr', List.getElem?_set_self (by rw [s.lookups.rows.property]; exact hsL)]
    rw [hlive0, hrow] at hlive
    simp only [Option.toList_some] at hlive
    left
    have hmem : p1 ∈ live sl := by rw [hlive]; simp
    -- the new lookup has no queued query, and its record starts empty
    have hnoq : ∀ xs, QueueProofs.Holds s.output xs → ∀ d t,
        xs.filterMap (qsendOf req.handle d t) = [] := by
      intro xs hxs d t
      rw [List.filterMap_eq_nil_iff]
      intro y hy
      cases y with
      | Query h' r id q opt =>
        cases r with
        | Udp loc rem =>
          simp only [qsendOf]
          split
          · rename_i hc
            obtain ⟨rfl, -⟩ := hc
            obtain ⟨z, hz, hzh, -⟩ := h.1.queries xs hxs _ _ id q opt hy
            exact absurd hzh (hfree z hz)
          · rfl
        | Tcp k => rfl
      | _ => rfl
    have hrecB : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d t,
        recordOfServer (tr ++ [.begin req]) xs t hh d =
          if hh = req.handle then [] else recordOfServer tr xs t hh d := by
      intro xs hxs hh d t
      unfold recordOfServer
      rw [lifeOf_snoc]
      by_cases hhe : hh = req.handle
      · subst hhe
        have hb : (LEv.begin req : LEv S).begins req.handle = true := by simp [LEv.begins]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb), hnoq xs hxs d t]
        simp
      · have hb : ¬ ((LEv.begin req : LEv S).begins hh = true) := by
          simp only [LEv.begins, decide_eq_true_eq]
          exact Ne.symm hhe
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb), List.filterMap_append]
        simp only [hhe, ↓reduceIte, List.filterMap_cons, List.filterMap_nil, bevOf,
          List.append_nil]
    have hworkB : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh,
        workOf (tr ++ [.begin req]) xs hh = if hh = req.handle then 0 else workOf tr xs hh := by
      intro xs hxs hh
      unfold workOf
      rw [lifeOf_snoc]
      by_cases hhe : hh = req.handle
      · subst hhe
        have hb : (LEv.begin req : LEv S).begins req.handle = true := by simp [LEv.begins]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        simp only [↓reduceIte, List.countP_nil, Nat.zero_add]
        rw [List.countP_eq_zero]
        intro y hy hq
        cases y with
        | Query h' r id q opt =>
          simp only [qIs, decide_eq_true_eq] at hq
          subst hq
          obtain ⟨z, hz, hzh, -⟩ := h.1.queries xs hxs _ _ id q opt hy
          exact hfree z hz hzh
        | _ => simp [qIs] at hq
      · have hb : ¬ ((LEv.begin req : LEv S).begins hh = true) := by
          simp only [LEv.begins, decide_eq_true_eq]
          exact Ne.symm hhe
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
        simp [hhe, List.countP_append, LEv.worksFor, LEv.queryOf, LEv.isSpend]
    refine ⟨⟨⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, p1, hmem, hreq⟩
    rotate_left 11
    · intro xs hxs x hx
      simp only at hx ⊢; rw [hlive] at hx
      rw [hworkB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.worked xs hxs x hx
      · simp at hx; subst hx
        simp [hreq, hrm]
    · intro xs hxs hh hnl
      simp only at hnl ⊢; rw [hlive] at hnl
      have hne : hh ≠ req.handle := fun he =>
        hnl p1 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hreq, he])
      rw [hworkB xs hxs]
      simp only [hne, ↓reduceIte]
      exact h.1.workCap xs hxs hh (fun x hx => hnl x (List.mem_append_left _ hx))
    rotate_left 8
    · intro xs hxs x hx j hj hjc
      simp only at hx ⊢; rw [hlive] at hx
      rw [hrecB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.counted xs hxs x hx j hj hjc
      · simp at hx; subst hx
        simp [hreq]
    · intro xs hxs x hx d hd
      simp only at hx ⊢; rw [hlive] at hx
      rw [hrecB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.strays xs hxs x hx d hd
      · simp at hx; subst hx
        simp [hreq]
    · intro x hx j hj hjc
      simp only at hx ⊢; rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.1.sendsCap x hx j hj hjc
      · simp at hx; subst hx
        simp [hus, Array.repeat]
    · intro xs hxs hh d hnl
      simp only at hnl ⊢; rw [hlive] at hnl
      have hne : hh ≠ req.handle := fun he =>
        hnl p1 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hreq, he])
      rw [hrecB xs hxs]
      simp only [hne, ↓reduceIte]
      exact h.1.capped xs hxs hh d (fun x hx => hnl x (List.mem_append_left _ hx))
    rotate_left 1
    · simp only; rw [hlive, List.pairwise_append]
      refine ⟨h.1.handles, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp at hb; subst hb; rw [hreq]; exact hfree a ha
    · intro x hx; simp only at hx; rw [hlive] at hx
      rw [lastBegin_snoc, endedIn_snoc]; simp only
      rcases List.mem_append.mp hx with hx | hx
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (hfree x hx)))]
        refine ⟨(h.1.begun x hx).1, ?_⟩
        simp [LEv.begins, LEv.endsFor, Ne.symm (hfree x hx), (h.1.begun x hx).2]
      · simp at hx; subst hx; rw [hreq]; simp [LEv.begins]
    · intro x hx; simp only at hx; rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.1.servers x hx
      · simp at hx; subst hx; rw [hreq]; exact valid_servers req hv
    · intro xs hxs hh route id q opt hm
      obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.1.queries xs hxs hh route id q opt hm
      exact ⟨x, by simp only; rw [hlive]; exact List.mem_append_left _ hx, hxh, hxq, hxr⟩
    · intro e he t ht
      rcases List.mem_append.mp he with he | he
      · exact h.1.clock e he t ht
      · simp at he; subst he; cases ht
    · intro xs hxs hh d
      unfold recordOfServer
      rw [lifeOf_snoc]
      by_cases hb : (LEv.begin req : LEv S).begins hh = true
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]
        have : xs.filterMap (qsendOf hh d s.now.val) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro x hx
          cases x with
          | Query h' r id q opt =>
            cases r with
            | Udp loc rem =>
              simp only [qsendOf]
              split
              · rename_i hc
                obtain ⟨rfl, -⟩ := hc
                obtain ⟨y, hy, hyh, -⟩ := h.1.queries xs hxs h' _ id q opt hx
                simp [LEv.begins] at hb
                exact absurd (hyh.trans hb.symm) (hfree y hy)
              · rfl
            | Tcp k => rfl
          | _ => rfl
        simp only at this ⊢
        rw [this]
        intro k t hk; simp at hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), List.filterMap_append]
        have := h.1.backoff xs hxs hh d
        unfold recordOfServer at this
        have hb' : ([LEv.begin req] : List (LEv S)).filterMap (bevOf hh d) = [] := rfl
        rw [hb', List.append_nil]
        exact this
    · intro xs hxs x hx j hj hjc t0 ht0
      simp only at hx; rw [hlive] at hx
      unfold recordOfServer at ht0
      rw [lifeOf_snoc] at ht0
      rcases List.mem_append.mp hx with hx | hx
      · have hb : ¬ ((LEv.begin req : LEv S).begins x.request.handle = true) := by
          unfold LEv.begins
          simp only [decide_eq_true_eq]
          exact Ne.symm (hfree x hx)
        rw [ite_eq_right_of_eq_false _ _ (eq_false hb), List.filterMap_append] at ht0
        have hb' : ([LEv.begin req] : List (LEv S)).filterMap
            (bevOf x.request.handle (serverOf x.request j hj)) = [] := rfl
        rw [hb', List.append_nil] at ht0
        exact h.1.armed xs hxs x hx j hj hjc t0 ht0
      · simp at hx; subst hx
        have hb : (LEv.begin req : LEv S).begins x.request.handle = true := by
          simp [LEv.begins, hreq]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hb)] at ht0
        have : xs.filterMap (qsendOf x.request.handle (serverOf x.request j hj) s.now.val) = [] := by
          rw [List.filterMap_eq_nil_iff]
          intro y hy
          cases y with
          | Query h' r id q opt =>
            cases r with
            | Udp loc rem =>
              simp only [qsendOf]
              split
              · rename_i hc
                obtain ⟨rfl, -⟩ := hc
                obtain ⟨z, hz, hzh, -⟩ := h.1.queries xs hxs _ _ id q opt hy
                rw [hreq] at hzh
                exact absurd hzh (hfree z hz)
              · rfl
            | Tcp k => rfl
          | _ => rfl
        simp only at ht0
        rw [this] at ht0
        cases ht0
    · exact h.2
  · rw [ok_eq_ok] at h'; subst h'; right; rfl

/-! ## Rows rewritten in place, queries dropped -/

/-- Every row of the new table keeps what `Inv2` reads of the old one. -/
def RowsSame {S A L : Usize} (rows rows' : Array (Pending S A) L) : Prop :=
  ∀ k (hk : k < L.val), SameRow (rows.val[k]'(by rw [rows.property]; exact hk))
    (rows'.val[k]'(by rw [rows'.property]; exact hk))

/-- The general frame: the same slots, rows that keep what `Inv2` reads, the
same clock, and a queue whose queries were all queued before and whose UDP
queries are the same. -/
theorem Inv2.general {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : Inv2 m tr s) (hord : s'.lookups.order = s.lookups.order)
    (hcnt : s'.lookups.count = s.lookups.count) (hrows : RowsSame s.lookups.rows s'.lookups.rows)
    (hnow : s'.now = s.now)
    (hq : ∀ ys, QueueProofs.Holds s'.output ys → ∃ xs, QueueProofs.Holds s.output xs ∧
      (∀ y ∈ ys, isQuery y = true → y ∈ xs) ∧
      (∀ hh d t, ys.filterMap (qsendOf hh d t) = xs.filterMap (qsendOf hh d t)) ∧
      ∀ hh, ys.countP (qIs hh) ≤ xs.countP (qIs hh))
    (hcfg : s'.config = s.config := by rfl) :
    Inv2 m tr s' := by
  have hsl : SlotsOk s'.lookups := by
    obtain ⟨a, b, c⟩ := h.slots; exact ⟨by rw [hcnt]; exact a, by rw [hord]; exact b, by rw [hord]; exact c⟩
  have hpos : ∀ i : Nat, ∀ x, (live s'.lookups)[i]? = some x → ∃ y, (live s.lookups)[i]? = some y ∧
      SameRow y x := by
    intro i x hx
    rw [live_getElem? _ hsl] at hx
    split at hx
    · rename_i hi
      unfold rowAt at hx
      rw [hord] at hx
      cases ho : s.lookups.order.val[i]? with
      | none => rw [ho] at hx; cases hx
      | some o =>
        rw [ho] at hx
        have hoL : o.val < L.val := h.slots.2.2 o (List.mem_of_getElem? ho)
        have hx' := (List.getElem?_eq_some_iff.mp hx).2
        refine ⟨s.lookups.rows.val[o.val]'(by rw [s.lookups.rows.property]; exact hoL), ?_, ?_⟩
        · rw [live_getElem? _ h.slots, ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hcnt]; exact hi))]
          unfold rowAt; rw [ho]; exact List.getElem?_eq_getElem _
        · rw [← hx']; exact hrows o.val hoL
    · cases hx
  have hpos' : ∀ i : Nat, ∀ y, (live s.lookups)[i]? = some y → ∃ x, (live s'.lookups)[i]? = some x ∧
      SameRow y x := by
    intro i y hy
    have hlen : (live s'.lookups).length = (live s.lookups).length := by
      rw [live_length _ hsl, live_length _ h.slots, hcnt]
    have hi : i < (live s'.lookups).length := by
      rw [hlen]; exact (List.getElem?_eq_some_iff.mp hy).1
    obtain ⟨y', hy', hr⟩ := hpos i _ (List.getElem?_eq_getElem hi)
    rw [hy] at hy'; cases hy'
    exact ⟨_, List.getElem?_eq_getElem hi, hr⟩
  have hto : ∀ x ∈ live s'.lookups, ∃ y ∈ live s.lookups, SameRow y x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, hy, hr⟩ := hpos i x hi
    exact ⟨y, List.mem_of_getElem? hy, hr⟩
  have hfrom : ∀ y ∈ live s.lookups, ∃ x ∈ live s'.lookups, SameRow y x := by
    intro y hy
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hy
    obtain ⟨x, hx, hr⟩ := hpos' i y hi
    exact ⟨x, List.mem_of_getElem? hx, hr⟩
  refine ⟨hsl, ?_, ?_, ?_, ?_, hnow ▸ h.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 10
  · intro ys hys x hx
    obtain ⟨xs, hxs, -, -, hc⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    have := h.worked xs hxs y hy
    have := hc y.request.handle
    have := hr.2.2.2.2
    rw [hcfg, hr.1]
    unfold workOf at *
    omega
  · intro ys hys hh hnl
    obtain ⟨xs, hxs, -, -, hc⟩ := hq ys hys
    have := h.workCap xs hxs hh (fun y hy => by
      obtain ⟨x, hx, hr⟩ := hfrom y hy
      rw [← hr.1]; exact hnl x hx)
    have := hc hh
    rw [hcfg]
    unfold workOf at *
    omega
  rotate_left 6
  · intro ys hys x hx j hj hjc
    obtain ⟨xs, hxs, -, hf, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.1]; exact hjc
    have := h.counted xs hxs y hy j hj hjc'
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.1, hr.2.2.2.1]
    exact this
  · intro ys hys x hx d hd
    obtain ⟨xs, hxs, -, hf, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    have := h.strays xs hxs y hy d (by rw [← hr.1]; exact hd)
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.1]
    exact this
  · intro x hx j hj hjc
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.1]; exact hjc
    rw [hcfg, hr.2.2.2.1]
    exact h.sendsCap y hy j hj hjc'
  · intro ys hys hh d hnl
    obtain ⟨xs, hxs, -, hf, -⟩ := hq ys hys
    have := h.capped xs hxs hh d (fun y hy => by
      obtain ⟨x, hx, hr⟩ := hfrom y hy
      rw [← hr.1]; exact hnl x hx)
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hcfg]
    exact this
  · have hmap : (live s'.lookups).map (fun a => a.request.handle) =
        (live s.lookups).map (fun a => a.request.handle) := by
      apply List.ext_getElem?
      intro i
      rw [List.getElem?_map, List.getElem?_map]
      cases hx : (live s'.lookups)[i]? with
      | none =>
        cases hy : (live s.lookups)[i]? with
        | none => rfl
        | some y =>
          obtain ⟨x, hx', -⟩ := hpos' i y hy
          rw [hx] at hx'; cases hx'
      | some x =>
        obtain ⟨y, hy, hr⟩ := hpos i x hx
        rw [hy]; simp [hr.1]
    have := h.handles
    rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at this ⊢
    rwa [hmap]
  · intro x hx
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.1]; exact h.begun y hy
  · intro x hx
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.1]; exact h.servers y hy
  · intro ys hys hh route id q opt hm
    obtain ⟨xs, hxs, hin, -⟩ := hq ys hys
    obtain ⟨y, hy, hyh, hyq, hyr⟩ := h.queries xs hxs hh route id q opt (hin _ hm rfl)
    obtain ⟨x, hx, hr⟩ := hfrom y hy
    refine ⟨x, hx, by rw [hr.1]; exact hyh, by rw [hyq]; unfold questionOf; rw [hr.1, hr.2.1],
      fun loc rem he => ?_⟩
    obtain ⟨j, hj, hjc, hje⟩ := hyr loc rem he
    exact ⟨j, hj, by rw [hr.1]; exact hjc, by rw [hr.1]; exact hje⟩
  · intro ys hys hh d
    obtain ⟨xs, hxs, -, hf, -⟩ := hq ys hys
    have := h.backoff xs hxs hh d
    unfold recordOfServer at this ⊢
    rw [hnow, hf]; exact this
  · intro ys hys x hx j hj hjc t0 ht0
    obtain ⟨xs, hxs, -, hf, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    unfold recordOfServer at ht0
    rw [hnow, hf, hr.1] at ht0
    rw [hr.1] at hjc
    have := h.armed xs hxs y hy j hj hjc t0 (by unfold recordOfServer; exact ht0)
    rw [hr.2.2.1]; exact this

theorem RowsSame.refl {S A L : Usize} (rows : Array (Pending S A) L) : RowsSame rows rows :=
  fun _ _ => ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem RowsSame.trans {S A L : Usize} {a b c : Array (Pending S A) L} (h1 : RowsSame a b)
    (h2 : RowsSame b c) : RowsSame a c :=
  fun k hk => ⟨(h2 k hk).1.trans (h1 k hk).1, (h2 k hk).2.1.trans (h1 k hk).2.1,
    (h2 k hk).2.2.1.trans (h1 k hk).2.2.1, (h2 k hk).2.2.2.1.trans (h1 k hk).2.2.2.1,
    Nat.le_trans (h2 k hk).2.2.2.2 (h1 k hk).2.2.2.2⟩

theorem RowsSame.set {S A L : Usize} (rows : Array (Pending S A) L) (slot : Usize)
    (hsl : slot.val < L.val) (p' : Pending S A)
    (hp : SameRow (rows.val[slot.val]'(by rw [rows.property]; exact hsl)) p') :
    RowsSame rows (Aeneas.Std.Array.set rows slot p') := by
  intro k hk
  simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
  split
  · rename_i he; subst he; exact hp
  · exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem lose_all_loop_same {L S A : Usize} (key now : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (at_ : Usize),
      Ok (lookup.lose_all_loop sl key now at_) (fun r => RowsSame sl.rows r.1 ∧
        r.2.1 = sl.order ∧ r.2.2 = sl.count) := by
  apply lookup.lose_all_loop.fixpoint_induct key now
    (motive := fun f => ∀ (sl : slots.Slots (Pending S A) L) at_, Ok (f sl at_)
      (fun r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count))
  · exact Ok.admissible2 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize)
      (fun sl _ r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count)
  · intro f ih sl at_ r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨a, ha, at1, -, h⟩ := h
      obtain ⟨h1, h2, h3⟩ := ih _ at1 r h
      have hsa : RowsSame sl.rows a := by
        split at ha
        · ok_simp ha
          obtain ⟨i, -, slot, -, ha⟩ := ha
          split at ha
          · ok_simp ha
            obtain ⟨p, back, hmut, p1, hp1, rfl⟩ := ha
            obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
            apply RowsSame.set _ _ hsl
            unfold lookup.lose at hp1
            ok_simp hp1
            obtain ⟨b, -, hp1⟩ := hp1
            split at hp1
            · ok_simp hp1; obtain ⟨i, a, -, rfl⟩ := hp1; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
            · rw [ok_eq_ok] at hp1; subst hp1; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
          · rw [ok_eq_ok] at ha; subst ha; exact RowsSame.refl _
        · rw [ok_eq_ok] at ha; subst ha; exact RowsSame.refl _
      exact ⟨hsa.trans h1, h2, h3⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨RowsSame.refl _, rfl, rfl⟩

theorem qsends_drop_uses (key hh : U64) (d : Dns.Endpoint) (t : Nat) (xs : List Queued) :
    (xs.filter fun x => !usesKey key x).filterMap (qsendOf hh d t) =
      xs.filterMap (qsendOf hh d t) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : (!usesKey key x) = false → qsendOf hh d t x = none := by
      cases x with
      | Query h' r id' q' opt' => cases r <;> simp [usesKey, qsendOf]
      | _ => simp [usesKey]
    rw [List.filter_cons]
    split
    · rename_i hf
      simp only [List.filterMap_cons, ih]
    · rename_i hf
      simp only [List.filterMap_cons, hx (by simpa using hf), ih]

/-- `lose_connection`: the connection's queued writes leave the queue (TCP
queries, no UDP one) and its lookups' transmissions on it leave their rows. -/
theorem lose_connection_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (key : U64) (h : K m tr s) :
    Ok (Dns.lose_connection s key) (K m tr) := by
  intro s' h'
  unfold Dns.lose_connection at h'
  ok_simp h'
  obtain ⟨i, a, -, q, hq, sl, hsl, rfl⟩ := h'
  unfold lookup.lose_all at hsl
  ok_simp hsl
  obtain ⟨a1, a2, i1, hl, rfl⟩ := hsl
  obtain ⟨hrs, ho, hc⟩ := lose_all_loop_same key s.now s.lookups 0#usize _ hl
  obtain ⟨xs, hxs⟩ := h.2
  obtain ⟨q', hq', hh'⟩ := DnsEngineCancel.drop_where_spec
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key (usesKey key) (uses_test key)
    s.output xs hxs
  rw [hq, ok_eq_ok] at hq'
  subst hq'
  refine ⟨Inv2.general h.1 ho hc hrs rfl (fun ys hys => ⟨xs, hxs, ?_, ?_, ?_⟩), _, hh'⟩
  · intro y hy _
    rw [QueueProofs.holds_unique _ _ _ hys hh'] at hy
    exact (List.mem_filter.mp hy).1
  · intro hh d t
    rw [QueueProofs.holds_unique _ _ _ hys hh']
    exact qsends_drop_uses key hh d t xs
  · intro hh
    rw [QueueProofs.holds_unique _ _ _ hys hh']
    apply List.Sublist.countP_le
    exact List.filter_sublist

/-! ## The other inputs -/

/-- A state with the same lookups, queue and clock keeps `K`. -/
theorem K.same {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} {s s' : Dns L S A C Q P X}
    (h : K m tr s) (hl : s'.lookups = s.lookups) (ho : s'.output = s.output)
    (hn : s'.now = s.now) (hcfg : s'.config = s.config := by rfl) : K m tr s' :=
  ⟨Inv2.general h.1 (by rw [hl]) (by rw [hl]) (by rw [hl]; exact RowsSame.refl _) hn
    (fun ys hys => ⟨ys, by rw [← ho]; exact hys, fun _ hy _ => hy, fun _ _ _ => rfl,
      fun _ => Nat.le_refl _⟩) hcfg,
    by unfold QHolds; rw [ho]; exact h.2⟩

theorem remove_opening_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : K m tr s) :
    Ok (Dns.remove_opening s loc remote) (K m tr) := by
  intro s' h'
  unfold Dns.remove_opening at h'
  ok_simp h'
  obtain ⟨i, a, -, rfl⟩ := h'
  exact h.same rfl rfl rfl

theorem established_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (c : Connection) (h : K m tr s) :
    Ok (Dns.established s c) (K m tr) := by
  intro s' h'
  unfold Dns.established at h'
  ok_simp h'
  obtain ⟨b, -, h'⟩ := h'
  obtain ⟨i, a, -, h'⟩ := h'
  refine remove_opening_K _ _ _ ?_ s' h'
  exact h.same rfl rfl rfl

theorem abort_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (key : U64) (h : K m tr s) :
    Ok (Dns.abort_connection s key) (K m tr) := by
  intro s' h'
  unfold Dns.abort_connection at h'
  ok_simp h'
  obtain ⟨b, -, b1, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, h'⟩ := h'
    exact K.enqueue _ _ rfl (lose_connection_K s key h s1 hs1) s' h'
  · rw [ok_eq_ok] at h'; subst h'; exact h

theorem spend_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : K m tr s) (hp : LivePos s at_ slot) :
    Ok (retry.Dns.spend s slot) (K m tr) := by
  intro s' h'
  unfold retry.Dns.spend at h'
  ok_simp h'
  obtain ⟨row, back, hmut, h'⟩ := h'
  obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
  split at h'
  · ok_simp h'
    obtain ⟨i, hi, i1, -, rfl⟩ := h'
    refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
    exact ⟨rfl, rfl, rfl, rfl, by have := DnsResolverInv.u32_pred hi; simp only; omega⟩
  · rw [ok_eq_ok] at h'; subst h'
    exact h.write at_ slot hp hsL _ ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
      (by rw [DnsEngineTakeReplyServer.set_same _ slot _ (List.getElem?_eq_getElem _)]) rfl rfl

theorem reduce_udp_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (size : U16) (h : K m tr s) :
    Ok (Dns.reduce_udp s handle size) (K m tr) := by
  intro s' h'
  unfold Dns.reduce_udp at h'
  ok_simp h'
  obtain ⟨at_, -, h'⟩ := h'
  split at h'
  · rename_i hat
    ok_simp h'
    obtain ⟨slot, hslot, h'⟩ := h'
    have hp : LivePos s at_ slot := ⟨by scalar_tac, hslot⟩
    split at h'
    · ok_simp h'
      obtain ⟨p, -, allowed, -, h'⟩ := h'
      split at h'
      · unfold Dns.reduce_row at h'
        ok_simp h'
        obtain ⟨row, back, hmut, h'⟩ := h'
        obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
        refine spend_K _ at_ slot ?_ ?_ s' h'
        · refine h.write at_ slot hp hsL _ ?_ rfl rfl rfl
          exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
        · exact hp.congr rfl rfl
      · rw [ok_eq_ok] at h'; subst h'; exact h
    · rw [ok_eq_ok] at h'; subst h'; exact h
  · rw [ok_eq_ok] at h'; subst h'; exact h

/-! ## A cancel -/

theorem remove_handle_loop_slots {L S A : Usize} (handle : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (credits : U64) (at_ : Usize),
      Ok (lookup.remove_handle_loop sl handle credits at_)
        (fun r => SlotsOk sl → SlotsOk ({ rows := r.1, order := r.2.1, count := r.2.2.1 } :
          slots.Slots (Pending S A) L)) := by
  apply lookup.remove_handle_loop.fixpoint_induct handle
    (motive := fun f => ∀ (sl : slots.Slots (Pending S A) L) credits at_, Ok (f sl credits at_)
      (fun r => SlotsOk sl → SlotsOk ({ rows := r.1, order := r.2.1, count := r.2.2.1 } :
        slots.Slots (Pending S A) L)))
  · exact Ok.admissible3 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize × U64)
      (fun sl _ _ r => SlotsOk sl → SlotsOk ({ rows := r.1, order := r.2.1, count := r.2.2.1 } :
        slots.Slots (Pending S A) L))
  · intro f ih sl credits at_ r h hs
    dsimp only at h
    split at h
    · rename_i hlt
      ok_simp h
      obtain ⟨slot, -, c1, -, sl1, hsl1, at1, -, h⟩ := h
      exact ih sl1 c1 at1 r h (remove_at_live _ _ _ hs at_ (by scalar_tac) hsl1).1
    · rw [ok_eq_ok] at h; subst h; exact hs

theorem qsend_drop_owned (h h' : U64) (d : Dns.Endpoint) (now : Nat) (x : Queued) :
    (if (!ownedBy x h) = true then qsendOf h' d now x else none) =
      if h' = h then none else qsendOf h' d now x := by
  cases x with
  | Query hq r id q opt =>
    cases r with
    | Udp loc rem =>
      by_cases hh : hq = h <;> by_cases hh' : h' = h <;> simp_all [ownedBy, qsendOf]
    | Tcp k => by_cases hh : hq = h <;> by_cases hh' : h' = h <;> simp [ownedBy, qsendOf, hh, hh']
  | Failed hf w => by_cases hh' : h' = h <;> by_cases hh : hf = h <;> simp [ownedBy, qsendOf, hh, hh']
  | _ => by_cases hh' : h' = h <;> simp [ownedBy, qsendOf, hh']

theorem qsends_drop_owned (h h' : U64) (d : Dns.Endpoint) (now : Nat) (xs : List Queued) :
    (xs.filter fun x => !ownedBy x h).filterMap (qsendOf h' d now) =
      if h' = h then [] else xs.filterMap (qsendOf h' d now) := by
  induction xs with
  | nil => split <;> rfl
  | cons x xs ih =>
    have hp := qsend_drop_owned h h' d now x
    rw [List.filter_cons]
    by_cases hx : (!ownedBy x h) = true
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

theorem countP_drop_owned (h hh : U64) (xs : List Queued) :
    (xs.filter fun x => !ownedBy x h).countP (qIs hh) = if hh = h then 0 else xs.countP (qIs hh) := by
  induction xs with
  | nil => split <;> rfl
  | cons x xs ih =>
    rw [List.filter_cons]
    cases x with
    | Query hq r id q opt =>
      by_cases h1 : hq = h <;> by_cases h2 : hh = h <;>
        simp_all [ownedBy, qIs, List.countP_cons]
    | Failed hf w =>
      by_cases h1 : hf = h <;> simp_all [ownedBy, qIs, List.countP_cons]
    | _ => simp_all [ownedBy, qIs, List.countP_cons]

theorem cancel_frame {L S A C Q P X : Usize} (s s' : Dns L S A C Q P X) (handle : U64)
    (h : Dns.cancel s handle = ok s') :
    s'.now = s.now ∧ s'.config = s.config ∧ ∃ at0 res, lookup.remove_handle_loop s.lookups handle 0#u64 at0 = ok res ∧
      s'.lookups = ({ rows := res.1, order := res.2.1, count := res.2.2.1 } :
        slots.Slots (Pending S A) L) := by
  unfold Dns.cancel lookup.remove_handle at h
  obtain ⟨⟨credits, sl⟩, hrh, h⟩ := DnsResolverInv.bind_eq_ok.mp h
  obtain ⟨at0, -, hloop⟩ := DnsResolverInv.bind_eq_ok.mp hrh
  obtain ⟨res, hres, hmk⟩ := DnsResolverInv.bind_eq_ok.mp hloop
  obtain ⟨rows, order, count, cr⟩ := res
  have hmk' : (ok (cr, ({ rows := rows, order := order, count := count } :
      slots.Slots (Pending S A) L)) : Result _) = ok (credits, sl) := hmk
  simp only [ok.injEq, Prod.mk.injEq] at hmk'
  obtain ⟨-, rfl⟩ := hmk'
  by_cases hc : credits > 0#u64
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at h
    obtain ⟨i, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    obtain ⟨q, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    rw [ok_eq_ok] at h; subst h
    exact ⟨rfl, rfl, at0, _, hres, rfl⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at h
    obtain ⟨q, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    rw [ok_eq_ok] at h; subst h
    exact ⟨rfl, rfl, at0, _, hres, rfl⟩

theorem cancel_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (h : K m tr s) :
    Ok (Dns.cancel s handle) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.2
  obtain ⟨hlive, hlv, hnl⟩ := cancel_retracts s s' handle xs hxs h.1.slots.1 h'
  obtain ⟨hnow, hcfg, at0, res, hres, hl⟩ := cancel_frame s s' handle h'
  have hsl : SlotsOk s'.lookups := by
    rw [hl]; exact remove_handle_loop_slots handle s.lookups 0#u64 at0 res hres h.1.slots
  -- the queue: the old one without what the cancel takes back, and no query of `handle`
  have hq : ∀ ys, QueueProofs.Holds s'.output ys →
      (∀ y ∈ ys, y ∈ xs) ∧ (∀ route id q opt, Queued.Query handle route id q opt ∉ ys) ∧
      (∀ hh d t, ys.filterMap (qsendOf hh d t) =
        if hh = handle then [] else xs.filterMap (qsendOf hh d t)) ∧
      ∀ hh, ys.countP (qIs hh) = if hh = handle then 0 else xs.countP (qIs hh) := by
    intro ys hys
    by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · rw [QueueProofs.holds_unique _ _ _ hys (hlv hl')]
      refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun route id q opt hm => ?_,
        fun hh d t => qsends_drop_query _ _ _ _ _, fun hh => countP_drop_query _ _ _⟩
      have := (List.mem_filter.mp hm).2
      simp [queryOf] at this
    · have hn : ∀ p ∈ live s.lookups, p.request.handle ≠ handle :=
        fun p hp he => hl' ⟨p, hp, he⟩
      rw [QueueProofs.holds_unique _ _ _ hys (hnl hn)]
      refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun route id q opt hm => ?_,
        fun hh d t => qsends_drop_owned _ _ _ _ _, fun hh => countP_drop_owned _ _ _⟩
      obtain ⟨p, hp, hph, -⟩ := h.1.queries xs hxs handle route id q opt (List.mem_filter.mp hm).1
      exact hn p hp hph
  have hkeep : ∀ x ∈ live s'.lookups, x ∈ live s.lookups ∧ x.request.handle ≠ handle := by
    intro x hx
    rw [hlive] at hx
    obtain ⟨hx, hk⟩ := List.mem_filter.mp hx
    exact ⟨hx, by simpa [keeps] using hk⟩
  refine ⟨⟨hsl, ?_, ?_, ?_, ?_, hnow ▸ h.1.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_left 10
  · intro ys hys x hx
    obtain ⟨-, -, -, hc⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.worked xs hxs x hx
    rw [hcfg]
    unfold workOf at this ⊢
    rw [hc, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro ys hys hh hnl
    obtain ⟨-, -, -, hc⟩ := hq ys hys
    rw [hcfg]
    unfold workOf
    rw [hc]
    split
    · rename_i hhe
      subst hhe
      by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = hh
      · obtain ⟨p, hp, hph⟩ := hl'
        have := h.1.worked xs hxs p hp
        rw [hph] at this
        unfold workOf at this
        omega
      · have := h.1.workCap xs hxs hh (fun p hp he => hl' ⟨p, hp, he⟩)
        unfold workOf at this
        omega
    · rename_i hhe
      have := h.1.workCap xs hxs hh (fun p hp hph => by
        refine hnl p ?_ hph
        rw [hlive]
        refine List.mem_filter.mpr ⟨hp, ?_⟩
        have hne : p.request.handle ≠ handle := fun he => hhe (hph ▸ he)
        simp [keeps, hne])
      unfold workOf at this
      exact this
  rotate_left 7
  · intro ys hys x hx j hj hjc
    obtain ⟨-, -, hf, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.counted xs hxs x hx j hj hjc
    unfold recordOfServer at this ⊢
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro ys hys x hx d hd
    obtain ⟨-, -, hf, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.strays xs hxs x hx d hd
    unfold recordOfServer at this ⊢
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro x hx j hj hjc
    rw [hcfg]
    exact h.1.sendsCap x (hkeep x hx).1 j hj hjc
  · intro ys hys hh d hnl
    obtain ⟨-, -, hf, -⟩ := hq ys hys
    unfold recordOfServer
    rw [hnow, hf, hcfg]
    split
    · rename_i hhe
      subst hhe
      rw [List.append_nil]
      by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = hh
      · obtain ⟨p, hp, hph⟩ := hl'
        have := h.1.live_capped xs hxs p hp d
        rw [hph] at this
        unfold recordOfServer at this
        exact Nat.le_trans (sendCount_le_append _ _) this
      · have := h.1.capped xs hxs hh d (fun p hp he => hl' ⟨p, hp, he⟩)
        unfold recordOfServer at this
        exact Nat.le_trans (sendCount_le_append _ _) this
    · rename_i hhe
      have := h.1.capped xs hxs hh d (fun p hp hph => by
        refine hnl p ?_ hph
        rw [hlive]
        refine List.mem_filter.mpr ⟨hp, ?_⟩
        have hne : p.request.handle ≠ handle := fun he => hhe (hph ▸ he)
        simp [keeps, hne])
      unfold recordOfServer at this
      exact this
  rotate_left 1
  · rw [hlive]; exact h.1.handles.filter _
  · intro x hx; exact h.1.begun x (hkeep x hx).1
  · intro x hx; exact h.1.servers x (hkeep x hx).1
  · intro ys hys hh route id q opt hm
    obtain ⟨hin, hno, -, -⟩ := hq ys hys
    obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.1.queries xs hxs hh route id q opt (hin _ hm)
    refine ⟨x, ?_, hxh, hxq, hxr⟩
    rw [hlive]
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    have hne : hh ≠ handle := fun he => by subst he; exact hno route id q opt hm
    simp [keeps, hxh, hne]
  · intro ys hys hh d
    obtain ⟨-, -, hf, -⟩ := hq ys hys
    have := h.1.backoff xs hxs hh d
    unfold recordOfServer at this ⊢
    rw [hnow, hf]
    split
    · rw [List.append_nil]; exact BOk.prefix this
    · exact this
  · intro ys hys x hx j hj hjc t0 ht0
    obtain ⟨-, -, hf, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    unfold recordOfServer at ht0
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)] at ht0
    exact h.1.armed xs hxs x hx j hj hjc t0 (by unfold recordOfServer; exact ht0)
  · by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · exact ⟨_, hlv hl'⟩
    · exact ⟨_, hnl (fun p hp he => hl' ⟨p, hp, he⟩)⟩

end DnsResolverLog
