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

theorem lastBegin_snoc {S : Usize} (tr : List (LEv S)) (e : LEv S) (h : U64) :
    lastBegin (tr ++ [e]) h = match e with
      | .begin r => if r.handle = h then some r else lastBegin tr h
      | _ => lastBegin tr h := by
  unfold lastBegin
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons]
  cases e with
  | begin r => by_cases hr : r.handle = h <;> simp [hr]
  | out t o => rfl
  | reply hh t src => rfl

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
    (u : U16) (p1 : Pending S A) (h : lookup.begin row req now w u = ok p1) :
    p1.request = req ∧ p1.current = req.question.name := by
  unfold lookup.begin at h
  ok_simp h
  obtain ⟨em, edns, hem, rfl⟩ := h
  refine ⟨?_, rfl⟩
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
    obtain ⟨p, back, hmut, p1, hp1, sl, hsl, i, -, i1, -, i2, -, i3, -, rfl⟩ := h'
    obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hreq, -⟩ := begin_row _ req _ _ _ p1 hp1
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
    refine ⟨⟨⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, p1, hmem, hreq⟩
    · simp only; rw [hlive, List.pairwise_append]
      refine ⟨h.1.handles, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp at hb; subst hb; rw [hreq]; exact hfree a ha
    · intro x hx; simp only at hx; rw [hlive] at hx
      rw [lastBegin_snoc]; simp only
      rcases List.mem_append.mp hx with hx | hx
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (hfree x hx)))]
        exact h.1.begun x hx
      · simp at hx; subst hx; rw [hreq]; simp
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
      ∀ hh d t, ys.filterMap (qsendOf hh d t) = xs.filterMap (qsendOf hh d t)) :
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
  refine ⟨hsl, ?_, ?_, ?_, ?_, hnow ▸ h.clock, ?_, ?_⟩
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
    obtain ⟨xs, hxs, -, hf⟩ := hq ys hys
    have := h.backoff xs hxs hh d
    unfold recordOfServer at this ⊢
    rw [hnow, hf]; exact this
  · intro ys hys x hx j hj hjc t0 ht0
    obtain ⟨xs, hxs, -, hf⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    unfold recordOfServer at ht0
    rw [hnow, hf, hr.1] at ht0
    rw [hr.1] at hjc
    have := h.armed xs hxs y hy j hj hjc t0 (by unfold recordOfServer; exact ht0)
    rw [hr.2.2]; exact this

end DnsResolverLog
