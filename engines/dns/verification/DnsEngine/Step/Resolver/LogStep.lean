import DnsEngine.Step.Resolver.LogTick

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

/-- A valid request gives a server. -/
theorem valid_cnt {S : Usize} (req : Lookup S) (hv : lookup.valid req = ok true) : 0 < cntOf req := by
  unfold lookup.valid at hv
  obtain ⟨b, -, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
  split at hv
  · split at hv
    · rw [ok_eq_ok] at hv; cases hv
    · obtain ⟨c, hc, hv⟩ := DnsResolverInv.bind_eq_ok.mp hv
      have hcc := server_count_cnt _ _ hc
      split at hv
      · rw [ok_eq_ok] at hv; cases hv
      · rename_i hc0
        have : c.val ≠ 0 := fun h0 => hc0 (UScalar.eq_of_val_eq (by rw [h0]; rfl))
        omega
  · rw [ok_eq_ok] at hv; cases hv

/-- `unreachable_loop` from `server`: bit `j` is set exactly when it was, or
`j` is a server from `server` on that cannot be reached from this host. -/
theorem unreachable_loop_spec {S P X : Usize} (cfg : Config P X) (r : Lookup S) (count : Usize)
    (hc : count.val ≤ S.val) :
    ∀ (k : Nat) (server : Usize) (mask : U64), server.val + k = count.val → ∀ res,
      tick.Config.unreachable_loop cfg r count mask server = ok res → ∀ j, j < 64 →
        (res.val / 2 ^ j % 2 = 1 ↔ mask.val / 2 ^ j % 2 = 1 ∨
          (server.val ≤ j ∧ j < count.val ∧ ∃ hj : j < S.val, Unreach cfg r j hj)) := by
  intro k
  induction k with
  | zero =>
    intro server mask hk res h j hj
    have hge : ¬ (server < count) := by scalar_tac
    unfold tick.Config.unreachable_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1, h2, -⟩)
      · exact h
      · omega
  | succ k ih =>
    intro server mask hk res h j hj
    have hlt : server < count := by scalar_tac
    have hSv : server.val < S.val := by scalar_tac
    obtain ⟨s1, hs1, hv⟩ := usize_add1 server (by scalar_tac)
    unfold tick.Config.unreachable_loop at h
    simp only [hlt, ↓reduceIte] at h
    ok_simp h
    obtain ⟨cfg1, r1, mask1, htr, s1', hs1', h⟩ := h
    rw [hs1, ok_eq_ok] at hs1'
    subst hs1'
    -- what this step does to the mask
    have hstep : cfg1 = cfg ∧ r1 = r ∧ ∀ j, j < 64 → (mask1.val / 2 ^ j % 2 = 1 ↔
        mask.val / 2 ^ j % 2 = 1 ∨ (j = server.val ∧ ∃ hj : j < S.val, Unreach cfg r j hj)) := by
      split at htr
      · rename_i hc2
        have h64 : server.val < 64 := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hc2; scalar_tac
        have hidx1 : Array.index_usize r.sources server =
            ok (r.sources.val[server.val]'(by rw [r.sources.property]; exact hSv)) := by
          simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
            (show server.val < r.sources.val.length by rw [r.sources.property]; exact hSv)]
        have hidx2 : Array.index_usize r.servers server =
            ok (r.servers.val[server.val]'(by rw [r.servers.property]; exact hSv)) := by
          simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
            (show server.val < r.servers.val.length by rw [r.servers.property]; exact hSv)]
        rw [hidx1, bind_ok, hidx2, bind_ok] at htr
        obtain ⟨v, hvv, htr⟩ := DnsResolverInv.bind_eq_ok.mp htr
        obtain ⟨i1, hi1, htr⟩ := DnsResolverInv.bind_eq_ok.mp htr
        rw [ok_eq_ok, Prod.mk.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        obtain ⟨-, hiff⟩ := source_to_spec cfg r server.val hSv v hvv
        refine ⟨rfl, rfl, fun j hj => ?_⟩
        split at hi1
        · rename_i hge
          ok_simp hi1
          obtain ⟨i2, hi2, rfl⟩ := hi1
          obtain ⟨-, hi2v⟩ := DnsResolverLog.shl_one server i2 hi2
          have hun : Unreach cfg r server.val hSv := hiff.mp (by scalar_tac)
          rw [UScalar.val_or, hi2v, DnsResolverLog.bit_or_pow]
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · exact Or.inr ⟨h, by subst h; exact ⟨hSv, hun⟩⟩
          · rintro (h | ⟨h, -⟩)
            · exact Or.inl h
            · exact Or.inr h
        · rename_i hlt2
          rw [ok_eq_ok] at hi1; subst hi1
          constructor
          · exact Or.inl
          · rintro (h | ⟨rfl, _, hu⟩)
            · exact h
            · exact absurd (hiff.mpr hu) (by scalar_tac)
      · rename_i hc2
        rw [ok_eq_ok, Prod.mk.injEq, Prod.mk.injEq] at htr
        obtain ⟨rfl, rfl, rfl⟩ := htr
        refine ⟨rfl, rfl, fun j hj => ⟨Or.inl, ?_⟩⟩
        rintro (h | ⟨rfl, -⟩)
        · exact h
        · exfalso; apply hc2
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨by scalar_tac, by scalar_tac⟩
    obtain ⟨rfl, rfl, hst⟩ := hstep
    rw [ih s1 mask1 (by omega) res h j hj, hst j hj]
    constructor
    · rintro ((h | ⟨rfl, _, hu⟩) | ⟨h1, h2, hj', hu⟩)
      · exact Or.inl h
      · exact Or.inr ⟨le_refl _, by scalar_tac, hSv, hu⟩
      · exact Or.inr ⟨by omega, h2, hj', hu⟩
    · rintro (h | ⟨h1, h2, hj', hu⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : j = server.val
        · subst he; exact Or.inl (Or.inr ⟨rfl, hj', hu⟩)
        · exact Or.inr ⟨by omega, h2, hj', hu⟩

/-- RFC 1122 3.3.4.3: a begun lookup's removed servers are those that cannot
be reached from this host. -/
theorem unreachable_spec {S P X : Usize} (cfg : Config P X) (r : Lookup S) (u : U64)
    (h : tick.Config.unreachable cfg r = ok u) (hS : S.val ≤ 64) :
    ∀ j (hj : j < S.val), j < cntOf r →
      ((j < 64 ∧ u.val / 2 ^ j % 2 = 1) ↔ Unreach cfg r j hj) := by
  intro j hj hjc
  unfold tick.Config.unreachable at h
  obtain ⟨c, hc, hcv⟩ := server_count_ok r
  rw [hc, bind_ok] at h
  have hcS : c.val ≤ S.val := by rw [hcv]; unfold cntOf; omega
  have h64 : j < 64 := by omega
  have := unreachable_loop_spec cfg r c hcS c.val 0#usize 0#u64 (by simp) u h j h64
  rw [this]
  constructor
  · rintro ⟨-, h | ⟨_, _, _, hu⟩⟩
    · simp at h
    · exact hu
  · intro hu; exact ⟨h64, Or.inr ⟨by simp, by omega, hj, hu⟩⟩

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

theorem FailReason.extend {S P X : Usize} {cfg : Config P X} {tr : List (LEv S)} {hh : U64}
    {why : Failure} {n : Nat} (h : FailReason cfg tr hh why n) (ev : List (LEv S)) :
    FailReason cfg (tr ++ ev) hh why n := by
  rcases h with hb | ⟨pre, hpre, req, hl, hok⟩
  · exact Or.inl hb
  · exact Or.inr ⟨pre, hpre.trans (List.prefix_append tr ev), req, hl, hok⟩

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

/-- A begun row: what `RowGood` reads of it. -/
theorem begin_row2 {S A : Usize} (row : Pending S A) (req : Lookup S) (now : U64) (w : U32)
    (u : U16) (un : U64) (p1 : Pending S A) (h : lookup.begin row req now w u un = ok p1) :
    p1.removed = un ∧ p1.preferred = none ∧ p1.attempt_count = 0#usize ∧
      p1.tcp_sends = Array.repeat S 0#u32 ∧ (req.edns = .Required → p1.edns = true) ∧
      (p1.edns = true → req.edns ≠ .Off) := by
  unfold lookup.begin at h
  ok_simp h
  obtain ⟨em, edns, hem, rfl⟩ := h
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩ <;>
  cases hr : req.edns <;> rw [hr] at hem <;> simp only [ok_eq_ok, Prod.mk.injEq] at hem <;>
    (obtain ⟨-, rfl⟩ := hem; simp)

theorem begin_rowGood {S A P X : Usize} (cfg : Config P X) (life : List (LEv S)) (row : Pending S A)
    (req : Lookup S) (now : U64) (w : U32) (u : U16) (un : U64) (p1 : Pending S A)
    (h : lookup.begin row req now w u un = ok p1) (hun : tick.Config.unreachable cfg req = ok un)
    (hS : S.val ≤ 64) (hv : lookup.valid req = ok true) : RowGood cfg life p1 := by
  obtain ⟨hreq, -, -, -⟩ := begin_row _ req _ _ _ _ p1 h
  obtain ⟨hrm, hpf, hac, -, hreqd, hask⟩ := begin_row2 _ req _ _ _ _ p1 h
  have hsp := unreachable_spec cfg req un hun hS
  have hatt : attList p1 = [] := by unfold attList; rw [hac]; simp
  refine ⟨fun j hj hjc hr => ?_, fun j hj hjc hu => ?_, fun k hk => ?_, fun _ a ha => ?_,
    fun a ha => ?_, fun hr => ?_, fun he => ?_, ?_⟩
  · left; rw [hreq] at hjc ⊢
    unfold RemovedBit at hr; rw [hrm] at hr
    exact (hsp j hj hjc).mp hr
  · rw [hreq] at hjc hu
    unfold RemovedBit; rw [hrm]
    exact (hsp j hj hjc).mpr hu
  · rw [hpf] at hk; cases hk
  · rw [hatt] at ha; cases ha
  · rw [hatt] at ha; cases ha
  · rw [hreq] at hr; exact hreqd hr
  · rw [hreq]; exact hask he
  · rw [hreq]; exact valid_cnt req hv

/-- `begin` of a valid request with a free handle: either the table had no free
slot and nothing changed, or the lookup is live and the run shows it begun. -/
theorem begin_inv2 {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : K m tr s) (hv : lookup.valid req = ok true)
    (hfree : ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle) (hS : S.val ≤ 64) :
    Ok (Dns.begin s req) (fun s' => (K m (tr ++ [.begin req]) s' ∧
      ∃ p ∈ live s'.lookups, p.request = req ∧ live s'.lookups = live s.lookups ++ [p] ∧
        p.remaining.val = s.config.work_limit.val) ∨ s' = s) := by
  intro s' h'
  unfold Dns.begin at h'
  ok_simp h'
  obtain ⟨slot, hfr, h'⟩ := h'
  split at h'
  · rename_i hsL'
    ok_simp h'
    obtain ⟨unr, hunr, p, back, hmut, p1, hp1, sl, hsl, i, -, i1, -, i2, -, i3, -, rfl⟩ := h'
    obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hreq, -, hus, hrm⟩ := begin_row _ req _ _ _ _ p1 hp1
    have htcpz := (begin_row2 _ req _ _ _ _ p1 hp1).2.2.2.1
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
    -- the facts `Inv2` gained for failure reasons
    have hlifeB : ∀ x ∈ live s.lookups, lifeOf (tr ++ [.begin req]) x.request.handle =
        lifeOf tr x.request.handle ++ [.begin req] := by
      intro x hx
      rw [lifeOf_snoc, ite_eq_right_of_eq_false _ _ (eq_false (by
        simp only [LEv.begins, decide_eq_true_eq]; exact Ne.symm (hfree x hx)))]
    have hnoqB : ∀ xs, QueueProofs.Holds s.output xs → ∀ r id q opt,
        Queued.Query req.handle r id q opt ∉ xs := by
      intro xs hxs r id q opt hm
      obtain ⟨z, hz, hzh, -⟩ := h.1.queries xs hxs _ _ id q opt hm
      exact hfree z hz hzh
    have hRG : ∀ x ∈ live sl, RowGood s.config (lifeOf (tr ++ [.begin req]) x.request.handle) x := by
      intro x hx
      rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [hlifeB x hx]
        exact RowGood.life (fun e he => List.mem_append_left _ he) (h.1.rowsGood x hx)
      · simp at hx; subst hx
        exact begin_rowGood _ _ _ req _ _ _ _ x hp1 hunr hS hv
    have hCG : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ live sl, ∀ j (hj : j < S.val),
        j < cntOf x.request →
          (x.udp_sends.val[j]'(by rw [x.udp_sends.property]; exact hj)).val ≤
            sendCount (recordOfServer (tr ++ [.begin req]) xs s.now.val x.request.handle
              (serverOf x.request j hj)) := by
      intro xs hxs x hx j hj hjc
      rw [hlive] at hx
      rw [hrecB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.countedGe xs hxs x hx j hj hjc
      · simp at hx; subst hx
        simp [hus, Array.repeat]
    have hOpt : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ live sl, x.request.edns = .Required →
        OptAll (lifeOf (tr ++ [.begin req]) x.request.handle) x.request.handle ∧
          ∀ r id q opt, Queued.Query x.request.handle r id q opt ∈ xs → opt.isSome := by
      intro xs hxs x hx hreqd
      rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h1, h2⟩ := h.1.optOk xs hxs x hx hreqd
        refine ⟨fun t r id q opt pe hm => ?_, h2⟩
        rw [hlifeB x hx] at hm
        rcases List.mem_append.mp hm with hm | hm
        · exact h1 t r id q opt pe hm
        · simp at hm
      · simp at hx; subst hx
        refine ⟨fun t r id q opt pe hm => ?_, fun r id q opt hm => ?_⟩
        · rw [lifeOf_snoc, ite_eq_left_of_eq_true _ _ (eq_true (by simp [LEv.begins, hreq]))] at hm
          cases hm
        · rw [hreq] at hm; exact absurd hm (hnoqB xs hxs r id q opt)
    have hTcp : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ live sl, ∀ j (hj : j < S.val),
        j < cntOf x.request →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            tcpSends (lifeOf (tr ++ [.begin req]) x.request.handle) x.request.handle
              (serverOf x.request j hj) + xs.countP (qTcpTo s x.request.handle (serverOf x.request j hj)) := by
      intro xs hxs x hx j hj hjc
      rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [hlifeB x hx, tcpSends, List.countP_append]
        have := h.1.tcpGe xs hxs x hx j hj hjc
        unfold tcpSends at this
        simp only [List.countP_cons, List.countP_nil]
        omega
      · simp at hx; subst hx
        simp [htcpz, Array.repeat]
    refine ⟨⟨⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hRG, hCG, hOpt,
      fun xs hxs hh why hm => (h.1.fails xs hxs hh why hm).extend _, h.1.keysOk, hTcp⟩, ?_⟩,
      p1, hmem, hreq, hlive, by rw [hrm]⟩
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
    (hgood : ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s'.lookups)[i]? = some x →
      RowGood s.config (lifeOf tr y.request.handle) y → RowGood s.config (lifeOf tr y.request.handle) x)
    (hq : ∀ ys, QueueProofs.Holds s'.output ys → ∃ xs, QueueProofs.Holds s.output xs ∧
      (∀ y ∈ ys, isQuery y = true → y ∈ xs) ∧
      (∀ hh d t, ys.filterMap (qsendOf hh d t) = xs.filterMap (qsendOf hh d t)) ∧
      (∀ hh, ys.countP (qIs hh) ≤ xs.countP (qIs hh)) ∧
      (∀ hh why, Queued.Failed hh why ∈ ys → Queued.Failed hh why ∈ xs) ∧
      ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s'.lookups)[i]? = some x →
        ∀ j (hj : j < S.val), j < cntOf y.request → ∀ T,
          (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val ≤
            T + xs.countP (qTcpTo s y.request.handle (serverOf y.request j hj)) →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            T + ys.countP (qTcpTo s y.request.handle (serverOf y.request j hj)))
    (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) :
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
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hconn.1, hconn.2]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  have hto2 : ∀ x ∈ live s'.lookups, ∃ (i : Nat) (y : Pending S A), (live s.lookups)[i]? = some y ∧
      (live s'.lookups)[i]? = some x ∧ SameRow y x := by
    intro x hx
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hx
    obtain ⟨y, hy, hr⟩ := hpos i x hi
    exact ⟨i, y, hy, hi, hr⟩
  refine ⟨hsl, ?_, ?_, ?_, ?_, hnow ▸ h.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 12
  · intro x hx
    obtain ⟨i, y, hy, hx', hr⟩ := hto2 x hx
    rw [hcfg, hr.1]
    exact hgood i y x hy hx' (h.rowsGood y (List.mem_of_getElem? hy))
  · intro ys hys x hx j hj hjc
    obtain ⟨xs, hxs, -, hf, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    have hjc' : j < cntOf y.request := by rw [← hr.1]; exact hjc
    have := h.countedGe xs hxs y hy j hj hjc'
    unfold recordOfServer at this ⊢
    rw [hnow, hf, hr.1, hr.2.2.2.1]
    exact this
  · intro ys hys x hx hreq
    obtain ⟨xs, hxs, hin, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    rw [hr.1] at hreq ⊢
    obtain ⟨h1, h2⟩ := h.optOk xs hxs y hy hreq
    exact ⟨h1, fun r id q opt hm => h2 r id q opt (hin _ hm rfl)⟩
  · intro ys hys hh why hm
    obtain ⟨xs, hxs, -, -, -, hfl, -⟩ := hq ys hys
    rw [hcfg, hnow]; exact h.fails xs hxs hh why (hfl hh why hm)
  · unfold connsOf; rw [hconn.1, hconn.2]; exact h.keysOk
  · intro ys hys x hx j hj hjc
    obtain ⟨xs, hxs, -, -, -, -, htc⟩ := hq ys hys
    obtain ⟨i, y, hy, hx', hr⟩ := hto2 x hx
    have hjc' : j < cntOf y.request := by rw [← hr.1]; exact hjc
    have h1 := h.tcpGe xs hxs y (List.mem_of_getElem? hy) j hj hjc'
    have h2 := htc i y x hy hx' j hj hjc' _ h1
    rw [hqt, hr.1]
    exact h2
  rotate_left 10
  · intro ys hys x hx
    obtain ⟨xs, hxs, -, -, hc, -⟩ := hq ys hys
    obtain ⟨y, hy, hr⟩ := hto x hx
    have := h.worked xs hxs y hy
    have := hc y.request.handle
    have := hr.2.2.2.2
    rw [hcfg, hr.1]
    unfold workOf at *
    omega
  · intro ys hys hh hnl
    obtain ⟨xs, hxs, -, -, hc, -⟩ := hq ys hys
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

/-! ## A TCP query lost unsent gives its lookup the send back (`release_unsent`) -/

theorem iteT {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : (if c then a else b) = a :=
  ite_eq_left_of_eq_true _ _ (eq_true h)

theorem iteF {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) : (if c then a else b) = b :=
  ite_eq_right_of_eq_false _ _ (eq_false h)

theorem live_rowOk' {S A L P X : Usize} {cfg : Config P X} {sl : slots.Slots (Pending S A) L}
    (hok : RowsOk cfg sl.rows) (hsl : SlotsOk sl) (p : Pending S A) (hp : p ∈ live sl) :
    RowOk cfg p := by
  unfold live at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨o, ho, hrow⟩ := hp
  have hoL : o.val < L.val := hsl.2.2 o (List.mem_of_mem_take ho)
  rw [List.getElem?_eq_getElem (by rw [sl.rows.property]; exact hoL)] at hrow
  cases hrow
  exact hok o.val hoL

theorem RowGood.unsent {S A P X : Usize} {c : Config P X} {life : List (LEv S)} {p p' : Pending S A}
    {server : Nat} (hu : Unsent p p' server) (hg : RowGood c life p) : RowGood c life p' := by
  obtain ⟨⟨sent, sc, ts, rfl⟩, hts⟩ := hu
  refine ⟨hg.removedOk, hg.unreach, fun k hk => ?_, hg.udpOnly, hg.attServers, hg.required, hg.asked,
    hg.cntPos⟩
  obtain ⟨a1, a2, a3⟩ := hg.pref k hk
  refine ⟨a1, a2, ?_⟩
  have hkS : k.val < S.val := by have : cntOf p.request ≤ S.val := by unfold cntOf; omega
                                 omega
  unfold sentAt at a3 ⊢
  simp only at a3 ⊢
  split
  · rename_i ht
    rw [iteT ht] at a3
    have := hts k.val hkS
    simp only at this
    rw [List.getD_eq_getElem _ _ (by rw [ts.property]; exact hkS)] at ⊢
    rw [List.getD_eq_getElem _ _ (by rw [p.tcp_sends.property]; exact hkS)] at a3
    rw [this]; split <;> omega
  · rename_i ht
    rw [iteF ht] at a3
    exact a3

theorem sameRow_unsent {S A : Usize} {p p' : Pending S A} {server : Nat} (hu : Unsent p p' server) :
    SameRow p p' := by
  obtain ⟨⟨sent, sc, ts, rfl⟩, -⟩ := hu
  exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩

/-- RFC 1035 7.1 (board decision, option (a)): `unsend` at the server
`server_at` names takes one send off exactly the server at `remote`. -/
theorem unsend_server_at {S A P X : Usize} {cfg : Config P X} (p p' : Pending S A) (remote : Endpoint)
    (sv : Usize) (hsv : reply.server_at p remote = ok sv) (hok : RowOk cfg p)
    (hA : cfg.work_limit.val ≤ A.val) (hsrv : ServersOk p.request)
    (h : lookup.unsend p sv = ok p') :
    Unsent p p' sv.val ∧ ∀ j (hj : j < S.val), j < cntOf p.request →
      (p'.tcp_sends.val[j]'(by rw [p'.tcp_sends.property]; exact hj)).val =
        (p.tcp_sends.val[j]'(by rw [p.tcp_sends.property]; exact hj)).val -
          (if epOf remote = serverOf p.request j hj then 1 else 0) := by
  obtain ⟨-, hu⟩ := DnsResolverInv.unsend_row p sv hok hA p' h
  refine ⟨hu, fun j hj hjc => ?_⟩
  rw [hu.2 j hj]
  obtain ⟨k, hk, hkr, hbefore, hat⟩ := DnsEngineTakeReplyServer.server_at_spec p remote
  rw [hsv, ok_eq_ok] at hk
  subst hk
  have hcc : (if p.request.server_count < S then p.request.server_count else S).val = cntOf p.request := by
    unfold cntOf; split <;> scalar_tac
  by_cases he : epOf remote = serverOf p.request j hj
  · rw [iteT he]
    have hle : sv.val ≤ j := by
      by_contra hlt
      exact hbefore j hj (by omega) he.symm
    have hsvc : sv.val < cntOf p.request := by omega
    have hsvS : sv.val < S.val := by unfold cntOf at hsvc; omega
    have heq := hat hsvS (by omega)
    have : sv.val = j := hsrv _ _ hsvS hj hsvc hjc (heq.trans he)
    rw [iteT this.symm]
  · rw [iteF he]
    have hne : ¬ (j = sv.val) := by
      intro hjs
      subst hjs
      have hsvc : sv.val < (if p.request.server_count < S then p.request.server_count else S).val := by
        omega
      exact he (hat hj hsvc).symm
    rw [iteF hne, Nat.sub_zero]

/-- One output through `release_unsent`, position by position: a live row
whose handle the output's TCP query on the connection carries gives that
send back; every other row stays as it was. -/
theorem unsend1_live {L S A C Q P X : Usize} (key : U64) (remote : Endpoint)
    (sl sl1 : slots.Slots (Pending S A) L) (x : Queued)
    (h : Unsend1 (C := C) (Q := Q) (P := P) (X := X) key remote sl x sl1) (hsl : SlotsOk sl)
    (hd : (live sl).Pairwise (fun a b => a.request.handle ≠ b.request.handle)) :
    sl1.order = sl.order ∧ sl1.count = sl.count ∧
    (∀ k (hk : k < L.val), sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk) =
        sl.rows.val[k]'(by rw [sl.rows.property]; exact hk) ∨
      ∃ sv, reply.server_at (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) remote = ok sv ∧
        lookup.unsend (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) sv =
          ok (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk))) ∧
    ∀ (i : Nat) (y : Pending S A), (live sl)[i]? = some y → ∃ x1, (live sl1)[i]? = some x1 ∧
      (onKey key x = some y.request.handle →
        ∃ sv, reply.server_at y remote = ok sv ∧ lookup.unsend y sv = ok x1) ∧
      (onKey key x ≠ some y.request.handle → x1 = y) := by
  unfold Unsend1 at h
  split at h
  · rename_i hn
    subst h
    refine ⟨rfl, rfl, fun k hk => Or.inl rfl, fun i y hy => ⟨y, hy, fun he => ?_, fun _ => rfl⟩⟩
    rw [hn] at he; cases he
  · rename_i hh hk
    obtain ⟨t, t', rfl, ht, rfl⟩ := h
    unfold Dns.unsend at ht
    ok_simp ht
    obtain ⟨at_, hat, ht⟩ := ht
    unfold slots.Slots.find slots.Slots.find_from at hat
    obtain ⟨-, hr2, hr3, hr4⟩ := DnsEngineCancel.find_from_loop_handle t.lookups hh hsl.1
      t.lookups.count.val 0#usize (by simp) at_ hat
    split at ht
    · rename_i hlt
      ok_simp ht
      obtain ⟨slot, hslot, ht⟩ := ht
      split at ht
      · ok_simp ht
        obtain ⟨p, hp, sv, hsv, p1, back, hmut, p2, hp2, rfl⟩ := ht
        obtain ⟨hsL, rfl, rfl⟩ := DnsResolverInv.rows_index_mut _ _ _ _ hmut
        obtain ⟨hsL', rfl⟩ := DnsResolverInv.rows_index _ _ _ hp
        obtain ⟨o, ho, hso, -, hrowAt⟩ := rowAt_slot _ _ hsl at_ slot (by scalar_tac) hslot
        have hpl : (live t.lookups)[at_.val]? = some
            (t.lookups.rows.val[slot.val]'(by rw [t.lookups.rows.property]; exact hsL)) := by
          rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true (by scalar_tac)), hrowAt,
            List.getElem?_eq_getElem]
        obtain ⟨p0, hp0, hp0h⟩ := hr4 (by scalar_tac)
        have hp0e : p0 = t.lookups.rows.val[slot.val]'(by rw [t.lookups.rows.property]; exact hsL) := by
          rw [hrowAt, List.getElem?_eq_getElem] at hp0; exact (Option.some.inj hp0).symm
        subst hp0e
        have hlive : live { t.lookups with rows := Aeneas.Std.Array.set t.lookups.rows slot p2 } =
            (live t.lookups).set at_.val p2 := by
          have := set_live t.lookups hsl slot p2 at_.val o ho hso
          simp only [show at_.val < t.lookups.count.val by scalar_tac, ↓reduceIte] at this
          exact this
        refine ⟨rfl, rfl, fun k hk => ?_, fun i y hy => ?_⟩
        · simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
          split
          · rename_i hke; subst hke; exact Or.inr ⟨sv, hsv, hp2⟩
          · exact Or.inl rfl
        · rw [hlive]
          by_cases hia : i = at_.val
          · subst hia
            rw [hpl] at hy; cases hy
            refine ⟨p2, by simp [List.getElem?_set, (List.getElem?_eq_some_iff.mp hpl).1],
              fun _ => ⟨sv, hsv, hp2⟩, fun hne => absurd (by rw [hk, hp0h]) hne⟩
          · refine ⟨y, by rw [List.getElem?_set_ne (Ne.symm hia)]; exact hy, fun he => ?_, fun _ => rfl⟩
            exfalso
            rw [hk, Option.some.injEq] at he
            have hi' : i < (live t.lookups).length := (List.getElem?_eq_some_iff.mp hy).1
            have ha' : at_.val < (live t.lookups).length := (List.getElem?_eq_some_iff.mp hpl).1
            have := pairwise_ne_getElem (f := fun a : Pending S A => a.request.handle) hd ha' hi' hia
            have hyi : (live t.lookups)[i] = y := Option.some.inj ((List.getElem?_eq_getElem hi').symm.trans hy)
            have hai : (live t.lookups)[at_.val] = _ :=
              Option.some.inj ((List.getElem?_eq_getElem ha').symm.trans hpl)
            rw [hyi, hai, hp0h] at this
            exact this he.symm
      · rename_i hge
        exfalso
        obtain ⟨o, -, -, hsL, -⟩ := rowAt_slot _ _ hsl at_ slot (by scalar_tac) hslot
        exact hge (by scalar_tac)
    · rename_i hge
      rw [ok_eq_ok] at ht; subst ht
      refine ⟨rfl, rfl, fun k hk => Or.inl rfl, fun i y hy => ⟨y, hy, fun he => ?_, fun _ => rfl⟩⟩
      exfalso
      rw [hk, Option.some.injEq] at he
      rw [live_getElem? _ hsl] at hy
      split at hy
      · rename_i hic
        exact hr3 i (by simp) (by scalar_tac) y hy he.symm
      · cases hy

/-- The outputs `xs` through `release_unsent`: the table keeps its order,
every row keeps what `Inv2` reads but its TCP counts, and each live row's TCP
count to the server at `remote` goes down by its queries in `xs`. -/
theorem unsends_live {L S A C Q P X : Usize} {cfg : Config P X} (key : U64) (remote : Endpoint)
    (hA : cfg.work_limit.val ≤ A.val) :
    ∀ (xs : List Queued) (sl sl' : slots.Slots (Pending S A) L),
      Unsends (C := C) (Q := Q) (P := P) (X := X) key remote sl xs sl' → SlotsOk sl →
      RowsOk cfg sl.rows → (live sl).Pairwise (fun a b => a.request.handle ≠ b.request.handle) →
      (∀ p ∈ live sl, ServersOk p.request) →
      sl'.order = sl.order ∧ sl'.count = sl.count ∧
      (∀ k (hk : k < L.val), SameRow (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
        (sl'.rows.val[k]'(by rw [sl'.rows.property]; exact hk)) ∧
        ∀ {P' X' : Usize} (c : Config P' X') life,
          RowGood c life (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) →
          RowGood c life (sl'.rows.val[k]'(by rw [sl'.rows.property]; exact hk))) ∧
      ∀ (i : Nat) (y x : Pending S A), (live sl)[i]? = some y → (live sl')[i]? = some x →
        ∀ j (hj : j < S.val), j < cntOf y.request →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val -
              (if epOf remote = serverOf y.request j hj then
                xs.countP (fun z => decide (onKey key z = some y.request.handle)) else 0) := by
  intro xs
  induction xs with
  | nil =>
    intro sl sl' h _ _ _ _
    unfold Unsends at h; subst h
    refine ⟨rfl, rfl, fun k hk => ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, fun _ _ hg => hg⟩,
      fun i y x hy hx j hj hjc => ?_⟩
    rw [hy] at hx; cases hx
    simp
  | cons z xs ih =>
    intro sl sl' h hsl hok hd hsrv
    obtain ⟨sl1, h1, h2⟩ := h
    obtain ⟨o1, c1, hrow1, hpos1⟩ := unsend1_live key remote sl sl1 z h1 hsl hd
    -- each slot: unchanged, or the send given back
    have hslot : ∀ k (hk : k < L.val), SameRow (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
        (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk)) ∧
        RowOk cfg (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk)) ∧
        ∀ {P' X' : Usize} (c : Config P' X') life,
          RowGood c life (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) →
          RowGood c life (sl1.rows.val[k]'(by rw [sl1.rows.property]; exact hk)) := by
      intro k hk
      rcases hrow1 k hk with he | ⟨sv, -, hu⟩
      · rw [he]; exact ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩, hok k hk, fun _ _ hg => hg⟩
      · obtain ⟨hok1, hun⟩ := DnsResolverInv.unsend_row _ sv (hok k hk) hA _ hu
        exact ⟨sameRow_unsent hun, hok1, fun _ _ hg => RowGood.unsent hun hg⟩
    have hsl1 : SlotsOk sl1 := by
      obtain ⟨a, b, c⟩ := hsl; exact ⟨by rw [c1]; exact a, by rw [o1]; exact b, by rw [o1]; exact c⟩
    have hok1 : RowsOk cfg sl1.rows := fun k hk => (hslot k hk).2.1
    -- the live rows of `sl1` are those of `sl`, position by position
    have hlen : (live sl1).length = (live sl).length := by
      rw [live_length _ hsl1, live_length _ hsl, c1]
    have hmap : ∀ (i : Nat) (x1 : Pending S A), (live sl1)[i]? = some x1 →
        ∃ y, (live sl)[i]? = some y ∧ SameRow y x1 := by
      intro i x1 hx1
      have hi : i < (live sl).length := by rw [← hlen]; exact (List.getElem?_eq_some_iff.mp hx1).1
      obtain ⟨x1', hx1', hc1, hc2⟩ := hpos1 i _ (List.getElem?_eq_getElem hi)
      rw [hx1] at hx1'; cases hx1'
      refine ⟨_, List.getElem?_eq_getElem hi, ?_⟩
      by_cases he : onKey key z = some (live sl)[i].request.handle
      · obtain ⟨sv, hsv, hu⟩ := hc1 he
        obtain ⟨-, hun⟩ := DnsResolverInv.unsend_row _ sv (live_rowOk' hok hsl _ (List.getElem_mem hi)) hA _ hu
        exact sameRow_unsent hun
      · rw [hc2 he]; exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩
    have hd1 : (live sl1).Pairwise (fun a b => a.request.handle ≠ b.request.handle) := by
      have hm : (live sl1).map (fun a => a.request.handle) = (live sl).map (fun a => a.request.handle) := by
        apply List.ext_getElem?
        intro i
        rw [List.getElem?_map, List.getElem?_map]
        cases hx : (live sl1)[i]? with
        | none =>
          cases hy : (live sl)[i]? with
          | none => rfl
          | some y =>
            have := (List.getElem?_eq_some_iff.mp hy).1
            rw [← hlen] at this
            rw [List.getElem?_eq_getElem this] at hx; cases hx
        | some x1 =>
          obtain ⟨y, hy, hr⟩ := hmap i x1 hx
          rw [hy]; simp [hr.1]
      rw [← List.pairwise_map (f := fun a : Pending S A => a.request.handle)] at hd ⊢
      rwa [hm]
    have hsrv1 : ∀ p ∈ live sl1, ServersOk p.request := by
      intro p hp
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hp
      obtain ⟨y, hy, hr⟩ := hmap i p hi
      rw [hr.1]; exact hsrv y (List.mem_of_getElem? hy)
    obtain ⟨o2, c2, hrow2, htcp2⟩ := ih sl1 sl' h2 hsl1 hok1 hd1 hsrv1
    refine ⟨o2.trans o1, c2.trans c1, fun k hk => ⟨?_, fun c life hg => (hrow2 k hk).2 c life
      ((hslot k hk).2.2 c life hg)⟩, fun i y x hy hx j hj hjc => ?_⟩
    · obtain ⟨a1, b1, c1', d1, e1⟩ := (hslot k hk).1
      obtain ⟨a2, b2, c2', d2, e2⟩ := (hrow2 k hk).1
      exact ⟨a2.trans a1, b2.trans b1, c2'.trans c1', d2.trans d1, Nat.le_trans e2 e1⟩
    · obtain ⟨x1, hx1, hc1, hc2⟩ := hpos1 i y hy
      have hyx1 : SameRow y x1 := by
        obtain ⟨y', hy', hr'⟩ := hmap i x1 hx1
        rw [hy] at hy'; cases hy'; exact hr'
      have hjc1 : j < cntOf x1.request := by rw [hyx1.1]; exact hjc
      have hb := htcp2 i x1 x hx1 hx j hj hjc1
      rw [show serverOf x1.request j hj = serverOf y.request j hj by unfold serverOf; rw [hyx1.1],
        hyx1.1] at hb
      rw [List.countP_cons]
      by_cases he : onKey key z = some y.request.handle
      · obtain ⟨sv, hsv, hu⟩ := hc1 he
        obtain ⟨-, hb1⟩ := unsend_server_at y x1 remote sv hsv (live_rowOk' hok hsl y (List.mem_of_getElem? hy))
          hA (hsrv y (List.mem_of_getElem? hy)) hu
        have := hb1 j hj hjc
        simp only [he, decide_true, ↓reduceIte] at ⊢
        split
        · rename_i hep
          rw [iteT hep] at hb this
          omega
        · rename_i hep
          rw [iteF hep] at hb this
          omega
      · have hx1y := hc2 he
        subst hx1y
        simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at ⊢
        exact hb

/-- `lose`: the transmissions on the connection leave the row; nothing that
`RowGood` reads changes but those in flight, which only shrink. -/
theorem lose_keep {S A : Usize} (p p' : Pending S A) (key now : U64) (h : lookup.lose p key now = ok p') :
    Keep p p' ∧ SameRow p p' := by
  unfold lookup.lose at h
  ok_simp h
  obtain ⟨b, -, h⟩ := h
  split at h
  · ok_simp h
    obtain ⟨i, a, hrem, rfl⟩ := h
    refine ⟨Keep.of (h7 := fun x hx => ?_), ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩⟩
    unfold table.remove at hrem
    exact remove_loop_sub _ key p.attempts p.attempt_count p.attempt_count.val p.attempts 0#usize 0#usize
      (by simp) (le_refl _) (fun _ _ _ => rfl) (fun x hx => by simp at hx) _ hrem x hx
  · rw [ok_eq_ok] at h; subst h
    exact ⟨Keep.of, ⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩⟩

theorem lose_all_loop_keep {L S A : Usize} (key now : U64) :
    ∀ (sl : slots.Slots (Pending S A) L) (at_ : Usize),
      Ok (lookup.lose_all_loop sl key now at_) (fun r => RowsSame sl.rows r.1 ∧
        r.2.1 = sl.order ∧ r.2.2 = sl.count ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (r.1.val[k]'(by rw [r.1.property]; exact hk))) := by
  apply lookup.lose_all_loop.fixpoint_induct key now
    (motive := fun f => ∀ (sl : slots.Slots (Pending S A) L) at_, Ok (f sl at_)
      (fun r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (r.1.val[k]'(by rw [r.1.property]; exact hk))))
  · exact Ok.admissible2 (α := slots.Slots (Pending S A) L)
      (γ := Array (Pending S A) L × Array U16 L × Usize)
      (fun sl _ r => RowsSame sl.rows r.1 ∧ r.2.1 = sl.order ∧ r.2.2 = sl.count ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (r.1.val[k]'(by rw [r.1.property]; exact hk)))
  · intro f ih sl at_ r h
    dsimp only at h
    split at h
    · ok_simp h
      obtain ⟨a, ha, at1, -, h⟩ := h
      obtain ⟨h1, h2, h3, h4⟩ := ih _ at1 r h
      have hsa : RowsSame sl.rows a ∧ ∀ k (hk : k < L.val),
          Keep (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk))
            (a.val[k]'(by rw [a.property]; exact hk)) := by
        split at ha
        · ok_simp ha
          obtain ⟨i, -, slot, -, ha⟩ := ha
          split at ha
          · ok_simp ha
            obtain ⟨p, back, hmut, p1, hp1, rfl⟩ := ha
            obtain ⟨hsl, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
            obtain ⟨hk1, hs1⟩ := lose_keep _ p1 key now hp1
            refine ⟨RowsSame.set _ _ hsl _ hs1, fun k hk => ?_⟩
            simp only [Aeneas.Std.Array.set_val_eq, List.getElem_set]
            split
            · rename_i he; subst he; exact hk1
            · exact Keep.of
          · rw [ok_eq_ok] at ha; subst ha; exact ⟨RowsSame.refl _, fun k hk => Keep.of⟩
        · rw [ok_eq_ok] at ha; subst ha; exact ⟨RowsSame.refl _, fun k hk => Keep.of⟩
      refine ⟨hsa.1.trans h1, h2, h3, fun k hk => ?_⟩
      obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7⟩ := hsa.2 k hk
      obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := h4 k hk
      exact ⟨b0.trans a0, b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
        fun x hx => a7 x (b7 x hx)⟩
    · rw [ok_eq_ok] at h; subst h; exact ⟨RowsSame.refl _, rfl, rfl, fun k hk => Keep.of⟩

/-- Same order and count: a live row at a position is the row in one slot of
each table. -/
theorem live_pos_slot {L S A : Usize} (sl sl' : slots.Slots (Pending S A) L) (hsl : SlotsOk sl)
    (hord : sl'.order = sl.order) (hcnt : sl'.count = sl.count) (i : Nat) (x : Pending S A)
    (hx : (live sl')[i]? = some x) :
    ∃ k, ∃ hk : k < L.val, (live sl)[i]? = some (sl.rows.val[k]'(by rw [sl.rows.property]; exact hk)) ∧
      x = sl'.rows.val[k]'(by rw [sl'.rows.property]; exact hk) := by
  have hsl' : SlotsOk sl' := by
    obtain ⟨a, b, c⟩ := hsl; exact ⟨by rw [hcnt]; exact a, by rw [hord]; exact b, by rw [hord]; exact c⟩
  rw [live_getElem? _ hsl'] at hx
  split at hx
  · rename_i hi
    unfold rowAt at hx
    rw [hord] at hx
    cases ho : sl.order.val[i]? with
    | none => rw [ho] at hx; cases hx
    | some o =>
      rw [ho] at hx
      have hoL : o.val < L.val := hsl.2.2 o (List.mem_of_getElem? ho)
      refine ⟨o.val, hoL, ?_, ?_⟩
      · rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true (by rw [← hcnt]; exact hi))]
        unfold rowAt; rw [ho]; exact List.getElem?_eq_getElem _
      · dsimp only at hx
        rw [List.getElem?_eq_getElem (by rw [sl'.rows.property]; exact hoL)] at hx
        exact (Option.some.inj hx).symm
  · cases hx

/-- A query's count on a server, split into those on connection `key` and the rest. -/
theorem countP_qTcp_split {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (key hh : U64)
    (d : Dns.Endpoint) (xs : List Queued) :
    xs.countP (qTcpTo s hh d) = (xs.filter fun x => !usesKey key x).countP (qTcpTo s hh d) +
      (if srcOf s (.Tcp key) = some d then xs.countP (fun z => decide (onKey key z = some hh)) else 0) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.countP_cons, ih, List.filter_cons]
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm =>
        simp [usesKey, qTcpTo, onKey]
      | Tcp k =>
        by_cases hk : k = key
        · subst hk
          simp only [usesKey, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          by_cases hs : srcOf s (.Tcp k) = some d
          · simp only [hs, ↓reduceIte, List.countP_cons, onKey]
            by_cases hh' : h' = hh
            · subst hh'; simp [qTcpTo, hs]; omega
            · simp [qTcpTo, hh']
          · simp only [hs, ↓reduceIte, qTcpTo, decide_eq_true_eq, and_false, decide_false,
              Bool.false_eq_true, Nat.add_zero]
        · simp only [usesKey, hk, decide_false, Bool.not_false, ↓reduceIte, List.countP_cons]
          split
          · simp only [List.countP_cons, onKey, hk, ↓reduceIte, reduceCtorEq, decide_false,
              Bool.false_eq_true, Nat.add_zero]
            omega
          · simp only [onKey, hk, ↓reduceIte, reduceCtorEq, decide_false, Bool.false_eq_true,
              Nat.add_zero]
    | _ =>
      simp only [usesKey, Bool.not_false, ↓reduceIte, List.countP_cons, qTcpTo, onKey,
        Bool.false_eq_true, reduceCtorEq, decide_false]
      split <;> simp

/-- The connection's remote end, as `srcOf` names it. -/
theorem srcOf_remote {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (key : U64) (remote : Endpoint)
    (h : reply.connection_remote s.connections s.connection_count key = ok (some remote)) :
    srcOf s (.Tcp key) = some (epOf remote) := by
  unfold srcOf; simp only [h, ofResult_ok]

theorem srcOf_remote_none {L S A C Q P X : Usize} (s : Dns L S A C Q P X) (key : U64)
    (h : reply.connection_remote s.connections s.connection_count key = ok none) :
    srcOf s (.Tcp key) = none := by
  unfold srcOf; simp only [h, ofResult_ok]

/-- `lose_connection`: the queries still queued on the connection leave the
queue, and each gives its lookup back the TCP send it counted (board
decision, option (a)); the lookups' transmissions on it leave their rows;
the connection goes. -/
theorem lose_connection_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (key : U64) (hi : Inv cfg d s)
    (h : K m tr s) :
    Ok (Dns.lose_connection s key) (K m tr) := by
  intro s' h'
  unfold Dns.lose_connection at h'
  ok_simp h'
  obtain ⟨s1, hs1, i, a, hrem, q, hq, sl, hsl, rfl⟩ := h'
  obtain ⟨xs, hxs⟩ := h.2
  have hok : RowsOk s.config s.lookups.rows := hi.config ▸ hi.rows
  have hA : s.config.work_limit.val ≤ A.val := hi.config ▸ hi.dims.2
  -- what the release leaves
  obtain ⟨hc1, hn1, hcs1, hcc1, hxs1, ho1, hco1, hrows1, htcp1⟩ :
      s1.config = s.config ∧ s1.now = s.now ∧ s1.connections = s.connections ∧
      s1.connection_count = s.connection_count ∧ QueueProofs.Holds s1.output xs ∧
      s1.lookups.order = s.lookups.order ∧ s1.lookups.count = s.lookups.count ∧
      (∀ k (hk : k < L.val), SameRow (s.lookups.rows.val[k]'(by rw [s.lookups.rows.property]; exact hk))
        (s1.lookups.rows.val[k]'(by rw [s1.lookups.rows.property]; exact hk)) ∧
        ∀ {P' X' : Usize} (c : Config P' X') life,
          RowGood c life (s.lookups.rows.val[k]'(by rw [s.lookups.rows.property]; exact hk)) →
          RowGood c life (s1.lookups.rows.val[k]'(by rw [s1.lookups.rows.property]; exact hk))) ∧
      ∀ (i : Nat) (y x : Pending S A), (live s.lookups)[i]? = some y → (live s1.lookups)[i]? = some x →
        ∀ j (hj : j < S.val), j < cntOf y.request →
          (x.tcp_sends.val[j]'(by rw [x.tcp_sends.property]; exact hj)).val ≤
            (y.tcp_sends.val[j]'(by rw [y.tcp_sends.property]; exact hj)).val -
              (if srcOf s (.Tcp key) = some (serverOf y.request j hj) then
                xs.countP (fun z => decide (onKey key z = some y.request.handle)) else 0) := by
    rcases DnsResolverInv.release_unsent_spec s key xs hxs s1 hs1 with ⟨hnone, hs1e⟩ |
      ⟨remote, sl1, q1, hrm, rfl, hq1, hus⟩
    · subst s1
      refine ⟨rfl, rfl, rfl, rfl, hxs, rfl, rfl, fun k hk => ⟨⟨rfl, rfl, rfl, rfl, Nat.le_refl _⟩,
        fun _ _ hg => hg⟩, fun i y x hy hx j hj hjc => ?_⟩
      rw [hy] at hx; cases hx
      rw [srcOf_remote_none s key hnone]
      simp
    · obtain ⟨o2, c2, hr2, ht2⟩ := unsends_live (cfg := s.config) key remote hA xs s.lookups sl1 hus
        h.1.slots hok h.1.handles h.1.servers
      refine ⟨rfl, rfl, rfl, rfl, hq1, o2, c2, hr2, fun i y x hy hx j hj hjc => ?_⟩
      have := ht2 i y x hy hx j hj hjc
      rw [srcOf_remote s key remote hrm]
      by_cases hep : epOf remote = serverOf y.request j hj
      · rw [iteT (by rw [hep])]; rw [iteT hep] at this; exact this
      · rw [iteF (fun hh => hep (Option.some.inj hh))]; rw [iteF hep] at this; exact this
  unfold lookup.lose_all at hsl
  ok_simp hsl
  obtain ⟨a1, a2, i1, hl, rfl⟩ := hsl
  obtain ⟨hrs, ho, hc, hkeep⟩ := lose_all_loop_keep key s1.now s1.lookups 0#usize _ hl
  obtain ⟨q', hq', hh'⟩ := DnsEngineCancel.drop_where_spec
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key (usesKey key) (uses_test key)
    s1.output xs hxs1
  rw [hq, ok_eq_ok] at hq'
  subst hq'
  have hsl1 : SlotsOk s1.lookups := by
    obtain ⟨x1, x2, x3⟩ := h.1.slots
    exact ⟨by rw [hco1]; exact x1, by rw [ho1]; exact x2, by rw [ho1]; exact x3⟩
  set s2 : Dns L S A C Q P X := Dns.mk s1.now s1.connection_count s1.opening_count s1.client_credits
    s1.draw s1.server_idle q s1.config ⟨a1, a2, i1⟩ s1.rtts s1.connections s1.opening with hs2
  -- the rows of `s2` against those of `s`, slot by slot
  have hrowsS : RowsSame s.lookups.rows s2.lookups.rows := by
    intro k hk
    obtain ⟨b0, b1, b2, b3, b4⟩ := (hrows1 k hk).1
    obtain ⟨c0, c1', c2, c3, c4⟩ := hrs k hk
    exact ⟨c0.trans b0, c1'.trans b1, c2.trans b2, c3.trans b3, Nat.le_trans c4 b4⟩
  have hord2 : s2.lookups.order = s.lookups.order := ho.trans ho1
  have hcnt2 : s2.lookups.count = s.lookups.count := hc.trans hco1
  have hpos12 : ∀ (i : Nat) (x : Pending S A), (live s2.lookups)[i]? = some x →
      ∃ x1, (live s1.lookups)[i]? = some x1 ∧ Keep x1 x := by
    intro i x hx
    obtain ⟨k, hk, hx1, rfl⟩ := live_pos_slot s1.lookups s2.lookups hsl1 ho hc i x hx
    exact ⟨_, hx1, hkeep k hk⟩
  have hpos01 : ∀ (i : Nat) (x1 : Pending S A), (live s1.lookups)[i]? = some x1 →
      ∃ y, (live s.lookups)[i]? = some y ∧ SameRow y x1 ∧
        ∀ {P' X' : Usize} (c : Config P' X') life, RowGood c life y → RowGood c life x1 := by
    intro i x1 hx1
    obtain ⟨k, hk, hy, rfl⟩ := live_pos_slot s.lookups s1.lookups h.1.slots ho1 hco1 i x1 hx1
    exact ⟨_, hy, (hrows1 k hk).1, (hrows1 k hk).2⟩
  have hI2 : Inv2 m tr s2 := by
    refine Inv2.general h.1 hord2 hcnt2 hrowsS (by simp only [hs2]; exact hn1)
      (fun i y x hy hx hg => ?_) (fun ys hys => ⟨xs, hxs, ?_, ?_, ?_, ?_, ?_⟩)
      (by simp only [hs2]; exact hc1) ⟨by simp only [hs2]; exact hcs1, by simp only [hs2]; exact hcc1⟩
    · obtain ⟨x1, hx1, hk⟩ := hpos12 i x hx
      obtain ⟨y', hy', hs', hg'⟩ := hpos01 i x1 hx1
      rw [hy] at hy'; cases hy'
      have := RowGood.keep hk (hg' _ _ hg)
      exact this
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
    · intro hh why hm
      rw [QueueProofs.holds_unique _ _ _ hys hh'] at hm
      exact (List.mem_filter.mp hm).1
    · intro i y x hy hx j hj hjc T hT
      rw [QueueProofs.holds_unique _ _ _ hys hh']
      obtain ⟨x1, hx1, hk⟩ := hpos12 i x hx
      have hb := htcp1 i y x1 hy hx1 j hj hjc
      rw [hk.2.2.2.2.1]
      rw [countP_qTcp_split s key y.request.handle (serverOf y.request j hj) xs] at hT
      split at hT <;> rename_i hsp <;> simp only [hsp, ↓reduceIte] at hb <;> omega
  -- the connection goes
  have hcon := DnsResolverLog.remove_conns s2 key i a (by simp only [hs2]; rw [hcs1, hcc1] at hrem ⊢; exact hrem)
  have hkeys : (connsOf { s2 with connection_count := i, connections := a }).Pairwise
      (fun a b => a.key ≠ b.key) := by
    rw [hcon]; exact hI2.keysOk.filter _
  refine ⟨Inv2.conns hI2 i a hkeys (fun ys hys x hx hh r id qq o hxe dd hd => ?_), _, hh'⟩
  rw [QueueProofs.holds_unique _ _ _ hys hh'] at hx
  have hk' : usesKey key x = false := by simpa using (List.mem_filter.mp hx).2
  cases r with
  | Udp l rm => exact hd
  | Tcp k =>
    have hk : k ≠ key := by subst hxe; simpa [usesKey] using hk'
    by_cases hex : ∃ c' ∈ connsOf s2, c'.key = k
    · obtain ⟨c', hc', rfl⟩ := hex
      have hc'' : c' ∈ connsOf { s2 with connection_count := i, connections := a } := by
        rw [hcon]; exact List.mem_filter.mpr ⟨hc', by simpa using hk⟩
      rw [srcOf_conn _ hkeys c' hc'', ← srcOf_conn _ hI2.keysOk c' hc']
      exact hd
    · rw [srcOf_none _ k (fun c' hc' he => hex ⟨c', hc', he⟩)] at hd
      cases hd

/-! ## The other inputs -/

/-- A state with the same lookups, queue, clock and connections keeps `K`. -/
theorem K.same {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)} {s s' : Dns L S A C Q P X}
    (h : K m tr s) (hl : s'.lookups = s.lookups) (ho : s'.output = s.output)
    (hn : s'.now = s.now) (hcfg : s'.config = s.config := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : K m tr s' :=
  ⟨Inv2.frame h.1 (by rw [hl]; exact h.1.slots) (by rw [hl]) hn (QKeep.same ho) hcfg hconn,
    by unfold QHolds; rw [ho]; exact h.2⟩

/-- `any_loop` that says no: no row from `at_` passes the test. -/
theorem any_loop_false {T K : Type} {N : Usize} (inst : table.Test K T) (rows : Array T N)
    (count : Usize) (test : K) :
    ∀ (n : Nat) (at_ : Usize), at_.val + n = count.val →
      table.any_loop inst rows count test at_ = ok false →
      ∀ i (hi : i < N.val), at_.val ≤ i → i < count.val →
        inst.test test (rows.val[i]'(by rw [rows.property]; exact hi)) ≠ ok true := by
  intro n
  induction n with
  | zero => intro at_ hn _ i hi h1 h2; omega
  | succ n ih =>
    intro at_ hn h i hi h1 h2
    have hlt : at_ < count := by scalar_tac
    obtain ⟨a1, ha1, hv⟩ := usize_add1 at_ (by scalar_tac)
    unfold table.any_loop at h
    simp only [hlt, ↓reduceIte] at h
    split at h
    · rename_i hN
      have hNv : at_.val < N.val := by scalar_tac
      have hidx : Array.index_usize rows at_ = ok (rows.val[at_.val]'(by rw [rows.property]; exact hNv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show at_.val < rows.val.length by rw [rows.property]; exact hNv)]
      rw [hidx, bind_ok] at h
      obtain ⟨b, hb, h⟩ := DnsResolverInv.bind_eq_ok.mp h
      split at h
      · rw [ok_eq_ok] at h; cases h
      · rename_i hbf
        rw [ha1, bind_ok] at h
        by_cases he : i = at_.val
        · subst he; rw [hb]; intro hh; rw [ok_eq_ok] at hh; exact hbf hh
        · exact ih a1 (by omega) h i hi (by omega) h2
    · rename_i hN
      rw [ha1, bind_ok] at h
      by_cases he : i = at_.val
      · subst he; exact absurd (by scalar_tac) hN
      · exact ih a1 (by omega) h i hi (by omega) h2

theorem remove_opening_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (loc remote : Endpoint) (h : K m tr s) :
    Ok (Dns.remove_opening s loc remote) (K m tr) := by
  intro s' h'
  unfold Dns.remove_opening at h'
  ok_simp h'
  obtain ⟨i, a, -, rfl⟩ := h'
  exact h.same rfl rfl rfl

/-- RFC 7766 6: a connection key names one connection; an established notice
for a live key is ignored (board ruling), so the live keys stay distinct, and
every live connection keeps its remote end. -/
theorem established_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (c : Connection) (h : K m tr s) :
    Ok (Dns.established s c) (K m tr) := by
  intro s' h'
  unfold Dns.established at h'
  ok_simp h'
  obtain ⟨b, hb, i, a, hia, h'⟩ := h'
  refine remove_opening_K _ _ _ ?_ s' h'
  split at hia
  · rename_i hc
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hc
    obtain ⟨hcC, hbf⟩ := hc
    have hbf' : b = false := by simpa using hbf
    subst hbf'
    ok_simp hia
    obtain ⟨a1, ha1, i1, hi1, hh⟩ := hia
    rw [Prod.mk.injEq] at hh
    obtain ⟨rfl, rfl⟩ := hh
    have hcCv : s.connection_count.val < C.val := by scalar_tac
    have hav := DnsResolverInv.arr_update _ _ _ _ hcCv ha1
    have hi1v := DnsResolverInv.usize_succ hi1
    have hcon : connsOf { s with connection_count := i1, connections := a1 } = connsOf s ++ [c] := by
      unfold connsOf
      simp only
      rw [hav, hi1v, DnsResolverInv.take_set_succ _ _ _ (by rw [s.connections.property]; exact hcCv)]
    have hfresh : ∀ c' ∈ connsOf s, c'.key ≠ c.key := by
      intro c' hc' he
      unfold Dns.has_connection table.any at hb
      unfold connsOf at hc'
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hc'
      have hkl : k < s.connection_count.val ∧ k < C.val := by
        simp [s.connections.property] at hk; exact ⟨by omega, by omega⟩
      have := any_loop_false _ s.connections s.connection_count c.key s.connection_count.val 0#usize
        (by simp) hb k hkl.2 (by simp) hkl.1
      apply this
      rw [List.getElem_take] at he
      simp [table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection.test, he]
    have hkeys : (connsOf { s with connection_count := i1, connections := a1 }).Pairwise
        (fun a b => a.key ≠ b.key) := by
      rw [hcon, List.pairwise_append]
      exact ⟨h.1.keysOk, List.pairwise_singleton _ _, fun x hx y hy => by
        simp at hy; subst hy; exact hfresh x hx⟩
    refine ⟨Inv2.conns h.1 i1 a1 hkeys (fun xs hxs x hx hh r id q o hxe d hd => ?_), h.2⟩
    cases r with
    | Udp l rm => exact hd
    | Tcp k =>
      by_cases hex : ∃ c' ∈ connsOf s, c'.key = k
      · obtain ⟨c', hc', rfl⟩ := hex
        have hc'' : c' ∈ connsOf { s with connection_count := i1, connections := a1 } := by
          rw [hcon]; exact List.mem_append_left _ hc'
        rw [srcOf_conn _ hkeys c' hc'', ← srcOf_conn _ h.1.keysOk c' hc']
        exact hd
      · rw [srcOf_none _ k (fun c' hc' he => hex ⟨c', hc', he⟩)] at hd
        cases hd
  · rw [ok_eq_ok, Prod.mk.injEq] at hia
    obtain ⟨rfl, rfl⟩ := hia
    exact h

theorem abort_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    {cfg : Config P X} {d : List (U16 × U16)} (s : Dns L S A C Q P X) (key : U64) (hi : Inv cfg d s)
    (h : K m tr s) :
    Ok (Dns.abort_connection s key) (K m tr) := by
  intro s' h'
  unfold Dns.abort_connection at h'
  ok_simp h'
  obtain ⟨b, -, b1, -, h'⟩ := h'
  split at h'
  · ok_simp h'
    obtain ⟨s1, hs1, h'⟩ := h'
    exact K.enqueue_nf _ _ rfl rfl (lose_connection_K s key hi h s1 hs1) s' h'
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

theorem countP_filter_of {α : Type} (f g : α → Bool) (xs : List α)
    (h : ∀ y, f y = false → g y = false) : (xs.filter f).countP g = xs.countP g := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.filter_cons, List.countP_cons]
    split
    · rw [List.countP_cons, ih]
    · rename_i hfy
      rw [h y (by simpa using hfy), ih]; simp

theorem cancel_frame {L S A C Q P X : Usize} (s s' : Dns L S A C Q P X) (handle : U64)
    (h : Dns.cancel s handle = ok s') :
    s'.now = s.now ∧ s'.config = s.config ∧ s'.connections = s.connections ∧
    s'.connection_count = s.connection_count ∧
    ∃ at0 res, lookup.remove_handle_loop s.lookups handle 0#u64 at0 = ok res ∧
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
    exact ⟨rfl, rfl, rfl, rfl, at0, _, hres, rfl⟩
  · simp only [Aeneas.Std.uncurry_apply_pair, hc, ↓reduceIte] at h
    obtain ⟨q, -, h⟩ := DnsResolverInv.bind_eq_ok.mp h
    rw [ok_eq_ok] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, at0, _, hres, rfl⟩

theorem cancel_K {L S A C Q P X : Usize} {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (handle : U64) (h : K m tr s) :
    Ok (Dns.cancel s handle) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.2
  obtain ⟨hlive, hlv, hnl⟩ := cancel_retracts s s' handle xs hxs h.1.slots.1 h'
  obtain ⟨hnow, hcfg, hcs, hcc, at0, res, hres, hl⟩ := cancel_frame s s' handle h'
  have hsl : SlotsOk s'.lookups := by
    rw [hl]; exact remove_handle_loop_slots handle s.lookups 0#u64 at0 res hres h.1.slots
  -- the queue: the old one without what the cancel takes back, and no query of `handle`
  have hq : ∀ ys, QueueProofs.Holds s'.output ys →
      (∀ y ∈ ys, y ∈ xs) ∧ (∀ route id q opt, Queued.Query handle route id q opt ∉ ys) ∧
      (∀ hh d t, ys.filterMap (qsendOf hh d t) =
        if hh = handle then [] else xs.filterMap (qsendOf hh d t)) ∧
      (∀ hh, ys.countP (qIs hh) = if hh = handle then 0 else xs.countP (qIs hh)) ∧
      ∀ hh d, hh ≠ handle → ys.countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d) := by
    intro ys hys
    have hfl : ∀ (f : Queued → Bool), (∀ y, f y = false → ∀ hh d, hh ≠ handle → qTcpTo s hh d y = false) →
        ∀ hh d, hh ≠ handle → (xs.filter f).countP (qTcpTo s hh d) = xs.countP (qTcpTo s hh d) :=
      fun f hf hh d hne => countP_filter_of _ _ xs (fun y hy => hf y hy hh d hne)
    by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · rw [QueueProofs.holds_unique _ _ _ hys (hlv hl')]
      refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun route id q opt hm => ?_,
        fun hh d t => qsends_drop_query _ _ _ _ _, fun hh => countP_drop_query _ _ _,
        hfl _ (fun y hy hh d hne => ?_)⟩
      · have := (List.mem_filter.mp hm).2
        simp [queryOf] at this
      · cases y with
        | Query h' r id' q' o' =>
          simp only [queryOf, Bool.not_eq_false', decide_eq_true_eq] at hy
          subst hy
          cases r <;> simp [qTcpTo, hne, Ne.symm hne]
        | _ => simp [qTcpTo]
    · have hn : ∀ p ∈ live s.lookups, p.request.handle ≠ handle :=
        fun p hp he => hl' ⟨p, hp, he⟩
      rw [QueueProofs.holds_unique _ _ _ hys (hnl hn)]
      refine ⟨fun y hy => (List.mem_filter.mp hy).1, fun route id q opt hm => ?_,
        fun hh d t => qsends_drop_owned _ _ _ _ _, fun hh => countP_drop_owned _ _ _,
        hfl _ (fun y hy hh d hne => ?_)⟩
      · obtain ⟨p, hp, hph, -⟩ := h.1.queries xs hxs handle route id q opt (List.mem_filter.mp hm).1
        exact absurd hph (hn p hp)
      · cases y with
        | Query h' r id' q' o' =>
          simp only [ownedBy, Bool.not_eq_false', decide_eq_true_eq] at hy
          subst hy
          cases r <;> simp [qTcpTo, hne, Ne.symm hne]
        | _ => simp [qTcpTo]
  have hkeep : ∀ x ∈ live s'.lookups, x ∈ live s.lookups ∧ x.request.handle ≠ handle := by
    intro x hx
    rw [hlive] at hx
    obtain ⟨hx, hk⟩ := List.mem_filter.mp hx
    exact ⟨hx, by simpa [keeps] using hk⟩
  have hsrc : ∀ r, srcOf s' r = srcOf s r := fun r => by cases r <;> simp [srcOf, hcs, hcc]
  have hqt : ∀ hh d, qTcpTo s' hh d = qTcpTo s hh d := by
    intro hh d; funext x; cases x with
    | Query h' r id q o => cases r <;> simp [qTcpTo, hsrc]
    | _ => rfl
  refine ⟨⟨hsl, ?_, ?_, ?_, ?_, hnow ▸ h.1.clock, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    fun x hx => by rw [hcfg]; exact h.1.rowsGood x (hkeep x hx).1, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  rotate_left 12
  · intro ys hys x hx j hj hjc
    obtain ⟨-, -, hf, -, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.countedGe xs hxs x hx j hj hjc
    unfold recordOfServer at this ⊢
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro ys hys x hx hreq
    obtain ⟨hin, -⟩ := hq ys hys
    obtain ⟨h1, h2⟩ := h.1.optOk xs hxs x (hkeep x hx).1 hreq
    exact ⟨h1, fun r id q opt hm => h2 r id q opt (hin _ hm)⟩
  · intro ys hys hh why hm
    obtain ⟨hin, -⟩ := hq ys hys
    rw [hcfg, hnow]; exact h.1.fails xs hxs hh why (hin _ hm)
  · unfold connsOf; rw [hcs, hcc]; exact h.1.keysOk
  · intro ys hys x hx j hj hjc
    obtain ⟨-, -, -, -, hct⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    rw [hqt, hct _ _ hne]
    exact h.1.tcpGe xs hxs x hx j hj hjc
  rotate_left 11
  · intro ys hys x hx
    obtain ⟨-, -, -, hc, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.worked xs hxs x hx
    rw [hcfg]
    unfold workOf at this ⊢
    rw [hc, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro ys hys hh hnl
    obtain ⟨-, -, -, hc, -⟩ := hq ys hys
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
    obtain ⟨-, -, hf, -, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.counted xs hxs x hx j hj hjc
    unfold recordOfServer at this ⊢
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro ys hys x hx d hd
    obtain ⟨-, -, hf, -, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    have := h.1.strays xs hxs x hx d hd
    unfold recordOfServer at this ⊢
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)]
    exact this
  · intro x hx j hj hjc
    rw [hcfg]
    exact h.1.sendsCap x (hkeep x hx).1 j hj hjc
  · intro ys hys hh d hnl
    obtain ⟨-, -, hf, -, -⟩ := hq ys hys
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
    obtain ⟨hin, hno, -, -, -⟩ := hq ys hys
    obtain ⟨x, hx, hxh, hxq, hxr⟩ := h.1.queries xs hxs hh route id q opt (hin _ hm)
    refine ⟨x, ?_, hxh, hxq, hxr⟩
    rw [hlive]
    refine List.mem_filter.mpr ⟨hx, ?_⟩
    have hne : hh ≠ handle := fun he => by subst he; exact hno route id q opt hm
    simp [keeps, hxh, hne]
  · intro ys hys hh d
    obtain ⟨-, -, hf, -, -⟩ := hq ys hys
    have := h.1.backoff xs hxs hh d
    unfold recordOfServer at this ⊢
    rw [hnow, hf]
    split
    · rw [List.append_nil]; exact BOk.prefix this
    · exact this
  · intro ys hys x hx j hj hjc t0 ht0
    obtain ⟨-, -, hf, -, -⟩ := hq ys hys
    obtain ⟨hx, hne⟩ := hkeep x hx
    unfold recordOfServer at ht0
    rw [hnow, hf, ite_eq_right_of_eq_false _ _ (eq_false hne)] at ht0
    exact h.1.armed xs hxs x hx j hj hjc t0 (by unfold recordOfServer; exact ht0)
  · by_cases hl' : ∃ p ∈ live s.lookups, p.request.handle = handle
    · exact ⟨_, hlv hl'⟩
    · exact ⟨_, hnl (fun p hp he => hl' ⟨p, hp, he⟩)⟩

end DnsResolverLog
