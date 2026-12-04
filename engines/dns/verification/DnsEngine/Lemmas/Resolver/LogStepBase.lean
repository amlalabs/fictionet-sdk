import DnsEngine.Lemmas.Resolver.LogTickBase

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

variable {L S A C Q P X : Usize}

/-! ## Valid requests have distinct servers -/

theorem servers_valid_loop_distinct (servers : Array Endpoint S) (count : Usize)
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
          have := hiff.mpr ⟨i, hi, by simp, ⟨hij, heq⟩⟩
          rw [this] at hnb; exact hnb rfl
        · exact ih at1 (by omega) hv i j hi hj hij (by omega) h2
    · rw [ok_eq_ok] at hv; cases hv

/-- `lookup::valid` admits only requests with distinct servers. -/
theorem valid_servers (req : Lookup S) (hv : lookup.valid req = ok true) :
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
theorem valid_cnt (req : Lookup S) (hv : lookup.valid req = ok true) : 0 < cntOf req := by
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
theorem unreachable_loop_spec (cfg : Config P X) (r : Lookup S) (count : Usize)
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
    obtain ⟨cfg1, r1, mask1, _hr7⟩ := h; obtain ⟨htr, s1', hs1', h⟩ := _hr7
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
theorem unreachable_spec (cfg : Config P X) (r : Lookup S) (u : U64)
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

theorem lifeOf_snoc (tr : List (LEv S)) (e : LEv S) (h : U64) :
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

theorem endedIn_snoc (tr : List (LEv S)) (e : LEv S) (h : U64) :
    endedIn (tr ++ [e]) h = if e.begins h then false else (endedIn tr h || e.endsFor h) := by
  unfold endedIn
  rw [lifeOf_snoc]
  split <;> simp [List.any_append]

theorem lastBegin_snoc (tr : List (LEv S)) (e : LEv S) (h : U64) :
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
theorem handle_free (s : Dns L S A C Q P X) (handle : U64)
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

theorem FailReason.extend {cfg : Config P X} {tr : List (LEv S)} {hh : U64}
    {why : Failure} {n : Nat} (h : FailReason cfg tr hh why n) (ev : List (LEv S)) :
    FailReason cfg (tr ++ ev) hh why n := by
  rcases h with hb | ⟨pre, hpre, req, ⟨hl, hok⟩⟩
  · exact Or.inl hb
  · exact Or.inr ⟨pre, hpre.trans (List.prefix_append tr ev), req, ⟨hl, hok⟩⟩

/-- A begun lookup's row holds its request. -/
theorem begin_row (row : Pending S A) (req : Lookup S) (now : U64) (w : U32)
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
structure BeginRow2 (req : Lookup S) (un : U64) (p1 : Pending S A) : Prop where
  removed : p1.removed = un
  preferred : p1.preferred = none
  attempt_count : p1.attempt_count = 0#usize
  tcp_sends : p1.tcp_sends = Array.repeat S 0#u32
  edns_required : req.edns = .Required → p1.edns = true
  edns_enabled : p1.edns = true → req.edns ≠ .Off

theorem begin_row2 (row : Pending S A) (req : Lookup S) (now : U64) (w : U32)
    (u : U16) (un : U64) (p1 : Pending S A) (h : lookup.begin row req now w u un = ok p1) :
    BeginRow2 req un p1 := by
  unfold lookup.begin at h
  ok_simp h
  obtain ⟨em, edns, hem, rfl⟩ := h
  refine {
    removed := rfl, preferred := rfl, attempt_count := rfl, tcp_sends := rfl,
    edns_required := ?_, edns_enabled := ?_ } <;>
  cases hr : req.edns <;> rw [hr] at hem <;> simp only [ok_eq_ok, Prod.mk.injEq] at hem <;>
    (obtain ⟨-, rfl⟩ := hem; simp)

theorem begin_rowGood (cfg : Config P X) (life : List (LEv S)) (row : Pending S A)
    (req : Lookup S) (now : U64) (w : U32) (u : U16) (un : U64) (p1 : Pending S A)
    (h : lookup.begin row req now w u un = ok p1) (hun : tick.Config.unreachable cfg req = ok un)
    (hS : S.val ≤ 64) (hv : lookup.valid req = ok true) : RowGood cfg life p1 := by
  obtain ⟨hreq, -, -, -⟩ := begin_row _ req _ _ _ _ p1 h
  have _hbr := begin_row2 _ req _ _ _ _ p1 h
  have hrm := _hbr.removed; have hpf := _hbr.preferred; have hac := _hbr.attempt_count
  have hreqd := _hbr.edns_required; have hask := _hbr.edns_enabled
  have hsp := unreachable_spec cfg req un hun hS
  have hatt : attList p1 = [] := by unfold attList; rw [hac]; simp
  refine {
    removedOk := (fun j hj hjc hr => ?_),
    unreach := (fun j hj hjc hu => ?_),
    pref := (fun k hk => ?_),
    udpOnly := (fun _ a ha => ?_),
    attServers := (fun a ha => ?_),
    required := (fun hr => ?_),
    asked := (fun he => ?_),
    cntPos := ?_ }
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
theorem begin_inv2 {m : Nat} {tr : List (LEv S)}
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
    obtain ⟨unr, hunr, p, _hr2⟩ := h'; obtain ⟨back, hmut, p1, _hr3⟩ := _hr2
    obtain ⟨hp1, sl, hsl, _hr4⟩ := _hr3; obtain ⟨i, _, i1, _hr5⟩ := _hr4; obtain ⟨_, i2, _, _hr6⟩ := _hr5
    obtain ⟨i3, -, rfl⟩ := _hr6
    obtain ⟨hsL, rfl, rfl⟩ := rows_index_mut _ _ _ _ hmut
    obtain ⟨hreq, -, hus, hrm⟩ := begin_row _ req _ _ _ _ p1 hp1
    have htcpz := (begin_row2 _ req _ _ _ _ p1 hp1).tcp_sends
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
    have _htfl := take_free_live _
      { s.lookups with rows := s.lookups.rows.set slot p1 } sl h.1.slots hcL hsl
    have hok := _htfl.slots_ok; have hlive := _htfl.live_eq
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
    refine ⟨⟨inv2_frame h.1 (.dns .lookups :: .live :: .tr :: Inv2Part.unread) (by inv2_same) (fun f hf => ?_), h.2⟩,
      p1, hmem, ⟨hreq, hlive, by rw [hrm]⟩⟩
    cases f with
    | slots => exact hok
    | handles =>
      simp only [Inv2Fld.holds]; rw [hlive, List.pairwise_append]
      refine ⟨h.1.handles, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp at hb; subst hb; rw [hreq]; exact hfree a ha
    | begun =>
      intro x hx; simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [lastBegin_snoc, endedIn_snoc]; simp only
      rcases List.mem_append.mp hx with hx | hx
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (hfree x hx)))]
        refine ⟨(h.1.begun x hx).1, ?_⟩
        simp [LEv.begins, LEv.endsFor, Ne.symm (hfree x hx), (h.1.begun x hx).2]
      · simp at hx; subst hx; rw [hreq]; simp [LEv.begins]
    | servers =>
      intro x hx; simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.1.servers x hx
      · simp at hx; subst hx; rw [hreq]; exact valid_servers req hv
    | queries =>
      intro xs hxs hh route id q opt hm
      obtain ⟨x, hx, hxh, _hr1⟩ := h.1.queries xs hxs hh route id q opt hm; obtain ⟨hxq, hxr⟩ := _hr1
      exact ⟨x, by simp only; rw [hlive]; exact List.mem_append_left _ hx, hxh, ⟨hxq, hxr⟩⟩
    | clock =>
      intro e he t ht
      rcases List.mem_append.mp he with he | he
      · exact h.1.clock e he t ht
      · simp at he; subst he; cases ht
    | backoff =>
      intro xs hxs hh d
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
        simp only [Inv2Fld.holds] at this ⊢
        rw [this]
        intro k t hk; simp at hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), List.filterMap_append]
        have := h.1.backoff xs hxs hh d
        unfold recordOfServer at this
        have hb' : ([LEv.begin req] : List (LEv S)).filterMap (bevOf hh d) = [] := rfl
        rw [hb', List.append_nil]
        exact this
    | armed =>
      intro xs hxs x hx j hj hjc t0 ht0
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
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
    | counted =>
      intro xs hxs x hx j hj hjc
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hrecB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.counted xs hxs x hx j hj hjc
      · simp at hx; subst hx
        simp [hreq]
    | strays =>
      intro xs hxs x hx d hd
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hrecB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.strays xs hxs x hx d hd
      · simp at hx; subst hx
        simp [hreq]
    | sendsCap =>
      intro x hx j hj hjc
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.1.sendsCap x hx j hj hjc
      · simp at hx; subst hx
        simp [hus, Array.repeat]
    | capped =>
      intro xs hxs hh d hnl
      simp only [Inv2Fld.holds] at hnl ⊢; rw [hlive] at hnl
      have hne : hh ≠ req.handle := fun he =>
        hnl p1 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hreq, he])
      rw [hrecB xs hxs]
      simp only [hne, ↓reduceIte]
      exact h.1.capped xs hxs hh d (fun x hx => hnl x (List.mem_append_left _ hx))
    | worked =>
      intro xs hxs x hx
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hworkB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.1.worked xs hxs x hx
      · simp at hx; subst hx
        simp [hreq, hrm]
    | workCap =>
      intro xs hxs hh hnl
      simp only [Inv2Fld.holds] at hnl ⊢; rw [hlive] at hnl
      have hne : hh ≠ req.handle := fun he =>
        hnl p1 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hreq, he])
      rw [hworkB xs hxs]
      simp only [hne, ↓reduceIte]
      exact h.1.workCap xs hxs hh (fun x hx => hnl x (List.mem_append_left _ hx))
    | rowsGood => exact hRG
    | countedGe => exact hCG
    | optOk => exact hOpt
    | fails => exact fun xs hxs hh why hm => (h.1.fails xs hxs hh why hm).extend _
    | tcpGe => exact hTcp
    | _ => exact absurd hf (by decide)
  · rw [ok_eq_ok] at h'; subst h'; right; rfl

/-! ## Rows rewritten in place, queries dropped -/

/-- Every row of the new table keeps what `Inv2` reads of the old one. -/
def RowsSame (rows rows' : Array (Pending S A) L) : Prop :=
  ∀ k (hk : k < L.val), SameRow (rows.val[k]'(by rw [rows.property]; exact hk))
    (rows'.val[k]'(by rw [rows'.property]; exact hk))


end DnsResolverLog
