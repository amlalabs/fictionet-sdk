import DnsEngine.Lemmas.Resolver.LogTickBase
import DnsEngine.Effect.Lookup.Valid
import DnsEngine.Effect.Lookup.Begin
import DnsEngine.Effect.Names.NameValid
import DnsEngine.Effect.Lib.EndpointValid
import DnsEngine.Effect.Lib.EndpointSame
import DnsEngine.Effect.Lib.DnsHandleInUse
import DnsEngine.Effect.Lib.DnsBegin
import DnsEngine.Effect.Tick.Unreachable
import DnsEngine.Effect.Slots.Any
import DnsEngine.Effect.Slots.Find
import DnsEngine.Effect.Slots.Free
import DnsEngine.Effect.Table.Tests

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

/-- The servers a request gives, as `lookup::server_count` counts them. -/
theorem serverCount_cnt (r : Lookup S) : (DnsEffect.Lookup.serverCount r).val = cntOf r := by
  unfold DnsEffect.Lookup.serverCount cntOf
  split <;> scalar_tac

/-- What `lookup::valid` answering `true` says of the servers: there is one,
and each is valid and the same endpoint as none before it. -/
theorem valid_true (req : Lookup S) (hv : lookup.valid req = ok true) :
    (DnsEffect.Lookup.serverCount req).val ≠ 0 ∧
      DnsEffect.Lookup.serversOk req.servers (DnsEffect.Lookup.serverCount req)
        DnsEffect.Lib.endpointValid DnsEffect.Lib.endpointSame = true := by
  rw [DnsEffect.Lookup.valid_eq req _ (DnsEffect.Names.name_valid_eq _)
    DnsEffect.Lib.endpointValid DnsEffect.Lib.endpointSame
    (fun e _ => DnsEffect.Lib.endpoint_valid_eq e)
    (fun a _ b _ => DnsEffect.Lib.endpoint_same_eq a b), ok.injEq] at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  exact ⟨hv.1.2, hv.2⟩

/-- `Endpoint::same` answers whether the spec's endpoints are equal. -/
theorem endpointSame_epOf (x y : Endpoint) :
    DnsEffect.Lib.endpointSame x y = true ↔ epOf x = epOf y := by
  obtain ⟨r0, hr0, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff x y
  rw [DnsEffect.Lib.endpoint_same_eq, ok.injEq] at hr0
  rw [hr0]; exact hiff

/-- Server `b` of a valid request is not server `a` before it. -/
theorem valid_before (req : Lookup S) (hv : lookup.valid req = ok true) (a b : Nat)
    (ha : a < S.val) (hb : b < S.val) (hab : a < b) (hbc : b < cntOf req) :
    epOf (req.servers.val[a]'(by rw [req.servers.property]; exact ha)) ≠
      epOf (req.servers.val[b]'(by rw [req.servers.property]; exact hb)) := by
  have hs := (valid_true req hv).2
  unfold DnsEffect.Lookup.serversOk at hs
  rw [List.all_eq_true] at hs
  have hmin : min (DnsEffect.Lookup.serverCount req).val S.val = cntOf req := by
    rw [serverCount_cnt]; unfold cntOf; omega
  have hok := hs b (by rw [List.mem_range, hmin]; exact hbc)
  unfold DnsEffect.Lookup.serverOk at hok
  have hbl : b < req.servers.val.length := by rw [req.servers.property]; exact hb
  have hget : req.servers.val.getD b Endpoint.ZERO = req.servers.val[b]'hbl := by
    simp [List.getD, List.getElem?_eq_getElem hbl]
  rw [hget, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_false] at hok
  have hmem : req.servers.val[a]'(by rw [req.servers.property]; exact ha) ∈
      req.servers.val.take b :=
    List.mem_iff_getElem.mpr ⟨a, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
  intro heq
  exact hok.2 _ hmem ((endpointSame_epOf _ _).mpr heq)

/-- `lookup::valid` admits only requests with distinct servers. -/
theorem valid_servers (req : Lookup S) (hv : lookup.valid req = ok true) :
    ServersOk req := by
  intro i j hi hj hic hjc he
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact valid_before req hv i j hi hj h hjc he
  · exact valid_before req hv j i hj hi h hic he.symm

/-- A valid request gives a server. -/
theorem valid_cnt (req : Lookup S) (hv : lookup.valid req = ok true) : 0 < cntOf req := by
  have h := (valid_true req hv).1
  rw [serverCount_cnt] at h
  omega

/-- An element read from an array at an index inside it. -/
theorem index_usize_val {α : Type} {n : Usize} (a : Array α n) (i : Usize) (hi : i.val < n.val)
    {v : α} (h : Array.index_usize a i = ok v) :
    v = a.val[i.val]'(by rw [a.property]; exact hi) := by
  have hl : i.val < a.val.length := by rw [a.property]; exact hi
  have hidx : Array.index_usize a i = ok (a.val[i.val]'hl) := by
    simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl]
  rw [hidx, ok.injEq] at h
  exact h.symm

/-- Server `j` is one the fold of `unreachable` checks between `server` and
`count`, and it cannot be reached from this host. -/
structure FoldUnreach (cfg : Config P X) (r : Lookup S) (server count j : Nat) : Prop where
  atLeast : server ≤ j
  below : j < count
  inside : j < S.val
  unreach : Unreach cfg r j inside

/-- The fold of `unreachable` from `server`: bit `j` is set exactly when it
was, or `j` is a server from `server` on that cannot be reached from this
host. -/
theorem unreachable_fold_spec (cfg : Config P X) (r : Lookup S) (count : Usize)
    (hc : count.val ≤ S.val) {server : Usize} {mask res : U64}
    (h : DnsEffect.Lib.LoopFold count (DnsEffect.Tick.UnreachableStep cfg r) server mask res) :
    ∀ j, j < 64 →
      (res.val / 2 ^ j % 2 = 1 ↔ mask.val / 2 ^ j % 2 = 1 ∨
        FoldUnreach cfg r server.val count.val j) := by
  induction h with
  | done past =>
    intro j hj
    constructor
    · exact Or.inl
    · rintro (h | h)
      · exact h
      · have := h.atLeast; have := h.below; omega
  | @step i i1 acc acc' res below st inc rest ih =>
    intro j hj
    have hi1 : i1.val = i.val + 1 := by
      have := UScalar.add_equiv i 1#usize
      rw [inc] at this; simp at this; omega
    have hSv : i.val < S.val := by omega
    -- what this server does to the mask
    have hst : acc'.val / 2 ^ j % 2 = 1 ↔ acc.val / 2 ^ j % 2 = 1 ∨
        FoldUnreach cfg r i.val (i.val + 1) j := by
      cases st with
      | far past =>
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · obtain rfl : j = i.val := by have := h.atLeast; have := h.below; omega
            exact absurd ⟨hSv, hj⟩ past
      | reach small want toward source below' =>
        have hw := index_usize_val r.sources i hSv want
        have hr := index_usize_val r.servers i hSv toward
        subst hw hr
        obtain ⟨-, hiff⟩ := source_to_spec cfg r i.val hSv _ source
        constructor
        · exact Or.inl
        · rintro (h | h)
          · exact h
          · obtain rfl : j = i.val := by have := h.atLeast; have := h.below; omega
            exact absurd (hiff.mpr h.unreach) (by omega)
      | unreach small want toward source past shift =>
        have hw := index_usize_val r.sources i hSv want
        have hr := index_usize_val r.servers i hSv toward
        subst hw hr
        obtain ⟨-, hiff⟩ := source_to_spec cfg r i.val hSv _ source
        have hun : Unreach cfg r i.val hSv := hiff.mp past
        obtain ⟨-, hbit⟩ := DnsResolverLog.shl_one i _ shift
        rw [UScalar.val_or, hbit, DnsResolverLog.bit_or_pow]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · subst h
            have hb : i.val < i.val + 1 := Nat.lt_succ_self _
            exact Or.inr { atLeast := le_refl _, below := hb, inside := hSv, unreach := hun }
        · rintro (h | h)
          · exact Or.inl h
          · exact Or.inr (by have := h.atLeast; have := h.below; omega)
    rw [ih j hj, hst]
    constructor
    · rintro ((h | h) | h)
      · exact Or.inl h
      · have hb : j < count.val := by have := h.below; omega
        exact Or.inr { atLeast := h.atLeast, below := hb, inside := h.inside, unreach := h.unreach }
      · have ha : i.val ≤ j := by have := h.atLeast; omega
        exact Or.inr { atLeast := ha, below := h.below, inside := h.inside, unreach := h.unreach }
    · rintro (h | h)
      · exact Or.inl (Or.inl h)
      · by_cases he : j = i.val
        · have hb : j < i.val + 1 := by omega
          have hu : FoldUnreach cfg r i.val (i.val + 1) j :=
            { atLeast := h.atLeast, below := hb, inside := h.inside, unreach := h.unreach }
          exact Or.inl (Or.inr hu)
        · have ha : i1.val ≤ j := by have := h.atLeast; omega
          exact Or.inr { atLeast := ha, below := h.below, inside := h.inside, unreach := h.unreach }

/-- RFC 1122 3.3.4.3: a begun lookup's removed servers are those that cannot
be reached from this host. -/
theorem unreachable_spec (cfg : Config P X) (r : Lookup S) (u : U64)
    (h : tick.Config.unreachable cfg r = ok u) (hS : S.val ≤ 64) :
    ∀ j (hj : j < S.val), j < cntOf r →
      ((j < 64 ∧ u.val / 2 ^ j % 2 = 1) ↔ Unreach cfg r j hj) := by
  intro j hj hjc
  match (DnsEffect.Tick.unreachable_effect cfg r u).mp h with
  | .run (count := count) (steps := steps) .. =>
    rw [DnsEffect.Lookup.server_count_eq, ok.injEq] at count
    subst count
    have hcv := serverCount_cnt r
    have hcS : (DnsEffect.Lookup.serverCount r).val ≤ S.val := by rw [hcv]; unfold cntOf; omega
    have h64 : j < 64 := by omega
    rw [unreachable_fold_spec cfg r _ hcS steps j h64]
    constructor
    · rintro ⟨-, h | h⟩
      · simp at h
      · exact h.unreach
    · intro hu
      have ha : (0#usize).val ≤ j := by simp
      have hb : j < (DnsEffect.Lookup.serverCount r).val := by omega
      exact ⟨h64, Or.inr { atLeast := ha, below := hb, inside := hj, unreach := hu }⟩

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

/-- The search's entry at a position is the row `rowAt` reads there. -/
theorem entryAt_eq_rowAt {T : Type} {N : Usize} (s : slots.Slots T N) (i : Nat) :
    DnsEffect.Slots.entryAt s i = rowAt s i := by
  unfold DnsEffect.Slots.entryAt rowAt
  split
  · rename_i hi
    have hl : i < s.order.val.length := by rw [s.order.property]; exact hi
    simp [List.getD, List.getElem?_eq_getElem hl]
  · rename_i hi
    rw [List.getElem?_eq_none (by rw [s.order.property]; omega)]

/-- The row test `HandleIs`: the lookup's handle. -/
def handleTest (handle : U64) (p : Pending S A) : Bool := decide (p.request.handle = handle)

theorem handleTest_rows (sl : slots.Slots (Pending S A) L) (handle : U64) :
    ∀ x ∈ sl.rows.val, (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A).test
      handle x = ok (handleTest handle x) :=
  fun x _ => DnsEffect.Table.handleIs_test handle x

/-- What the search for a handle answers: no row before it has the handle,
and the row it names, below the count, has it. -/
structure FindHandle (sl : slots.Slots (Pending S A) L) (handle : U64) (idx : Usize) : Prop where
  le : idx.val ≤ sl.count.val
  before : ∀ i, i < idx.val → ∀ p, rowAt sl i = some p → p.request.handle ≠ handle
  found : idx.val < sl.count.val → ∃ p, rowAt sl idx.val = some p ∧ p.request.handle = handle

theorem find_handle (sl : slots.Slots (Pending S A) L) (handle : U64) (idx : Usize)
    (h : slots.Slots.find (Pending.Insts.CoreMarkerCopy S A)
      (table.HandleIs.Insts.Fictionet_engine_dnsTableTestPending S A) sl handle = ok idx) :
    FindHandle sl handle idx := by
  have hv := (DnsEffect.Slots.find_effect _ _ sl handle (handleTest handle)
    (handleTest_rows sl handle) idx).mp h
  have hpick : ∀ i, DnsEffect.Slots.picks sl (handleTest handle) i =
      (rowAt sl i).any (handleTest handle) := fun i => by
    unfold DnsEffect.Slots.picks; rw [entryAt_eq_rowAt]
  refine { le := ?_, before := fun i hi p hp => ?_, found := fun hlt => ?_ }
  · rw [hv]; exact DnsEffect.Slots.findFrom_le _ _ _
  · have := DnsEffect.Slots.not_picks_before sl (handleTest handle) 0 i (Nat.zero_le _) (by rw [← hv]; exact hi)
    rw [hpick, hp] at this
    simpa [handleTest] using this
  · have := DnsEffect.Slots.picks_findFrom sl (handleTest handle) 0 (by rw [← hv]; exact hlt)
    rw [← hv, hpick] at this
    cases hr : rowAt sl idx.val with
    | none => rw [hr] at this; cases this
    | some p =>
      rw [hr] at this
      exact ⟨p, rfl, by simpa [handleTest] using this⟩

/-- A lookup's handle is free when `handle_in_use` says so. -/
theorem handle_free (s : Dns L S A C Q P X) (handle : U64)
    (hsl : SlotsOk s.lookups) (h : Dns.handle_in_use s handle = ok false) :
    ∀ p ∈ live s.lookups, p.request.handle ≠ handle := by
  rw [DnsEffect.Lib.dns_handle_in_use_eq,
    DnsEffect.Slots.any_eq _ _ _ _ (handleTest handle) (handleTest_rows s.lookups handle),
    ok.injEq] at h
  intro p hp he
  rw [List.mem_iff_getElem?] at hp
  obtain ⟨i, hi⟩ := hp
  rw [live_getElem? _ hsl] at hi
  split at hi
  · rename_i hic
    have hany := (DnsEffect.Slots.anyPicked_iff s.lookups (handleTest handle)).mpr
      ⟨i, hic, by unfold DnsEffect.Slots.picks; rw [entryAt_eq_rowAt, hi]; simp [handleTest, he]⟩
    rw [h] at hany; cases hany
  · cases hi

theorem FailReason.extend {cfg : Config P X} {tr : List (LEv S)} {hh : U64}
    {why : Failure} {n : Nat} (h : FailReason cfg tr hh why n) (ev : List (LEv S)) :
    FailReason cfg (tr ++ ev) hh why n := by
  cases h with
  | bad refused => exact .bad refused
  | rests within begun ok => exact .rests (within.trans (List.prefix_append tr ev)) begun ok

/-- A begun lookup's row holds its request. -/
theorem begin_row (row : Pending S A) (req : Lookup S) (now : U64) (w : U32)
    (u : U16) (un : U64) (p1 : Pending S A) (h : lookup.begin row req now w u un = ok p1) :
    p1.request = req ∧ p1.current = req.question.name ∧ p1.udp_sends = Array.repeat S 0#u32 ∧
      p1.remaining = w := by
  rw [DnsEffect.Lookup.begin_eq, ok.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl, rfl⟩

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
  rw [DnsEffect.Lookup.begin_eq, ok.injEq] at h
  subst h
  refine {
    removed := rfl, preferred := rfl, attempt_count := rfl, tcp_sends := rfl,
    edns_required := ?_, edns_enabled := ?_ } <;>
  cases hr : req.edns <;> simp [DnsEffect.Lookup.begun, DnsEffect.Lookup.ednsOn, hr]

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

/-- The row a lookup began with: its request, last in the live rows, and with
all the work the configuration allows. -/
structure NewRow (s s' : Dns L S A C Q P X) (req : Lookup S) (p : Pending S A) : Prop where
  request : p.request = req
  live_eq : live s'.lookups = live s.lookups ++ [p]
  remaining : p.remaining.val = s.config.work_limit.val

/-- What `begin` leaves when the lookup began: `K` with the begin in the run,
and the new live row. -/
structure Begun (m : Nat) (tr : List (LEv S)) (s s' : Dns L S A C Q P X) (req : Lookup S) :
    Prop where
  inv : K m (tr ++ [.begin req]) s'
  row : ∃ p ∈ live s'.lookups, NewRow s s' req p

/-- `begin` of a valid request with a free handle: either the table had no free
slot and nothing changed, or the lookup is live and the run shows it begun. -/
theorem begin_inv2 {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (req : Lookup S) (h : K m tr s) (hv : lookup.valid req = ok true)
    (hfree : ∀ p ∈ live s.lookups, p.request.handle ≠ req.handle) (hS : S.val ≤ 64) :
    Ok (Dns.begin s req) (fun s' => Begun m tr s s' req ∨ s' = s) := by
  intro s' h'
  match (DnsEffect.Lib.dns_begin_effect s s' req).mp h' with
  | .full .. => right; rfl
  | .begun (slot := slot) (unreachable := unr) (row' := p1) (sl := sl) (free := hfr) (inside := inside) (skip := hunr) (start := hp1) (take := hsl) .. =>
    have hsL : slot.val < L.val := inside
    obtain ⟨hreq, -, hus, hrm⟩ := begin_row _ req _ _ _ _ p1 hp1
    have htcpz := (begin_row2 _ req _ _ _ _ p1 hp1).tcp_sends
    -- the free slot: the order's entry at the count
    rw [DnsEffect.Slots.free_eq, ok.injEq] at hfr
    have hcL : s.lookups.count.val < L.val := by
      by_contra hn
      unfold DnsEffect.Slots.freeSlot at hfr
      simp only [hn, ↓reduceIte] at hfr
      subst hfr; omega
    have hol : s.lookups.count.val < s.lookups.order.val.length := by
      rw [s.lookups.order.property]; exact hcL
    have hfr' : slot.val = (s.lookups.order.val[s.lookups.count.val]'hol).val := by
      rw [← hfr, DnsEffect.Slots.freeSlot_val _ hcL]
      simp [List.getD, List.getElem?_eq_getElem hol]
    have hlive0 : live { s.lookups with rows := s.lookups.rows.set slot p1 } = live s.lookups := by
      have := set_live s.lookups h.inv.slots slot p1 s.lookups.count.val _
        (List.getElem?_eq_getElem hol) hfr'
      simp only [lt_irrefl, ↓reduceIte] at this
      exact this
    have _htfl := take_free_live _
      { s.lookups with rows := s.lookups.rows.set slot p1 } sl (h.inv.slots.frame rfl rfl) hcL hsl
    have hok := _htfl.slots_ok; have hlive := _htfl.live_eq
    have hrow : rowAt { s.lookups with rows := s.lookups.rows.set slot p1 } s.lookups.count.val =
        some p1 := by
      unfold rowAt
      simp only [List.getElem?_eq_getElem hol, Aeneas.Std.Array.set_val_eq]
      rw [← hfr', List.getElem?_set_self (by rw [s.lookups.rows.property]; exact hsL)]
    rw [hlive0, hrow] at hlive
    simp only [Option.toList_some] at hlive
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
            obtain ⟨z, hz, zq⟩ := h.inv.queries xs hxs _ _ id q opt hy
            have hzh := zq.handle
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
          obtain ⟨z, hz, zq⟩ := h.inv.queries xs hxs _ _ id q opt hy
          have hzh := zq.handle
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
      obtain ⟨z, hz, zq⟩ := h.inv.queries xs hxs _ _ id q opt hm
      have hzh := zq.handle
      exact hfree z hz hzh
    have hRG : ∀ x ∈ live sl, RowGood s.config (lifeOf (tr ++ [.begin req]) x.request.handle) x := by
      intro x hx
      rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · rw [hlifeB x hx]
        exact RowGood.life (fun e he => List.mem_append_left _ he) (h.inv.rowsGood x hx)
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
        exact h.inv.countedGe xs hxs x hx j hj hjc
      · simp at hx; subst hx
        simp [hus, Array.repeat]
    have hOpt : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ live sl, x.request.edns = .Required →
        OptAll (lifeOf (tr ++ [.begin req]) x.request.handle) x.request.handle ∧
          ∀ r id q opt, Queued.Query x.request.handle r id q opt ∈ xs → opt.isSome := by
      intro xs hxs x hx hreqd
      rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · obtain ⟨h1, h2⟩ := h.inv.optOk xs hxs x hx hreqd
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
        have := h.inv.tcpGe xs hxs x hx j hj hjc
        unfold tcpSends at this
        simp only [List.countP_cons, List.countP_nil]
        omega
      · simp at hx; subst hx
        simp [htcpz, Array.repeat]
    left
    refine {
      inv := ⟨inv2_frame h.inv (.dns .lookups :: .live :: .tr :: Inv2Part.unread) (by inv2_same)
        (fun f hf => ?_), h.holds⟩
      row := ⟨p1, hmem, { request := hreq, live_eq := hlive, remaining := by rw [hrm] }⟩ }
    cases f with
    | slots => exact hok
    | handles =>
      simp only [Inv2Fld.holds]; rw [hlive, List.pairwise_append]
      refine ⟨h.inv.handles, List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      simp at hb; subst hb; rw [hreq]; exact hfree a ha
    | begun =>
      intro x hx; simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [lastBegin_snoc, endedIn_snoc]; simp only
      rcases List.mem_append.mp hx with hx | hx
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm (hfree x hx)))]
        refine ⟨(h.inv.begun x hx).1, ?_⟩
        simp [LEv.begins, LEv.endsFor, Ne.symm (hfree x hx), (h.inv.begun x hx).2]
      · simp at hx; subst hx; rw [hreq]; simp [LEv.begins]
    | servers =>
      intro x hx; simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.inv.servers x hx
      · simp at hx; subst hx; rw [hreq]; exact valid_servers req hv
    | queries =>
      intro xs hxs hh route id q opt hm
      obtain ⟨x, hx, xq⟩ := h.inv.queries xs hxs hh route id q opt hm
      exact ⟨x, by simp only; rw [hlive]; exact List.mem_append_left _ hx, xq⟩
    | clock =>
      intro e he t ht
      rcases List.mem_append.mp he with he | he
      · exact h.inv.clock e he t ht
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
                obtain ⟨y, hy, yq⟩ := h.inv.queries xs hxs h' _ id q opt hx
                have hyh := yq.handle
                simp [LEv.begins] at hb
                exact absurd (hyh.trans hb.symm) (hfree y hy)
              · rfl
            | Tcp k => rfl
          | _ => rfl
        simp only [Inv2Fld.holds] at this ⊢
        rw [this]
        intro k t hk; simp at hk
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hb), List.filterMap_append]
        have := h.inv.backoff xs hxs hh d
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
        exact h.inv.armed xs hxs x hx j hj hjc t0 ht0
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
                obtain ⟨z, hz, zq⟩ := h.inv.queries xs hxs _ _ id q opt hy
                have hzh := zq.handle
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
        exact h.inv.counted xs hxs x hx j hj hjc
      · simp at hx; subst hx
        simp [hreq]
    | strays =>
      intro xs hxs x hx d hd
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hrecB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.inv.strays xs hxs x hx d hd
      · simp at hx; subst hx
        simp [hreq]
    | sendsCap =>
      intro x hx j hj hjc
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rcases List.mem_append.mp hx with hx | hx
      · exact h.inv.sendsCap x hx j hj hjc
      · simp at hx; subst hx
        simp [hus, Array.repeat]
    | capped =>
      intro xs hxs hh d hnl
      simp only [Inv2Fld.holds] at hnl ⊢; rw [hlive] at hnl
      have hne : hh ≠ req.handle := fun he =>
        hnl p1 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hreq, he])
      rw [hrecB xs hxs]
      simp only [hne, ↓reduceIte]
      exact h.inv.capped xs hxs hh d (fun x hx => hnl x (List.mem_append_left _ hx))
    | worked =>
      intro xs hxs x hx
      simp only [Inv2Fld.holds] at hx ⊢; rw [hlive] at hx
      rw [hworkB xs hxs]
      rcases List.mem_append.mp hx with hx | hx
      · simp only [hfree x hx, ↓reduceIte]
        exact h.inv.worked xs hxs x hx
      · simp at hx; subst hx
        simp [hreq, hrm]
    | workCap =>
      intro xs hxs hh hnl
      simp only [Inv2Fld.holds] at hnl ⊢; rw [hlive] at hnl
      have hne : hh ≠ req.handle := fun he =>
        hnl p1 (List.mem_append_right _ (List.mem_singleton_self _)) (by rw [hreq, he])
      rw [hworkB xs hxs]
      simp only [hne, ↓reduceIte]
      exact h.inv.workCap xs hxs hh (fun x hx => hnl x (List.mem_append_left _ hx))
    | rowsGood => exact hRG
    | countedGe => exact hCG
    | optOk => exact hOpt
    | fails => exact fun xs hxs hh why hm => (h.inv.fails xs hxs hh why hm).extend _
    | tcpGe => exact hTcp
    | _ => exact absurd hf (by decide)

/-! ## Rows rewritten in place, queries dropped -/

/-- Every row of the new table keeps what `Inv2` reads of the old one. -/
def RowsSame (rows rows' : Array (Pending S A) L) : Prop :=
  ∀ k (hk : k < L.val), SameRow (rows.val[k]'(by rw [rows.property]; exact hk))
    (rows'.val[k]'(by rw [rows'.property]; exact hk))


end DnsResolverLog
