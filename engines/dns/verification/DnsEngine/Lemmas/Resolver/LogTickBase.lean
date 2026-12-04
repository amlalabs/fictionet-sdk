import DnsEngine.Lemmas.Resolver.LogReplyBase

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Usize}

/-- What a tick keeps: `Inv2`, and a queue that holds a list. -/
def K (m : Nat) (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  Inv2 m tr s ∧ QHolds s

/-- A write of the row in a live slot that keeps what `Inv2` reads. -/
theorem K.write {m : Nat} {tr : List (LEv S)}
    {s s' : Dns L S A C Q P X} (h : K m tr s) (at_ slot : Usize) (hp : LivePos s at_ slot)
    (hsL : slot.val < L.val) (p' : Pending S A)
    (hsame : SameRow (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) p')
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hcfg : s'.config = s.config := by rfl)
    (hg : RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle)
        (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) →
      RowGood s.config (lifeOf tr (s.lookups.rows.val[slot.val]'(by
        rw [s.lookups.rows.property]; exact hsL)).request.handle) p' :=
      by exact fun g => RowGood.keep Keep.of g)
    (htcps : p'.tcp_sends = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).tcp_sends := by rfl)
    (hconn : s'.connections = s.connections ∧ s'.connection_count = s.connection_count :=
      by exact ⟨rfl, rfl⟩) : K m tr s' := by
  obtain ⟨hi, hh⟩ := h
  obtain ⟨o, ho, hso, _hr4⟩ := rowAt_slot _ _ hi.slots at_ slot hp.1 hp.2; obtain ⟨-, hrowAt⟩ := _hr4
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hi.slots, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  refine ⟨Inv2.setRow hi (by rw [hl]; exact hi.slots) at_.val p' (fun p hp' => ?_) ?_ hnow hq hcfg
      hconn, by rw [QHolds, hq]; exact hh⟩
  · rw [hpl] at hp'; cases hp'; exact ⟨hsame, hg, htcps⟩
  · rw [hl]
    have := set_live s.lookups hi.slots slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this

/-- Queueing an output that is not a query keeps `K`. -/
theorem K.enqueue {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (h : K m tr s)
    (hf : ∀ hh why, x = .Failed hh why → FailReason s.config tr hh why s.now.val :=
      by intro hh why he; cases he) :
    Ok (Dns.enqueue s x) (K m tr) := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := h.2
  unfold Dns.enqueue at h'
  ok_simp h'
  obtain ⟨res, q2, hpush, rfl⟩ := h'
  obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s.output xs hxs x
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  have hfilt : ∀ ys, ys = xs ++ [x] ∨ ys = xs → ys.filter isQuery = xs.filter isQuery := by
    rintro ys (rfl | rfl)
    · rw [List.filter_append]; simp [hx]
    · rfl
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · refine ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inl
      (QueueProofs.holds_unique _ _ _ hys h3)), fun hh why hm => ?_⟩), _, h3⟩
    rw [QueueProofs.holds_unique _ _ _ hys h3] at hm
    rcases List.mem_append.mp hm with hm | hm
    · exact Or.inl hm
    · simp at hm; exact Or.inr (hf hh why hm.symm)
  · subst h3
    exact ⟨Inv2.frame h.1 h.1.slots rfl rfl (fun ys hys => ⟨xs, hxs, hfilt ys (Or.inr
      (QueueProofs.holds_unique _ _ _ hys hxs)), fun hh why hm => Or.inl (by
        rwa [QueueProofs.holds_unique _ _ _ hys hxs] at hm)⟩), _, hxs⟩

theorem server_count_cnt (r : Lookup S) (c : Usize) (h : lookup.server_count r = ok c) :
    c.val = cntOf r := by
  unfold lookup.server_count at h
  unfold cntOf
  split at h <;> (rw [ok_eq_ok] at h; subst h; scalar_tac)

theorem usize_add1 (a : Usize) (h : a.val + 1 ≤ Usize.max) :
    ∃ z : Usize, a + 1#usize = ok z ∧ z.val = a.val + 1 := by
  obtain ⟨z, hz, hzv⟩ := spec_ok (UScalar.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

theorem server_count_ok (r : Lookup S) :
    ∃ c, lookup.server_count r = ok c ∧ c.val = cntOf r := by
  unfold lookup.server_count cntOf
  split
  · exact ⟨_, rfl, by scalar_tac⟩
  · exact ⟨_, rfl, by scalar_tac⟩

/-- `source_to_loop` from `source`, while nothing is found: a result below
`found` is a source below `P` that fits, and the result is `found` exactly
when no source from `source` on fits. -/
theorem source_to_loop_spec (a : Array Endpoint P) (found : Usize) (remote : Endpoint)
    (wanted : Address) :
    ∀ (k : Nat) (source : Usize), source.val + k = found.val → ∀ r,
      tick.Config.source_to_loop a found remote wanted found source = ok r →
      (r.val < found.val → ∃ hr : r.val < P.val,
        tick.fits (a.val[r.val]'(by rw [a.property]; exact hr)) remote wanted = ok true) ∧
      (found.val ≤ r.val ↔ ∀ k (hk : k < P.val), source.val ≤ k → k < found.val →
        tick.fits (a.val[k]'(by rw [a.property]; exact hk)) remote wanted ≠ ok true) := by
  intro k
  induction k with
  | zero =>
    intro source hk r h
    have hge : ¬ (source < found) := by scalar_tac
    unfold tick.Config.source_to_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    exact ⟨fun h => absurd h (lt_irrefl _), ⟨fun _ k hk h1 h2 => by omega, fun _ => le_refl _⟩⟩
  | succ k ih =>
    intro source hk r h
    have hlt : source < found := by scalar_tac
    unfold tick.Config.source_to_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨s1, hs1, hv⟩ := usize_add1 source (by scalar_tac)
    by_cases hP : source < P
    · have hPv : source.val < P.val := by scalar_tac
      have hidx : Array.index_usize a source = ok (a.val[source.val]'(by rw [a.property]; exact hPv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show source.val < a.val.length by rw [a.property]; exact hPv)]
      have hc : ((decide (source < P)) && (decide True)) = true := by simp [hP]
      rw [ite_eq_left_of_eq_true _ _ (eq_true hc)] at h
      obtain ⟨f2, hf2, h⟩ := bind_eq_ok.mp h
      rw [hidx, bind_ok] at hf2
      obtain ⟨b, hb, hf2⟩ := bind_eq_ok.mp hf2
      rw [hs1, bind_ok] at h
      cases b with
      | true =>
        simp only [↓reduceIte, ok_eq_ok] at hf2
        rw [← hf2] at h
        have hne0 : ¬ (source = found) := by
          intro he; have := hlt; rw [he] at this; scalar_tac
        -- found, then nothing more is looked at
        have hrest : ∀ (k : Nat) (src : Usize), src.val + k = found.val → ∀ r,
            tick.Config.source_to_loop a found remote wanted source src = ok r → r = source := by
          intro k
          induction k with
          | zero =>
            intro src hk r h
            have hge : ¬ (src < found) := by scalar_tac
            unfold tick.Config.source_to_loop at h
            simp only [hge, ↓reduceIte, ok_eq_ok] at h
            exact h.symm
          | succ k ih2 =>
            intro src hk r h
            have hlt2 : src < found := by scalar_tac
            unfold tick.Config.source_to_loop at h
            obtain ⟨s2, hs2, hv2⟩ := usize_add1 src (by scalar_tac)
            simp only [hlt2, ↓reduceIte, hne0, decide_false, Bool.and_false, Bool.false_eq_true,
              hs2, bind_ok] at h
            exact ih2 s2 (by omega) r h
        have hr := hrest k s1 (by omega) r h
        subst r
        refine ⟨fun _ => ⟨hPv, hb⟩, ⟨fun h => absurd h (by scalar_tac), fun hall => ?_⟩⟩
        exact absurd hb (hall source.val hPv (le_refl _) (by scalar_tac))
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, ok_eq_ok] at hf2
        rw [← hf2] at h
        obtain ⟨h1, h2⟩ := ih s1 (by omega) r h
        refine ⟨h1, ?_⟩
        rw [h2]
        constructor
        · intro hall k' hk' h3 h4
          by_cases he : k' = source.val
          · subst he; rw [hb]; simp
          · exact hall k' hk' (by omega) h4
        · intro hall k' hk' h3 h4
          exact hall k' hk' (by omega) h4
    · have hPv : ¬ source.val < P.val := by scalar_tac
      simp only [hP, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs1, bind_ok] at h
      obtain ⟨h1, h2⟩ := ih s1 (by omega) r h
      refine ⟨h1, ?_⟩
      rw [h2]
      constructor
      · intro hall k' hk' h3 h4
        by_cases he : k' = source.val
        · subst he; exact absurd hk' hPv
        · exact hall k' hk' (by omega) h4
      · intro hall k' hk' h3 h4
        exact hall k' hk' (by omega) h4

/-- `source_to`: a source that fits, or the source count exactly when the
server cannot be reached from this host (`Unreach`). -/
theorem source_to_spec (cfg : Config P X) (r : Lookup S) (j : Nat) (hj : j < S.val)
    (v : Usize)
    (h : tick.Config.source_to cfg (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
      (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) = ok v) :
    (v.val < cfg.source_count.val → ∃ hv : v.val < P.val,
      tick.fits (cfg.sources.val[v.val]'(by rw [cfg.sources.property]; exact hv))
        (r.servers.val[j]'(by rw [r.servers.property]; exact hj))
        (r.sources.val[j]'(by rw [r.sources.property]; exact hj)) = ok true) ∧
    (cfg.source_count.val ≤ v.val ↔ Unreach cfg r j hj) := by
  unfold tick.Config.source_to at h
  obtain ⟨h1, h2⟩ := source_to_loop_spec cfg.sources cfg.source_count _ _ cfg.source_count.val 0#usize
    (by simp) v h
  refine ⟨h1, ?_⟩
  rw [h2]
  unfold Unreach
  constructor
  · intro hall k hk hkc; exact hall k hk (by simp) hkc
  · intro hall k hk _ hkc; exact hall k hk hkc

/-- `connection_remote` from `at_` with a found end kept: some end when a
connection from `at_` on has the key. -/
theorem connection_remote_loop_some (conns : Array Connection C) (count : Usize)
    (key : U64) :
    ∀ (n : Nat) (found : Option Endpoint) (at_ : Usize), count.val - at_.val = n →
      (found.isSome ∨ ∃ i, ∃ hi : i < C.val, at_.val ≤ i ∧ i < count.val ∧
        (conns.val[i]'(by rw [conns.property]; exact hi)).key = key) →
      ∀ o, reply.connection_remote_loop conns count key found at_ = ok o → o.isSome := by
  intro n
  induction n with
  | zero =>
    intro found at_ hn hex o h
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold reply.connection_remote_loop at h
    simp only [hge, ↓reduceIte, ok_eq_ok] at h
    subst h
    rcases hex with hf | ⟨i, -, h1, ⟨h2, -⟩⟩
    · exact hf
    · omega
  | succ n ih =>
    intro found at_ hn hex o h
    have hlt : at_ < count := by scalar_tac
    obtain ⟨a1, ha1, hv⟩ := usize_add1 at_ (by scalar_tac)
    unfold reply.connection_remote_loop at h
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨f1, hf1, h⟩ := bind_eq_ok.mp h
    rw [ha1, bind_ok] at h
    refine ih f1 a1 (by omega) ?_ o h
    split at hf1
    · rename_i hC
      have hCv : at_.val < C.val := by scalar_tac
      have hidx : Array.index_usize conns at_ =
          ok (conns.val[at_.val]'(by rw [conns.property]; exact hCv)) := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem
          (show at_.val < conns.val.length by rw [conns.property]; exact hCv)]
      rw [hidx, bind_ok] at hf1
      split at hf1
      · rw [ok_eq_ok] at hf1; subst hf1; left; rfl
      · rename_i hne
        rw [ok_eq_ok] at hf1; subst hf1
        rcases hex with hf | ⟨i, hi, h1, ⟨h2, h3⟩⟩
        · exact Or.inl hf
        · by_cases he : i = at_.val
          · subst he; exact absurd h3 hne
          · exact Or.inr ⟨i, hi, by omega, ⟨h2, h3⟩⟩
    · rename_i hC
      rw [ok_eq_ok] at hf1; subst hf1
      rcases hex with hf | ⟨i, hi, h1, ⟨h2, h3⟩⟩
      · exact Or.inl hf
      · by_cases he : i = at_.val
        · subst he; exact absurd (by scalar_tac) hC
        · exact Or.inr ⟨i, hi, by omega, ⟨h2, h3⟩⟩

/-- With one connection per key, a live connection's key names its remote end. -/
theorem srcOf_conn (s : Dns L S A C Q P X)
    (hk : (connsOf s).Pairwise (fun a b => a.key ≠ b.key)) (c : Connection) (hc : c ∈ connsOf s) :
    srcOf s (.Tcp c.key) = some (epOf c.remote) := by
  have hc' := hc
  unfold connsOf at hc'
  obtain ⟨i, hi, hce⟩ := List.mem_iff_getElem.mp hc'
  rw [List.getElem_take] at hce
  have hil : i < s.connection_count.val ∧ i < C.val := by
    have hi' := hi
    simp [s.connections.property] at hi'
    exact ⟨by omega, by omega⟩
  have hiC : i < s.connections.val.length := by rw [s.connections.property]; exact hil.2
  obtain ⟨o, ho, hsome, -⟩ := DnsEngineTakeReplyServer.connection_remote_loop_spec s.connections
    s.connection_count c.key _ none 0#usize rfl
  have hos := connection_remote_loop_some s.connections s.connection_count c.key _ none
    0#usize rfl (Or.inr ⟨i, hil.2, by simp, ⟨hil.1, by rw [← hce]⟩⟩) o ho
  obtain ⟨e, rfl⟩ := Option.isSome_iff_exists.mp hos
  rcases hsome e rfl with hn | ⟨i', hi', -, ⟨hi'c, hk', hr'⟩⟩
  · cases hn
  · -- one connection per key: the one `connection_remote` found is `c`
    have hl : i' < (connsOf s).length := by
      unfold connsOf; simp [s.connections.property]; omega
    have hl2 : i < (connsOf s).length := by
      unfold connsOf; simp [s.connections.property]; omega
    have hg1 : (connsOf s)[i']'hl = s.connections.val[i']'(by rw [s.connections.property]; exact hi') := by
      simp only [connsOf, List.getElem_take]
    have hg2 : (connsOf s)[i]'hl2 = c := by
      simp only [connsOf, List.getElem_take]; exact hce
    have hii : i' = i := by
      by_contra hne
      have := pairwise_ne_getElem (f := fun a : Connection => a.key) hk hl2 hl hne
      apply this
      rw [hg1, hg2, hk']
    subst hii
    unfold srcOf
    simp only [reply.connection_remote, ho, ofResult_ok]
    rw [← hr', hce]

/-- No query of a lookup is queued unless the lookup waits (`now < next`):
what a tick keeps while it services the lookups one by one, from a queue
with no query at its start. -/
def QNext (s : Dns L S A C Q P X) : Prop :=
  ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
    (∃ r id q o, Queued.Query p.request.handle r id q o ∈ xs) → s.now.val < p.next.val

theorem QNext.of_sub {s s' : Dns L S A C Q P X} (h : QNext s)
    (hsub : ∀ p ∈ live s'.lookups, p ∈ live s.lookups) (hnow : s'.now = s.now)
    (hq : QueriesFrom s s') : QNext s' := by
  intro ys hys p hp ⟨r, id, q, ⟨o, hm⟩⟩
  obtain ⟨xs, hxs, hin⟩ := hq ys hys
  rw [hnow]
  exact h xs hxs p (hsub p hp) ⟨r, id, q, ⟨o, hin _ hm rfl⟩⟩

theorem QNext.same {s s' : Dns L S A C Q P X} (h : QNext s)
    (hl : s'.lookups = s.lookups) (hnow : s'.now = s.now) (ho : s'.output = s.output) : QNext s' :=
  h.of_sub (fun p hp => by rw [hl] at hp; exact hp) hnow
    (fun ys hys => ⟨ys, by rw [← ho]; exact hys, fun _ hy _ => hy⟩)

/-- A row in a live slot rewritten with the same request, waiting while the
old one waited, keeps `QNext`. -/
theorem QNext.write {s s' : Dns L S A C Q P X} (h : QNext s)
    (hsl : SlotsOk s.lookups) (at_ slot : Usize) (hp : LivePos s at_ slot) (hsL : slot.val < L.val)
    (p' : Pending S A)
    (hl : s'.lookups = { s.lookups with rows := Aeneas.Std.Array.set s.lookups.rows slot p' })
    (hnow : s'.now = s.now) (hq : s'.output = s.output)
    (hreq : p'.request = (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).request)
    (hnext : s.now.val < (s.lookups.rows.val[slot.val]'(by
      rw [s.lookups.rows.property]; exact hsL)).next.val → s.now.val < p'.next.val) : QNext s' := by
  obtain ⟨o, ho, hso, _hr3⟩ := rowAt_slot _ _ hsl at_ slot hp.1 hp.2; obtain ⟨-, hrowAt⟩ := _hr3
  have hpl : (live s.lookups)[at_.val]? = some
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)) := by
    rw [live_getElem? _ hsl, ite_eq_left_of_eq_true _ _ (eq_true hp.1), hrowAt,
      List.getElem?_eq_getElem]
  have hlive : live s'.lookups = (live s.lookups).set at_.val p' := by
    rw [hl]
    have := set_live s.lookups hsl slot p' at_.val o ho hso
    simp only [hp.1, ↓reduceIte] at this
    exact this
  intro ys hys y hy hm
  rw [hq] at hys
  rw [hnow]
  rw [hlive] at hy
  rcases List.mem_or_eq_of_mem_set hy with hy | rfl
  · exact h ys hys y hy hm
  · apply hnext
    rw [hreq] at hm
    exact h ys hys _ (List.mem_of_getElem? hpl) hm

theorem QNext.enqueue (s : Dns L S A C Q P X) (x : Queued)
    (hx : isQuery x = false) (h : QNext s) (hQ : QHolds s) : Ok (Dns.enqueue s x) QNext := by
  intro s' h'
  obtain ⟨xs, hxs⟩ := hQ
  unfold Dns.enqueue at h'
  ok_simp h'
  obtain ⟨res, q2, hpush, rfl⟩ := h'
  obtain ⟨b, q3, hpush', hcase⟩ := QueueProofs.push_spec s.output xs hxs x
  rw [hpush, ok_eq_ok, Prod.mk.injEq] at hpush'
  obtain ⟨-, rfl⟩ := hpush'
  refine h.of_sub (fun p hp => hp) rfl (fun ys hys => ⟨xs, hxs, fun y hy hyq => ?_⟩)
  rcases hcase with ⟨-, -, h3⟩ | ⟨-, -, h3⟩
  · rw [QueueProofs.holds_unique _ _ _ hys h3] at hy
    rcases List.mem_append.mp hy with hy | hy
    · exact hy
    · simp at hy; subst hy; rw [hx] at hyq; cases hyq
  · subst h3; rw [QueueProofs.holds_unique _ _ _ hys hxs] at hy; exact hy

/-- `enqueue` of an output that is neither a query nor a failure keeps `K`. -/
theorem K.enqueue_nf {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (x : Queued) (hx : isQuery x = false) (hnf : isFailed x = false)
    (h : K m tr s) : Ok (Dns.enqueue s x) (K m tr) :=
  K.enqueue s x hx h (fun hh why he => by subst he; cases hnf)

/-- Whether a queued output writes on connection `key`. -/
def usesKey (key : U64) : Queued → Bool
  | .Query _ (.Tcp k) _ _ _ => decide (k = key)
  | _ => false

theorem uses_test (key : U64) (x : Queued) :
    table.Test.test table.Uses.Insts.Fictionet_engine_dnsTableTestQueued key x = ok (usesKey key x) := by
  unfold table.Uses.Insts.Fictionet_engine_dnsTableTestQueued
    table.Uses.Insts.Fictionet_engine_dnsTableTestQueued.test Queued.uses
  cases x with
  | Query h r id q opt => cases r <;> rfl
  | _ => rfl

/-- `table::remove` with a total test keeps the rows the test refuses, in order. -/
theorem remove_loop_filter {T K : Type} {N : Usize} (inst : table.Test K T) (test : K) (f : T → Bool)
    (htest : ∀ x, inst.test test x = ok (f x)) (orig : Array T N) (count : Usize) :
    ∀ (n : Nat) (rows : Array T N) (kept at_ : Usize), count.val - at_.val = n →
      kept.val ≤ at_.val →
      (∀ i (hi : i < N.val), at_.val ≤ i →
        rows.val[i]'(by rw [rows.property]; exact hi) = orig.val[i]'(by rw [orig.property]; exact hi)) →
      ∀ r, table.remove_loop inst rows count test kept at_ = ok r →
        r.2.val.take r.1.val = rows.val.take kept.val ++
          ((orig.val.take count.val).drop at_.val).filter (fun x => !f x) := by
  intro n
  induction n with
  | zero =>
    intro rows kept at_ hn hka hsame r hr
    have hge : ¬ (at_ < count) := by scalar_tac
    unfold table.remove_loop at hr
    simp only [hge, ↓reduceIte, ok_eq_ok] at hr
    subst hr
    have : (orig.val.take count.val).drop at_.val = [] := by
      apply List.drop_eq_nil_of_le; simp; omega
    simp [this]
  | succ n ih =>
    intro rows kept at_ hn hka hsame r hr
    have hlt : at_ < count := by scalar_tac
    unfold table.remove_loop at hr
    simp only [hlt, ↓reduceIte] at hr
    split at hr
    · rename_i hN
      have hN' : at_.val < N.val := by scalar_tac
      ok_simp hr
      obtain ⟨row, hrow, b, _hr2⟩ := hr; obtain ⟨hb, hr⟩ := _hr2
      have hl : at_.val < rows.val.length := by rw [rows.property]; exact hN'
      have hrowv : row = orig.val[at_.val]'(by rw [orig.property]; exact hN') := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hl] at hrow
        rw [← hrow]; exact hsame _ hN' (le_refl _)
      rw [htest, ok_eq_ok] at hb
      subst hb
      have hdrop : (orig.val.take count.val).drop at_.val =
          row :: (orig.val.take count.val).drop (at_.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [orig.property]; omega), List.getElem_take, hrowv]
      split at hr
      · rename_i hf
        ok_simp hr
        obtain ⟨a1, ha1, hr⟩ := hr
        have ha1v := DnsResolverInv.usize_succ ha1
        rw [ih rows kept a1 (by omega) (by omega) (fun i hi hai => hsame i hi (by omega)) r hr, hdrop,
          ha1v]
        simp [hf]
      · rename_i hf
        ok_simp hr
        obtain ⟨rows1, hu, k1, _hr1⟩ := hr; obtain ⟨hk1, a1, ha1, hr⟩ := _hr1
        have ha1v := DnsResolverInv.usize_succ ha1
        have hk1v := DnsResolverInv.usize_succ hk1
        obtain ⟨rows1', hu', hrv⟩ := spec_ok (Array.update_spec rows kept row (by scalar_tac))
        rw [hu, ok_eq_ok] at hu'
        subst hu'
        have hkN : kept.val < N.val := by omega
        have hset : rows1.val = rows.val.set kept.val row := by rw [hrv]; simp [Aeneas.Std.Array.set]
        rw [ih rows1 k1 a1 (by omega) (by omega) (fun i hi hai => by
          simp only [hset, List.getElem_set]
          split
          · omega
          · exact hsame i hi (by omega)) r hr, hdrop, ha1v, hset, hk1v,
          DnsResolverInv.take_set_succ _ _ _ (by rw [rows.property]; exact hkN)]
        simp [hf]
    · rename_i hN
      ok_simp hr
      obtain ⟨a1, ha1, hr⟩ := hr
      have ha1v := DnsResolverInv.usize_succ ha1
      have hN' : N.val ≤ at_.val := by scalar_tac
      rw [ih rows kept a1 (by omega) (by omega) (fun i hi hai => hsame i hi (by omega)) r hr, ha1v]
      have h1 : (orig.val.take count.val).drop at_.val = [] := by
        apply List.drop_eq_nil_of_le; simp [orig.property]; omega
      have h2 : (orig.val.take count.val).drop (at_.val + 1) = [] := by
        apply List.drop_eq_nil_of_le; simp [orig.property]; omega
      rw [h1, h2]

/-- No live connection with the key: no remote end for it. -/
theorem srcOf_none (s : Dns L S A C Q P X) (k : U64)
    (hno : ∀ c ∈ connsOf s, c.key ≠ k) : srcOf s (.Tcp k) = none := by
  obtain ⟨o, ho, hsome, -⟩ := DnsEngineTakeReplyServer.connection_remote_loop_spec s.connections
    s.connection_count k _ none 0#usize rfl
  cases o with
  | none =>
    unfold srcOf
    simp only [reply.connection_remote, ho, ofResult_ok]
  | some e =>
    rcases hsome e rfl with hn | ⟨i, hi, -, ⟨hic, hk, -⟩⟩
    · cases hn
    · exfalso
      apply hno _ _ hk
      unfold connsOf
      exact List.mem_iff_getElem.mpr ⟨i, by simp [s.connections.property]; omega, by simp⟩

/-- A state with other connections whose remote ends agree with the old ones
on every queued query keeps `Inv2`. -/
theorem Inv2.conns {m : Nat} {tr : List (LEv S)}
    {s : Dns L S A C Q P X} (h : Inv2 m tr s) (cc : Usize) (cs : Array Connection C)
    (hkeys : (connsOf { s with connection_count := cc, connections := cs }).Pairwise
      (fun a b => a.key ≠ b.key))
    (hsrc : ∀ xs, QueueProofs.Holds s.output xs → ∀ x ∈ xs, ∀ hh r id q o, x = .Query hh r id q o →
      ∀ d, srcOf s r = some d → srcOf { s with connection_count := cc, connections := cs } r = some d) :
    Inv2 m tr { s with connection_count := cc, connections := cs } := by
  have hqt : ∀ xs, QueueProofs.Holds s.output xs → ∀ hh d,
      xs.countP (qTcpTo s hh d) ≤
        xs.countP (qTcpTo { s with connection_count := cc, connections := cs } hh d) := by
    intro xs hxs hh d
    apply List.countP_mono_left
    intro x hx hq
    cases x with
    | Query h' r id q o =>
      cases r with
      | Udp l rm => simp [qTcpTo] at hq
      | Tcp k =>
        simp only [qTcpTo, decide_eq_true_eq] at hq ⊢
        exact ⟨hq.1, hsrc xs hxs _ hx h' (.Tcp k) id q o rfl d hq.2⟩
    | _ => simp [qTcpTo] at hq
  exact {
    slots := h.slots,
    handles := h.handles,
    begun := h.begun,
    servers := h.servers,
    queries := h.queries,
    clock := h.clock,
    backoff := h.backoff,
    armed := h.armed,
    counted := h.counted,
    strays := h.strays,
    sendsCap := h.sendsCap,
    capped := h.capped,
    worked := h.worked,
    workCap := h.workCap,
    rowsGood := h.rowsGood,
    countedGe := h.countedGe,
    optOk := h.optOk,
    fails := h.fails,
    keysOk := hkeys,
    tcpGe := (fun xs hxs p hp j hj hjc => Nat.le_trans (h.tcpGe xs hxs p hp j hj hjc)
      (Nat.add_le_add_left (hqt xs hxs _ _) _)) }

theorem keyIs_test (key : U64) (c : Connection) :
    table.Test.test table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key c =
      ok (decide (c.key = key)) := rfl

/-- `remove` of the connection `key`: the other live connections, in order. -/
theorem remove_conns (s : Dns L S A C Q P X) (key : U64) (cc : Usize)
    (cs : Array Connection C)
    (h : table.remove Connection.Insts.CoreMarkerCopy
      table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection s.connections s.connection_count key =
        ok (cc, cs)) :
    connsOf { s with connection_count := cc, connections := cs } =
      (connsOf s).filter (fun c => !decide (c.key = key)) := by
  unfold table.remove at h
  have := remove_loop_filter table.KeyIs.Insts.Fictionet_engine_dnsTableTestConnection key
    (fun c => decide (c.key = key)) (keyIs_test key) s.connections s.connection_count
    s.connection_count.val s.connections 0#usize 0#usize (by simp) (le_refl _) (fun _ _ _ => rfl) _ h
  unfold connsOf
  simpa using this

end DnsResolverLog
