import DnsResolverLogCall
import DnsResolverReplies

/-! # Every lookup of every run keeps the log rules

`resolver_lookups_meet_rfc`: in every run of the translated engine from
`Dns::new`, through calls the stack makes (`Dns::step` on any input, and
replies handed in through `reply_lookup` and `take_reply`), whose driver takes
every queued output before it hands in a tick or a reply (`Drained`, the
contract `wake` states and net's poll keeps), what the run shows of its
lookups (`logOf`) keeps, at every point:

* RFC 1035 4.2.1 and 7.2, RFC 1123 6.1.3.3 (5): for every lookup and server,
  each UDP query goes at least `udp_minimum` after the lookup's last query to
  that server that no reply from that server followed (`BOk`);
* time order: the run's clock never goes back;
* the question per handle: every query the driver takes asks the question of
  the request the lookup with its handle began with (the last `begin` of that
  handle before it);
* RFC 1035 7.1, RFC 1123 6.1.3.3 (1) and (2): for every lookup and server, the
  UDP queries the driver took (`sendCount`) are at most `retry_limit`, the
  original transmission and its retries, while the lookup lives and after it
  ended;
* RFC 1035 7.1, RFC 1123 6.1.3.3 (1): for every lookup, the queries the
  driver took (UDP and TCP) are at most `work_limit`.
-/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

theorem new_parts {L S A C Q P X : Usize} (cfg : Config P X) (s0 : Dns L S A C Q P X)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) :
    L.val < 2 ^ 16 ∧ QueueProofs.Holds s0.output [] ∧ s0.lookups.count.val = 0 ∧
      ∃ e, slots.Slots.new L (Pending.Insts.CoreMarkerCopy S A) e = ok s0.lookups := by
  have h512 := (DnsEngineConfig.new_config_rfc cfg s0 hnew).2.2.1
  have hnone : ∀ {α : Type} {x : α}, (ok (none : Option α) : Result _) ≠ ok (some x) :=
    fun h => by rw [ok_eq_ok] at h; cases h
  unfold Dns.new at hnew
  simp only [lift, bind_ok] at hnew
  by_cases h1 : ((decide (cfg.work_limit = 0#u32) || decide (cfg.max_retained = 0#u64)) ||
      decide (cfg.udp_receive < 512#u16)) = true
  · simp only [h1, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h1, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h2 : (decide (cfg.max_lookups = 0#u32) ||
      decide (UScalar.cast .U64 cfg.max_lookups > UScalar.cast .U64 L)) = true
  · simp only [h2, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h2, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h3 : (decide (cfg.max_retained > UScalar.cast .U64 C) ||
      decide (cfg.max_retained > UScalar.cast .U64 Q)) = true
  · simp only [h3, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h3, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases h4 : (decide (S > 64#usize) ||
      decide (UScalar.cast .U64 cfg.work_limit > UScalar.cast .U64 A)) = true
  · simp only [h4, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [h4, Bool.false_eq_true, ↓reduceIte] at hnew
  have hdims : S.val ≤ 64 ∧ cfg.work_limit.val ≤ A.val := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at h4
    obtain ⟨ha, hb⟩ := h4
    constructor <;> scalar_tac
  by_cases hmin : (decide (cfg.udp_minimum < 2000#u32) ||
      decide (cfg.udp_minimum > 5000#u32)) = true
  · simp only [hmin, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hmin, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hnh : (decide (cfg.no_history < 5000#u32) ||
      decide (cfg.no_history > 10000#u32)) = true
  · simp only [hnh, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hnh, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hret : ((decide (cfg.retry_limit = 0#u32) || decide (cfg.tcp_wait = 0#u64)) ||
      decide (cfg.tcp_wait >= CLOCK_LIMIT)) = true
  · simp only [hret, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hret, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hsc : (decide (cfg.source_count > P) || decide (cfg.excluded_count > X)) = true
  · simp only [hsc, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hsc, Bool.false_eq_true, ↓reduceIte] at hnew
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hsc
  have hsc_le : cfg.source_count.val ≤ P.val := by scalar_tac
  have hxc : cfg.excluded_count.val ≤ X.val := by scalar_tac
  by_cases hhp : (decide (UScalar.cast .U64 L >= HIGH_PORTS) ||
      decide (UScalar.cast .U64 cfg.excluded_count >= HIGH_PORTS)) = true
  · simp only [hhp, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hhp, Bool.false_eq_true, ↓reduceIte] at hnew
  obtain ⟨inf, -, hnew⟩ := DnsResolverInv.bind_eq_ok.mp hnew
  obtain ⟨tot, -, hnew⟩ := DnsResolverInv.bind_eq_ok.mp hnew
  by_cases hhp2 : tot >= HIGH_PORTS
  · simp only [hhp2, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hhp2, ↓reduceIte] at hnew
  by_cases hlc : cfg.unicast_count > P
  · simp only [hlc, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hlc, ↓reduceIte] at hnew
  have huc : cfg.unicast_count.val ≤ P.val := by scalar_tac
  obtain ⟨tv, htv, hnew⟩ := DnsResolverInv.bind_eq_ok.mp hnew
  cases tv with
  | false => exact absurd hnew hnone
  | true =>
    simp only [↓reduceIte] at hnew
    ok_simp hnew
    obtain ⟨q, hq, p, hp, sl, hsl, sl1, -, hnew⟩ := hnew
    simp only [Option.some.injEq] at hnew
    subst hnew
    obtain ⟨q0, hq0, hh⟩ := QueueProofs.new_spec Queued Q
    rw [hq0, ok_eq_ok] at hq
    subst hq
    have hL : L.val < 2 ^ 16 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hhp
      have := hhp.1
      simp [HIGH_PORTS] at this
      scalar_tac
    refine ⟨hL, hh, ?_, p, hsl⟩
    unfold slots.Slots.new at hsl
    ok_simp hsl
    obtain ⟨a1, -, rfl⟩ := hsl
    rfl

/-- `Slots::new`: no entries, and the order names each slot once. -/
theorem slots_new_ok {T : Type} {N : Usize} (inst : core.marker.Copy T) (e : T)
    (sl : slots.Slots T N) (hN : N.val < 2 ^ 16) (h : slots.Slots.new N inst e = ok sl) :
    SlotsOk sl ∧ sl.count.val = 0 := by
  unfold slots.Slots.new at h
  ok_simp h
  obtain ⟨a1, ha1, rfl⟩ := h
  have hspec := core.array.from_fn.spec N
    (slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16 N inst) ()
    (fun _ _ => True) (fun j (v : U16) => v.val = j) trivial (by
      intro i g hi _
      unfold slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16
        slots.Slots.new.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU16.call_mut
      simp only [lift, bind_tc_ok, bind_ok]
      apply (Aeneas.Std.WP.spec_ok _).mpr
      show (UScalar.cast UScalarTy.U16 i).val = i.val ∧ True
      exact ⟨by scalar_tac, trivial⟩)
  rw [ha1] at hspec
  simp only [Aeneas.Std.WP.spec_ok] at hspec
  have hlen : a1.val.length = N.val := a1.property
  have hmap : a1.val.map (·.val) = List.range N.val := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hspec j (by simpa using h1)
  refine ⟨⟨by simp, by rw [hmap]; exact List.nodup_range, fun o ho => ?_⟩, rfl⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  have hj' : j < a1.val.length := hj
  rw [hspec j hj']; rw [hlen] at hj'; exact hj'

/-- `Dns::new` establishes `K`, with no events yet. -/
theorem new_K {L S A C Q P X : Usize} (cfg : Config P X) (s0 : Dns L S A C Q P X) (m : Nat)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) : K m [] s0 := by
  obtain ⟨hL, hq, hc, e, hsl⟩ := new_parts cfg s0 hnew
  obtain ⟨hok, -⟩ := slots_new_ok _ e _ (by
    have : L.val < 2 ^ 16 := hL
    exact this) hsl
  have hlive : live s0.lookups = [] := by
    have := live_length _ hok; rw [hc] at this; exact List.eq_nil_of_length_eq_zero this
  have hnil : ∀ xs, QueueProofs.Holds s0.output xs → xs = [] :=
    fun xs hxs => QueueProofs.holds_unique _ _ _ hxs hq
  refine ⟨⟨hok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, _, hq⟩
  · rw [hlive]; exact List.Pairwise.nil
  · intro p hp; rw [hlive] at hp; cases hp
  · intro p hp; rw [hlive] at hp; cases hp
  · intro xs hxs _ _ _ _ _ hm; rw [hnil xs hxs] at hm; cases hm
  · intro e he; cases he
  · intro xs hxs h d
    rw [hnil xs hxs]
    intro k t hk; simp [recordOfServer, lifeOf] at hk
  · intro xs hxs p hp; rw [hlive] at hp; cases hp
  · intro xs hxs p hp; rw [hlive] at hp; cases hp
  · intro xs hxs p hp; rw [hlive] at hp; cases hp
  · intro p hp; rw [hlive] at hp; cases hp
  · intro xs hxs h d _
    rw [hnil xs hxs]
    simp [recordOfServer, lifeOf]
  · intro xs hxs p hp; rw [hlive] at hp; cases hp
  · intro xs hxs h _
    rw [hnil xs hxs]
    simp [workOf, lifeOf]

/-- What the first `n` calls showed of the lookups, in order. -/
noncomputable def logOf {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned) (n : Nat) :
    List (LEv S) :=
  (List.range n).flatMap fun i => eventsOf2 inst (st i) (call i) (ans i) (st (i + 1))

theorem logOf_succ {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned) (n : Nat) :
    logOf inst st call ans (n + 1) =
      logOf inst st call ans n ++ eventsOf2 inst (st n) (call n) (ans n) (st (n + 1)) := by
  simp [logOf, List.range_succ, List.flatMap_append]

/-- `K` holds of every state of a run the stack drives with a draining driver. -/
theorem prefix_K {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (n : Nat) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (hnt : ∀ i < n, ∀ at_ r msg, call i ≠ .take at_ r msg)
    (hdr : ∀ i < n, ((∃ e, call i = .step (.Tick e)) ∨ (∃ r msg, call i = .reply r msg)) →
      Drained (st i)) :
    K cfg.udp_minimum.val (logOf inst st call ans n) (st n) := by
  have hL := (new_parts cfg s0 hnew).1
  induction n with
  | zero => simpa [logOf, hst] using new_K cfg s0 cfg.udp_minimum.val hnew
  | succ n ih =>
    have hk := ih (fun i hi => hcalls i (by omega)) (fun i hi => hnt i (by omega))
      (fun i hi => hdr i (by omega))
    have hi := run_inv inst cfg s0 hnew st call ans hst n (fun i hi => hcalls i (by omega))
    have hi' := run_inv inst cfg s0 hnew st call ans hst (n + 1) (fun i hi => hcalls i (by omega))
    rw [logOf_succ]
    exact call_K inst (st n) (st (n + 1)) (call n) (ans n) hi hk (le_refl _) hL
      (hnt n (by omega)) (hdr n (by omega)) (hcalls n (by omega)) (hi'.config.trans hi.config.symm)

/-! ## The clauses -/

/-- Every event a call shows carries the clock before the call. -/
theorem events_time {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (s s' : Dns L S A C Q P X) (c : Call S B R) (a : Returned) :
    ∀ e ∈ eventsOf2 inst s c a s', ∀ t, e.time? = some t → t = s.now.val := by
  have hsp : ∀ e ∈ spendsOf s s', ∀ t, e.time? = some t → t = s.now.val := by
    intro e he t ht
    rw [(spends_nb (d := ⟨[], 0⟩) s s' 0#u64 e he).2.2.1] at ht; cases ht
  have hen : ∀ e ∈ endsOf s s', ∀ t, e.time? = some t → t = s.now.val := by
    intro e he t ht
    unfold endsOf at he
    obtain ⟨p, -, he⟩ := List.mem_filterMap.mp he
    split at he
    · cases he
    · cases he; cases ht
  intro e he t ht
  unfold eventsOf2 at he
  split at he
  · rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · unfold beginsOf at he
        split at he
        · rcases List.mem_cons.mp he with he | he
          · subst he; cases ht
          · split at he
            · cases he
            · simp at he; subst he; cases ht
        · cases he
      · exact hsp e he t ht
    · exact hen e he t ht
  · simp at he; subst he; simp [LEv.time?] at ht; omega
  · cases he
  · rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · split at he
        · simp at he; subst he; simp [LEv.time?] at ht; omega
        · cases he
      · exact hsp e he t ht
    · exact hen e he t ht
  · rcases List.mem_append.mp he with he | he
    · exact hsp e he t ht
    · exact hen e he t ht

theorem pairwise_of_all {α : Type} {R : α → α → Prop} :
    ∀ (l : List α), (∀ a ∈ l, ∀ b ∈ l, R a b) → l.Pairwise R := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons x l ih =>
    intro h
    exact List.Pairwise.cons (fun b hb => h x List.mem_cons_self b (List.mem_cons_of_mem _ hb))
      (ih (fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)))

/-- The events of one call keep time order: they all carry one clock. -/
theorem events_pairwise {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (s s' : Dns L S A C Q P X) (c : Call S B R) (a : Returned) :
    (eventsOf2 inst s c a s').Pairwise
      (fun a b => ∀ ta tb, a.time? = some ta → b.time? = some tb → ta ≤ tb) := by
  apply pairwise_of_all
  intro x hx y hy ta tb hta htb
  rw [events_time inst s s' c a x hx ta hta, events_time inst s s' c a y hy tb htb]

/-- A live row keeps `RowOk`. -/
theorem live_rowOk {L S A C Q P X : Usize} {cfg : Config P X} {d : List (U16 × U16)}
    {s : Dns L S A C Q P X} (hi : Inv cfg d s) (hsl : SlotsOk s.lookups) (p : Pending S A)
    (hp : p ∈ live s.lookups) : RowOk cfg p := by
  unfold live at hp
  rw [List.mem_filterMap] at hp
  obtain ⟨o, ho, hrow⟩ := hp
  have hoL : o.val < L.val := hsl.2.2 o (List.mem_of_mem_take ho)
  have := hi.rows o.val hoL
  rw [List.getElem?_eq_getElem (by rw [s.lookups.rows.property]; exact hoL)] at hrow
  cases hrow
  exact this

/-- RFC 1035 4.2.1 and 7.2, RFC 1123 6.1.3.3 (5), the clock and the question
per handle, over every run: see the module comment. -/
theorem resolver_lookups_meet_rfc {B : Type} {L S A C Q P X R : Usize} (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (n : Nat) (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (hnt : ∀ i < n, ∀ at_ r msg, call i ≠ .take at_ r msg)
    (hdr : ∀ i < n, ((∃ e, call i = .step (.Tick e)) ∨ (∃ r msg, call i = .reply r msg)) →
      Drained (st i)) :
    (∀ k ≤ n, ∀ h d, BOk cfg.udp_minimum.val
      ((lifeOf (logOf inst st call ans k) h).filterMap (bevOf h d))) ∧
    (logOf inst st call ans n).Pairwise
      (fun a b => ∀ ta tb, a.time? = some ta → b.time? = some tb → ta ≤ tb) ∧
    (∀ k < n, ∀ h route id q opt, call k = .step .Drain →
      ans k = .stepped (some (.Query h route id q opt)) →
      ∃ req, lastBegin (logOf inst st call ans k) h = some req ∧ q = req.question) ∧
    (∀ k ≤ n, ∀ h d, sendCount ((lifeOf (logOf inst st call ans k) h).filterMap (bevOf h d)) ≤
      cfg.retry_limit.val) ∧
    (∀ k ≤ n, ∀ h, (lifeOf (logOf inst st call ans k) h).countP (LEv.queryOf h) ≤
      cfg.work_limit.val) := by
  have hK : ∀ k ≤ n, K cfg.udp_minimum.val (logOf inst st call ans k) (st k) := fun k hk =>
    prefix_K inst cfg s0 hnew st call ans hst k (fun i hi => hcalls i (by omega))
      (fun i hi => hnt i (by omega)) (fun i hi => hdr i (by omega))
  refine ⟨fun k hk h d => ?_, ?_, fun k hk h route id q opt hc ha => ?_, fun k hk h d => ?_,
    fun k hk h => ?_⟩
  rotate_left 3
  swap
  · -- RFC 1035 7.1, RFC 1123 6.1.3.3 (1): the queries the driver took, per lookup
    obtain ⟨hi2, xs, hxs⟩ := hK k hk
    have hinv := run_inv inst cfg s0 hnew st call ans hst k (fun i hi => hcalls i (by omega))
    rw [← hinv.config]
    by_cases hl : ∃ p ∈ live (st k).lookups, p.request.handle = h
    · obtain ⟨p, hp, hph⟩ := hl
      have := hi2.worked xs hxs p hp
      rw [hph] at this
      unfold workOf at this
      have := countP_query_le_works h (lifeOf (logOf inst st call ans k) h)
      omega
    · have := hi2.workCap xs hxs h (fun p hp he => hl ⟨p, hp, he⟩)
      unfold workOf at this
      have := countP_query_le_works h (lifeOf (logOf inst st call ans k) h)
      omega
  · -- RFC 1035 7.1: the queries the driver took, per lookup and server
    obtain ⟨hi2, xs, hxs⟩ := hK k hk
    have hinv := run_inv inst cfg s0 hnew st call ans hst k (fun i hi => hcalls i (by omega))
    rw [← hinv.config]
    by_cases hl : ∃ p ∈ live (st k).lookups, p.request.handle = h
    · obtain ⟨p, hp, hph⟩ := hl
      have := hi2.live_capped xs hxs p hp d
      rw [hph] at this
      unfold recordOfServer at this
      exact Nat.le_trans (sendCount_le_append _ _) this
    · have := hi2.capped xs hxs h d (fun p hp he => hl ⟨p, hp, he⟩)
      unfold recordOfServer at this
      exact Nat.le_trans (sendCount_le_append _ _) this
  · obtain ⟨hi2, xs, hxs⟩ := hK k hk
    have := hi2.backoff xs hxs h d
    unfold recordOfServer at this
    exact BOk.prefix this
  · -- the clock never goes back
    have : ∀ k ≤ n, (logOf inst st call ans k).Pairwise
        (fun a b => ∀ ta tb, a.time? = some ta → b.time? = some tb → ta ≤ tb) := by
      intro k
      induction k with
      | zero => intro _; simp [logOf]
      | succ k ih =>
        intro hk
        rw [logOf_succ, List.pairwise_append]
        refine ⟨ih (by omega), events_pairwise inst _ _ _ _, fun a ha b hb ta tb hta htb => ?_⟩
        have h1 := (hK k (by omega)).1.clock a ha ta hta
        have h2 := events_time inst _ _ _ _ b hb tb htb
        omega
    exact this n (le_refl _)
  · -- the question of a drained query
    obtain ⟨hi2, -⟩ := hK k (by omega)
    have hinv := run_inv inst cfg s0 hnew st call ans hst k (fun i hi => hcalls i (by omega))
    have hcall := hcalls k hk
    rw [hc, ha] at hcall
    have hd : Dns.step (st k) .Drain = ok (some (.Query h route id q opt), st (k + 1)) := hcall
    obtain ⟨xs, hxs⟩ := (hK k (by omega)).2
    unfold Dns.step at hd
    ok_simp hd
    obtain ⟨o, q', hpop, hd⟩ := hd
    obtain ⟨q'', hpop', -⟩ := QueueProofs.pop_spec _ xs hxs
    rw [hpop, ok_eq_ok, Prod.mk.injEq] at hpop'
    obtain ⟨rfl, -⟩ := hpop'
    cases xs with
    | nil => simp at hd
    | cons x rest =>
      simp only [List.head?_cons] at hd
      obtain ⟨o1, ho1, hd⟩ := DnsResolverInv.bind_eq_ok.mp hd
      rw [ok_eq_ok, Prod.mk.injEq] at hd
      obtain ⟨hd, -⟩ := hd
      simp only [Option.some.injEq] at hd
      subst hd
      have hx : x = .Query h route id q opt := by
        cases x <;> (unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; cases ho1; try rfl)
      subst hx
      obtain ⟨p, hp, hph, hpq, -⟩ := hi2.queries _ hxs h route id q opt List.mem_cons_self
      refine ⟨p.request, by rw [← hph]; exact (hi2.begun p hp).1, ?_⟩
      have hrow := live_rowOk hinv hi2.slots p hp
      rw [hpq]
      unfold questionOf
      rw [hrow.1]

#print axioms resolver_lookups_meet_rfc

end DnsResolverLog
