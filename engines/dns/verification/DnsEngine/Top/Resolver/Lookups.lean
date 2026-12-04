import DnsEngine.Top.Resolver.LogCall.Calls
import DnsEngine.Top.Resolver.Replies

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
  driver took (UDP and TCP) are at most `work_limit`;
* RFC 1035 7.1, RFC 1123 6.1.3.3 (1) and (2), RFC 6891 6.2.2, RFC 2181 9
  (`Dns.Lookup.SoftErrorAllowed`): every failure the driver takes is a request
  refused as invalid, or rests, over the run up to some point, on an allowed
  reason for the lookup its handle last began (`FailOk`): the client's
  deadline passed, the work limit was reached, every server cannot be reached,
  answered with an error RCODE or had the most queries allowed, a reply with
  TC came over TCP, or EDNS was required and a reply came with BADVERS or
  without OPT.
-/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Usize}

structure NewParts (cfg : Config P X) (s0 : Dns L S A C Q P X) : Prop where
  max_lookups_lt : L.val < 2 ^ 16
  output_empty : QueueProofs.Holds s0.output []
  count_zero : s0.lookups.count.val = 0
  slots_new : ∃ e, slots.Slots.new L (Pending.Insts.CoreMarkerCopy S A) e = ok s0.lookups
  udp_min_pos : 0 < cfg.udp_minimum.val
  tcp_wait_pos : 0 < cfg.tcp_wait.val
  conns_empty : connsOf s0 = []

theorem new_parts (cfg : Config P X) (s0 : Dns L S A C Q P X)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) :
    NewParts cfg s0 := by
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
  have hm0 : 0 < cfg.udp_minimum.val := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hmin
    have := hmin.1; scalar_tac
  by_cases hnh : (decide (cfg.no_history < 5000#u32) ||
      decide (cfg.no_history > 10000#u32)) = true
  · simp only [hnh, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hnh, Bool.false_eq_true, ↓reduceIte] at hnew
  by_cases hret : ((decide (cfg.retry_limit = 0#u32) || decide (cfg.tcp_wait = 0#u64)) ||
      decide (cfg.tcp_wait >= CLOCK_LIMIT)) = true
  · simp only [hret, ↓reduceIte] at hnew; exact absurd hnew hnone
  simp only [hret, Bool.false_eq_true, ↓reduceIte] at hnew
  have htw : 0 < cfg.tcp_wait.val := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hret
    have := hret.1.2
    have : cfg.tcp_wait.val ≠ 0 := fun h0 => this (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    omega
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
    obtain ⟨q, hq, p, _hr2⟩ := hnew; obtain ⟨hp, sl, hsl, _hr3⟩ := _hr2; obtain ⟨sl1, -, hnew⟩ := _hr3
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
    refine {
      max_lookups_lt := hL, output_empty := hh, count_zero := ?_,
      slots_new := ⟨p, hsl⟩, udp_min_pos := hm0, tcp_wait_pos := htw,
      conns_empty := by simp [connsOf] }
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
theorem new_K (cfg : Config P X) (s0 : Dns L S A C Q P X) (m : Nat)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) : K m [] s0 := by
  have _hnp := new_parts cfg s0 hnew
  have hL := _hnp.max_lookups_lt; have hq := _hnp.output_empty; have hc := _hnp.count_zero; have hcn := _hnp.conns_empty
  obtain ⟨e, hsl⟩ := _hnp.slots_new
  obtain ⟨hok, -⟩ := slots_new_ok _ e _ (by
    have : L.val < 2 ^ 16 := hL
    exact this) hsl
  have hlive : live s0.lookups = [] := by
    have := live_length _ hok; rw [hc] at this; exact List.eq_nil_of_length_eq_zero this
  have hnil : ∀ xs, QueueProofs.Holds s0.output xs → xs = [] :=
    fun xs hxs => QueueProofs.holds_unique _ _ _ hxs hq
  have hno : ∀ p, p ∉ live s0.lookups := fun p hp => by rw [hlive] at hp; cases hp
  have hkeys : (connsOf s0).Pairwise (fun a b => a.key ≠ b.key) := by
    rw [hcn]; exact List.Pairwise.nil
  have hfl : ∀ xs, QueueProofs.Holds s0.output xs → ∀ hh why, Queued.Failed hh why ∈ xs →
      FailReason s0.config ([] : List (LEv S)) hh why s0.now.val := by
    intro xs hxs hh why hm; rw [hnil xs hxs] at hm; cases hm
  refine ⟨Inv2.ofFields (fun f => ?_), _, hq⟩
  cases f with
  | slots => exact hok
  | handles => dsimp only [Inv2Fld.holds]; rw [hlive]; exact List.Pairwise.nil
  | begun => intro p hp; rw [hlive] at hp; cases hp
  | servers => intro p hp; rw [hlive] at hp; cases hp
  | queries => intro xs hxs _ _ _ _ _ hm; rw [hnil xs hxs] at hm; cases hm
  | clock => intro e he; cases he
  | backoff =>
    intro xs hxs h d
    rw [hnil xs hxs]
    intro k t hk; simp [recordOfServer, lifeOf] at hk
  | armed => intro xs hxs p hp; rw [hlive] at hp; cases hp
  | counted => intro xs hxs p hp; rw [hlive] at hp; cases hp
  | strays => intro xs hxs p hp; rw [hlive] at hp; cases hp
  | sendsCap => intro p hp; rw [hlive] at hp; cases hp
  | capped =>
    intro xs hxs h d _
    rw [hnil xs hxs]
    simp [recordOfServer, lifeOf]
  | worked => intro xs hxs p hp; rw [hlive] at hp; cases hp
  | workCap =>
    intro xs hxs h _
    rw [hnil xs hxs]
    simp [workOf, lifeOf]
  | rowsGood => exact fun p hp => absurd hp (hno p)
  | countedGe => exact fun xs hxs p hp => absurd hp (hno p)
  | optOk => exact fun xs hxs p hp => absurd hp (hno p)
  | fails => exact hfl
  | keysOk => exact hkeys
  | tcpGe => exact fun xs hxs p hp => absurd hp (hno p)

/-- What the first `n` calls showed of the lookups, in order. -/
noncomputable def logOf (inst : message.Octets B)
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned) (n : Nat) :
    List (LEv S) :=
  (List.range n).flatMap fun i => eventsOf2 inst (st i) (call i) (ans i) (st (i + 1))

theorem logOf_succ (inst : message.Octets B)
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned) (n : Nat) :
    logOf inst st call ans (n + 1) =
      logOf inst st call ans n ++ eventsOf2 inst (st n) (call n) (ans n) (st (n + 1)) := by
  simp [logOf, List.range_succ, List.flatMap_append]

/-! ## Work accounted, and lookups that ended -/

/-- RFC 1035 7.1: every live lookup's work, as the run shows it, with its
queries still queued and the work it has left, reaches the work limit. -/
def WFq (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  ∀ xs, QueueProofs.Holds s.output xs → ∀ p ∈ live s.lookups,
    s.config.work_limit.val ≤ workOf tr xs p.request.handle + p.remaining.val

/-- A handle no live lookup has was never begun, or its last lookup ended. -/
def Fresh (tr : List (LEv S)) (s : Dns L S A C Q P X) : Prop :=
  ∀ h, (∀ p ∈ live s.lookups, p.request.handle ≠ h) → lastBegin tr h = none ∨ endedIn tr h = true

theorem WFq.wf {tr : List (LEv S)} {s : Dns L S A C Q P X} (h : WFq tr s)
    (hd : Drained s) (hq : QHolds s) : WF tr s := by
  intro p hp
  obtain ⟨xs, hxs⟩ := hq
  have := h xs hxs p hp
  have hn : xs = [] := by
    have := hxs.1; unfold Drained at hd; rw [hd] at this
    exact List.eq_nil_of_length_eq_zero this.symm
  subst hn
  unfold workOf at this
  simpa using this

theorem endedIn_append_nb (tr ev : List (LEv S)) (h : U64)
    (hev : ∀ e ∈ ev, e.begins h = false) (he : endedIn tr h = true) : endedIn (tr ++ ev) h = true := by
  unfold endedIn at he ⊢
  rw [lifeOf_append_nb _ _ _ hev, List.any_append, he, Bool.true_or]

theorem endedIn_append_nb' (tr ev : List (LEv S)) (h : U64)
    (hev : ∀ e ∈ ev, e.begins h = false) (he : endedIn (tr ++ ev) h = false) : endedIn tr h = false := by
  cases hc : endedIn tr h
  · rfl
  · rw [endedIn_append_nb tr ev h hev hc] at he; cases he

theorem spendsOf_nb (s s' : Dns L S A C Q P X) (hh : U64) :
    ∀ e ∈ spendsOf s s' ++ endsOf s s', e.begins hh = false := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact (spends_nb (d := ⟨[], 0⟩) s s' hh e he).1
  · unfold endsOf at he
    obtain ⟨p, -, he⟩ := List.mem_filterMap.mp he
    split at he
    · cases he
    · cases he; rfl

/-- What a call that is not a drain keeps of the work and the ended lookups,
from what its first events (`pre`) do. -/
theorem wf_generic {m : Nat} {tr : List (LEv S)}
    (s s' : Dns L S A C Q P X) (pre : List (LEv S)) (h : K m tr s) (h' : K m (tr ++ (pre ++ spendsOf s s' ++
      endsOf s s')) s') (hw : WFq tr s) (hcfg : s'.config = s.config)
    (hpb : ∀ e ∈ pre, ∀ p ∈ live s.lookups, e.begins p.request.handle = false)
    (hfp : ∀ hh, (∀ p ∈ live s'.lookups, p.request.handle ≠ hh) → (∀ p ∈ live s.lookups,
      p.request.handle ≠ hh) → lastBegin (tr ++ pre) hh = none ∨ endedIn (tr ++ pre) hh = true)
    (hlv : ∀ p' ∈ live s'.lookups, (∃ p ∈ live s.lookups, p.request.handle = p'.request.handle) ∨
      p'.remaining.val = s.config.work_limit.val) :
    WFq (tr ++ (pre ++ spendsOf s s' ++ endsOf s s')) s' ∧
    Fresh (tr ++ (pre ++ spendsOf s s' ++ endsOf s s')) s' := by
  have hnb : ∀ p ∈ live s.lookups, ∀ e ∈ pre ++ spendsOf s s' ++ endsOf s s', e.begins p.request.handle = false := by
    intro p hp e he
    rw [List.append_assoc] at he
    rcases List.mem_append.mp he with he | he
    · exact hpb e he p hp
    · exact spendsOf_nb s s' _ e he
  refine ⟨fun ys hys p' hp' => ?_, fun hh hno => ?_⟩
  · rcases hlv p' hp' with ⟨p, hp, hph⟩ | hrem
    · obtain ⟨xs, hxs⟩ := h.2
      have h0 := hw xs hxs p hp
      have hsp := spends_works s s' p'.request.handle _ h'.1.handles
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨⟨p', hp', rfl⟩, ⟨p, hp, hph⟩⟩)] at hsp
      have hws : wst s p'.request.handle = xs.countP (qIs p'.request.handle) + p.remaining.val := by
        unfold wst; rw [qOf_eq hxs, ← hph, remOf_eq s h.1.handles p hp]
      have hws' : wst s' p'.request.handle = ys.countP (qIs p'.request.handle) + p'.remaining.val := by
        unfold wst; rw [qOf_eq hys, remOf_eq s' h'.1.handles p' hp']
      have hlife : lifeOf (tr ++ (pre ++ spendsOf s s' ++ endsOf s s')) p'.request.handle =
          lifeOf tr p'.request.handle ++ (pre ++ spendsOf s s' ++ endsOf s s') := by
        rw [← hph]; exact lifeOf_append_nb _ _ _ (hnb p hp)
      have hge : (spendsOf s s').countP (LEv.worksFor p'.request.handle) ≤
          (pre ++ spendsOf s s' ++ endsOf s s').countP (LEv.worksFor p'.request.handle) := by
        rw [List.countP_append, List.countP_append]; omega
      rw [hph] at h0
      unfold workOf at h0 ⊢
      have hsp' : (spendsOf s s').countP (LEv.worksFor p'.request.handle) =
          wst s p'.request.handle - wst s' p'.request.handle := hsp
      rw [hlife, List.countP_append, hcfg]
      omega
    · rw [hcfg]; omega
  · by_cases hl : ∃ p ∈ live s.lookups, p.request.handle = hh
    · obtain ⟨p, hp, rfl⟩ := hl
      right
      have hend : LEv.ended p.request.handle ∈ endsOf s s' := by
        unfold endsOf
        refine List.mem_filterMap.mpr ⟨p, hp, ?_⟩
        rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p', hp', he⟩ => hno p' hp' he))]
      unfold endedIn
      rw [lifeOf_append_nb _ _ _ (hnb p hp), List.any_append, Bool.or_eq_true]
      right
      exact List.any_eq_true.mpr ⟨_, List.mem_append_right _ hend, by simp [LEv.endsFor]⟩
    · have hn : ∀ p ∈ live s.lookups, p.request.handle ≠ hh := fun p hp he => hl ⟨p, hp, he⟩
      have hrest : ∀ e ∈ spendsOf s s' ++ endsOf s s', e.begins hh = false := spendsOf_nb s s' hh
      rw [List.append_assoc, ← List.append_assoc tr]
      rcases hfp hh hno hn with h1 | h1
      · left; rw [lastBegin_append_nb _ _ _ hrest]; exact h1
      · right; exact endedIn_append_nb _ _ _ hrest h1

/-- No begin in the first events: every live lookup after the call was live
before it. -/
theorem live_of_nobegin {m : Nat} {tr : List (LEv S)}
    (s s' : Dns L S A C Q P X) (pre : List (LEv S)) (hf : Fresh tr s)
    (h' : K m (tr ++ (pre ++ spendsOf s s' ++ endsOf s s')) s')
    (hpre : ∀ e ∈ pre, ∀ hh, e.begins hh = false) :
    ∀ p' ∈ live s'.lookups, (∃ p ∈ live s.lookups, p.request.handle = p'.request.handle) ∨
      p'.remaining.val = s.config.work_limit.val := by
  intro p' hp'
  by_contra hno
  rw [not_or] at hno
  have hn : ∀ p ∈ live s.lookups, p.request.handle ≠ p'.request.handle :=
    fun p hp he => hno.1 ⟨p, hp, he⟩
  have hev : ∀ e ∈ pre ++ spendsOf s s' ++ endsOf s s', e.begins p'.request.handle = false := by
    intro e he
    rw [List.append_assoc] at he
    rcases List.mem_append.mp he with he | he
    · exact hpre e he _
    · exact spendsOf_nb s s' _ e he
  obtain ⟨hb, he⟩ := h'.1.begun p' hp'
  rw [lastBegin_append_nb _ _ _ hev] at hb
  have he' := endedIn_append_nb' _ _ _ hev he
  rcases hf _ hn with h1 | h1
  · rw [h1] at hb; cases hb
  · rw [h1] at he'; cases he'

theorem emit_works (hh : U64) (x : Queued) (o : Output) (h : Queued.emit x = ok o)
    (t : U64) (pe : Option Dns.Endpoint) : LEv.worksFor hh (LEv.out t o pe : LEv S) = qIs hh x := by
  cases x with
  | Query h' r id q opt =>
    unfold Queued.emit at h; rw [ok_eq_ok] at h; subst h
    simp [LEv.worksFor, LEv.queryOf, LEv.isSpend, qIs]
  | Connect l r => unfold Queued.emit at h; rw [ok_eq_ok] at h; subst h; rfl
  | Close k => unfold Queued.emit at h; rw [ok_eq_ok] at h; subst h; rfl
  | Failed hf w => unfold Queued.emit at h; rw [ok_eq_ok] at h; subst h; rfl

/-- RFC 1035 7.1: every call the stack makes keeps every live lookup's work
accounted, and every lookup that is not live begun never or ended. -/
theorem call_WF (inst : message.Octets B) {m : Nat}
    {tr : List (LEv S)} (s s' : Dns L S A C Q P X) (c : Call S B R) (a : Returned) (h : K m tr s)
    (hS : S.val ≤ 64) (hw : WFq tr s) (hf : Fresh tr s)
    (hk : K m (tr ++ eventsOf2 inst s c a s') s') (hnt : ∀ at_ r msg, c ≠ .take at_ r msg)
    (hc : Called inst s c a s') (hcfg : s'.config = s.config) :
    WFq (tr ++ eventsOf2 inst s c a s') s' ∧ Fresh (tr ++ eventsOf2 inst s c a s') s' := by
  -- calls whose first events begin nothing
  have hnone : ∀ pre : List (LEv S), eventsOf2 inst s c a s' = pre ++ spendsOf s s' ++ endsOf s s' →
      (∀ e ∈ pre, ∀ hh, e.begins hh = false) →
      WFq (tr ++ eventsOf2 inst s c a s') s' ∧ Fresh (tr ++ eventsOf2 inst s c a s') s' := by
    intro pre hev hpre
    rw [hev] at hk ⊢
    refine wf_generic s s' pre h hk hw hcfg (fun e he p _ => hpre e he _) (fun hh hno hn => ?_)
      (live_of_nobegin s s' pre hf hk hpre)
    have hb : ∀ e ∈ pre, e.begins hh = false := fun e he => hpre e he hh
    rcases hf hh hn with h1 | h1
    · left; rw [lastBegin_append_nb _ _ _ hb]; exact h1
    · right; exact endedIn_append_nb _ _ _ hb h1
  cases c with
  | take at_ r msg => exact absurd rfl (hnt at_ r msg)
  | reply route msg =>
    cases a with
    | stepped _ => cases hc
    | taken _ => cases hc
    | replied at_ t =>
      refine hnone (match (live s.lookups)[at_.val]? with
        | some p => [.reply p.request.handle s.now (srcOf s route) (factsOf inst route msg)]
        | none => []) rfl (fun e he hh => ?_)
      split at he
      · simp at he; subst he; rfl
      · cases he
  | step input =>
    cases a with
    | taken _ => cases hc
    | replied _ _ => cases hc
    | stepped out =>
      have hst : Dns.step s input = ok (out, s') := hc
      cases input with
      | Lookup req =>
        have hev : eventsOf2 inst s (.step (.Lookup req) : Call S B R) (.stepped out) s' =
            beginsOf s req s' ++ spendsOf s s' ++ endsOf s s' := rfl
        rw [hev] at hk ⊢
        unfold Dns.step at hst
        obtain ⟨-, hlv⟩ := lookup_live s req out s' h hS hst
        refine wf_generic s s' _ h hk hw hcfg (fun e he p hp => ?_) (fun hh hno hn => ?_) hlv
        · unfold beginsOf at he
          split at he
          · rename_i hcnd
            rcases List.mem_cons.mp he with rfl | he
            · simp only [LEv.begins, decide_eq_false_iff_not]
              intro hr; exact hcnd.1 ⟨p, hp, hr.symm⟩
            · split at he
              · cases he
              · simp at he; subst he; rfl
          · cases he
        · unfold beginsOf
          split
          · rename_i hcnd
            by_cases hreq : req.handle = hh
            · subst hreq
              right
              rw [ite_eq_right_of_eq_false _ _ (eq_false (fun ⟨p', hp', he⟩ => hno p' hp' he))]
              unfold endedIn
              rw [show tr ++ [LEv.begin req, LEv.ended req.handle] = tr ++ [.begin req] ++ [.ended req.handle]
                by simp, lifeOf_snoc, lifeOf_snoc]
              simp [LEv.begins, LEv.endsFor]
            · have hb : ∀ e ∈ (LEv.begin req :: (if ∃ p' ∈ live s'.lookups, p'.request.handle = req.handle
                  then [] else [LEv.ended req.handle]) : List (LEv S)), e.begins hh = false := by
                intro e he
                rcases List.mem_cons.mp he with rfl | he
                · simp [LEv.begins, hreq]
                · split at he
                  · cases he
                  · simp at he; subst he; rfl
              rcases hf hh hn with h1 | h1
              · left; rw [lastBegin_append_nb _ _ _ hb]; exact h1
              · right; exact endedIn_append_nb _ _ _ hb h1
          · rw [List.append_nil]; exact hf hh hn
      | Drain =>
        unfold Dns.step at hst
        ok_simp hst
        obtain ⟨o, q, hpop, hd⟩ := hst
        obtain ⟨xs, hxs⟩ := h.2
        obtain ⟨q', hpop', hh'⟩ := QueueProofs.pop_spec s.output xs hxs
        rw [hpop, ok_eq_ok, Prod.mk.injEq] at hpop'
        obtain ⟨rfl, rfl⟩ := hpop'
        cases xs with
        | nil =>
          simp only [List.head?_nil] at hd
          rw [ok_eq_ok, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          simp only [eventsOf2, List.append_nil]
          refine ⟨fun ys hys p hp => ?_, hf⟩
          rw [QueueProofs.holds_unique _ _ _ hys hh']
          have := hw [] hxs p hp
          exact this
        | cons x rest =>
          simp only [List.head?_cons, List.tail_cons] at hd hh'
          obtain ⟨o1, ho1, hd⟩ := DnsResolverInv.bind_eq_ok.mp hd
          rw [ok_eq_ok, Prod.mk.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          simp only [eventsOf2]
          have hb : ∀ hh, ∀ e ∈ ([LEv.out s.now o1 (peerOf s o1)] : List (LEv S)), e.begins hh = false := by
            intro hh e he; simp at he; subst he; rfl
          refine ⟨fun ys hys p hp => ?_, fun hh hno => ?_⟩
          · rw [QueueProofs.holds_unique _ _ _ hys hh']
            have := hw _ hxs p hp
            unfold workOf at this ⊢
            rw [lifeOf_append_nb _ _ _ (hb _), List.countP_append, List.countP_singleton,
              emit_works _ x o1 ho1]
            rw [List.countP_cons] at this
            by_cases hq : qIs p.request.handle x = true
            · simp only [hq, ↓reduceIte] at this ⊢; omega
            · simp only [hq, Bool.false_eq_true, ↓reduceIte] at this ⊢; omega
          · rcases hf hh hno with h1 | h1
            · left; rw [lastBegin_append_nb _ _ _ (hb hh)]; exact h1
            · right; exact endedIn_append_nb _ _ _ (hb hh) h1
      | _ =>
        refine hnone [] (by simp [eventsOf2]) (fun e he => by cases he)

/-- `K`, the work accounted and the ended lookups hold of every state of a run
the stack drives with a draining driver. -/
theorem prefix_K (inst : message.Octets B)
    (cfg : Config P X) (s0 : Dns L S A C Q P X) (hnew : Dns.new L S A C Q cfg = ok (some s0))
    (st : Nat → Dns L S A C Q P X) (call : Nat → Call S B R) (ans : Nat → Returned)
    (hst : st 0 = s0) (n : Nat) (hcalls : ∀ i < n, Called inst (st i) (call i) (ans i) (st (i + 1)))
    (hnt : ∀ i < n, ∀ at_ r msg, call i ≠ .take at_ r msg)
    (hdr : ∀ i < n, ((∃ e, call i = .step (.Tick e)) ∨ (∃ r msg, call i = .reply r msg)) →
      Drained (st i)) :
    K cfg.udp_minimum.val (logOf inst st call ans n) (st n) ∧
      WFq (logOf inst st call ans n) (st n) ∧ Fresh (logOf inst st call ans n) (st n) := by
  have _hnp := new_parts cfg s0 hnew
  have hL := _hnp.max_lookups_lt; have hc0 := _hnp.count_zero; have hm0 := _hnp.udp_min_pos; have htw := _hnp.tcp_wait_pos
  induction n with
  | zero =>
    refine ⟨by simpa [logOf, hst] using new_K cfg s0 cfg.udp_minimum.val hnew, ?_, ?_⟩
    · intro xs hxs p hp
      rw [hst] at hp
      have hlive : live s0.lookups = [] := by
        have := live_length _ (new_K cfg s0 cfg.udp_minimum.val hnew).1.slots
        rw [hc0] at this; exact List.eq_nil_of_length_eq_zero this
      rw [hlive] at hp; cases hp
    · intro hh _; left; simp [logOf, lastBegin]
  | succ n ih =>
    obtain ⟨hk, hw, hf⟩ := ih (fun i hi => hcalls i (by omega)) (fun i hi => hnt i (by omega))
      (fun i hi => hdr i (by omega))
    have hi := run_inv inst cfg s0 hnew st call ans hst n (fun i hi => hcalls i (by omega))
    have hi' := run_inv inst cfg s0 hnew st call ans hst (n + 1) (fun i hi => hcalls i (by omega))
    rw [logOf_succ]
    have hcfg := hi'.config.trans hi.config.symm
    have hk' := call_K inst (st n) (st (n + 1)) (call n) (ans n) hi hk (le_refl _) hm0 htw hL
      (hnt n (by omega)) (hdr n (by omega))
      (fun he => hw.wf (hdr n (by omega) (Or.inl he)) hk.2) (hcalls n (by omega)) hcfg
    obtain ⟨hw', hf'⟩ := call_WF inst (st n) (st (n + 1)) (call n) (ans n) hk hi.dims.1 hw hf hk'
      (hnt n (by omega)) (hcalls n (by omega)) hcfg
    exact ⟨hk', hw', hf'⟩

/-! ## The clauses -/

/-- Every event a call shows carries the clock before the call. -/
theorem events_time (inst : message.Octets B)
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
theorem events_pairwise (inst : message.Octets B)
    (s s' : Dns L S A C Q P X) (c : Call S B R) (a : Returned) :
    (eventsOf2 inst s c a s').Pairwise
      (fun a b => ∀ ta tb, a.time? = some ta → b.time? = some tb → ta ≤ tb) := by
  apply pairwise_of_all
  intro x hx y hy ta tb hta htb
  rw [events_time inst s s' c a x hx ta hta, events_time inst s s' c a y hy tb htb]

/-- A live row keeps `RowOk`. -/
theorem live_rowOk {cfg : Config P X} {d : List (U16 × U16)}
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

/-- RFC 1035 4.2.1, 7.1 and 7.2, RFC 1123 6.1.3.3 (1), (2) and (5), RFC 6891
6.2.2, RFC 2181 9, the clock and the question per handle, over every run: see
the module comment. -/
theorem resolver_lookups_meet_rfc (inst : message.Octets B)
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
      cfg.work_limit.val) ∧
    (∀ k < n, ∀ h why, call k = .step .Drain → ans k = .stepped (some (.Failed h why)) →
      why = .BadRequest ∨ ∃ pre, pre <+: logOf inst st call ans k ∧ ∃ req, lastBegin pre h = some req ∧
        FailOk cfg req (lifeOf pre h) why (st k).now.val) := by
  have hK : ∀ k ≤ n, K cfg.udp_minimum.val (logOf inst st call ans k) (st k) := fun k hk =>
    (prefix_K inst cfg s0 hnew st call ans hst k (fun i hi => hcalls i (by omega))
      (fun i hi => hnt i (by omega)) (fun i hi => hdr i (by omega))).1
  refine ⟨fun k hk h d => ?_, ?_, fun k hk h route id q opt hc ha => ?_, ⟨fun k hk h d => ?_, fun k hk h => ?_, fun k hk h why hc ha => ?_⟩⟩
  rotate_left 5
  · -- RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 6891 6.2.2, RFC 2181 9: a failure the
    -- driver takes rests on an allowed reason
    obtain ⟨hi2, -⟩ := hK k (by omega)
    have hinv := run_inv inst cfg s0 hnew st call ans hst k (fun i hi => hcalls i (by omega))
    have hcall := hcalls k hk
    rw [hc, ha] at hcall
    have hd : Dns.step (st k) .Drain = ok (some (.Failed h why), st (k + 1)) := hcall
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
      have hx : x = .Failed h why := by
        cases x <;> (unfold Queued.emit at ho1; rw [ok_eq_ok] at ho1; cases ho1; try rfl)
      subst hx
      have := hi2.fails _ hxs h why List.mem_cons_self
      rw [hinv.config] at this
      exact this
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
      obtain ⟨p, hp, hph, _hr1⟩ := hi2.queries _ hxs h route id q opt List.mem_cons_self
      obtain ⟨hpq, -⟩ := _hr1
      refine ⟨p.request, by rw [← hph]; exact (hi2.begun p hp).1, ?_⟩
      have hrow := live_rowOk hinv hi2.slots p hp
      rw [hpq]
      unfold questionOf
      rw [hrow.1]

#print axioms resolver_lookups_meet_rfc

end DnsResolverLog
