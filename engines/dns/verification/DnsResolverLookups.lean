import DnsResolverLogCall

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
  handle before it).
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

end DnsResolverLog
