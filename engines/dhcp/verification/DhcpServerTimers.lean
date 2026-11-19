import DhcpServerOffer
import DhcpClientTimes

/-! # The timers of a reply

For the translated `engines/dhcp/src/server/receive.rs`:

* `timers_ordered_spec`: `timers_ordered` is `serverTimers`' test, the
  configured renewal time before the rebinding time before the lease ends
  (`ltT` on `relativeTimer` and `deadline`);
* `server_timers_spec`: `server_timers` is `serverTimers` (RFC 2131
  section 4.4.5), for every lease, configured times and entropy word. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open TableProofs (ok_of_spec)
open DhcpClient (w32 dur limit lt_t_spec relative_timer_spec deadline_spec)

namespace DhcpServer

/-- `timers_ordered` is `serverTimers`' test of the configured times. -/
theorem timers_ordered_spec (d first second : Duration) :
    server.receive.timers_ordered d first second =
      ok (Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur d) (some (dur first)) 1 2)
            (DhcpEngineSpec.relativeTimer (dur d) (some (dur second)) 7 8) &&
          Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur d) (some (dur second)) 7 8)
            (DhcpEngineSpec.deadline 0 (dur d))) := by
  obtain ⟨a, ha, hav, -⟩ := relative_timer_spec d (some first) 1#u64 2#u64 (by simp) (by simp)
  obtain ⟨b, hb, hbv, -⟩ := relative_timer_spec d (some second) 7#u64 8#u64 (by simp) (by simp)
  obtain ⟨o, ho, hov, -⟩ := deadline_spec 0#u64 d (by simp [limit])
  simp only [Option.map_some] at hav hbv hov
  have h1 : (1#u64).val = 1 := rfl
  have h2 : (2#u64).val = 2 := rfl
  have h7 : (7#u64).val = 7 := rfl
  have h8 : (8#u64).val = 8 := rfl
  have h0 : (0#u64).val = 0 := rfl
  rw [h1, h2] at hav
  rw [h7, h8] at hbv
  rw [h0] at hov
  unfold server.receive.timers_ordered
  simp only [ha, hb, bind_ok, lt_t_spec]
  rw [hav, hbv]
  cases Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur d) (some (dur first)) 1 2)
      (DhcpEngineSpec.relativeTimer (dur d) (some (dur second)) 7 8)
  · simp
  · simp only [↓reduceIte, ho, bind_ok, Bool.true_and]
    rw [hov]

/-- `seven_eighths` is `7 * n / 8`. -/
theorem seven_eighths_spec (n : U32) :
    ∃ x, server.receive.seven_eighths n = ok x ∧ x.val = 7 * n.val / 8 := by
  have hv := core.convert.num.FromU64U32.from_val_eq n
  obtain ⟨i1, h1, h1v⟩ := ok_of_spec (U64.mul_spec (x := 7#u64)
    (y := core.convert.num.FromU64U32.from n) (by rw [hv]; scalar_tac))
  obtain ⟨i2, h2, h2v⟩ := ok_of_spec (U64.div_spec i1 (y := 8#u64) (by simp))
  have hi2 : i2.val = 7 * n.val / 8 := by rw [h2v, h1v, hv]; rfl
  refine ⟨UScalar.cast .U32 i2, ?_, ?_⟩
  · unfold server.receive.seven_eighths
    simp only [lift, bind_ok, h1, h2]
  · rw [UScalar.cast_val_eq, hi2]
    exact Nat.mod_eq_of_lt (by scalar_tac)

/-- `infinite_coherent` is `serverTimers`' test of an infinite lease's
timers, the one `leaseFrom` makes. -/
theorem infinite_coherent_spec (a b : Option U64) :
    server.receive.infinite_coherent a b =
      ok (((a.map (·.val)).isNone && (b.map (·.val)).isNone) ||
        (Dhcp.ltT (a.map (·.val)) (b.map (·.val)) && Dhcp.ltT (b.map (·.val)) none)) := by
  cases a with
  | none => cases b <;> rfl
  | some x =>
    cases b with
    | none => rfl
    | some y =>
      simp only [server.receive.infinite_coherent, Option.map_some, Dhcp.ltT, Option.isNone_some,
        Bool.false_and, Bool.false_or, Bool.and_true]
      rw [decide_eq_decide.mpr (UScalar.lt_equiv x y)]

/-- Every infinite lease `serverTimers` advertises carries timers
`leaseFrom` accepts (RFC 2131 section 4.4.5): none, both infinite, or T1
before a finite T2, whatever is configured. -/
theorem infinite_timers_coherent (t1 t2 : Option Dhcp.Duration) (w : UInt32) :
    let p := DhcpEngineSpec.serverTimers .infinity t1 t2 w
    let a := DhcpEngineSpec.relativeTimer .infinity p.1 1 2
    let b := DhcpEngineSpec.relativeTimer .infinity p.2 7 8
    ((a.isNone && b.isNone) || (Dhcp.ltT a b && Dhcp.ltT b none)) = true := by
  unfold DhcpEngineSpec.serverTimers
  dsimp only
  split
  · assumption
  · rfl

/-- `server_timers` is `serverTimers`. -/
theorem server_timers_spec (d : Duration) (t1 t2 : Option Duration) (word : U32) :
    ∃ r1 r2, server.receive.server_timers d t1 t2 word = ok (r1, r2) ∧
      (r1.map dur, r2.map dur) =
        DhcpEngineSpec.serverTimers (dur d) (t1.map dur) (t2.map dur) (w32 word) := by
  have hw : (w32 word).toNat = word.val := by
    simp only [w32]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  cases d with
  | Infinity =>
    obtain ⟨a, ha, hav, -⟩ := relative_timer_spec .Infinity t1 1#u64 2#u64 (by simp) (by simp)
    obtain ⟨b, hb, hbv, -⟩ := relative_timer_spec .Infinity t2 7#u64 8#u64 (by simp) (by simp)
    have hcall : server.receive.server_timers .Infinity t1 t2 word =
        server.receive.infinite_timers t1 t2 := rfl
    have hd : dur .Infinity = .infinity := rfl
    have h1 : (1#u64).val = 1 := rfl
    have h2 : (2#u64).val = 2 := rfl
    have h7 : (7#u64).val = 7 := rfl
    have h8 : (8#u64).val = 8 := rfl
    rw [hd, h1, h2] at hav
    rw [hd, h7, h8] at hbv
    rw [hcall]
    unfold server.receive.infinite_timers
    rw [ha, bind_ok, hb, bind_ok, infinite_coherent_spec, bind_ok, hav, hbv, hd]
    unfold DhcpEngineSpec.serverTimers
    dsimp only
    generalize ((DhcpEngineSpec.relativeTimer .infinity (t1.map dur) 1 2).isNone &&
        (DhcpEngineSpec.relativeTimer .infinity (t2.map dur) 7 8).isNone ||
      Dhcp.ltT (DhcpEngineSpec.relativeTimer .infinity (t1.map dur) 1 2)
          (DhcpEngineSpec.relativeTimer .infinity (t2.map dur) 7 8) &&
        Dhcp.ltT (DhcpEngineSpec.relativeTimer .infinity (t2.map dur) 7 8) none) = B
    cases B
    · exact ⟨none, none, rfl, rfl⟩
    · exact ⟨t1, t2, rfl, rfl⟩
  | Seconds n =>
    by_cases h3 : n.val < 3
    · have h3' : n < 3#u32 := (UScalar.lt_equiv _ _).mpr h3
      refine ⟨none, none, ?_, ?_⟩
      · unfold server.receive.server_timers
        simp only [h3', ↓reduceIte]
      · simp [DhcpEngineSpec.serverTimers, dur, h3]
    · have h3' : ¬ n < 3#u32 := fun h => h3 ((UScalar.lt_equiv _ _).mp h)
      -- The fuzz: the entropy word modulo a sixteenth of the lease.
      obtain ⟨f, hf, hfv⟩ : ∃ f : U32, (if n < 16#u32 then ok 0#u32 else do
            let i ← n / 16#u32
            word % i) = ok f ∧
          f.val = (if n.val < 16 then 0 else word.val % (n.val / 16)) := by
        by_cases h16 : n.val < 16
        · have h16' : n < 16#u32 := (UScalar.lt_equiv _ _).mpr h16
          exact ⟨0#u32, by simp only [h16', ↓reduceIte], by simp [h16]⟩
        · have h16' : ¬ n < 16#u32 := fun h => h16 ((UScalar.lt_equiv _ _).mp h)
          obtain ⟨q, hq, hqv⟩ := ok_of_spec (U32.div_spec n (y := 16#u32) (by simp))
          have hqv' : q.val = n.val / 16 := by rw [hqv]; rfl
          obtain ⟨r, hr, hrv⟩ := ok_of_spec (U32.rem_spec word (y := q)
            (by rw [hqv']; omega))
          refine ⟨r, by simp only [h16', ↓reduceIte, hq, bind_ok, hr], ?_⟩
          simp only [h16, ↓reduceIte, hrv, hqv']
      have hfb : f.val < n.val / 16 ∨ f.val = 0 := by
        rw [hfv]
        by_cases h16 : n.val < 16
        · simp [h16]
        · simp only [h16, ↓reduceIte]
          exact Or.inl (Nat.mod_lt _ (by omega))
      have hn := n.hBounds
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (U32.div_spec n (y := 2#u32) (by simp))
      have hiv' : i.val = n.val / 2 := by rw [hiv]; rfl
      obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U32.add_spec (x := i) (y := f)
        (by rw [hiv']; scalar_tac))
      obtain ⟨i2, hi2, hi2v⟩ := seven_eighths_spec n
      obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U32.add_spec (x := i2) (y := f)
        (by rw [hi2v]; scalar_tac))
      -- The two timers the reply offers before the order test.
      have hfirstv : dur (t1.getD (.Seconds i1)) = (t1.map dur).getD (.seconds i1.val) := by
        cases t1 <;> rfl
      have hsecondv : dur (t2.getD (.Seconds i3)) = (t2.map dur).getD (.seconds i3.val) := by
        cases t2 <;> rfl
      have hfuzz : (if n.val < 16 then 0 else (w32 word).toNat % max (n.val / 16) 1) = f.val := by
        rw [hfv, hw]
        by_cases h16 : n.val < 16
        · simp [h16]
        · simp only [h16, ↓reduceIte]
          rw [Nat.max_eq_left (by omega)]
      have e1 : n.val / 2 + f.val = i1.val := by rw [hi1v, hiv']
      have e2 : 7 * n.val / 8 + f.val = i3.val := by rw [hi3v, hi2v]
      have hcall : server.receive.server_timers (.Seconds n) t1 t2 word =
          (do
            let b ← server.receive.timers_ordered (.Seconds n) (t1.getD (.Seconds i1))
              (t2.getD (.Seconds i3))
            if b then ok (some (t1.getD (.Seconds i1)), some (t2.getD (.Seconds i3)))
            else ok (some (Duration.Seconds i1), some (Duration.Seconds i3))) := by
        unfold server.receive.server_timers
        simp only [h3', ↓reduceIte, hf, bind_ok, hi, hi1, hi2, hi3]
        cases t1 <;> cases t2 <;> simp only [bind_ok, Option.getD_none, Option.getD_some]
      have hspec : DhcpEngineSpec.serverTimers (dur (.Seconds n)) (t1.map dur) (t2.map dur)
          (w32 word) =
          if (Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur (.Seconds n))
                (some (dur (t1.getD (.Seconds i1)))) 1 2)
              (DhcpEngineSpec.relativeTimer (dur (.Seconds n))
                (some (dur (t2.getD (.Seconds i3)))) 7 8) &&
            Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur (.Seconds n))
                (some (dur (t2.getD (.Seconds i3)))) 7 8)
              (DhcpEngineSpec.deadline 0 (dur (.Seconds n)))) then
            (some (dur (t1.getD (.Seconds i1))), some (dur (t2.getD (.Seconds i3))))
          else (some (dur (.Seconds i1)), some (dur (.Seconds i3))) := by
        rw [hfirstv, hsecondv]
        have hd : dur (.Seconds n) = .seconds n.val := rfl
        have hd1 : dur (.Seconds i1) = .seconds i1.val := rfl
        have hd3 : dur (.Seconds i3) = .seconds i3.val := rfl
        rw [hd, hd1, hd3]
        unfold DhcpEngineSpec.serverTimers
        simp only [h3, ↓reduceIte, hfuzz, e1, e2]
      rw [hcall, timers_ordered_spec, bind_ok, hspec]
      generalize (Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur (.Seconds n))
                (some (dur (t1.getD (.Seconds i1)))) 1 2)
              (DhcpEngineSpec.relativeTimer (dur (.Seconds n))
                (some (dur (t2.getD (.Seconds i3)))) 7 8) &&
            Dhcp.ltT (DhcpEngineSpec.relativeTimer (dur (.Seconds n))
                (some (dur (t2.getD (.Seconds i3)))) 7 8)
              (DhcpEngineSpec.deadline 0 (dur (.Seconds n)))) = B
      cases B
      · exact ⟨_, _, rfl, rfl⟩
      · exact ⟨_, _, rfl, rfl⟩

end DhcpServer

#print axioms DhcpServer.timers_ordered_spec
#print axioms DhcpServer.seven_eighths_spec
#print axioms DhcpServer.infinite_coherent_spec
#print axioms DhcpServer.infinite_timers_coherent
#print axioms DhcpServer.server_timers_spec
