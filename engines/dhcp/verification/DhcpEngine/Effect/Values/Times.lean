import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.Address

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineValues

/-! ## 6. Lease timing computation (`Client.times`) -/

private theorem ltT_shift (base : Nat) (a b : Option Nat) :
    Dhcp.ltT (a.map (base + ·)) (b.map (base + ·)) = Dhcp.ltT a b := by
  cases a <;> cases b <;> simp [Dhcp.ltT]

private theorem leaseTimesOk_shift (base : Nat) (t1 t2 exp : Option Nat) :
    Dhcp.LeaseTimesOk (t1.map (base + ·)) (t2.map (base + ·)) (exp.map (base + ·)) ↔
      Dhcp.LeaseTimesOk t1 t2 exp := by
  unfold Dhcp.LeaseTimesOk
  rw [ltT_shift, ltT_shift]
  cases t1 <;> cases t2 <;> cases exp <;> simp

/-- `times_ok` answers whether its three moments are in order the way
`Dhcp.LeaseTimesOk` states (RFC 2131 §4.4.5). -/
theorem times_ok_spec (a b c : Option U64) :
    ∃ r, times_ok a b c = ok r ∧
      (r = true ↔
        Dhcp.LeaseTimesOk (a.map UScalar.val) (b.map UScalar.val) (c.map UScalar.val)) := by
  unfold times_ok
  rw [lt_t_spec, bind_ok, lt_t_spec, bind_ok]
  cases a <;> cases b <;> cases c <;> simp [Dhcp.LeaseTimesOk, Dhcp.ltT]

/-- `lease_timers` against RFC 2131 §4.4.5 (`Dhcp.LeaseTimers`): the given T1
and T2 when they are in order; else each the given or the default, in order;
the lease's end for both only when even the defaults are out of order. -/
theorem lease_timers_spec (g1 g2 d1 d2 e : Option U64) :
    ∃ r1 r2, lease_timers g1 g2 d1 d2 e = ok (r1, r2) ∧
      (Dhcp.LeaseTimesOk (g1.map UScalar.val) (g2.map UScalar.val) (e.map UScalar.val) →
        r1 = g1 ∧ r2 = g2) ∧
      (r1 = g1 ∨ r1 = d1 ∨ r1 = e) ∧ (r2 = g2 ∨ r2 = d2 ∨ r2 = e) ∧
      (Dhcp.LeaseTimesOk (r1.map UScalar.val) (r2.map UScalar.val) (e.map UScalar.val) ∨
        (¬ Dhcp.LeaseTimesOk (d1.map UScalar.val) (d2.map UScalar.val) (e.map UScalar.val) ∧
          r1 = e ∧ r2 = e)) := by
  unfold lease_timers
  obtain ⟨b, hb, hbiff⟩ := times_ok_spec g1 g2 e
  rw [hb, bind_ok]
  cases b with
  | true =>
    simp only [↓reduceIte]
    exact ⟨g1, g2, rfl, fun _ => ⟨rfl, rfl⟩, Or.inl rfl, Or.inl rfl, Or.inl (hbiff.mp rfl)⟩
  | false =>
    have hno : ¬ Dhcp.LeaseTimesOk (g1.map UScalar.val) (g2.map UScalar.val)
        (e.map UScalar.val) := fun h => absurd (hbiff.mpr h) (by simp)
    simp only [Bool.false_eq_true, ↓reduceIte]
    have tail : ∀ t1 t2 : Option U64, (t1 = g1 ∨ t1 = d1) → (t2 = g2 ∨ t2 = d2) →
        ∃ r1 r2, (do
            let b3 ← times_ok t1 t2 e
            if b3 = true then ok (t1, t2)
            else do
              let b4 ← times_ok d1 d2 e
              if b4 = true then ok (d1, d2) else ok (e, e)) = ok (r1, r2) ∧
          (r1 = g1 ∨ r1 = d1 ∨ r1 = e) ∧ (r2 = g2 ∨ r2 = d2 ∨ r2 = e) ∧
          (Dhcp.LeaseTimesOk (r1.map UScalar.val) (r2.map UScalar.val) (e.map UScalar.val) ∨
            (¬ Dhcp.LeaseTimesOk (d1.map UScalar.val) (d2.map UScalar.val)
                (e.map UScalar.val) ∧ r1 = e ∧ r2 = e)) := by
      intro t1 t2 h1 h2
      obtain ⟨b3, hb3, hb3iff⟩ := times_ok_spec t1 t2 e
      obtain ⟨b4, hb4, hb4iff⟩ := times_ok_spec d1 d2 e
      rw [hb3, bind_ok]
      cases b3 with
      | true =>
        simp only [↓reduceIte]
        refine ⟨t1, t2, rfl, ?_, ?_, Or.inl (hb3iff.mp rfl)⟩
        · rcases h1 with h | h <;> simp [h]
        · rcases h2 with h | h <;> simp [h]
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hb4, bind_ok]
        cases b4 with
        | true =>
          simp only [↓reduceIte]
          exact ⟨d1, d2, rfl, Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), Or.inl (hb4iff.mp rfl)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨e, e, rfl, Or.inr (Or.inr rfl), Or.inr (Or.inr rfl),
            Or.inr ⟨fun h => absurd (hb4iff.mpr h) (by simp), rfl, rfl⟩⟩
    rw [lt_t_spec, bind_ok]
    cases h2 : Dhcp.ltT (g2.map UScalar.val) (e.map UScalar.val) with
    | true =>
      simp only [↓reduceIte, bind_ok]
      rw [lt_t_spec, bind_ok]
      cases h1 : Dhcp.ltT (g1.map UScalar.val) (g2.map UScalar.val) with
      | true =>
        simp only [↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail g1 g2 (Or.inl rfl) (Or.inl rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail d1 g2 (Or.inr rfl) (Or.inl rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
      rw [lt_t_spec, bind_ok]
      cases h1 : Dhcp.ltT (g1.map UScalar.val) (d2.map UScalar.val) with
      | true =>
        simp only [↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail g1 d2 (Or.inl rfl) (Or.inr rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        obtain ⟨r1, r2, hr, hm1, hm2, hc⟩ := tail d1 d2 (Or.inr rfl) (Or.inr rfl)
        exact ⟨r1, r2, hr, fun h => absurd h hno, hm1, hm2, hc⟩

/-- A timer `relative_timer` computes for `code` (58 or 59), moved to
`sentAt`, is the spec's `givenTimer` with its `defaultTimer`. -/
private theorem given_shift (sentAt : Nat) (ack : Dhcp.Message) (code : UInt8)
    (d : fictionet_engine_dhcp.Duration) (ren : Option fictionet_engine_dhcp.Duration)
    (num den : U64) (o : Option U64)
    (hov : o.map UScalar.val =
      match ren with
      | some (.Seconds n) => some (1000 * n.val)
      | some .Infinity => none
      | none => match d with
        | .Seconds n => some (1000 * n.val * num.val / den.val)
        | .Infinity => none)
    (hren : ren.map specDuration = ack.durationOpt code) :
    (o.map UScalar.val).map (sentAt + ·) =
      Dhcp.givenTimer sentAt ack code
        (Dhcp.defaultTimer sentAt num.val den.val (specDuration d)) := by
  unfold Dhcp.givenTimer
  rw [← hren, hov]
  cases ren with
  | none => cases d <;> simp [specDuration, Dhcp.defaultTimer]
  | some r => cases r <;> simp [specDuration]

/-- The default timer `relative_timer` computes, moved to `sentAt`. -/
private theorem default_shift (sentAt : Nat) (d : fictionet_engine_dhcp.Duration) (num den : U64)
    (o : Option U64)
    (hov : o.map UScalar.val =
      match (none : Option fictionet_engine_dhcp.Duration) with
      | some (.Seconds n) => some (1000 * n.val)
      | some .Infinity => none
      | none => match d with
        | .Seconds n => some (1000 * n.val * num.val / den.val)
        | .Infinity => none) :
    (o.map UScalar.val).map (sentAt + ·) =
      Dhcp.defaultTimer sentAt num.val den.val (specDuration d) := by
  rw [hov]; cases d <;> simp [specDuration, Dhcp.defaultTimer]

/-- The given timer of an option the ACK carries is its value, whatever the
fallback. -/
private theorem given_present (sentAt : Nat) (ack : Dhcp.Message) (code : UInt8)
    (f : Option Nat) (x : Dhcp.Duration) (hx : ack.durationOpt code = some x) :
    Dhcp.givenTimer sentAt ack code f = Dhcp.givenTimer sentAt ack code none := by
  unfold Dhcp.givenTimer; rw [hx]; cases x <;> rfl

/-- Every moment `relative_timer` computes for T1 (1/2) or T2 (7/8) is at most
1000 * 4294967295 milliseconds. -/
private theorem rel_timer_le (d : fictionet_engine_dhcp.Duration)
    (ren : Option fictionet_engine_dhcp.Duration) (num den : U64)
    (hnd : (num.val = 1 ∧ den.val = 2) ∨ (num.val = 7 ∧ den.val = 8)) (o : Option U64)
    (hov : o.map UScalar.val =
      match ren with
      | some (.Seconds n) => some (1000 * n.val)
      | some .Infinity => none
      | none => match d with
        | .Seconds n => some (1000 * n.val * num.val / den.val)
        | .Infinity => none) :
    ∀ t, o = some t → t.val ≤ 1000 * 4294967295 := by
  intro t ht
  subst ht
  cases ren with
  | none =>
    cases d with
    | Infinity => simp at hov
    | Seconds n =>
      have := u32_lt n
      simp only [Option.map_some, Option.some.injEq] at hov
      rcases hnd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hov <;> omega
  | some r =>
    cases r with
    | Infinity => simp at hov
    | Seconds n =>
      have := u32_lt n
      simp only [Option.map_some, Option.some.injEq] at hov
      omega

private theorem map_shift (base : Nat) (o : Option U64) :
    o.map (fun t => base + t.val) = (o.map UScalar.val).map (base + ·) := by
  cases o <;> rfl

/-- `Client.times` always terminates when `self.request_at ≤ 2^62` (`LIMIT`).
When it returns `some t`, `leaseOf yiaddr t` satisfies `Dhcp.LeaseFrom` (its T1
and T2 the server's when in order, else the defaults, RFC 2131 §4.4.5) and
`Dhcp.LeaseTimesShould 0`, and all timestamps stay below `self.request_at +
1000 * 4294967295`. When it returns `none`, the ACK lacks a lease time or a
server identifier, or its `yiaddr` is not usable. -/
theorem times_spec {B M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (yiaddr : U32) (facts : Facts) (ack : Dhcp.Message)
    (hreq : self.request_at.val ≤ 2 ^ 62)
    (hyi : UInt32.ofNat yiaddr.val = ack.yiaddr)
    (hfacts : FactsMatch facts ack) :
    ∃ r, Client.times asRef cloneB inst self yiaddr facts = ok r ∧
      match r with
      | some t =>
        Dhcp.LeaseFrom self.request_at.val ack (leaseOf yiaddr t) ∧
        Dhcp.LeaseTimesShould 0 self.request_at.val ack (leaseOf yiaddr t) ∧
        (∀ x, t.t1 = some x → x.val ≤ self.request_at.val + 1000 * 4294967295) ∧
        (∀ x, t.t2 = some x → x.val ≤ self.request_at.val + 1000 * 4294967295) ∧
        (∀ x, t.expires = some x → x.val ≤ self.request_at.val + 1000 * 4294967295)
      | none =>
        ¬ (ack.durationOpt 51 ≠ none ∧
          (∃ sid, ack.serverId = some sid ∧ Dhcp.hostAddress sid = true) ∧
          Dhcp.usableAddress ack.yiaddr (ack.addrOpt 1) = true) := by
  obtain ⟨hsid, hlt51, hren58, hreb59, hmask1⟩ := hfacts
  unfold Client.times
  cases hlt : facts.lease_time with
  | none =>
    rw [hlt] at hlt51
    exact ⟨none, rfl, fun ⟨h, _⟩ => h hlt51.symm⟩
  | some d =>
    rw [hlt] at hlt51
    cases hsr : facts.server_id with
    | none =>
      rw [hsr] at hsid
      exact ⟨none, rfl, fun ⟨_, ⟨sid, h, _⟩, _⟩ => by rw [← hsid] at h; cases h⟩
    | some s =>
      rw [hsr] at hsid
      dsimp only
      rw [host_address_spec s, bind_ok]
      cases hh : Dhcp.hostAddress (UInt32.ofNat s.val) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        refine ⟨none, rfl, fun ⟨_, ⟨sid, h, hs'⟩, _⟩ => ?_⟩
        rw [← hsid] at h
        simp only [Option.map_some, Option.some.injEq] at h
        rw [← h, hh] at hs'
        cases hs'
      | true =>
        simp only [↓reduceIte]
        rw [usable_spec yiaddr facts.mask, bind_ok, hyi, hmask1]
        cases hus : Dhcp.usableAddress ack.yiaddr (ack.addrOpt 1) with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨none, rfl, fun ⟨_, _, h⟩ => h⟩
        | true =>
          simp only [↓reduceIte]
          set req := self.request_at.val with hreqdef
          obtain ⟨rel_end, hrel_end, hrel_endv⟩ := deadline_spec 0#u64 d (by rw [U64.max_eq]; decide)
          obtain ⟨g1, hg1, hg1v⟩ := relative_timer_spec d facts.renewal 1#u64 2#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨g2, hg2, hg2v⟩ := relative_timer_spec d facts.rebinding 7#u64 8#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨d1, hd1, hd1v⟩ := relative_timer_spec d none 1#u64 2#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨d2, hd2, hd2v⟩ := relative_timer_spec d none 7#u64 8#u64
            (by decide) (by rw [U64.max_eq]; decide)
          obtain ⟨r1, r2, hlts, hA, hm1, hm2, hC⟩ := lease_timers_spec g1 g2 d1 d2 rel_end
          rw [hrel_end, bind_ok, hg1, bind_ok, hg2, bind_ok, hd1, bind_ok, hd2, bind_ok, hlts,
            bind_ok]
          change ∃ r, (do
              let o4 ← after self.request_at r1
              let o5 ← after self.request_at r2
              let o6 ← after self.request_at rel_end
              ok (some ({ server := s, t1 := o4, t2 := o5, expires := o6 } : Times))) = ok r ∧ _
          -- Every relative moment is at most 1000 * 4294967295.
          have hrel_end_le : ∀ t, rel_end = some t → t.val ≤ 1000 * 4294967295 := by
            intro t ht
            rw [ht] at hrel_endv
            cases d with
            | Infinity => simp [specDuration] at hrel_endv
            | Seconds n =>
              have := u32_lt n
              simp only [specDuration, Option.map_some, Option.some.injEq] at hrel_endv
              have h0 : (0#u64).val = 0 := rfl
              omega
          have hg1_le := rel_timer_le d facts.renewal 1#u64 2#u64 (Or.inl ⟨rfl, rfl⟩) g1 hg1v
          have hg2_le := rel_timer_le d facts.rebinding 7#u64 8#u64 (Or.inr ⟨rfl, rfl⟩) g2 hg2v
          have hd1_le := rel_timer_le d none 1#u64 2#u64 (Or.inl ⟨rfl, rfl⟩) d1 hd1v
          have hd2_le := rel_timer_le d none 7#u64 8#u64 (Or.inr ⟨rfl, rfl⟩) d2 hd2v
          have hr1_le : ∀ t, r1 = some t → t.val ≤ 1000 * 4294967295 := by
            rcases hm1 with h | h | h <;> rw [h]
            · exact hg1_le
            · exact hd1_le
            · exact hrel_end_le
          have hr2_le : ∀ t, r2 = some t → t.val ≤ 1000 * 4294967295 := by
            rcases hm2 with h | h | h <;> rw [h]
            · exact hg2_le
            · exact hd2_le
            · exact hrel_end_le
          have fits : ∀ (o : Option U64), (∀ t, o = some t → t.val ≤ 1000 * 4294967295) →
              ∀ t, o = some t → self.request_at.val + t.val ≤ U64.max := by
            intro o ho t ht
            have := ho t ht
            rw [U64.max_eq]; omega
          obtain ⟨t1, ht1, ht1v⟩ := after_spec self.request_at r1 (fits r1 hr1_le)
          obtain ⟨t2, ht2, ht2v⟩ := after_spec self.request_at r2 (fits r2 hr2_le)
          obtain ⟨te, hte, htev⟩ := after_spec self.request_at rel_end (fits rel_end hrel_end_le)
          rw [ht1, bind_ok, ht2, bind_ok, hte, bind_ok]
          rw [map_shift] at ht1v ht2v htev
          -- The spec's moments.
          have hG1 := given_shift req ack 58 d facts.renewal 1#u64 2#u64 g1 hg1v hren58
          have hG2 := given_shift req ack 59 d facts.rebinding 7#u64 8#u64 g2 hg2v hreb59
          have hD1 := default_shift req d 1#u64 2#u64 d1 hd1v
          have hD2 := default_shift req d 7#u64 8#u64 d2 hd2v
          have e1 : (1#u64).val = 1 := rfl
          have e2 : (2#u64).val = 2 := rfl
          have e7 : (7#u64).val = 7 := rfl
          have e8 : (8#u64).val = 8 := rfl
          rw [e1, e2] at hG1 hD1
          rw [e7, e8] at hG2 hD2
          have hE : (rel_end.map UScalar.val).map (req + ·) =
              match specDuration d with
              | .seconds n => some (req + 1000 * n)
              | .infinity => none := by
            rw [hrel_endv]; cases d <;> simp [specDuration]
          refine ⟨some { server := s, t1 := t1, t2 := t2, expires := te }, rfl, ?_, ?_, ?_, ?_, ?_⟩
          · -- LeaseFrom
            refine ⟨hyi, hsid.symm, hus, ?_, ⟨specDuration d, hlt51.symm, ?_, ?_, ?_⟩, ?_⟩
            · simp only [leaseOf]
              rw [← hlt51, Option.map_some, htev, hE]
              cases d <;> rfl
            · intro hok
              simp only [leaseOf] at hok ⊢
              rw [htev, ← hG1, ← hG2, leaseTimesOk_shift] at hok
              obtain ⟨hr1, hr2⟩ := hA hok
              refine ⟨fun x hx => ?_, fun x hx => ?_⟩
              · rw [ht1v, hr1, hG1, given_present req ack 58 _ x hx]
              · rw [ht2v, hr2, hG2, given_present req ack 59 _ x hx]
            · intro hinf
              have hdinf : d = .Infinity := by cases d <;> simp_all [specDuration]
              subst hdinf
              have hd1n : d1 = none := by
                cases d1 with
                | none => rfl
                | some v => simp at hd1v
              have hd2n : d2 = none := by
                cases d2 with
                | none => rfl
                | some v => simp at hd2v
              have hen : rel_end = none := by
                cases rel_end with
                | none => rfl
                | some v => simp [specDuration] at hrel_endv
              refine ⟨fun h58 => ?_, fun h59 => ?_⟩
              · have hrn : facts.renewal = none := by
                  cases h : facts.renewal with
                  | none => rfl
                  | some r => rw [h] at hren58; rw [h58] at hren58; cases hren58
                have hg1n : g1 = none := by
                  rw [hrn] at hg1v
                  cases g1 with
                  | none => rfl
                  | some v => simp at hg1v
                have hr1n : r1 = none := by
                  rcases hm1 with h | h | h <;> rw [h] <;> assumption
                simp only [leaseOf]
                rw [ht1v, hr1n]; rfl
              · have hrn : facts.rebinding = none := by
                  cases h : facts.rebinding with
                  | none => rfl
                  | some r => rw [h] at hreb59; rw [h59] at hreb59; cases hreb59
                have hg2n : g2 = none := by
                  rw [hrn] at hg2v
                  cases g2 with
                  | none => rfl
                  | some v => simp at hg2v
                have hr2n : r2 = none := by
                  rcases hm2 with h | h | h <;> rw [h] <;> assumption
                simp only [leaseOf]
                rw [ht2v, hr2n]; rfl
            · simp only [leaseOf]
              rw [ht1v, ht2v, htev, ← hD1, ← hD2, leaseTimesOk_shift, leaseTimesOk_shift]
              rcases hC with hok | ⟨hno, he1, he2⟩
              · exact Or.inl hok
              · exact Or.inr ⟨hno, by rw [he1], by rw [he2]⟩
            · simpa [leaseOf] using hh
          · -- LeaseTimesShould 0
            unfold Dhcp.LeaseTimesShould
            rw [← hlt51]
            cases d with
            | Infinity => trivial
            | Seconds n =>
              simp only [Option.map_some, specDuration]
              intro hok
              have hokr : Dhcp.LeaseTimesOk (g1.map UScalar.val) (g2.map UScalar.val)
                  (rel_end.map UScalar.val) := by
                rw [← leaseTimesOk_shift req, hG1, hG2, hE]
                exact hok
              obtain ⟨hr1, hr2⟩ := hA hokr
              simp only [leaseOf]
              rw [ht1v, ht2v, hr1, hr2]
              have hG1' := hG1
              have hG2' := hG2
              simp only [Option.map_map] at hG1' hG2' ⊢
              rw [hG1', hG2']
              have hok' := hok
              unfold Dhcp.givenTimer at hok' ⊢
              rw [← hren58, ← hreb59] at hok' ⊢
              constructor
              · cases hr : facts.renewal with
                | none =>
                  refine ⟨req + 1000 * n.val * 1 / 2, ?_, ?_, ?_⟩ <;>
                    simp [Dhcp.defaultTimer, specDuration]
                | some r =>
                  cases r with
                  | Infinity =>
                    rw [hr] at hok'
                    simp [specDuration, Dhcp.LeaseTimesOk, Dhcp.ltT] at hok'
                  | Seconds x =>
                    refine ⟨req + 1000 * x.val, ?_, ?_, ?_⟩ <;> simp [specDuration]
              · cases hr : facts.rebinding with
                | none =>
                  refine ⟨req + 1000 * n.val * 7 / 8, ?_, ?_, ?_⟩ <;>
                    simp [Dhcp.defaultTimer, specDuration]
                | some r =>
                  cases r with
                  | Infinity =>
                    rw [hr] at hok'
                    simp [specDuration, Dhcp.LeaseTimesOk, Dhcp.ltT] at hok'
                  | Seconds x =>
                    refine ⟨req + 1000 * x.val, ?_, ?_, ?_⟩ <;> simp [specDuration]
          · intro x hx
            have hm : t1.map UScalar.val = some x.val := by simp only at hx; rw [hx]; rfl
            rw [ht1v] at hm
            cases hr : r1 with
            | none => rw [hr] at hm; cases hm
            | some y =>
              rw [hr] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              have := hr1_le y hr; omega
          · intro x hx
            have hm : t2.map UScalar.val = some x.val := by simp only at hx; rw [hx]; rfl
            rw [ht2v] at hm
            cases hr : r2 with
            | none => rw [hr] at hm; cases hm
            | some y =>
              rw [hr] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              have := hr2_le y hr; omega
          · intro x hx
            have hm : te.map UScalar.val = some x.val := by simp only at hx; rw [hx]; rfl
            rw [htev] at hm
            cases hr : rel_end with
            | none => rw [hr] at hm; cases hm
            | some y =>
              rw [hr] at hm
              simp only [Option.map_some, Option.some.injEq] at hm
              have := hrel_end_le y hr; omega

/-- Completeness companion to `times_spec`: when `Client.times` returns `none`, no
`Dhcp.Lease` satisfies `Dhcp.LeaseFrom`: the ACK lacks a lease time or a server
identifier, or its `yiaddr` is not usable. -/
theorem times_none_no_lease {B M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (yiaddr : U32) (facts : Facts) (ack : Dhcp.Message)
    (hreq : self.request_at.val ≤ 2 ^ 62)
    (hyi : UInt32.ofNat yiaddr.val = ack.yiaddr)
    (hfacts : FactsMatch facts ack)
    (hnone : Client.times asRef cloneB inst self yiaddr facts = ok none) :
    ¬ ∃ l, Dhcp.LeaseFrom self.request_at.val ack l := by
  obtain ⟨r, hr, hspec⟩ := times_spec asRef cloneB inst self yiaddr facts ack hreq hyi hfacts
  rw [hnone, Result.ok.injEq] at hr
  subst hr
  rintro ⟨l, hl⟩
  obtain ⟨-, hsid, hus, hexp, -, hhost⟩ := hl
  apply hspec
  refine ⟨fun h => ?_, ⟨l.server, hsid, hhost⟩, hus⟩
  rw [h] at hexp
  exact hexp

/-! ## 7. Lease timer fuzzing (`Client.fuzz`) -/

private theorem draw_spec {E : Type _} (entInst : Entropy E) (entropy : E)
    (index upper : U64) (hbounded : ∃ x, entInst.bounded entropy index upper = ok x) :
    ∃ r, draw entInst entropy index upper = ok r ∧ r.val ≤ upper.val := by
  unfold draw
  obtain ⟨x, hx⟩ := hbounded
  rw [hx, bind_ok]
  by_cases hgt : x > upper
  · exact ⟨upper, by simp [hgt], Nat.le_refl _⟩
  · have hle : x.val ≤ upper.val := by
      change ¬ (upper.val < x.val) at hgt; omega
    exact ⟨x, by simp [hgt], hle⟩

/-- `Client.fuzz` always terminates when `Entropy.bounded` succeeds and `times` obeys
`Dhcp.LeaseTimesOk`. It preserves `server`, `expires`, `Dhcp.LeaseTimesOk`, and any
explicitly supplied T1/T2 timers, while shifting default T1/T2 forward by at most
`min (t2 - t1) (expires - t2) / 4`. -/
theorem fuzz_spec {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (entInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (facts : Facts) (times : Times)
    (hbounded : ∀ u, ∃ x, entInst.bounded entropy self.entropy_index u = ok x)
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val)) :
    ∃ fuzzed, Client.fuzz asRef cloneB inst entInst self entropy facts times = ok fuzzed ∧
      fuzzed.server = times.server ∧
      fuzzed.expires = times.expires ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      (facts.renewal ≠ none → fuzzed.t1 = times.t1) ∧
      (facts.rebinding ≠ none → fuzzed.t2 = times.t2) ∧
      (∀ a b c, times.t1 = some a → times.t2 = some b → times.expires = some c →
        let radius := min (b.val - a.val) (c.val - b.val) / 4
        ∃ a' b', fuzzed.t1 = some a' ∧ fuzzed.t2 = some b' ∧
          a.val ≤ a'.val ∧ a'.val ≤ a.val + radius ∧
          b.val ≤ b'.val ∧ b'.val ≤ b.val + radius) := by
  unfold Client.fuzz
  cases ht1 : times.t1 with
  | none =>
    refine ⟨times, rfl, rfl, rfl, hok, fun _ => ht1, fun _ => rfl,
      fun _ _ _ h => by cases h⟩
  | some a =>
    cases ht2 : times.t2 with
    | none =>
      refine ⟨times, rfl, rfl, rfl, hok, fun _ => ht1, fun _ => ht2,
        fun _ _ _ _ h => by cases h⟩
    | some b =>
      cases hexp : times.expires with
      | none =>
        refine ⟨times, rfl, rfl, hexp, hok, fun _ => ht1, fun _ => ht2,
          fun _ _ _ _ _ h => by cases h⟩
      | some c =>
        have habc : a.val < b.val ∧ b.val < c.val := by
          rw [ht1, ht2, hexp] at hok
          unfold Dhcp.LeaseTimesOk at hok
          rcases hok with ⟨h12, h23⟩ | ⟨hnone, _, _⟩
          · simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq] at h12 h23
            exact ⟨h12, h23⟩
          · simp at hnone
        obtain ⟨hab, hbc⟩ := habc
        have hba : b >= a := by change a.val ≤ b.val; omega
        have hcb : c >= b := by change b.val ≤ c.val; omega
        simp only [hba, hcb, ↓reduceIte]
        obtain ⟨first, hfirst, hfirstv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := b) (y := a) (by scalar_tac))
        obtain ⟨second, hsecond, hsecondv⟩ := Library.ok_of_spec
          (U64.sub_spec (x := c) (y := b) (by scalar_tac))
        rw [hfirst, bind_ok, hsecond, bind_ok]
        have hfirstv' : first.val = b.val - a.val := by omega
        have hsecondv' : second.val = c.val - b.val := by omega
        set smaller : U64 := if first <= second then first else second
        have hsmaller_bind :
            (if first <= second then ok first else ok second) = ok smaller := by
          by_cases h : first <= second <;> simp [smaller, h]
        have hsmallerv : smaller.val = min (b.val - a.val) (c.val - b.val) := by
          by_cases h : first <= second
          · have hle : first.val ≤ second.val := h
            simp only [smaller, h, ↓reduceIte]; omega
          · have hgt : second.val < first.val := by
              change ¬ (first.val ≤ second.val) at h; omega
            simp only [smaller, h, ↓reduceIte]; omega
        rw [hsmaller_bind, bind_ok]
        obtain ⟨radius, hradius, hradiusv⟩ := Library.ok_of_spec
          (U64.div_spec (x := smaller) (y := 4#u64) (by scalar_tac))
        have hradiusv' : radius.val = min (b.val - a.val) (c.val - b.val) / 4 := by
          simpa [hsmallerv] using hradiusv
        rw [hradius, bind_ok]
        have hfuzz_ex :
            ∃ f : U64,
              (if radius = 0#u64 then ok 0#u64
               else do let i ← radius - 1#u64; draw entInst entropy self.entropy_index i) = ok f ∧
              f.val ≤ radius.val ∧
              f.val < min (b.val - a.val) (c.val - b.val) := by
          by_cases hr0 : radius = 0#u64
          · refine ⟨0#u64, by simp [hr0], by simp, ?_⟩
            have h0v : (0#u64).val = 0 := rfl
            omega
          · have hrpos : 0 < radius.val := by
              have : radius.val ≠ 0 := fun h => hr0 ((u64_eq_iff _ _).mpr h)
              omega
            obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
              (U64.sub_spec (x := radius) (y := 1#u64) (by scalar_tac))
            have hiv' : i.val = radius.val - 1 := by simpa using hiv.1
            obtain ⟨f, hf, hfv⟩ := draw_spec entInst entropy self.entropy_index i (hbounded i)
            refine ⟨f, by simp [hr0, hi, hf], by omega, by omega⟩
        obtain ⟨f, hf, hfle, hflt⟩ := hfuzz_ex
        rw [hf, bind_ok]
        have hcmax : c.val ≤ U64.max := by have := u64_lt c; rw [U64.max_eq]; omega
        have ha_add : a.val + f.val ≤ U64.max := by omega
        have hb_add : b.val + f.val ≤ U64.max := by omega
        have hstep : ∀ (a' : U64) (ren : Option fictionet_engine_dhcp.Duration),
            (ren ≠ none → a' = a) →
            a.val ≤ a'.val → a'.val ≤ a.val + f.val →
            ∃ (fuzzed : Times),
              (match facts.rebinding with
               | none => do
                 let new_t2 ← b + f
                 ok ({ server := times.server, t1 := some a', t2 := some new_t2, expires := some c } : Times)
               | some _ => ok ({ server := times.server, t1 := some a', t2 := some b, expires := some c } : Times)) = ok fuzzed ∧
              fuzzed.server = times.server ∧
              fuzzed.expires = some c ∧
              Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
                (fuzzed.expires.map UScalar.val) ∧
              (ren ≠ none → fuzzed.t1 = some a) ∧
              (facts.rebinding ≠ none → fuzzed.t2 = some b) ∧
              (∀ (a0 b0 c0 : U64), some a = some a0 → some b = some b0 → some c = some c0 →
                let radius := min (b0.val - a0.val) (c0.val - b0.val) / 4
                ∃ (a'' b'' : U64), fuzzed.t1 = some a'' ∧ fuzzed.t2 = some b'' ∧
                  a0.val ≤ a''.val ∧ a''.val ≤ a0.val + radius ∧
                  b0.val ≤ b''.val ∧ b''.val ≤ b0.val + radius) := by
          intro a' ren ha'some ha'lo ha'hi
          cases hreb : facts.rebinding with
          | none =>
            obtain ⟨b', hb', hb'v⟩ := Library.ok_of_spec
              (U64.add_spec (x := b) (y := f) (by scalar_tac))
            rw [hb', bind_ok]
            refine ⟨{ server := times.server, t1 := some a', t2 := some b', expires := some c },
              rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · left
              simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
              omega
            · intro hne; rw [ha'some hne]
            · intro hne; exact absurd rfl hne
            · intro a0 b0 c0 ha0 hb0 hc0
              rw [Option.some.injEq] at ha0 hb0 hc0
              subst ha0 hb0 hc0
              exact ⟨a', b', rfl, rfl, ha'lo, by omega, by omega, by omega⟩
          | some _ =>
            refine ⟨{ server := times.server, t1 := some a', t2 := some b, expires := some c },
              rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩
            · left
              simp only [Option.map_some, Dhcp.ltT, decide_eq_true_eq]
              omega
            · intro hne; rw [ha'some hne]
            · intro _; rfl
            · intro a0 b0 c0 ha0 hb0 hc0
              rw [Option.some.injEq] at ha0 hb0 hc0
              subst ha0 hb0 hc0
              exact ⟨a', b, rfl, rfl, ha'lo, by omega, Nat.le_refl _, by omega⟩
        cases hren : facts.renewal with
        | none =>
          obtain ⟨a', ha', ha'v⟩ := Library.ok_of_spec
            (U64.add_spec (x := a) (y := f) (by scalar_tac))
          dsimp only
          rw [ha', bind_ok]
          exact hstep a' none (fun h => absurd rfl h) (by omega) (by omega)
        | some v =>
          dsimp only
          rw [bind_ok]
          exact hstep a (some v) (fun _ => rfl) (Nat.le_refl _) (by omega)

/-- End-to-end lease preservation for `Client.fuzz`: given a `Times` produced for `ack`
that satisfies `Dhcp.LeaseFrom` and `Dhcp.LeaseTimesShould 0`, with its timers in order,
`Client.fuzz` preserves `Dhcp.LeaseFrom` and `Dhcp.LeaseTimesOk`, and achieves
`Dhcp.LeaseTimesShould` within `radius := min (t2 - t1) (expires - t2) / 4`. -/
theorem fuzz_lease_spec {B E M V D W S : Type _} {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8)) (cloneB : core.clone.Clone B) (inst : Memory M V D W S)
    (entInst : Entropy E) (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (yiaddr : U32) (facts : Facts) (times : Times) (sentAt : Nat) (ack : Dhcp.Message)
    (hbounded : ∀ u, ∃ x, entInst.bounded entropy self.entropy_index u = ok x)
    (hfacts : FactsMatch facts ack)
    (hfrom : Dhcp.LeaseFrom sentAt ack (leaseOf yiaddr times))
    (hok : Dhcp.LeaseTimesOk (times.t1.map UScalar.val) (times.t2.map UScalar.val)
      (times.expires.map UScalar.val))
    (hshould0 : Dhcp.LeaseTimesShould 0 sentAt ack (leaseOf yiaddr times)) :
    let radius := match times.t1, times.t2, times.expires with
      | some a, some b, some c => min (b.val - a.val) (c.val - b.val) / 4
      | _, _, _ => 0
    ∃ fuzzed, Client.fuzz asRef cloneB inst entInst self entropy facts times = ok fuzzed ∧
      Dhcp.LeaseFrom sentAt ack (leaseOf yiaddr fuzzed) ∧
      Dhcp.LeaseTimesOk (fuzzed.t1.map UScalar.val) (fuzzed.t2.map UScalar.val)
        (fuzzed.expires.map UScalar.val) ∧
      Dhcp.LeaseTimesShould radius sentAt ack (leaseOf yiaddr fuzzed) := by
  obtain ⟨_, _, hren58, hreb59, _⟩ := hfacts
  obtain ⟨haddr, hsid, hus, hexp, ⟨d, hd, hA, hB, -⟩, hhost⟩ := hfrom
  obtain ⟨fuzzed, hfz, hsrv, hfexp, hfok, hft1, hft2, hbounds⟩ :=
    fuzz_spec asRef cloneB inst entInst self entropy facts times hbounded hok
  have hsame_inf : times.expires = none → fuzzed = times := by
    intro hnil
    unfold Client.fuzz at hfz
    cases ht1 : times.t1 <;> cases ht2 : times.t2 <;>
      simp [ht1, ht2, hnil] at hfz <;> exact hfz.symm
  refine ⟨fuzzed, hfz, ?_, hfok, ?_⟩
  · -- LeaseFrom
    refine ⟨haddr, by simpa [leaseOf, hsrv] using hsid, hus, ?_, ⟨d, hd, ?_, ?_, Or.inl hfok⟩,
      by simpa [leaseOf, hsrv] using hhost⟩
    · simpa [leaseOf, hfexp] using hexp
    · intro hin
      have hin' : Dhcp.LeaseTimesOk
          (Dhcp.givenTimer sentAt ack 58 (Dhcp.defaultTimer sentAt 1 2 d))
          (Dhcp.givenTimer sentAt ack 59 (Dhcp.defaultTimer sentAt 7 8 d))
          (leaseOf yiaddr times).expiry := by
        simpa [leaseOf, hfexp] using hin
      obtain ⟨h1, h2⟩ := hA hin'
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · have hne : facts.renewal ≠ none := by
          intro h; rw [h] at hren58; rw [hx] at hren58; cases hren58
        simpa [leaseOf, hft1 hne] using h1 x hx
      · have hne : facts.rebinding ≠ none := by
          intro h; rw [h] at hreb59; rw [hx] at hreb59; cases hreb59
        simpa [leaseOf, hft2 hne] using h2 x hx
    · intro hinf
      subst hinf
      rw [hd] at hexp
      have hnil : times.expires = none := by
        simp only [leaseOf] at hexp; cases h : times.expires <;> simp_all
      rw [hsame_inf hnil]
      exact hB rfl
  · -- LeaseTimesShould
    unfold Dhcp.LeaseTimesShould at hshould0 ⊢
    rw [hd] at hshould0 hexp ⊢
    cases d with
    | infinity => trivial
    | seconds n =>
      intro hin
      obtain ⟨⟨x1, hx1, h1lo, h1hi⟩, ⟨x2, hx2, h2lo, h2hi⟩⟩ := hshould0 hin
      cases hta : times.t1 with
      | none => simp [leaseOf, hta] at hx1
      | some a =>
        cases htb : times.t2 with
        | none => simp [leaseOf, htb] at hx2
        | some b =>
          cases htc : times.expires with
          | none => simp [leaseOf, htc] at hexp
          | some c =>
            simp only [leaseOf, hta, Option.map_some, Option.some.injEq] at hx1
            simp only [leaseOf, htb, Option.map_some, Option.some.injEq] at hx2
            obtain ⟨a', b', ha', hb', hal, hah, hbl, hbh⟩ := hbounds a b c hta htb htc
            dsimp only
            refine ⟨⟨a'.val, by simp [leaseOf, ha'], by omega, by omega⟩,
              ⟨b'.val, by simp [leaseOf, hb'], by omega, by omega⟩⟩


end DhcpEngineValues
