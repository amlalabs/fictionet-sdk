import DhcpEngine.Effect.Send.Defs

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

namespace DhcpEngineSend

variable {B E M V D W S : Type _}

/-! ## Retransmission backoff (`retry_center`, `draw`, `Client.schedule_retry`) -/

private theorem pow2_ge_16_of_ge_4 {k : Nat} (hk : 4 ≤ k) : 16 ≤ 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.pow_add]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- `retry_center` returns `min (4000 * 2 ^ attempt.val) 64000` milliseconds
(RFC 2131 §4.1: 4 s, 8 s, 16 s, 32 s, 64 s cap). -/
theorem retry_center_spec (attempt : U64) :
    ∃ c, retry_center attempt = ok c ∧
      c.val = min (4000 * 2 ^ attempt.val) 64000 ∧
      4000 ≤ c.val ∧ c.val ≤ 64000 := by
  unfold retry_center
  by_cases h0 : attempt = 0#u64
  · subst h0
    exact ⟨4000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
  · by_cases h1 : attempt = 1#u64
    · subst h1
      exact ⟨8000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
    · by_cases h2 : attempt = 2#u64
      · subst h2
        exact ⟨16000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
      · by_cases h3 : attempt = 3#u64
        · subst h3
          exact ⟨32000#u64, rfl, by decide, ⟨by decide, by decide⟩⟩
        · have hv0 : attempt.val ≠ 0 := fun h => h0 (UScalar.eq_of_val_eq h)
          have hv1 : attempt.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
          have hv2 : attempt.val ≠ 2 := fun h => h2 (UScalar.eq_of_val_eq h)
          have hv3 : attempt.val ≠ 3 := fun h => h3 (UScalar.eq_of_val_eq h)
          have hge4 : 4 ≤ attempt.val := by omega
          have hpow : 16 ≤ 2 ^ attempt.val := pow2_ge_16_of_ge_4 hge4
          have hmin : min (4000 * 2 ^ attempt.val) 64000 = 64000 := Nat.min_eq_right (by omega)
          refine ⟨64000#u64, ?_, by simpa using hmin.symm, ⟨by decide, by decide⟩⟩
          split <;> first | rfl | contradiction

/-- `draw` clamps the entropy draw to `[0, upper]`. -/
theorem draw_spec {E : Type _} (EntropyInst : Entropy E) (entropy : E)
    (index upper x : U64)
    (hbound : EntropyInst.bounded entropy index upper = ok x) :
    ∃ j, draw EntropyInst entropy index upper = ok j ∧
      j.val = min x.val upper.val ∧ j.val ≤ upper.val := by
  unfold draw
  rw [hbound, bind_ok]
  by_cases hgt : x > upper
  · have hgt_nat : upper.val < x.val := by simpa [gt_iff_lt, UScalar.lt_equiv] using hgt
    refine ⟨upper, by simp [hgt], ?_, Nat.le_refl _⟩
    omega
  · have hle_nat : x.val ≤ upper.val := by
      simp only [gt_iff_lt, UScalar.lt_equiv] at hgt
      omega
    refine ⟨x, by simp [hgt], ?_, hle_nat⟩
    omega

private theorem u64_add_ok (a b : U64) (h : a.val + b.val ≤ U64.max) :
    ∃ c : U64, a + b = ok c ∧ c.val = a.val + b.val :=
  ok_of_spec (U64.add_spec (x := a) (y := b) h)

private theorem u64_sub_ok (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, a - b = ok c ∧ c.val = a.val - b.val := by
  obtain ⟨c, hc, hval, -⟩ := ok_of_spec (U64.sub_spec (x := a) (y := b) h)
  exact ⟨c, hc, hval⟩

private theorem u64_div_ok (a b : U64) (hb : b.val ≠ 0) :
    ∃ c : U64, a / b = ok c ∧ c.val = a.val / b.val :=
  ok_of_spec (U64.div_spec (x := a) (y := b) hb)

/-- Result of `Client.schedule_retry` obeying RFC 2131 §4.1 `Dhcp.BackoffShould`. -/
structure ScheduleRetryBackoffResult {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (cl : Client B M V D W S OFFERS OUT) (entropy : E) where
  client' : Client B M V D W S OFFERS OUT
  next_at : U64
  result : Client.schedule_retry coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
    cl entropy = ok client'
  next_at_eq : client'.next_at = some next_at
  entropy_index_eq : client'.entropy_index.val = cl.entropy_index.val + 1
  now_eq : client'.now = cl.now
  backoff_should : Dhcp.BackoffShould (if cl.tries.val = 0 then 0 else cl.tries.val - 1)
    (next_at.val - cl.now.val)

/-- `Client.schedule_retry` sets `next_at` to a timestamp obeying RFC 2131 §4.1
`Dhcp.BackoffShould` (4 s doubled up to 64 s, randomized by ±1 s). -/
theorem schedule_retry_backoff
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 2000#u64 = ok x) :
    Nonempty (ScheduleRetryBackoffResult coreconvertAsRefBSliceU8Inst corecloneCloneInst inst
      EntropyInst self entropy) := by
  obtain ⟨x, hx⟩ := hdraw
  have h1 : (1#u64).val = 1 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h2000 : (2000#u64).val = 2000 := rfl
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  obtain ⟨attempt, hatt_eq, hatt_val⟩ :
      ∃ attempt : U64,
        (if self.tries = 0#u64 then ok 0#u64 else self.tries - 1#u64) = ok attempt ∧
        attempt.val = if self.tries.val = 0 then 0 else self.tries.val - 1 := by
    by_cases hz : self.tries = 0#u64
    · rw [hz]
      exact ⟨0#u64, by simp, rfl⟩
    · have hne : self.tries.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      obtain ⟨a, ha_eq, ha_val⟩ := u64_sub_ok self.tries 1#u64 (by omega)
      refine ⟨a, by simp [hz, ha_eq], ?_⟩
      simp [hne, ha_val, h1]
  obtain ⟨jitter, hj_eq, -, hj_le⟩ := draw_spec EntropyInst entropy self.entropy_index 2000#u64 x hx
  obtain ⟨center, hc_eq, hc_val, ⟨hc_lo, hc_hi⟩⟩ := retry_center_spec attempt
  obtain ⟨i1, hi1_eq, hi1_val⟩ := u64_add_ok self.now center (by omega)
  obtain ⟨i2, hi2_eq, hi2_val⟩ := u64_sub_ok i1 1000#u64 (by omega)
  obtain ⟨i3, hi3_eq, hi3_val⟩ := u64_add_ok i2 jitter (by omega)
  obtain ⟨i4, hi4_eq, hi4_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  refine ⟨{ client' := { self with next_at := some i3, entropy_index := i4 }
            next_at := i3
            result := ?_
            next_at_eq := rfl
            entropy_index_eq := by rw [hi4_val, h1]
            now_eq := rfl
            backoff_should := ?_ }⟩
  · unfold Client.schedule_retry
    rw [hatt_eq, bind_ok, hj_eq, bind_ok, hc_eq, bind_ok, hi1_eq, bind_ok,
      hi2_eq, bind_ok, hi3_eq, bind_ok, hi4_eq, bind_ok]
  · unfold Dhcp.BackoffShould
    rw [← hatt_val, ← hc_val]
    have hj2000 : jitter.val ≤ 2000 := by omega
    omega

/-- Exact delay computed by `Client.schedule_retry`: `min (4000 * 2^attempt) 64000 - 1000 + min x 2000`. -/
theorem schedule_retry_exact
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (x : U64)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hdraw : EntropyInst.bounded entropy self.entropy_index 2000#u64 = ok x) :
    ∃ self' t,
      Client.schedule_retry coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy = ok self' ∧
      self'.next_at = some t ∧
      t.val - self.now.val =
        min (4000 * 2 ^ (if self.tries.val = 0 then 0 else self.tries.val - 1)) 64000 - 1000 +
          min x.val 2000 := by
  have h1 : (1#u64).val = 1 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h2000 : (2000#u64).val = 2000 := rfl
  have hmax : U64.max = 18446744073709551615 := U64.max_eq
  obtain ⟨attempt, hatt_eq, hatt_val⟩ :
      ∃ attempt : U64,
        (if self.tries = 0#u64 then ok 0#u64 else self.tries - 1#u64) = ok attempt ∧
        attempt.val = if self.tries.val = 0 then 0 else self.tries.val - 1 := by
    by_cases hz : self.tries = 0#u64
    · rw [hz]; exact ⟨0#u64, by simp, rfl⟩
    · have hne : self.tries.val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq h)
      obtain ⟨a, ha_eq, ha_val⟩ := u64_sub_ok self.tries 1#u64 (by omega)
      refine ⟨a, by simp [hz, ha_eq], ?_⟩
      simp [hne, ha_val, h1]
  obtain ⟨jitter, hj_eq, hj_val, hj_le⟩ := draw_spec EntropyInst entropy self.entropy_index 2000#u64 x hdraw
  obtain ⟨center, hc_eq, hc_val, ⟨hc_lo, hc_hi⟩⟩ := retry_center_spec attempt
  obtain ⟨i1, hi1_eq, hi1_val⟩ := u64_add_ok self.now center (by omega)
  obtain ⟨i2, hi2_eq, hi2_val⟩ := u64_sub_ok i1 1000#u64 (by omega)
  obtain ⟨i3, hi3_eq, hi3_val⟩ := u64_add_ok i2 jitter (by omega)
  obtain ⟨i4, hi4_eq, hi4_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  refine ⟨{ self with next_at := some i3, entropy_index := i4 }, i3, ?_, ⟨rfl, ?_⟩⟩
  · unfold Client.schedule_retry
    rw [hatt_eq, bind_ok, hj_eq, bind_ok, hc_eq, bind_ok, hi1_eq, bind_ok,
      hi2_eq, bind_ok, hi3_eq, bind_ok, hi4_eq, bind_ok]
  · rw [← hatt_val, ← hc_val]
    omega

private theorem foldl_range_even (A c : Nat) : ∀ (m a : Nat),
    (List.range (2 * m)).foldl (fun t w => t + (A + c * (w % 2))) a = a + 2 * m * A + c * m
  | 0, a => by simp
  | m + 1, a => by
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.foldl_append, List.foldl_append,
      foldl_range_even A c m a]
    simp only [List.foldl_cons, List.foldl_nil]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    ring

private theorem filter_parity_ge (A c d : Nat) (hc : c ≠ 0) : ∀ (m : Nat),
    m ≤ ((List.range (2 * m)).filter (fun w => (A + c * (w % 2)) != d)).length
  | 0 => Nat.zero_le _
  | m + 1 => by
    have ih := filter_parity_ge A c d hc m
    have e : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
    rw [e, List.range_succ, List.range_succ, List.filter_append, List.filter_append,
      List.length_append, List.length_append]
    simp only [List.filter_cons, List.filter_nil]
    have h1 : (2 * m) % 2 = 0 := by omega
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    rw [h1, h2]
    by_cases hA : A = d
    · subst hA; simp [hc]; omega
    · simp [hA]; omega

private theorem target_min_eq (k : Nat) :
    min (4000 * 2 ^ k / 1 ^ k) ((some 64000).getD (4000 * 2 ^ k / 1 ^ k)) =
      4000 * 2 ^ (min k 4) := by
  simp only [Nat.one_pow, Nat.div_one, Option.getD_some]
  rcases Nat.lt_or_ge k 4 with hk | hk
  · rw [Nat.min_eq_left (by omega : k ≤ 4)]
    have h : 2 ^ k ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.min_eq_left (by omega)
  · rw [Nat.min_eq_right hk]
    have h : 2 ^ 4 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
    exact Nat.min_eq_right (by omega)

/-- `Client.schedule_retry` and `Client.new_transaction` (under `XidPolicy.Random`)
jointly satisfy RFC 2131 §4.1 `Dhcp.ClientRandomMust` (`Dhcp.BackoffMust` and
`Dhcp.XidMapMust`) when driven by a uniform 32-bit entropy source `ent`: its
`word` is the drawn word, its `bounded` 1000 or 2000 by the word's parity. -/
theorem client_random_must_spec
     {OFFERS OUT : Usize}
    (asRef : core.convert.AsRef B (Slice U8))
    (cl : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT)
    (hnow : self.now.val ≤ 2 ^ 62)
    (hent : self.entropy_index.val ≤ 2 ^ 62)
    (hpol : self.config.transaction_identifiers = XidPolicy.Random)
    (ent : Entropy UInt32) (hword : ∀ w i, ent.word w i = ok (⟨w.toBitVec⟩ : U32))
    (hbounded : ∀ w i b, ent.bounded w i b = ok (if w.toNat % 2 = 0 then 1000#u64 else 2000#u64)) :
    ∃ (pol : Dhcp.Backoff) (xidOf : UInt32 → UInt32),
      (∀ k w, ∃ s' t,
        Client.schedule_retry asRef cl inst ent
          { self with tries := match min k 4 with
              | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 } w = ok s' ∧
        s'.next_at = some t ∧
        t.val - self.now.val = pol k w) ∧
      (∀ w, ∃ s',
        Client.new_transaction asRef cl inst ent self w = ok s' ∧
        u32Of s'.xid = xidOf w) ∧
      Dhcp.ClientRandomMust pol xidOf := by
  let pol : Dhcp.Backoff := fun k w => 4000 * 2 ^ (min k 4) + 1000 * (w.toNat % 2)
  let xidOf : UInt32 → UInt32 := id
  have htr_aux : ∀ m ≤ 4,
      (if (match m with
        | 0 => (1#u64 : U64) | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64).val = 0 then 0
       else (match m with
        | 0 => (1#u64 : U64) | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64).val - 1) = m := by
    intro m hm
    rcases m with _ | _ | _ | _ | _ | n <;> first | rfl | omega
  have hsched : ∀ k w, ∃ s' t,
      Client.schedule_retry asRef cl inst ent
        { self with tries := match min k 4 with
            | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 } w = ok s' ∧
      s'.next_at = some t ∧
      t.val - self.now.val = pol k w := by
    intro k w
    have hdraw : ent.bounded w self.entropy_index 2000#u64 =
        ok (if w.toNat % 2 = 0 then 1000#u64 else 2000#u64) := hbounded _ _ _
    obtain ⟨s', t, hs', ⟨ht, hdiff⟩⟩ :=
      schedule_retry_exact asRef cl inst ent
        { self with tries := match min k 4 with
            | 0 => 1#u64 | 1 => 2#u64 | 2 => 3#u64 | 3 => 4#u64 | _ => 5#u64 }
        w _ hnow hent hdraw
    refine ⟨s', t, hs', ⟨ht, ?_⟩⟩
    rw [hdiff, htr_aux (min k 4) (Nat.min_le_right k 4)]
    have hpow : 4000 * 2 ^ (min k 4) ≤ 64000 := by
      have : 2 ^ (min k 4) ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right k 4)
      omega
    rw [Nat.min_eq_left hpow]
    have hge : 1000 ≤ 4000 * 2 ^ (min k 4) := by
      have : 1 ≤ 2 ^ (min k 4) := Nat.one_le_pow _ _ (by decide)
      omega
    dsimp only [pol]
    split
    · rename_i hpar
      simp only [hpar, Nat.mul_zero, Nat.add_zero]
      have h1000 : (1000#u64).val = 1000 := rfl
      omega
    · rename_i hpar
      have h1 : w.toNat % 2 = 1 := by omega
      simp only [h1, Nat.mul_one]
      have h2000 : (2000#u64).val = 2000 := rfl
      omega
  have hxid : ∀ w : UInt32, ∃ s',
      Client.new_transaction asRef cl inst ent self w = ok s' ∧ u32Of s'.xid = xidOf w := by
    intro w
    unfold Client.new_transaction Client.select_xid Client.transaction_sequence
    rw [hpol]
    simp only [bind_ok]
    obtain ⟨i1, hi1, -⟩ := u64_add_ok self.entropy_index 1#u64 (by scalar_tac)
    have hword : ent.word w self.entropy_index = ok (⟨w.toBitVec⟩ : U32) := hword _ _
    simp only [hword, bind_ok, uncurry, hi1]
    refine ⟨_, rfl, ?_⟩
    apply UInt32.eq_of_toBitVec_eq
    change BitVec.ofNat 32 w.toBitVec.toNat = w.toBitVec
    simp
  have hmod2 : ∀ w : Nat, (UInt32.ofNat w).toNat % 2 = w % 2 := by
    intro w
    change (w % 2 ^ 32) % 2 = w % 2
    exact Nat.mod_mod_of_dvd w (by decide)
  have hmass : ∀ k, Dhcp.backoffMass pol k = 2 ^ 32 * (4000 * 2 ^ (min k 4)) + 1000 * 2 ^ 31 := by
    intro k
    unfold Dhcp.backoffMass
    have hw : ∀ w : Nat, pol k (UInt32.ofNat w) = 4000 * 2 ^ (min k 4) + 1000 * (w % 2) := by
      intro w
      dsimp only [pol]
      rw [hmod2]
    simp only [hw]
    have e : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
    rw [e, foldl_range_even]
    ring
  refine ⟨pol, xidOf, hsched, ⟨hxid, ⟨some 64000, 4000, 2, ⟨1, 1000, ?_⟩⟩, fun _ _ h => h⟩⟩
  dsimp only
  refine ⟨by decide, fun c hc => by cases hc; decide, Nat.one_pos, ⟨Nat.one_lt_two,
    by decide, by decide, ⟨fun k w => ?_, fun k => ?_, fun k hk => ?_, fun k d => ?_⟩⟩⟩
  · rw [target_min_eq k]
    dsimp only [pol]
    have hm : w.toNat % 2 ≤ 1 := by omega
    have hge : 1000 ≤ 4000 * 2 ^ (min k 4) := by
      have : 1 ≤ 2 ^ (min k 4) := Nat.one_le_pow _ _ (by decide)
      omega
    omega
  · rw [target_min_eq k, hmass k]
    constructor <;> omega
  · rw [target_min_eq k, target_min_eq (k + 1)] at hk
    rw [hmass k, hmass (k + 1)]
    omega
  · have hw : ∀ w : Nat, pol k (UInt32.ofNat w) = 4000 * 2 ^ (min k 4) + 1000 * (w % 2) := by
      intro w
      dsimp only [pol]
      rw [hmod2]
    simp only [hw]
    have e : (2 : Nat) ^ 32 = 2 * 2 ^ 31 := by norm_num
    rw [e]
    have h := filter_parity_ge (4000 * 2 ^ (min k 4)) 1000 d (by decide) (2 ^ 31)
    have hle : (2 : Nat) ^ 30 ≤ 2 ^ 31 := by norm_num
    omega

/-! ## Renewal / rebinding wait (`Client.schedule_renewal`) -/

/-- `Client.schedule_renewal` with `target = none` clears `next_at`. -/
theorem schedule_renewal_none
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.schedule_renewal coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self none =
      ok { self with next_at := none } := rfl

/-- `Client.schedule_renewal` with `target = some tg` schedules the next
retransmission at `now + max ((tg - now) / 2) 60000`, satisfying RFC 2131 §4.4.5
`Dhcp.RenewWaitShould`. -/
theorem schedule_renewal_wait
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) (tg : U64)
    (hbound : self.now.val + max ((tg.val - self.now.val) / 2) 60000 ≤ U64.max) :
    ∃ self' t,
      Client.schedule_renewal coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self (some tg) =
        ok self' ∧
      self' = { self with next_at := some t } ∧
      self'.next_at = some t ∧
      Dhcp.RenewWaitShould self.now.val tg.val (t.val - self.now.val) := by
  unfold Client.schedule_renewal
  have h2 : (2#u64).val = 2 := rfl
  have h60000 : (60000#u64).val = 60000 := rfl
  obtain ⟨half, hhalf_eq, hhalf_val⟩ :
      ∃ half : U64,
        (if tg >= self.now then do
           let i ← tg - self.now
           i / 2#u64
         else ok 0#u64) = ok half ∧
        half.val = (tg.val - self.now.val) / 2 := by
    by_cases hge : tg ≥ self.now
    · have hge_nat : self.now.val ≤ tg.val := by simpa [ge_iff_le, UScalar.le_equiv] using hge
      obtain ⟨d, hd_eq, hd_val⟩ := u64_sub_ok tg self.now hge_nat
      obtain ⟨q, hq_eq, hq_val⟩ := u64_div_ok d 2#u64 (by decide)
      refine ⟨q, ?_, ?_⟩
      · simp [hge, hd_eq, hq_eq]
      · rw [hq_val, hd_val, h2]
    · have hlt_nat : tg.val < self.now.val := by
        simp only [ge_iff_le, UScalar.le_equiv] at hge
        omega
      refine ⟨0#u64, by simp [hge], ?_⟩
      have : tg.val - self.now.val = 0 := by omega
      simp [this]
  obtain ⟨wait, hwait_eq, hwait_val⟩ :
      ∃ wait : U64,
        (if half >= 60000#u64 then ok half else ok 60000#u64) = ok wait ∧
        wait.val = max ((tg.val - self.now.val) / 2) 60000 := by
    by_cases h60 : half ≥ 60000#u64
    · have h60_nat : 60000 ≤ half.val := by
        have := (UScalar.le_equiv 60000#u64 half).1 h60
        omega
      refine ⟨half, by simp [h60], ?_⟩
      omega
    · have hlt60 : half.val < 60000 := by
        have := (UScalar.le_equiv 60000#u64 half).not.1 h60
        omega
      refine ⟨60000#u64, by simp [h60], ?_⟩
      omega
  obtain ⟨t, ht_eq, ht_val⟩ := u64_add_ok self.now wait (by rw [hwait_val]; exact hbound)
  refine ⟨{ self with next_at := some t }, t, ?_, ⟨rfl, rfl, ?_⟩⟩
  · dsimp only
    rw [hhalf_eq, bind_ok, hwait_eq, bind_ok, ht_eq, bind_ok]
  · unfold Dhcp.RenewWaitShould
    omega

/-! ## Clearing offers and restarting (`Client.clear_offers`, `Client.restart`) -/

private theorem clear_offers_loop_spec_aux
     {OFFERS OUT : Usize} :
    ∀ (n : Nat) (self : Client B M V D W S OFFERS OUT) (i : Usize)
      (hi : i.val ≤ OFFERS.val),
      OFFERS.val - i.val = n →
      (∀ j (hj : j < i.val), self.offers.val[j]'(by rw [self.offers.property]; omega) = none) →
      ∃ offers',
        Client.clear_offers_loop self i = ok { self with offers := offers' } ∧
        ∀ j (hj : j < offers'.val.length), offers'.val[j] = none := by
  intro n
  induction n with
  | zero =>
    intro self i hi hdiff hprev
    have heq : i.val = OFFERS.val := by omega
    rw [Client.clear_offers_loop]
    have hnotlt : ¬ (i < OFFERS) := by
      simp only [UScalar.lt_equiv]
      omega
    simp only [hnotlt, ↓reduceIte]
    refine ⟨self.offers, rfl, ?_⟩
    intro j hj
    have hj_lt : j < i.val := by rw [self.offers.property] at hj; omega
    exact hprev j hj_lt
  | succ k ih =>
    intro self i hi hdiff hprev
    have hlt_nat : i.val < OFFERS.val := by omega
    have hlt : i < OFFERS := by simpa [UScalar.lt_equiv] using hlt_nat
    have hlt_arr : i.val < self.offers.val.length := by rw [self.offers.property]; exact hlt_nat
    have hidx : Array.index_usize self.offers i = ok (self.offers.val[i.val]'hlt_arr) := by
      simp [Array.index_usize, List.getElem?_eq_getElem hlt_arr]
    have h1 : (1#usize).val = 1 := rfl
    obtain ⟨i1, hi1_eq, hi1_val⟩ :=
      ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi1_nat : i1.val = i.val + 1 := by omega
    let offers1 : Array (Option (Offer B)) OFFERS := self.offers.set i none
    rw [Client.clear_offers_loop]
    simp only [hlt, ↓reduceIte, Array.index_mut_usize, hidx, bind_tc_ok, bind_ok,
      core.option.Option.take, hi1_eq]
    have hprev1 :
        ∀ j (hj : j < i1.val),
          offers1.val[j]'(by rw [offers1.property]; omega) = none := by
      intro j hj
      by_cases hji : j = i.val
      · subst hji
        simp [offers1]
      · have hjlt : j < i.val := by omega
        simp [offers1, List.getElem_set_ne (Ne.symm hji), hprev j hjlt]
    exact ih { self with offers := offers1 } i1 (by omega) (by omega) hprev1

/-- `Client.clear_offers` always succeeds, zeroes all offer slots and
`offer_count`, and leaves every other field of `self` unchanged. -/
theorem clear_offers_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    ∃ offers',
      Client.clear_offers coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
        ok { self with offers := offers', offer_count := 0#usize } ∧
      ∀ j (hj : j < offers'.val.length), offers'.val[j] = none := by
  unfold Client.clear_offers
  obtain ⟨offers', hloop, hnone⟩ :=
    clear_offers_loop_spec_aux OFFERS.val self 0#usize (Nat.zero_le _) (Nat.sub_zero _)
      (fun j hj => absurd hj (Nat.not_lt_zero j))
  refine ⟨offers', ?_, hnone⟩
  rw [hloop, bind_ok]

/-- Result of `Client.restart`: clears state to `Phase.Init` and schedules
`next_at` in `[now + delay + 1000, now + delay + 10000]`. -/
structure RestartResult {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (cl : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64) where
  client' : Client B M V D W S OFFERS OUT
  next_at : U64
  result : Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
    cl entropy delay = ok client'
  next_at_eq : client'.next_at = some next_at
  phase : client'.phase = Phase.Init
  now : client'.now = cl.now
  started_at : client'.started_at = cl.started_at
  tries : client'.tries = 0#u64
  lease : client'.lease = none
  candidate : client'.candidate = none
  chosen : client'.chosen = none
  remembered : client'.remembered = none
  choose_at : client'.choose_at = none
  known_tried : client'.known_tried = false
  inform_address : client'.inform_address = none
  offer_count : client'.offer_count = 0#usize
  entropy_index : client'.entropy_index.val = cl.entropy_index.val + 1
  delay_lo : cl.now.val + delay.val + 1000 ≤ next_at.val
  delay_hi : next_at.val ≤ cl.now.val + delay.val + 10000

/-- General specification of `Client.restart`: clears state to `Phase.Init` and
schedules `next_at` in `[now + delay + 1000, now + delay + 10000]`. -/
theorem restart_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (delay : U64)
    (hnow : self.now.val + delay.val + 10000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    Nonempty (RestartResult coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
      self entropy delay) := by
  obtain ⟨x, hx⟩ := hdraw
  have h1 : (1#u64).val = 1 := rfl
  have h1000 : (1000#u64).val = 1000 := rfl
  have h9000 : (9000#u64).val = 9000 := rfl
  obtain ⟨jitter, hj_eq, -, hj_le⟩ := draw_spec EntropyInst entropy self.entropy_index 9000#u64 x hx
  obtain ⟨i, hi_eq, hi_val⟩ := u64_add_ok self.now delay (by omega)
  obtain ⟨i1, hi1_eq, hi1_val⟩ := u64_add_ok i 1000#u64 (by omega)
  obtain ⟨i2, hi2_eq, hi2_val⟩ := u64_add_ok i1 jitter (by omega)
  obtain ⟨i3, hi3_eq, hi3_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  let s0 : Client B M V D W S OFFERS OUT :=
    { self with
      next_at := some i2
      phase := Phase.Init
      entropy_index := i3
      lease := none
      candidate := none
      chosen := none
      remembered := none }
  obtain ⟨offers', hclr, -⟩ :=
    clear_offers_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst s0
  let s' : Client B M V D W S OFFERS OUT :=
    { s0 with
      offers := offers'
      offer_count := 0#usize
      choose_at := none
      tries := 0#u64
      known_tried := false
      inform_address := none }
  refine ⟨{ client' := s', next_at := i2, result := ?_, next_at_eq := rfl, phase := rfl,
            now := rfl, started_at := rfl, tries := rfl, lease := rfl, candidate := rfl,
            chosen := rfl, remembered := rfl, choose_at := rfl, known_tried := rfl,
            inform_address := rfl, offer_count := rfl, entropy_index := by rw [hi3_val, h1],
            delay_lo := by omega, delay_hi := by omega }⟩
  unfold Client.restart
  rw [hj_eq, bind_ok, hi_eq, bind_ok, hi1_eq, bind_ok, hi2_eq, bind_ok, hi3_eq, bind_ok,
    hclr, bind_ok]

/-- `Client.restart` with `delay = 0` meets `Dhcp.StartDelayShould` (RFC 2131
§4.4.1: 1–10 s startup desynchronization), and with `delay = 10000` (used by
`Client.decline`) meets `Dhcp.DeclineRestartShould` (RFC 2131 §3.1 step 5:
at least 10 s after DHCPDECLINE). -/
theorem restart_delay_should
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 20000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    (∃ self0 t0,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 0#u64 = ok self0 ∧
      self0.next_at = some t0 ∧
      Dhcp.StartDelayShould self.now.val t0.val) ∧
    (∃ self10 t10,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 10000#u64 = ok self10 ∧
      self10.next_at = some t10 ∧
      Dhcp.DeclineRestartShould self.now.val t10.val) := by
  have h0 : (0#u64).val = 0 := rfl
  have h10000 : (10000#u64).val = 10000 := rfl
  constructor
  · obtain ⟨r⟩ :=
      restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 0#u64 (by omega) hent hdraw
    refine ⟨r.client', r.next_at, r.result, ⟨r.next_at_eq, ?_⟩⟩
    unfold Dhcp.StartDelayShould
    have hlo := r.delay_lo; have hhi := r.delay_hi; omega
  · obtain ⟨r⟩ :=
      restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 10000#u64 (by omega) hent hdraw
    refine ⟨r.client', r.next_at, r.result, ⟨r.next_at_eq, ?_⟩⟩
    unfold Dhcp.DeclineRestartShould
    have hlo := r.delay_lo; omega

/-- `Client.restart` with `delay = 0` meets `Dhcp.StartDelayShould`. -/
theorem restart_start_delay_should
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 10000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    ∃ self' t,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 0#u64 = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.StartDelayShould self.now.val t.val := by
  have h0 : (0#u64).val = 0 := rfl
  obtain ⟨r⟩ :=
    restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
      self entropy 0#u64 (by omega) hent hdraw
  have hlo := r.delay_lo; have hhi := r.delay_hi
  exact ⟨r.client', r.next_at, r.result, ⟨r.next_at_eq, by unfold Dhcp.StartDelayShould; omega⟩⟩

/-- `Client.restart` with `delay = 10000` meets `Dhcp.DeclineRestartShould`. -/
theorem restart_decline_delay_should
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E)
    (hnow : self.now.val + 20000 ≤ U64.max)
    (hent : self.entropy_index.val < U64.max)
    (hdraw : ∃ x, EntropyInst.bounded entropy self.entropy_index 9000#u64 = ok x) :
    ∃ self' t,
      Client.restart coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy 10000#u64 = ok self' ∧
      self'.next_at = some t ∧
      Dhcp.DeclineRestartShould self.now.val t.val := by
  have h10000 : (10000#u64).val = 10000 := rfl
  obtain ⟨r⟩ :=
    restart_spec coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
      self entropy 10000#u64 (by omega) hent hdraw
  have hlo := r.delay_lo
  exact ⟨r.client', r.next_at, r.result, ⟨r.next_at_eq, by unfold Dhcp.DeclineRestartShould; omega⟩⟩

/-! ## Transaction identifier generation (`Client.new_transaction`, `Client.retransmission_xid`) -/

/-- The identity map on 32-bit random words satisfies `Dhcp.XidMapMust` (RFC 2131 §4.1). -/
theorem xidMap_id_must : Dhcp.XidMapMust id := fun _ _ h => h

/-- Exact behavior of `Client.transaction_sequence`. -/
theorem transaction_sequence_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.transaction_sequence coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (match self.config.transaction_identifiers with
          | .Sequential => self.last_xid
          | .Random | .Reuse => none) := by
  unfold Client.transaction_sequence
  cases self.config.transaction_identifiers <;> rfl

/-- Result of `Client.new_transaction`: selects a fresh or sequential `xid` and
resets the retry state. -/
structure NewTransactionResult {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (cl : Client B M V D W S OFFERS OUT) (entropy : E) (w : U32) where
  client' : Client B M V D W S OFFERS OUT
  result : Client.new_transaction coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
    cl entropy = ok client'
  last_xid : client'.last_xid = some client'.xid
  tries : client'.tries = 1#u64
  request_at : client'.request_at = cl.now
  entropy_index : client'.entropy_index.val = cl.entropy_index.val + 1
  first_uses_entropy : cl.last_xid = none → u32Of client'.xid = id (u32Of w)
  xid_rule : u32Of client'.xid = id (u32Of w) ∨
    ∃ p, cl.last_xid.map u32Of = some p ∧ u32Of client'.xid = p + 1

/-- `Client.new_transaction` either uses the entropy word directly (always on
the first transaction when `last_xid = none`, or under `Random`/`Reuse`) or
increments `last_xid` modulo 2^32 (under `Sequential` after the first), matching
RFC 2131 §4.1 `Dhcp.XidMust id`. -/
theorem new_transaction_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (w : U32)
    (hent : self.entropy_index.val < U64.max)
    (hword : EntropyInst.word entropy self.entropy_index = ok w) :
    Nonempty (NewTransactionResult coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
      self entropy w) := by
  have h1 : (1#u64).val = 1 := rfl
  obtain ⟨i, hi_eq, hi_val⟩ := u64_add_ok self.entropy_index 1#u64 (by omega)
  have hi_nat : i.val = self.entropy_index.val + 1 := by omega
  cases hp : self.config.transaction_identifiers with
  | Random =>
    let s' : Client B M V D W S OFFERS OUT :=
      { self with
        xid := w
        last_xid := some w
        entropy_index := i
        tries := 1#u64
        request_at := self.now }
    exact ⟨{
      client' := s'
      result := by
        unfold Client.new_transaction Client.select_xid
        rw [transaction_sequence_spec, bind_ok]
        simp [hp, hword, hi_eq, s']
      last_xid := rfl
      tries := rfl
      request_at := rfl
      entropy_index := hi_nat
      first_uses_entropy := fun _ => rfl
      xid_rule := Or.inl rfl
    }⟩
  | Reuse =>
    let s' : Client B M V D W S OFFERS OUT :=
      { self with
        xid := w
        last_xid := some w
        entropy_index := i
        tries := 1#u64
        request_at := self.now }
    exact ⟨{
      client' := s'
      result := by
        unfold Client.new_transaction Client.select_xid
        rw [transaction_sequence_spec, bind_ok]
        simp [hp, hword, hi_eq, s']
      last_xid := rfl
      tries := rfl
      request_at := rfl
      entropy_index := hi_nat
      first_uses_entropy := fun _ => rfl
      xid_rule := Or.inl rfl
    }⟩
  | Sequential =>
    cases hl : self.last_xid with
    | none =>
      let s' : Client B M V D W S OFFERS OUT :=
        { self with
          xid := w
          last_xid := some w
          entropy_index := i
          tries := 1#u64
          request_at := self.now }
      exact ⟨{
        client' := s'
        result := by
          unfold Client.new_transaction Client.select_xid
          rw [transaction_sequence_spec, bind_ok]
          simp [hp, hl, hword, hi_eq, s']
        last_xid := rfl
        tries := rfl
        request_at := rfl
        entropy_index := hi_nat
        first_uses_entropy := fun _ => rfl
        xid_rule := Or.inl rfl
      }⟩
    | some prev =>
      let next := core.num.U32.wrapping_add prev 1#u32
      let s' : Client B M V D W S OFFERS OUT :=
        { self with
          xid := next
          last_xid := some next
          entropy_index := i
          tries := 1#u64
          request_at := self.now }
      exact ⟨{
        client' := s'
        result := by
          unfold Client.new_transaction Client.select_xid
          rw [transaction_sequence_spec, bind_ok]
          simp [hp, hl, lift, hi_eq, s', next]
        last_xid := rfl
        tries := rfl
        request_at := rfl
        entropy_index := hi_nat
        first_uses_entropy := fun h => by rw [hl] at h; cases h
        xid_rule := Or.inr ⟨u32Of prev, by simp [hl], u32Of_wrapping_add_one prev⟩
      }⟩

/-- `Client.retransmission_xid` picks a fresh entropy word (`Random`), increments
the current `xid` modulo 2^32 (`Sequential`), or reuses the current `xid`
(`Reuse`), matching RFC 2131 §4.1 `Dhcp.XidMust id`. -/
theorem retransmission_xid_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (EntropyInst : Entropy E)
    (self : Client B M V D W S OFFERS OUT) (entropy : E) (w : U32)
    (hword : EntropyInst.word entropy self.entropy_index = ok w) :
    ∃ xid,
      Client.retransmission_xid coreconvertAsRefBSliceU8Inst corecloneCloneInst inst EntropyInst
        self entropy = ok xid ∧
      (match self.config.retransmission_identifiers with
       | .Random => u32Of xid = id (u32Of w)
       | .Sequential => u32Of xid = u32Of self.xid + 1
       | .Reuse => u32Of xid = u32Of self.xid) ∧
      (u32Of xid = id (u32Of w) ∨
        u32Of xid = u32Of self.xid + 1 ∨
        u32Of xid = u32Of self.xid) := by
  unfold Client.retransmission_xid
  cases self.config.retransmission_identifiers with
  | Random =>
    rw [hword]
    exact ⟨w, rfl, rfl, Or.inl rfl⟩
  | Sequential =>
    exact ⟨core.num.U32.wrapping_add self.xid 1#u32, rfl,
      u32Of_wrapping_add_one self.xid, Or.inr (Or.inl (u32Of_wrapping_add_one self.xid))⟩
  | Reuse =>
    exact ⟨self.xid, rfl, rfl, Or.inr (Or.inr rfl)⟩

/-- `Client.retransmission_draws` returns `1` for `Random` and `0` otherwise. -/
theorem retransmission_draws_spec
     {OFFERS OUT : Usize}
    (coreconvertAsRefBSliceU8Inst : core.convert.AsRef B (Slice U8))
    (corecloneCloneInst : core.clone.Clone B) (inst : Memory M V D W S)
    (self : Client B M V D W S OFFERS OUT) :
    Client.retransmission_draws coreconvertAsRefBSliceU8Inst corecloneCloneInst inst self =
      ok (match self.config.retransmission_identifiers with
          | .Random => 1#u64
          | .Sequential | .Reuse => 0#u64) := by
  unfold Client.retransmission_draws
  cases self.config.retransmission_identifiers <;> rfl


end DhcpEngineSend
