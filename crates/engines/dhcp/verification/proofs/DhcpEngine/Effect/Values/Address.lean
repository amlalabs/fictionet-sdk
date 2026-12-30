import DhcpEngine.Effect.Values.Decode
import DhcpEngine.Effect.Values.DurationOf
import DhcpEngine.Effect.Values.DurLe
import DhcpEngine.Effect.Client.Reached

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpAddress (num)

namespace DhcpEngineValues

/-! ## 4. Address usability (`host_address`, `unsubnetted_mask`, `reserved_host`, `reserved_network`, `usable`) -/

private theorem u32_shr_24 (a : U32) :
    ∃ r, a >>> 24#i32 = ok r ∧ UInt32.ofNat r.val = UInt32.ofNat a.val >>> 24 := by
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := a) (y := 24#i32) (by scalar_tac) (by scalar_tac))
  refine ⟨r, hr, ?_⟩
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec]
  apply BitVec.eq_of_toNat_eq
  have h1 : r.val = a.val / 2 ^ 24 := by simpa [Nat.shiftRight_eq_div_pow] using hrv.1
  have h2 : (UInt32.ofNat a.val >>> 24).toNat = a.val / 2 ^ 24 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact h1.trans h2.symm

private theorem u32_shr_28 (a : U32) :
    ∃ r, a >>> 28#i32 = ok r ∧ UInt32.ofNat r.val = UInt32.ofNat a.val >>> 28 := by
  obtain ⟨r, hr, hrv⟩ := Library.ok_of_spec
    (UScalar.ShiftRight_IScalar_spec (x := a) (y := 28#i32) (by scalar_tac) (by scalar_tac))
  refine ⟨r, hr, ?_⟩
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec]
  apply BitVec.eq_of_toNat_eq
  have h1 : r.val = a.val / 2 ^ 28 := by simpa [Nat.shiftRight_eq_div_pow] using hrv.1
  have h2 : (UInt32.ofNat a.val >>> 28).toNat = a.val / 2 ^ 28 := by
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
  exact h1.trans h2.symm

theorem host_address_spec (a : U32) :
    host_address a = ok (Dhcp.hostAddress (UInt32.ofNat a.val)) := by
  unfold host_address Dhcp.hostAddress
  obtain ⟨r24, hr24, hr24v⟩ := u32_shr_24 a
  obtain ⟨r28, hr28, hr28v⟩ := u32_shr_28 a
  rw [hr24, bind_ok, hr28, bind_ok, Result.ok.injEq, ← hr24v, ← hr28v]
  have h0 : (r24 != 0#u32) = (UInt32.ofNat r24.val != 0) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    rfl
  have h127 : (r24 != 127#u32) = (UInt32.ofNat r24.val != 127) := by
    rw [Bool.eq_iff_iff]
    simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    rfl
  have h14 : decide (r28 < 14#u32) = decide (UInt32.ofNat r28.val < 14) := by
    change decide (r28.val < (14#u32).val) = decide ((UInt32.ofNat r28.val).toNat < (14 : UInt32).toNat)
    rw [u32_ofNat_toNat]; rfl
  rw [h0, h127, h14]

theorem unsubnetted_mask_spec (a : U32) :
    ∃ r, unsubnetted_mask a = ok r ∧
      UInt32.ofNat r.val = Dhcp.unsubnettedMask (UInt32.ofNat a.val) := by
  unfold unsubnetted_mask Dhcp.unsubnettedMask Dhcp.classMask
  have h1 : (a < 2147483648#u32) ↔ UInt32.ofNat a.val < 0x80000000 := by
    change a.val < (2147483648#u32).val ↔ (UInt32.ofNat a.val).toNat < (0x80000000 : UInt32).toNat
    rw [u32_ofNat_toNat]; rfl
  have h2 : (a < 3221225472#u32) ↔ UInt32.ofNat a.val < 0xC0000000 := by
    change a.val < (3221225472#u32).val ↔ (UInt32.ofNat a.val).toNat < (0xC0000000 : UInt32).toNat
    rw [u32_ofNat_toNat]; rfl
  have h3 : (a < 3758096384#u32) ↔ UInt32.ofNat a.val < 0xE0000000 := by
    change a.val < (3758096384#u32).val ↔ (UInt32.ofNat a.val).toNat < (0xE0000000 : UInt32).toNat
    rw [u32_ofNat_toNat]; rfl
  by_cases c1 : a < 2147483648#u32
  · simp [c1, h1.mp c1]
  · by_cases c2 : a < 3221225472#u32
    · simp [c1, mt h1.mpr c1, c2, h2.mp c2]
    · by_cases c3 : a < 3758096384#u32
      · simp [c1, mt h1.mpr c1, c2, mt h2.mpr c2, c3, h3.mp c3]
      · simp [c1, mt h1.mpr c1, c2, mt h2.mpr c2, c3, mt h3.mpr c3]

private theorem u32_not_eq (m : U32) :
    UInt32.ofNat (~~~ m).val = ~~~ (UInt32.ofNat m.val) := by
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec]
  show (~~~ m).bv = ~~~ (UInt32.ofNat m.val).toBitVec
  rw [u32_ofNat_toBitVec]
  rfl

private theorem u32_and_eq (x y : U32) :
    UInt32.ofNat (x &&& y).val = UInt32.ofNat x.val &&& UInt32.ofNat y.val := by
  apply UInt32.eq_of_toBitVec_eq
  rw [u32_ofNat_toBitVec, UInt32.toBitVec_and, u32_ofNat_toBitVec, u32_ofNat_toBitVec]
  rfl

theorem reserved_host_spec (a mask : U32) :
    reserved_host a mask = ok (Dhcp.reservedHost (UInt32.ofNat a.val) (UInt32.ofNat mask.val)) := by
  unfold reserved_host Dhcp.reservedHost
  simp only [lift, bind_ok]
  set host : U32 := ~~~ mask
  have hhost : ~~~ (UInt32.ofNat mask.val) = UInt32.ofNat host.val := (u32_not_eq mask).symm
  rw [hhost]
  by_cases h0 : host = 0#u32
  · simp [h0]
  · have hpos : 0 < host.val := by
      have : host.val ≠ 0 := fun h => h0 ((u32_eq_iff _ _).mpr h)
      omega
    have hne0 : (UInt32.ofNat host.val != 0) = true := by
      simp only [bne_iff_ne, ne_eq, UInt32.ext_iff, u32_ofNat_toNat]
      change host.val ≠ 0; omega
    simp only [h0, ↓reduceIte, hne0, Bool.true_and]
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (U32.sub_spec (x := host) (y := 1#u32) (by scalar_tac))
    have hiv' : i.val = host.val - 1 := by simpa using hiv.1
    have hi_eq : UInt32.ofNat i.val = UInt32.ofNat host.val - 1 := by
      apply UInt32.ext
      rw [u32_ofNat_toNat, hiv', UInt32.toNat_sub_of_le]
      · rw [u32_ofNat_toNat]; rfl
      · change (1 : UInt32).toNat ≤ (UInt32.ofNat host.val).toNat
        rw [u32_ofNat_toNat]; exact hpos
    rw [hi, bind_ok, Result.ok.injEq]
    have h1 : ((host &&& i) != 0#u32) = ((UInt32.ofNat host.val &&& (UInt32.ofNat host.val - 1)) != 0) := by
      rw [← hi_eq, ← u32_and_eq, Bool.eq_iff_iff]
      simp only [bne_iff_ne, ne_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    have h2 : decide ((a &&& host) = host) = ((UInt32.ofNat a.val &&& UInt32.ofNat host.val) == UInt32.ofNat host.val) := by
      rw [← u32_and_eq, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    have h3 : decide ((a &&& host) = 0#u32) = ((UInt32.ofNat a.val &&& UInt32.ofNat host.val) == 0) := by
      rw [← u32_and_eq, Bool.eq_iff_iff]
      simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
      rfl
    rw [h1, h2, h3]

theorem reserved_network_spec (a mask : U32) :
    reserved_network a mask =
      ok (Dhcp.reservedNetwork (UInt32.ofNat a.val) (UInt32.ofNat mask.val)) := by
  unfold reserved_network Dhcp.reservedNetwork
  simp only [lift, bind_ok, Result.ok.injEq]
  rw [← u32_and_eq]
  have h1 : decide ((a &&& mask) = 0#u32) = (UInt32.ofNat (a &&& mask).val == 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
    rfl
  have h2 : decide ((a &&& mask) = mask) = (UInt32.ofNat (a &&& mask).val == UInt32.ofNat mask.val) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq, u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]
  rw [h1, h2]

theorem usable_spec (a : U32) (mask : Option U32) :
    usable a mask =
      ok (Dhcp.usableAddress (UInt32.ofNat a.val) (mask.map (fun m => UInt32.ofNat m.val))) := by
  unfold usable Dhcp.usableAddress
  rw [host_address_spec, bind_ok]
  cases Dhcp.hostAddress (UInt32.ofNat a.val) with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and]
    cases mask with
    | none =>
      obtain ⟨m, hm, hmv⟩ := unsubnetted_mask_spec a
      rw [hm, bind_ok, reserved_host_spec, bind_ok]
      simp only [Option.map_none, Option.getD_none, ← hmv]
      cases Dhcp.reservedHost (UInt32.ofNat a.val) (UInt32.ofNat m.val) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        rw [reserved_network_spec, bind_ok]
        simp
    | some m =>
      simp only [bind_ok, Option.map_some, Option.getD_some]
      rw [reserved_host_spec, bind_ok]
      cases Dhcp.reservedHost (UInt32.ofNat a.val) (UInt32.ofNat m.val) with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.true_and]
        rw [reserved_network_spec, bind_ok]
        simp

/-! ## 5. Duration and timer helpers -/

theorem duration_of_spec (word : U32) :
    ∃ d, duration_of word = ok d ∧
      specDuration d = Dhcp.Duration.ofWord (UInt32.ofNat word.val) := by
  rw [DhcpEffect.duration_of_eq]
  unfold DhcpEffect.durationOf Dhcp.Duration.ofWord
  have hiff : (word = 4294967295#u32) ↔ UInt32.ofNat word.val = 0xFFFFFFFF := by
    simp only [u32_eq_iff, UInt32.ext_iff, u32_ofNat_toNat]; rfl
  by_cases h : word = 4294967295#u32
  · refine ⟨.Infinity, by simp [h], by simp [specDuration, hiff.mp h]⟩
  · refine ⟨.Seconds word, by simp [h], by simp [specDuration, mt hiff.mpr h]⟩

theorem dur_le_spec (a b : fictionet_engine_dhcp.Duration) :
    dur_le a b = ok (Dhcp.durLe (specDuration a) (specDuration b)) := by
  rw [DhcpEffect.dur_le_eq]
  cases a <;> cases b <;> simp [DhcpEffect.durLe, specDuration, Dhcp.durLe]

theorem lt_t_spec (a b : Option U64) :
    lt_t a b = ok (Dhcp.ltT (a.map UScalar.val) (b.map UScalar.val)) := by
  cases a <;> cases b <;> simp [lt_t, Dhcp.ltT]

theorem reached_spec (now : U64) (target : Option U64) :
    reached now target = ok (!Dhcp.ltT (some now.val) (target.map UScalar.val)) := by
  rw [DhcpClientTimers.reached_eq]
  cases target with
  | none => simp [DhcpClientTimers.rch, Dhcp.ltT]
  | some t =>
    simp only [DhcpClientTimers.rch, Option.map_some, Dhcp.ltT, Result.ok.injEq]
    change decide (t.val ≤ now.val) = !decide (now.val < t.val)
    by_cases h : t.val ≤ now.val
    · have h' : ¬ now.val < t.val := by omega
      simp [h, h']
    · have h' : now.val < t.val := by omega
      simp [h, h']

theorem deadline_spec (origin : U64) (d : fictionet_engine_dhcp.Duration)
    (h : origin.val + 1000 * 4294967295 ≤ U64.max) :
    ∃ r, deadline origin d = ok r ∧
      r.map UScalar.val =
        match specDuration d with
        | .seconds n => some (origin.val + 1000 * n)
        | .infinity => none := by
  unfold deadline
  cases d with
  | Infinity => exact ⟨none, rfl, rfl⟩
  | Seconds n =>
    have hn : n.val ≤ 4294967295 := by have := u32_lt n; omega
    simp only [lift, bind_ok]
    obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
      (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
        (by rw [cast_u32_u64]; scalar_tac))
    have hi1v' : i1.val = 1000 * n.val := by
      rw [hi1v, cast_u32_u64]; rfl
    rw [hi1, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
      (U64.add_spec (x := origin) (y := i1) (by rw [hi1v']; scalar_tac))
    rw [hi2, bind_ok]
    exact ⟨some i2, rfl, by simp [specDuration, hi2v, hi1v']⟩

theorem after_spec (origin : U64) (offset : Option U64)
    (h : ∀ t, offset = some t → origin.val + t.val ≤ U64.max) :
    ∃ r, after origin offset = ok r ∧
      r.map UScalar.val = offset.map (fun t => origin.val + t.val) := by
  unfold after
  cases offset with
  | none => exact ⟨none, rfl, rfl⟩
  | some t =>
    dsimp only
    have ht := h t rfl
    obtain ⟨i, hi, hiv⟩ := Library.ok_of_spec
      (U64.add_spec (x := origin) (y := t) (by scalar_tac))
    rw [hi, bind_ok]
    exact ⟨some i, rfl, by simp [hiv]⟩

theorem relative_timer_spec (lease : fictionet_engine_dhcp.Duration)
    (explicit : Option fictionet_engine_dhcp.Duration) (num den : U64)
    (hden : 0 < den.val) (hnum : 1000 * 4294967295 * num.val ≤ U64.max) :
    ∃ r, relative_timer lease explicit num den = ok r ∧
      r.map UScalar.val =
        match explicit with
        | some (.Seconds n) => some (1000 * n.val)
        | some .Infinity => none
        | none =>
          match lease with
          | .Seconds n => some (1000 * n.val * num.val / den.val)
          | .Infinity => none := by
  unfold relative_timer
  cases explicit with
  | none =>
    cases lease with
    | Infinity => exact ⟨none, rfl, rfl⟩
    | Seconds n =>
      have hn : n.val ≤ 4294967295 := by have := u32_lt n; omega
      have hmul_le : 1000 * n.val * num.val ≤ 1000 * 4294967295 * num.val :=
        Nat.mul_le_mul_right num.val (Nat.mul_le_mul_left 1000 hn)
      simp only [lift, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
          (by rw [cast_u32_u64]; scalar_tac))
      have hi1v' : i1.val = 1000 * n.val := by rw [hi1v, cast_u32_u64]; rfl
      rw [hi1, bind_ok]
      obtain ⟨i2, hi2, hi2v⟩ := Library.ok_of_spec
        (U64.mul_spec (x := i1) (y := num) (by rw [hi1v']; scalar_tac))
      have hi2v' : i2.val = 1000 * n.val * num.val := by rw [hi2v, hi1v']
      rw [hi2, bind_ok]
      obtain ⟨i3, hi3, hi3v⟩ := Library.ok_of_spec
        (U64.div_spec (x := i2) (y := den) (by scalar_tac))
      rw [hi3, bind_ok]
      exact ⟨some i3, rfl, by simp [hi3v, hi2v']⟩
  | some d =>
    cases d with
    | Infinity => exact ⟨none, rfl, rfl⟩
    | Seconds n =>
      have hn : n.val ≤ 4294967295 := by have := u32_lt n; omega
      simp only [lift, bind_ok]
      obtain ⟨i1, hi1, hi1v⟩ := Library.ok_of_spec
        (U64.mul_spec (x := 1000#u64) (y := UScalar.cast .U64 n)
          (by rw [cast_u32_u64]; scalar_tac))
      have hi1v' : i1.val = 1000 * n.val := by rw [hi1v, cast_u32_u64]; rfl
      rw [hi1, bind_ok]
      exact ⟨some i1, rfl, by simp [hi1v']⟩


end DhcpEngineValues
