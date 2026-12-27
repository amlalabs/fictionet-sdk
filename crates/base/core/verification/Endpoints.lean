module

public import Endpoints.Core
import all FictionetCore.Groups.endpoints_endpoint_4tuple_hash
import all FictionetCore.Groups.endpoints_isn_hash
import all FictionetCore.Groups.endpoints_port_hash
import all FictionetCore.Groups.endpoints_put_address_loop0_body
import all FictionetCore.Groups.endpoints_put_port
import all FictionetCore.Groups.endpoints_ts_offset_hash
import all FictionetCore.Groups.siphash_State
import all FictionetCore.Groups.siphash_compress
import all FictionetCore.Groups.siphash_finalize
import all FictionetCore.Groups.siphash_fold_key
import all FictionetCore.Groups.siphash_init
import all FictionetCore.Groups.siphash_key_word
import all FictionetCore.Groups.siphash_siphash24_2blocks
import all FictionetCore.Groups.siphash_siphash24_5blocks
import all FictionetCore.Groups.siphash_siphash24_loop0_body

@[expose] public section

open Aeneas Aeneas.Std Result ControlFlow
open fictionet_core

namespace EndpointsProofs

open TableProofs (ok_of_spec)
open endpoints
variable {V : Type} {N : Usize}

/-! ## SipHash-2-4 endpoint PRF totality -/

theorem siphash_init_total (k0 k1 : U64) :
    ∃ s, siphash.init k0 k1 = ok s := by
  unfold siphash.init
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash_round_total (s : siphash.State) :
    ∃ s', siphash.sip_round s = ok s' := by
  unfold siphash.sip_round
  simp only [lift, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash_compress_total (s : siphash.State) (m : U64) :
    ∃ s', siphash.compress s m = ok s' := by
  unfold siphash.compress
  simp only [lift, bind_ok]
  obtain ⟨s1, hs1⟩ := siphash_round_total { s with v3 := s.v3 ^^^ m }
  obtain ⟨s2, hs2⟩ := siphash_round_total s1
  rw [hs1, bind_ok, hs2, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash_finalize_total (s : siphash.State) :
    ∃ tag, siphash.finalize s = ok tag := by
  unfold siphash.finalize
  simp only [lift, bind_ok]
  obtain ⟨s1, hs1⟩ := siphash_round_total { s with v2 := s.v2 ^^^ 255#u64 }
  obtain ⟨s2, hs2⟩ := siphash_round_total s1
  obtain ⟨s3, hs3⟩ := siphash_round_total s2
  obtain ⟨s4, hs4⟩ := siphash_round_total s3
  rw [hs1, bind_ok, hs2, bind_ok, hs3, bind_ok, hs4, bind_ok]
  exact ⟨_, rfl⟩

theorem siphash24_2blocks_total (k0 k1 m0 m1 : U64) :
    ∃ tag, siphash.siphash24_2blocks k0 k1 m0 m1 = ok tag := by
  unfold siphash.siphash24_2blocks
  obtain ⟨s0, hs0⟩ := siphash_init_total k0 k1
  obtain ⟨s1, hs1⟩ := siphash_compress_total s0 m0
  obtain ⟨s2, hs2⟩ := siphash_compress_total s1 m1
  rw [hs0, bind_ok, hs1, bind_ok, hs2, bind_ok]
  exact siphash_finalize_total s2

theorem siphash24_5blocks_total (k0 k1 m0 m1 m2 m3 m4 : U64) :
    ∃ tag, siphash.siphash24_5blocks k0 k1 m0 m1 m2 m3 m4 = ok tag := by
  unfold siphash.siphash24_5blocks
  obtain ⟨s0, hs0⟩ := siphash_init_total k0 k1
  obtain ⟨s1, hs1⟩ := siphash_compress_total s0 m0
  obtain ⟨s2, hs2⟩ := siphash_compress_total s1 m1
  obtain ⟨s3, hs3⟩ := siphash_compress_total s2 m2
  obtain ⟨s4, hs4⟩ := siphash_compress_total s3 m3
  obtain ⟨s5, hs5⟩ := siphash_compress_total s4 m4
  rw [hs0, bind_ok, hs1, bind_ok, hs2, bind_ok, hs3, bind_ok, hs4, bind_ok, hs5, bind_ok]
  exact siphash_finalize_total s5

theorem siphash_key_word_total (key : Array U8 32#usize) (offset : Usize)
    (hoff : offset.val + 7 < 32) :
    ∃ w, siphash.key_word key offset = ok w := by
  have hspec : siphash.key_word key offset ⦃ _ => True ⦄ := by
    unfold siphash.key_word
    step*
  obtain ⟨w, hw, -⟩ := ok_of_spec hspec
  exact ⟨w, hw⟩

theorem siphash_fold_key_total (key : Array U8 32#usize) :
    ∃ k, siphash.fold_key key = ok k := by
  unfold siphash.fold_key
  obtain ⟨w0, hw0⟩ := siphash_key_word_total key 0#usize (by decide)
  obtain ⟨w1, hw1⟩ := siphash_key_word_total key 8#usize (by decide)
  obtain ⟨w2, hw2⟩ := siphash_key_word_total key 16#usize (by decide)
  obtain ⟨w3, hw3⟩ := siphash_key_word_total key 24#usize (by decide)
  simp only [hw0, hw1, hw2, hw3, lift, bind_ok]
  exact ⟨_, rfl⟩

private theorem siphash_compress_spec (s : siphash.State) (m : U64) :
    siphash.compress s m ⦃ _ => True ⦄ := by
  obtain ⟨s', hs'⟩ := siphash_compress_total s m
  simp [hs']

private theorem siphash_finalize_spec (s : siphash.State) :
    siphash.finalize s ⦃ _ => True ⦄ := by
  obtain ⟨t, ht⟩ := siphash_finalize_total s
  simp [ht]

private theorem siphash_init_spec (k0 k1 : U64) :
    siphash.init k0 k1 ⦃ _ => True ⦄ := by
  obtain ⟨s, hs⟩ := siphash_init_total k0 k1
  simp [hs]

private theorem siphash_fold_key_spec (key : Array U8 32#usize) :
    siphash.fold_key key ⦃ _ => True ⦄ := by
  obtain ⟨k, hk⟩ := siphash_fold_key_total key
  simp [hk]

private theorem siphash24_2blocks_spec (k0 k1 m0 m1 : U64) :
    siphash.siphash24_2blocks k0 k1 m0 m1 ⦃ _ => True ⦄ := by
  obtain ⟨t, ht⟩ := siphash24_2blocks_total k0 k1 m0 m1
  simp [ht]

private theorem siphash24_5blocks_spec (k0 k1 m0 m1 m2 m3 m4 : U64) :
    siphash.siphash24_5blocks k0 k1 m0 m1 m2 m3 m4 ⦃ _ => True ⦄ := by
  obtain ⟨t, ht⟩ := siphash24_5blocks_total k0 k1 m0 m1 m2 m3 m4
  simp [ht]

theorem siphash24_total (k0 k1 : U64) (message : Slice U8) :
    ∃ tag, siphash.siphash24 k0 k1 message = ok tag := by
  have h8 : (8#usize : Usize).val = 8 := rfl
  have hl0 : ∀ (full : Usize), full.val ≤ message.length → full.val % 8 = 0 →
      ∀ k (st : siphash.State) (pos : Usize),
        pos.val ≤ full.val → pos.val % 8 = 0 → full.val - pos.val ≤ k →
        ∃ st' endPos, siphash.siphash24_loop0 message st full pos = ok (st', endPos) ∧
          endPos.val = full.val := by
    intro full hfull_le hfull_mod k; induction k with
    | zero =>
      intro st pos hle _ hk
      unfold siphash.siphash24_loop0; rw [loop]
      dsimp only
      unfold siphash.siphash24_loop0.body
      have hnot : ¬ (pos < full) := by intro h; have : pos.val < full.val := h; omega
      simp only [hnot, ↓reduceIte, bind_ok]
      exact ⟨st, pos, rfl, by omega⟩
    | succ k ih =>
      intro st pos hle hmod hk
      unfold siphash.siphash24_loop0; rw [loop]
      dsimp only
      by_cases hlt : pos < full
      · have hltv : pos.val < full.val := hlt
        have hstep8 : pos.val + 8 ≤ full.val := by omega
        have hb : siphash.siphash24_loop0.body message full st pos ⦃ r =>
            ∃ st1 pos1, r = cont (st1, pos1) ∧ pos1.val = pos.val + 8 ⦄ := by
          unfold siphash.siphash24_loop0.body
          simp only [hlt, ↓reduceIte, lift, bind_ok]
          step*
          step with siphash_compress_spec
          step*
        obtain ⟨r, hr, st1, pos1, hr_eq, hpos1v⟩ := ok_of_spec hb
        rw [hr, hr_eq, bind_ok]
        exact ih st1 pos1 (by omega) (by omega) (by omega)
      · unfold siphash.siphash24_loop0.body
        simp only [hlt, ↓reduceIte, bind_ok]
        have hnot : ¬ pos.val < full.val := fun h => hlt h
        exact ⟨st, pos, rfl, by omega⟩
  have hl1 : ∀ (len base : Usize), len.val = message.length → base.val ≤ len.val →
      len.val - base.val < 8 →
      ∀ k (last : U64) (rem : Usize), base.val + rem.val ≤ len.val →
        len.val - (base.val + rem.val) ≤ k →
        ∃ last', siphash.siphash24_loop1 message len base last rem = ok last' := by
    intro len base hlen hbase hrem_lt8 k; induction k with
    | zero =>
      intro last rem hle hk
      unfold siphash.siphash24_loop1; rw [loop]
      dsimp only
      unfold siphash.siphash24_loop1.body
      obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
        (UScalar.add_spec (x := base) (y := rem) (by scalar_tac))
      rw [hidx, bind_ok]
      have hnot : ¬ (idx < len) := by intro h; have : idx.val < len.val := h; omega
      simp [hnot]
    | succ k ih =>
      intro last rem hle hk
      unfold siphash.siphash24_loop1; rw [loop]
      dsimp only
      unfold siphash.siphash24_loop1.body
      obtain ⟨idx, hidx, hidxv⟩ := ok_of_spec
        (UScalar.add_spec (x := base) (y := rem) (by scalar_tac))
      rw [hidx, bind_ok]
      by_cases hlt : idx < len
      · have hltv : idx.val < len.val := hlt
        have hrem_lt : rem.val < 8 := by omega
        have hb : (do
            let i1 ← Slice.index_usize message idx
            let i2 ← lift (core.convert.num.FromU64U8.from i1)
            let i3 ← 8#usize * rem
            let i4 ← i2 <<< i3
            let last1 ← lift (last ||| i4)
            let rem1 ← rem + 1#usize
            (ok (cont (last1, rem1)) : Result (ControlFlow (U64 × Usize) U64)))
            ⦃ r => ∃ l' r', r = cont (l', r') ∧ r'.val = rem.val + 1 ⦄ := by
          simp only [lift, bind_ok]
          step*
        obtain ⟨r, hr, l', r', hr_eq, hr'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih l' r' (by omega) (by omega)
      · simp [hlt]
  unfold siphash.siphash24
  obtain ⟨st0, hst0⟩ := siphash_init_total k0 k1
  rw [hst0, bind_ok]
  set len : Usize := Slice.len message
  have hlen : len.val = message.length := by simp [len]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (Usize.rem_spec len (y := 8#usize) (by decide))
  rw [h8] at hiv
  have hi_le : i.val ≤ len.val := by rw [hiv]; exact Nat.mod_le _ _
  have hi_lt : i.val < 8 := by rw [hiv]; exact Nat.mod_lt _ (by decide)
  obtain ⟨full, hfull, hfullv⟩ := ok_of_spec (Usize.sub_spec (x := len) (y := i) hi_le)
  dsimp only
  rw [hi, bind_ok, hfull, bind_ok]
  obtain ⟨st1, pos, hloop0, hpos⟩ := hl0 full (by omega) (by omega) full.val st0 0#usize (by simp) (by simp) (by simp)
  rw [hloop0, bind_ok]
  simp only [Aeneas.Std.uncurry, lift, bind_ok]
  have hshl : (UScalar.cast .U64 (len &&& 255#usize) <<< 56#i32) ⦃ _ => True ⦄ := by step*
  obtain ⟨last0, hlast0, -⟩ := ok_of_spec hshl
  rw [hlast0, bind_ok]
  obtain ⟨last1, hlast1⟩ := hl1 len pos hlen (by omega) (by omega) (len.val - pos.val) last0 0#usize (by simp; omega) (by simp)
  rw [hlast1, bind_ok]
  obtain ⟨st2, hst2⟩ := siphash_compress_total st1 last1
  rw [hst2, bind_ok]
  exact siphash_finalize_total st2

private theorem siphash24_spec (k0 k1 : U64) (message : Slice U8) :
    siphash.siphash24 k0 k1 message ⦃ _ => True ⦄ := by
  obtain ⟨tag, htag⟩ := siphash24_total k0 k1 message
  simp [htag]

private theorem put_address_v4_total (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    ∃ pos' out', endpoints.put_address out pos (.V4 a) = ok (pos', out') ∧
      pos'.val = pos.val + 5 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 4 - i.val ≤ k →
      ∃ o', endpoints.put_address_loop0 o pos a i = ok o' := by
    intro k; induction k with
    | zero =>
      intro o i hk
      unfold endpoints.put_address_loop0; rw [loop]
      unfold endpoints.put_address_loop0.body
      have hnot : ¬ (i < 4#usize) := by intro h; have : i.val < 4 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold endpoints.put_address_loop0; rw [loop]
      unfold endpoints.put_address_loop0.body
      by_cases hlt : i < 4#usize
      · have hlt_v : i.val < 4 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (cont (a1, i4)) : Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold endpoints.put_address; dsimp only
  obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec out pos 4#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 4 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 5#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_address_v6_total (out : Array U8 40#usize) (pos : Usize) (a : Array U8 16#usize)
    (hpos : pos.val + 17 ≤ 40) :
    ∃ pos' out', endpoints.put_address out pos (.V6 a) = ok (pos', out') ∧
      pos'.val = pos.val + 17 := by
  have hloop : ∀ k (o : Array U8 40#usize) (i : Usize), 16 - i.val ≤ k →
      ∃ o', endpoints.put_address_loop1 o pos a i = ok o' := by
    intro k; induction k with
    | zero =>
      intro o i hk
      unfold endpoints.put_address_loop1; rw [loop]
      unfold endpoints.put_address_loop1.body
      have hnot : ¬ (i < 16#usize) := by intro h; have : i.val < 16 := h; omega
      simp [hnot]
    | succ k ih =>
      intro o i hk
      unfold endpoints.put_address_loop1; rw [loop]
      unfold endpoints.put_address_loop1.body
      by_cases hlt : i < 16#usize
      · have hlt_v : i.val < 16 := hlt
        have hb : (do
            let i1 ← Array.index_usize a i
            let i2 ← pos + 1#usize
            let i3 ← i2 + i
            let a1 ← Array.update o i3 i1
            let i4 ← i + 1#usize
            (ok (cont (a1, i4)) : Result (ControlFlow ((Array U8 40#usize) × Usize) (Array U8 40#usize))))
            ⦃ r => ∃ o' i', r = cont (o', i') ∧ i'.val = i.val + 1 ⦄ := by
          step*
        obtain ⟨r, hr, o', i', hr_eq, hi'⟩ := ok_of_spec hb
        simp only [hlt, ↓reduceIte, hr, hr_eq, bind_ok]
        exact ih o' i' (by omega)
      · simp [hlt]
  unfold endpoints.put_address; dsimp only
  obtain ⟨a1, ha1, -⟩ := ok_of_spec (Array.update_spec out pos 16#u8 (by simp; omega))
  obtain ⟨o1, ho1⟩ := hloop 16 a1 0#usize (by decide)
  obtain ⟨p1, hp1, hp1v⟩ := ok_of_spec (UScalar.add_spec (x := pos) (y := 17#usize) (by scalar_tac))
  rw [ha1, bind_ok, ho1, bind_ok, hp1, bind_ok]
  exact ⟨p1, o1, rfl, by simpa using hp1v⟩

private theorem put_address_v4_spec (out : Array U8 40#usize) (pos : Usize) (a : Array U8 4#usize)
    (hpos : pos.val + 5 ≤ 40) :
    endpoints.put_address out pos (.V4 a) ⦃ r => r.1.val = pos.val + 5 ⦄ := by
  obtain ⟨p', o', hr, hp'⟩ := put_address_v4_total out pos a hpos
  simp [hr, hp']

private theorem put_address_v6_spec (out : Array U8 40#usize) (pos : Usize) (a : Array U8 16#usize)
    (hpos : pos.val + 17 ≤ 40) :
    endpoints.put_address out pos (.V6 a) ⦃ r => r.1.val = pos.val + 17 ⦄ := by
  obtain ⟨p', o', hr, hp'⟩ := put_address_v6_total out pos a hpos
  simp [hr, hp']

private theorem put_port_spec (out : Array U8 40#usize) (pos : Usize) (port : U16)
    (hpos : pos.val + 2 ≤ 40) :
    endpoints.put_port out pos port ⦃ r => r.1.val = pos.val + 2 ⦄ := by
  unfold endpoints.put_port
  step*

theorem endpoint_4tuple_hash_total (key : Array U8 32#usize) (domain : U8)
    (l : addresses.Address) (lp : U16) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.endpoint_4tuple_hash key domain l lp r rp = ok v := by
  have hspec : endpoints.endpoint_4tuple_hash key domain l lp r rp ⦃ _ => True ⦄ := by
    unfold endpoints.endpoint_4tuple_hash
    step with siphash_fold_key_spec as ⟨kk⟩
    rcases kk with ⟨k0, k1⟩
    cases l with
    | V4 la =>
      cases r with
      | V4 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_2blocks_spec
      | V6 ra =>
        step*
        step with put_address_v4_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_port_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_address_v6_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step with put_port_spec as ⟨x4, hx4⟩
        rcases x4 with ⟨p4, m5⟩
        dsimp only at hx4 ⊢
        step*
        step with siphash24_spec
    | V6 la =>
      cases r with
      | V4 ra =>
        step*
        step with put_address_v6_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_port_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_address_v4_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step with put_port_spec as ⟨x4, hx4⟩
        rcases x4 with ⟨p4, m5⟩
        dsimp only at hx4 ⊢
        step*
        step with siphash24_spec
      | V6 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_5blocks_spec
  obtain ⟨v, hv, -⟩ := ok_of_spec hspec
  exact ⟨v, hv⟩

theorem isn_hash_total (key : Array U8 32#usize)
    (l : addresses.Address) (lp : U16) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.isn_hash key l lp r rp = ok v :=
  endpoint_4tuple_hash_total key endpoints.DOMAIN_ISN l lp r rp

theorem ts_offset_hash_total (key : Array U8 32#usize)
    (l : addresses.Address) (lp : U16) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.ts_offset_hash key l lp r rp = ok v :=
  endpoint_4tuple_hash_total key endpoints.DOMAIN_TS_OFFSET l lp r rp

theorem port_hash_total (key : Array U8 32#usize)
    (l : addresses.Address) (r : addresses.Address) (rp : U16) :
    ∃ v : U32, endpoints.port_hash key l r rp = ok v := by
  have hspec : endpoints.port_hash key l r rp ⦃ _ => True ⦄ := by
    unfold endpoints.port_hash
    step with siphash_fold_key_spec as ⟨kk⟩
    rcases kk with ⟨k0, k1⟩
    cases l with
    | V4 la =>
      cases r with
      | V4 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_2blocks_spec
      | V6 ra =>
        step*
        step with put_address_v4_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_address_v6_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_port_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step*
        step with siphash24_spec
    | V6 la =>
      cases r with
      | V4 ra =>
        step*
        step with put_address_v6_spec as ⟨x1, hx1⟩
        rcases x1 with ⟨p1, m2⟩
        dsimp only at hx1 ⊢
        step with put_address_v4_spec as ⟨x2, hx2⟩
        rcases x2 with ⟨p2, m3⟩
        dsimp only at hx2 ⊢
        step with put_port_spec as ⟨x3, hx3⟩
        rcases x3 with ⟨p3, m4⟩
        dsimp only at hx3 ⊢
        step*
        step with siphash24_spec
      | V6 ra =>
        simp only [lift, bind_ok]
        step*
        step with siphash24_5blocks_spec
  obtain ⟨v, hv, -⟩ := ok_of_spec hspec
  exact ⟨v, hv⟩

#print axioms siphash_fold_key_total
#print axioms siphash24_total
#print axioms endpoint_4tuple_hash_total
#print axioms isn_hash_total
#print axioms ts_offset_hash_total
#print axioms port_hash_total
#print axioms select_port_work
#print axioms table_find_work
#print axioms is_v4_spec
#print axioms same_spec
#print axioms is_group_spec
#print axioms binding_same_spec
#print axioms binding_clone_spec
#print axioms binding_eq_spec
#print axioms overlaps_spec
#print axioms exact_pure
#print axioms overlapping_pure
#print axioms new_spec
#print axioms default_spec
#print axioms find_spec
#print axioms lookup_spec
#print axioms conflicts_spec
#print axioms binding_spec
#print axioms get_spec
#print axioms get_mut_spec
#print axioms insert_spec
#print axioms remove_spec
#print axioms suitable_pure
#print axioms select_port_spec
#print axioms select_port_unordered_spec
#print axioms bind_result_foreign_spec
#print axioms bind_result_named_spec
#print axioms bind_result_zero_spec
#print axioms bind_result_zero_unordered_spec
#print axioms bind_result_spec
#print axioms select_port_exhausted

end EndpointsProofs
