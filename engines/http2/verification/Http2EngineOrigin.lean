import Http2EngineUri
import Http2EngineOriginSpec

/-! # `fields::origin_key` against the spec's `originKey`

The engine writes the origin key of a `:authority` or Host value into
caller scratch (`fields.rs`, `origin_key`): first the normalized authority
(`normalize`), then the key (`put_host`, `put_decimal`, `put_copy`). This
file proves what each step writes, against the octet form of the spec's
`originKey` in `Http2EngineOriginSpec` (`keyB`).

`Wrote s s' a w`: the scratch `s'` is `s` with the octets `w` written from
`a`, and nothing else changed. `Puts r s a w`: the step `r` returns the end
`a + w.length` and such a scratch.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineArena Http2EngineClassify Http2EngineSection Http2EngineUri
open Http2EngineOriginSpec Http2EngineSplit

namespace Http2EngineOrigin

/-! ## Writing into scratch -/

/-- `s'` is `s` with `w` written from `a`, and nothing else changed. -/
def Wrote (s s' : Slice U8) (a : Nat) (w : List U8) : Prop :=
  s'.val.length = s.val.length ∧ a + w.length ≤ s.val.length ∧
    seg s' a (a + w.length) = w ∧ ∀ i, (i < a ∨ a + w.length ≤ i) → s'.val[i]? = s.val[i]?

/-- The step `r` writes `w` from `a` into `s` and returns where it ends. -/
def Puts (r : Result (Usize × Slice U8)) (s : Slice U8) (a : Nat) (w : List U8) : Prop :=
  ∃ (n : Usize) (s' : Slice U8), r = ok (n, s') ∧ n.val = a + w.length ∧ Wrote s s' a w

theorem wrote_nil (s : Slice U8) (a : Nat) (h : a ≤ s.val.length) : Wrote s s a [] := by
  refine ⟨rfl, by simpa using h, ?_, fun _ _ => rfl⟩
  simp [seg]

theorem seg_append_split (s : Slice U8) (a b c : Nat) (hab : a ≤ b) (hbc : b ≤ c) :
    seg s a c = seg s a b ++ seg s b c := by
  simp only [seg]
  rw [show c - a = (b - a) + (c - b) by omega, List.take_add, List.drop_drop]
  congr 3; omega

theorem seg_congr (s s' : Slice U8) (a b : Nat) (_hl : s'.val.length = s.val.length)
    (h : ∀ i, a ≤ i → i < b → s'.val[i]? = s.val[i]?) : seg s' a b = seg s a b := by
  apply List.ext_getElem?
  intro k
  simp only [seg, List.getElem?_take, List.getElem?_drop]
  split
  · exact h _ (by omega) (by omega)
  · rfl

theorem wrote_trans (s1 s2 s3 : Slice U8) (a : Nat) (w1 w2 : List U8)
    (h1 : Wrote s1 s2 a w1) (h2 : Wrote s2 s3 (a + w1.length) w2) :
    Wrote s1 s3 a (w1 ++ w2) := by
  obtain ⟨l1, r1, g1, f1⟩ := h1
  obtain ⟨l2, r2, g2, f2⟩ := h2
  unfold Wrote
  simp only [List.length_append]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · rw [seg_append_split s3 a (a + w1.length) _ (by omega) (by omega), ← Nat.add_assoc, g2]
    rw [seg_congr s2 s3 a (a + w1.length) (by omega)
      (fun i _ hi => f2 i (Or.inl hi)), g1]
  · intro i hi
    rw [f2 i (by omega), f1 i (by omega)]

theorem put_spec (s : Slice U8) (a : Usize) (b : U8) (h : a.val < s.val.length) :
    Puts (fictionet_engine_http2.fields.put s a b) s a.val [b] := by
  unfold fictionet_engine_http2.fields.put
  have hlt : a < Slice.len s := by
    rw [UScalar.lt_equiv]; simpa using h
  have hs : s.val.length ≤ Usize.max := s.property
  obtain ⟨n, hn, hnv⟩ := usize_add a 1#usize (by
    simp; omega)
  simp only [hlt, ↓reduceIte, Slice.update, List.getElem?_eq_getElem h, bind_ok, hn]
  refine ⟨n, _, rfl, by simpa using hnv, ?_⟩
  refine ⟨by simp, by simp; omega, ?_, ?_⟩
  · simp only [List.length_singleton]
    rw [seg_cons _ a.val (a.val + 1) (by omega) (by simp; omega), seg_nil _ _ _ le_rfl]
    simp
  · intro i hi
    simp only [List.length_singleton] at hi
    simp [List.getElem?_set]
    omega


/-! ## Octet tests against the spec's -/

/-- The spec's case fold of one octet (`Interface.lower` maps it). -/
def lowerU (b : UInt8) : UInt8 :=
  if 65 ≤ b.toNat && b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

theorem lower_map (bs : List UInt8) : Http2Spec.Interface.lower bs = bs.map lowerU := rfl

theorem lowerByte_octet (x : U8) : octet (HttpSemantics.lowerByte x) = lowerU (octet x) := by
  apply u8_all (fun x => octet (HttpSemantics.lowerByte x) = lowerU (octet x))
  decide +kernel

theorem hexdig_octet (x : U8) :
    HttpSemantics.hexdig x = (Http2Spec.Interface.hexValue (octet x)).isSome := by
  apply u8_all (fun x => HttpSemantics.hexdig x =
    (Http2Spec.Interface.hexValue (octet x)).isSome)
  decide +kernel

theorem marks_unreserved_spec : Http2Spec.Interface.ascii "-._~" = [45, 46, 95, 126] := by
  decide +kernel

theorem unreserved_octet (x : U8) :
    HttpSemantics.unreserved x = Http2Spec.Interface.unreserved (octet x) := by
  unfold Http2Spec.Interface.unreserved
  rw [marks_unreserved_spec]
  apply u8_all (fun x => HttpSemantics.unreserved x = _)
  decide +kernel

theorem hex_value_spec (x : U8) (h : HttpSemantics.hexdig x = true) :
    ∃ v : U32, fictionet_engine_http2.fields.hex_value x = ok v ∧
      Http2Spec.Interface.hexValue (octet x) = some v.val := by
  have hx : x.val < 256 := by have := x.hBounds; simpa using this
  unfold fictionet_engine_http2.fields.hex_value
  rw [digit_sem]
  simp only [HttpSemantics.hexdig, HttpSemantics.digit, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  simp only [HttpSemantics.digit, Http2Spec.Interface.hexValue, octet_toNat, bind_ok]
  by_cases hd : 48 ≤ x.val ∧ x.val ≤ 57
  · obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := 48#u8) (by simp; omega))
    have hd2 : (decide (48 ≤ x.val) && decide (x.val ≤ 57)) = true := by simp; omega
    have hk : (48#u8 : U8).val = 48 := rfl
    simp only [hd2, ↓reduceIte, hi, bind_ok]
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.cast_val_eq]; simp [hiv.1, hk]; omega
  · have hd' : (decide (48 ≤ x.val) && decide (x.val ≤ 57)) = false := by simp; omega
    simp only [hd', Bool.false_eq_true, ↓reduceIte]
    by_cases hl : 97 ≤ x.val ∧ x.val ≤ 102
    · have hc : ((97#u8 : U8) ≤ x && x ≤ (102#u8 : U8)) = true := by
        simp [UScalar.le_equiv]; omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := 87#u8) (by simp; omega))
      simp only [hc, ↓reduceIte, hi, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hk : (87#u8 : U8).val = 87 := rfl
      rw [UScalar.cast_val_eq]; simp [hiv.1, hk, hl]; omega
    · have hc : ((97#u8 : U8) ≤ x && x ≤ (102#u8 : U8)) = false := by
        simp [UScalar.le_equiv]; omega
      have hu : 65 ≤ x.val ∧ x.val ≤ 70 := by omega
      obtain ⟨i, hi, hiv⟩ := ok_of_spec (UScalar.sub_spec (x := x) (y := 55#u8) (by simp; omega))
      simp only [hc, Bool.false_eq_true, ↓reduceIte, hi, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hk : (55#u8 : U8).val = 55 := rfl
      rw [UScalar.cast_val_eq]; simp [hiv.1, hk, hl, hu]; omega


/-! ## `normalize`: RFC 3986 section 6.2.2 -/

open Http2Spec.Interface in
/-- What `normalize` writes for the octets `l` (`originKey`'s `normalized`). -/
def normOf (l : List U8) : List UInt8 := lower (percentNormalize (l.map octet))

theorem lowerU_idem : ∀ b : UInt8, lowerU (lowerU b) = lowerU b := by decide

theorem lowerU_37 : lowerU 37 = 37 := rfl

open Http2Spec.Interface in
theorem pn_other (c : UInt8) (rest : List UInt8) (h : c ≠ 37) :
    percentNormalize (c :: rest) = c :: percentNormalize rest := by
  rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp [percentNormalize, h]

open Http2Spec.Interface in
theorem pn_short (rest : List UInt8) (h : rest.length < 2) :
    percentNormalize (37 :: rest) = 37 :: percentNormalize rest := by
  rcases rest with _ | ⟨a, _ | ⟨b, rest⟩⟩
  · rfl
  · rfl
  · simp at h

theorem u8_ne_37 (x : U8) (h : x ≠ 37#u8) : octet x ≠ 37 := by
  intro e; apply h
  apply UScalar.eq_of_val_eq
  have := congrArg UInt8.toNat e
  rw [octet_toNat] at this; simpa using this

theorem octet_37 : octet 37#u8 = 37 := rfl

theorem room_of (s : Slice U8) (a : Nat) (w : List U8) (h : Wrote s s a w) : a + w.length ≤ s.val.length :=
  h.2.1


theorem hexValue_lt (b : UInt8) (v : Nat) (h : Http2Spec.Interface.hexValue b = some v) : v < 16 := by
  unfold Http2Spec.Interface.hexValue at h
  split at h
  · simp at h; rename_i hc; simp at hc; omega
  split at h
  · simp at h; rename_i hc; simp at hc; omega
  split at h
  · simp at h; rename_i hc; simp at hc; omega
  · simp at h

theorem lowerByte_37 : HttpSemantics.lowerByte 37#u8 = 37#u8 := rfl



/-- Writing one octet then `w`. -/
theorem wrote_cons (s s1 s2 : Slice U8) (a : Nat) (b : U8) (w : List U8)
    (h1 : Wrote s s1 a [b]) (h2 : Wrote s1 s2 (a + 1) w) : Wrote s s2 a (b :: w) :=
  wrote_trans s s1 s2 a [b] w h1 h2

open Http2Spec.Interface in
theorem norm_other (x : U8) (l : List U8) (h : octet x ≠ 37 ∨ l.length < 2) :
    normOf (x :: l) = lowerU (octet x) :: normOf l := by
  unfold normOf
  rcases h with h | h
  · rw [List.map_cons, pn_other _ _ h]; rfl
  · by_cases hx : octet x = 37
    · rw [List.map_cons, hx, pn_short _ (by simpa using h)]; rfl
    · rw [List.map_cons, pn_other _ _ hx]; rfl

open Http2Spec.Interface in
theorem norm_hex (x0 x1 x2 : U8) (l : List U8) (h0 : octet x0 = 37) (a b : Nat)
    (ha : hexValue (octet x1) = some a) (hb : hexValue (octet x2) = some b) :
    normOf (x0 :: x1 :: x2 :: l) =
      (if unreserved (UInt8.ofNat (16 * a + b)) then [lowerU (UInt8.ofNat (16 * a + b))]
        else [37, lowerU (octet x1), lowerU (octet x2)]) ++ normOf l := by
  unfold normOf
  simp only [List.map_cons, h0, percentNormalize, ha, hb]
  split <;> simp [lower_map, lowerU_idem, lowerU_37]

open Http2Spec.Interface in
theorem norm_bad (x0 x1 x2 : U8) (l : List U8) (h0 : octet x0 = 37)
    (h : ¬ ((hexValue (octet x1)).isSome ∧ (hexValue (octet x2)).isSome)) :
    normOf (x0 :: x1 :: x2 :: l) = [37, lowerU (octet x1), lowerU (octet x2)] ++ normOf l := by
  unfold normOf
  simp only [List.map_cons, h0, percentNormalize]
  cases h1 : hexValue (octet x1) <;> cases h2 : hexValue (octet x2) <;>
    simp_all [lower_map, lowerU_37]

theorem normalize_loop_spec (o : Slice U8) (e : Usize) (he : e.val ≤ o.val.length) :
    ∀ (n : Nat) (k out : Usize) (s : Slice U8), e.val - k.val ≤ n → k.val ≤ e.val →
      out.val + (normOf (seg o k.val e.val)).length ≤ s.val.length →
      ∃ w, Puts (fictionet_engine_http2.fields.normalize_loop o e s out k) s out.val w ∧
        w.map octet = normOf (seg o k.val e.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k out s hn hke hroom
    rw [fictionet_engine_http2.fields.normalize_loop]
    by_cases hlt : k < e
    · have hltv : k.val < e.val := (UScalar.lt_equiv _ _).mp hlt
      have ho : o.val.length ≤ Usize.max := o.property
      have hs : s.val.length ≤ Usize.max := s.property
      obtain ⟨i, hi, hiv⟩ := usize_sub e k (by omega)
      have hcons := seg_cons o _ _ hltv he
      by_cases hp : o.val[k.val]'(by omega) = 37#u8 ∧ 3 ≤ e.val - k.val
      · obtain ⟨h37, h3⟩ := hp
        have h3i : 3 ≤ i.val := by rw [hiv]; exact h3
        obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; omega)
        obtain ⟨k2, hk2, hk2v⟩ := usize_add k 2#usize (by simp; omega)
        obtain ⟨k3, hk3, hk3v⟩ := usize_add k 3#usize (by simp; omega)
        have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
        have hk2v' : k2.val = k.val + 2 := by simpa using hk2v
        have hk3v' : k3.val = k.val + 3 := by simpa using hk3v
        have hseg3 : seg o k.val e.val = o.val[k.val]'(by omega) ::
            o.val[k1.val]'(by omega) :: o.val[k2.val]'(by omega) :: seg o k3.val e.val := by
          rw [hcons, seg_cons o (k.val + 1) e.val (by omega) he,
            seg_cons o (k.val + 1 + 1) e.val (by omega) he]
          simp only [hk1v', hk2v', hk3v']
        have h0 : octet (o.val[k.val]'(by omega)) = 37 := by rw [h37]; rfl
        have hroom' := hroom
        rw [hseg3] at hroom' ⊢
        have hgo : ∀ (w0 : List U8) (s1 : Slice U8) (n1 : Usize),
            n1.val = out.val + w0.length → Wrote s s1 out.val w0 →
            w0.map octet ++ normOf (seg o k3.val e.val) = normOf (seg o k.val e.val) →
            ∃ w n2 s2, fictionet_engine_http2.fields.normalize_loop o e s1 n1 k3 = ok (n2, s2) ∧
              n2.val = out.val + (w0 ++ w).length ∧ Wrote s s2 out.val (w0 ++ w) ∧
              (w0 ++ w).map octet = normOf (seg o k.val e.val) := by
          intro w0 s1 n1 hn1 w1 hw0
          rw [hseg3] at hw0
          have hl : n1.val + (normOf (seg o k3.val e.val)).length ≤ s1.val.length := by
            rw [w1.1, hn1]
            have := congrArg List.length hw0
            simp only [List.length_append, List.length_map] at this
            omega
          obtain ⟨w, ⟨n2, s2, hr, hn2, w2⟩, hw⟩ := ih (e.val - k3.val) (by omega) k3 n1 s1 le_rfl
            (by omega) hl
          refine ⟨w, n2, s2, hr, by rw [hn2, hn1]; simp; omega,
            wrote_trans s s1 s2 _ w0 w w1 (by rw [← hn1]; exact w2), ?_⟩
          rw [List.map_append, hw, hseg3]; exact hw0
        -- the three octets "%", x, y, case-folded
        have three : out.val + 3 ≤ s.val.length → ∃ (n1 n2 n3 : Usize) (s1 s2 s3 : Slice U8),
            fictionet_engine_http2.fields.put s out 37#u8 = ok (n1, s1) ∧
            fictionet_engine_http2.fields.put s1 n1
              (HttpSemantics.lowerByte (o.val[k1.val]'(by omega))) = ok (n2, s2) ∧
            fictionet_engine_http2.fields.put s2 n2
              (HttpSemantics.lowerByte (o.val[k2.val]'(by omega))) = ok (n3, s3) ∧
            n3.val = out.val + 3 ∧ Wrote s s3 out.val [37#u8,
              HttpSemantics.lowerByte (o.val[k1.val]'(by omega)),
              HttpSemantics.lowerByte (o.val[k2.val]'(by omega))] := by
          intro hr3
          obtain ⟨n1, s1, hp1, hn1, w1⟩ := put_spec s out 37#u8 (by omega)
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn1
          obtain ⟨n2, s2, hp2, hn2, w2⟩ := put_spec s1 n1
            (HttpSemantics.lowerByte (o.val[k1.val]'(by omega))) (by rw [w1.1]; omega)
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn2
          obtain ⟨n3, s3, hp3, hn3, w3⟩ := put_spec s2 n2
            (HttpSemantics.lowerByte (o.val[k2.val]'(by omega))) (by rw [w2.1, w1.1]; omega)
          simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn3
          refine ⟨n1, n2, n3, s1, s2, s3, hp1, hp2, hp3, by omega, ?_⟩
          exact wrote_cons _ _ _ _ _ _ w1 (wrote_cons _ _ _ _ _ _ (by rw [← hn1]; exact w2)
            (by rw [show out.val + 1 + 1 = n2.val by omega]; exact w3))
        have hmap3 : ∀ rest : List U8, [37#u8, HttpSemantics.lowerByte (o.val[k1.val]'(by omega)),
            HttpSemantics.lowerByte (o.val[k2.val]'(by omega))].map octet ++ rest.map octet =
            [37, lowerU (octet (o.val[k1.val]'(by omega))),
              lowerU (octet (o.val[k2.val]'(by omega)))] ++ rest.map octet := by
          intro rest; simp [lowerByte_octet, octet_37]
        have hcode : ∀ x : U8, (HttpSemantics.hexdig x) = (Http2Spec.Interface.hexValue (octet x)).isSome :=
          hexdig_octet
        by_cases hh : HttpSemantics.hexdig (o.val[k1.val]'(by omega)) = true ∧
            HttpSemantics.hexdig (o.val[k2.val]'(by omega)) = true
        · obtain ⟨hh1, hh2⟩ := hh
          obtain ⟨v1, hv1, hv1s⟩ := hex_value_spec _ hh1
          obtain ⟨v2, hv2, hv2s⟩ := hex_value_spec _ hh2
          have hl1 := hexValue_lt _ _ hv1s
          have hl2 := hexValue_lt _ _ hv2s
          have hu32 : U32.max = 4294967295 := by simp [U32.max, U32.numBits]
          obtain ⟨m, hm, hmv⟩ := ok_of_spec (UScalar.mul_spec (x := v1) (y := 16#u32)
            (by simp; omega))
          obtain ⟨a6, ha6, ha6v⟩ := ok_of_spec (UScalar.add_spec (x := m) (y := v2)
            (by simp [hmv]; omega))
          have hd : octet (UScalar.cast .U8 a6) = UInt8.ofNat (16 * v1.val + v2.val) := by
            apply UInt8.toNat_inj.mp
            rw [octet_toNat, UScalar.cast_val_eq]
            simp [ha6v, hmv]
            omega
          have hnh := norm_hex _ _ _ (seg o k3.val e.val) h0 v1.val v2.val hv1s hv2s
          by_cases hu : HttpSemantics.unreserved (UScalar.cast .U8 a6) = true
          · have hu' : Http2Spec.Interface.unreserved (UInt8.ofNat (16 * v1.val + v2.val)) = true := by
              rw [← hd, ← unreserved_octet]; exact hu
            rw [hnh] at hroom'
            simp only [hu', ↓reduceIte, List.length_append, List.length_cons, List.length_nil] at hroom'
            obtain ⟨n1, s1, hp1, hn1, w1⟩ :=
              put_spec s out (HttpSemantics.lowerByte (UScalar.cast .U8 a6)) (by omega)
            obtain ⟨w, n4, s4, hr, hn4, w4, hw⟩ := hgo _ s1 n1 hn1 w1
              (by rw [hseg3, hnh]; simp only [hu', ↓reduceIte, List.map_cons, List.map_nil,
                lowerByte_octet, hd, List.singleton_append])
            refine ⟨_, ⟨n4, s4, ?_, hn4, w4⟩, by rw [hseg3] at hw; exact hw⟩
            simp [hk1, sindex_ok o k1 (by omega), hk2, sindex_ok o k2 (by omega), hexdig_sem, hh1,
              hh2, hv1, hm, hv2, ha6, lift, unreserved_sem, hu, lower_spec]
            rw [hp1]; simp [hk3, hr]
            simp [hltv, sindex_ok o k (by omega), hi, h37, h3i]
          · have hu' : Http2Spec.Interface.unreserved (UInt8.ofNat (16 * v1.val + v2.val)) = false := by
              rw [← hd, ← unreserved_octet]; simpa using hu
            rw [hnh] at hroom'
            simp only [hu', Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
              List.length_nil] at hroom'
            obtain ⟨n1, n2, n3, s1, s2, s3, hp1, hp2, hp3, hn3, w3⟩ := three (by omega)
            obtain ⟨w, n4, s4, hr, hn4, w4, hw⟩ := hgo _ s3 n3 (by simpa using hn3) w3
              (by rw [hseg3, hnh]; simp only [hu', Bool.false_eq_true, ↓reduceIte, List.map_cons,
                List.map_nil, lowerByte_octet, octet_37, List.cons_append, List.nil_append])
            refine ⟨_, ⟨n4, s4, ?_, hn4, w4⟩, by rw [hseg3] at hw; exact hw⟩
            simp [hk1, sindex_ok o k1 (by omega), hk2, sindex_ok o k2 (by omega), hexdig_sem, hh1,
              hh2, hv1, hm, hv2, ha6, lift, unreserved_sem, hu, lower_spec]
            rw [hp1]; simp; rw [hp2]; simp; rw [hp3]; simp [hk3, hr]
            simp [hltv, sindex_ok o k (by omega), hi, h37, h3i]
        · have hnb := norm_bad _ (o.val[k1.val]'(by omega)) (o.val[k2.val]'(by omega))
            (seg o k3.val e.val) h0 (by rw [← hcode, ← hcode]; exact hh)
          rw [hnb] at hroom'
          simp only [List.length_append, List.length_cons, List.length_nil] at hroom'
          obtain ⟨n1, n2, n3, s1, s2, s3, hp1, hp2, hp3, hn3, w3⟩ := three (by omega)
          obtain ⟨w, n4, s4, hr, hn4, w4, hw⟩ := hgo _ s3 n3 (by simpa using hn3) w3
            (by rw [hseg3, hnb]; simp [lowerByte_octet, octet_37])
          refine ⟨_, ⟨n4, s4, ?_, hn4, w4⟩, by rw [hseg3] at hw; exact hw⟩
          have hnh : ¬ (HttpSemantics.hexdig (o.val[k1.val]'(by omega)) = true ∧
            HttpSemantics.hexdig (o.val[k2.val]'(by omega)) = true) := hh
          simp only [hlt, ↓reduceIte, sindex_ok o k (by omega), bind_ok, hi]
          simp only [h37]
          simp [hk1, sindex_ok o k1 (by omega), hk2, sindex_ok o k2 (by omega), hexdig_sem, hnh,
            h3i, lower_spec]
          rw [hp1]; simp; rw [hp2]; simp; rw [hp3]; simp [hk3, hr]
      · have hnorm : normOf (seg o k.val e.val) =
            lowerU (octet (o.val[k.val]'(by omega))) :: normOf (seg o (k.val + 1) e.val) := by
          rw [hcons]; apply norm_other
          by_cases h37 : o.val[k.val]'(by omega) = 37#u8
          · right; rw [seg_length o _ _ he]
            have h3 : ¬ 3 ≤ e.val - k.val := fun h => hp ⟨h37, h⟩
            omega
          · left; exact u8_ne_37 _ h37
        rw [hnorm] at hroom ⊢
        simp only [List.length_cons] at hroom
        obtain ⟨n1, s1, hp1, hn1, w1⟩ :=
          put_spec s out (HttpSemantics.lowerByte (o.val[k.val]'(by omega))) (by omega)
        obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; omega)
        simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn1
        have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
        obtain ⟨w, ⟨n2, s2, hr, hn2, w2⟩, hw⟩ := ih (e.val - k1.val) (by omega) k1 n1
          s1 le_rfl (by omega) (by rw [w1.1, hk1v', hn1]; omega)
        rw [hk1v'] at hw
        refine ⟨HttpSemantics.lowerByte (o.val[k.val]'(by omega)) :: w,
          ⟨n2, s2, ?_, by rw [hn2, hn1]; simp; omega, wrote_cons s s1 s2 _ _ _ w1 (by rw [← hn1]; exact w2)⟩, ?_⟩
        · by_cases h37 : o.val[k.val]'(by omega) = 37#u8
          · have h3 : ¬ 3 ≤ i.val := by rw [hiv]; exact fun h => hp ⟨h37, h⟩
            simp [hlt, sindex_ok o k (by omega), hi, h37, h3, lower_spec, hk1]
            rw [← h37, hp1]; simp [hr]
          · simp [hlt, sindex_ok o k (by omega), hi, h37, lower_spec, hk1]
            rw [hp1]; simp [hr]
        · rw [List.map_cons, hw, lowerByte_octet]
    · have hge : e.val ≤ k.val := by have := (UScalar.lt_equiv k e).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      refine ⟨[], ⟨out, s, rfl, by simp, wrote_nil s _ (by omega)⟩, ?_⟩
      rw [seg_nil o _ _ hge]
      rfl


/-! ## Copies within scratch -/

theorem seg_wrote (s s' : Slice U8) (a : Nat) (w : List U8) (h : Wrote s s' a w) (x y : Nat)
    (hy : y ≤ a) : seg s' x y = seg s x y :=
  seg_congr s s' x y h.1 (fun i _ hi => h.2.2.2 i (Or.inl (by omega)))

theorem put_copy_loop_spec (t : Usize) :
    ∀ (n : Nat) (k out : Usize) (s : Slice U8), t.val - k.val ≤ n → k.val ≤ t.val →
      t.val ≤ out.val → out.val + (t.val - k.val) ≤ s.val.length →
      Puts (fictionet_engine_http2.fields.put_copy_loop s t out k) s out.val
        (seg s k.val t.val) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k out s hn hk hta hroom
    rw [fictionet_engine_http2.fields.put_copy_loop]
    by_cases hlt : k < t
    · have hltv : k.val < t.val := (UScalar.lt_equiv _ _).mp hlt
      have hs : s.val.length ≤ Usize.max := s.property
      obtain ⟨n1, s1, hp1, hn1, w1⟩ := put_spec s out (s.val[k.val]'(by omega)) (by omega)
      simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn1
      obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; omega)
      have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
      obtain ⟨n2, s2, hr, hn2, w2⟩ := ih (t.val - k1.val) (by omega) k1 n1 s1 le_rfl (by omega)
        (by omega) (by rw [w1.1]; omega)
      have hseg : seg s k.val t.val = s.val[k.val]'(by omega) :: seg s1 k1.val t.val := by
        rw [seg_cons s _ _ hltv (by omega), hk1v', seg_wrote s s1 out.val _ w1 _ _ hta]
      refine ⟨n2, s2, ?_, ?_, ?_⟩
      · simp only [hlt, ↓reduceIte, sindex_ok s k (by omega), bind_ok]
        rw [hp1]; simp [hk1, hr]
      · rw [hn2, hn1, hseg]; simp; omega
      · rw [hseg]; exact wrote_cons s s1 s2 _ _ _ w1 (by rw [← hn1]; exact w2)
    · have hge : t.val ≤ k.val := by have := (UScalar.lt_equiv k t).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      rw [seg_nil s _ _ hge]
      exact ⟨out, s, rfl, by simp, wrote_nil s _ (by omega)⟩

/-- RFC 3986 section 6.2.3: `put_copy` copies `scratch[from..to]` to `at`. -/
theorem put_copy_spec (s : Slice U8) (fr t a : Usize) (hft : fr.val ≤ t.val)
    (hta : t.val ≤ a.val) (hroom : a.val + (t.val - fr.val) ≤ s.val.length) :
    Puts (fictionet_engine_http2.fields.put_copy s fr t a) s a.val (seg s fr.val t.val) :=
  put_copy_loop_spec t _ fr a s le_rfl hft hta hroom

/-! ## Characters as UTF-8 (`uriString`, then `ascii`) -/

theorem octet_lt (b : U8) : (octet b < 128) = (b < 128#u8) := by
  apply u8_all (fun b => (octet b < 128) = (b < 128#u8))
  decide +kernel

theorem latin1_high_octet : ∀ b : U8, ¬ b < 128#u8 →
    latin1 (octet b) = [octet (192#u8 ||| (⟨b.bv >>> 6⟩ : U8)),
      octet (128#u8 ||| (b &&& 63#u8))] := by
  intro b
  apply u8_all (fun b => ¬ b < 128#u8 → latin1 (octet b) = [octet (192#u8 ||| (⟨b.bv >>> 6⟩ : U8)),
      octet (128#u8 ||| (b &&& 63#u8))])
  decide +kernel

theorem latin1_low_octet : ∀ b : U8, b < 128#u8 → latin1 (octet b) = [octet b] := by
  intro b
  apply u8_all (fun b => b < 128#u8 → latin1 (octet b) = [octet b])
  decide +kernel

theorem put_char_spec (s : Slice U8) (a : Usize) (b : U8)
    (h : a.val + (latin1 (octet b)).length ≤ s.val.length) :
    ∃ w, Puts (fictionet_engine_http2.fields.put_char s a b) s a.val w ∧
      w.map octet = latin1 (octet b) := by
  unfold fictionet_engine_http2.fields.put_char
  by_cases hb : b < 128#u8
  · rw [latin1_low_octet b hb] at h ⊢
    simp only [List.length_singleton] at h
    exact ⟨[b], by simpa [hb] using put_spec s a b (by omega), rfl⟩
  · rw [latin1_high_octet b hb] at h ⊢
    simp only [List.length_cons, List.length_nil] at h
    have hs : s.val.length ≤ Usize.max := s.property
    obtain ⟨z, hz, hzv, hzb⟩ := ok_of_spec (UScalar.ShiftRight_IScalar_spec (x := b) (y := 6#i32)
      (by simp) (by simp))
    have hz' : z = ⟨b.bv >>> 6⟩ := by
      cases z; simp at hzb; simp [hzb]
    obtain ⟨n1, s1, hp1, hn1, w1⟩ := put_spec s a (192#u8 ||| (⟨b.bv >>> 6⟩ : U8)) (by omega)
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn1
    obtain ⟨n2, s2, hp2, hn2, w2⟩ := put_spec s1 n1 (128#u8 ||| (b &&& 63#u8))
      (by rw [w1.1]; omega)
    simp only [List.length_cons, List.length_nil, Nat.zero_add] at hn2
    refine ⟨[192#u8 ||| (⟨b.bv >>> 6⟩ : U8), 128#u8 ||| (b &&& 63#u8)], ⟨n2, s2, ?_, by simp; omega,
      wrote_cons s s1 s2 _ _ _ w1 (by rw [← hn1]; exact w2)⟩, rfl⟩
    simp only [hb, ↓reduceIte, hz, bind_ok, hz', lift]
    rw [hp1]; simp [hp2]


theorem put_chars_loop_spec (t : Usize) :
    ∀ (n : Nat) (k out : Usize) (s : Slice U8), t.val - k.val ≤ n → k.val ≤ t.val →
      t.val ≤ out.val →
      out.val + (((seg s k.val t.val).map octet).flatMap latin1).length ≤ s.val.length →
      ∃ w, Puts (fictionet_engine_http2.fields.put_chars_loop s t out k) s out.val w ∧
        w.map octet = ((seg s k.val t.val).map octet).flatMap latin1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k out s hn hk hta hroom
    rw [fictionet_engine_http2.fields.put_chars_loop]
    by_cases hlt : k < t
    · have hltv : k.val < t.val := (UScalar.lt_equiv _ _).mp hlt
      have hs : s.val.length ≤ Usize.max := s.property
      have hcons := seg_cons s _ _ hltv (by omega)
      rw [hcons] at hroom ⊢
      simp only [List.map_cons, List.flatMap_cons, List.length_append] at hroom
      obtain ⟨w1, ⟨n1, s1, hp1, hn1, wr1⟩, hw1⟩ := put_char_spec s out (s.val[k.val]'(by omega))
        (by omega)
      have hl1 : w1.length = (latin1 (octet (s.val[k.val]'(by omega)))).length := by
        rw [← hw1, List.length_map]
      have hl1' : 1 ≤ w1.length := by rw [hl1]; unfold latin1; split <;> simp
      obtain ⟨k1, hk1, hk1v⟩ := usize_add k 1#usize (by simp; omega)
      have hk1v' : k1.val = k.val + 1 := by simpa using hk1v
      have hseg : seg s (k.val + 1) t.val = seg s1 k1.val t.val := by
        rw [hk1v', seg_wrote s s1 out.val _ wr1 _ _ hta]
      rw [hseg] at hroom ⊢
      obtain ⟨w2, ⟨n2, s2, hr, hn2, wr2⟩, hw2⟩ := ih (t.val - k1.val) (by omega) k1 n1 s1 le_rfl
        (by omega) (by omega) (by rw [wr1.1, hn1]; omega)
      refine ⟨w1 ++ w2, ⟨n2, s2, ?_, by rw [hn2, hn1]; simp; omega,
        wrote_trans s s1 s2 _ w1 w2 wr1 (by rw [← hn1]; exact wr2)⟩, ?_⟩
      · simp only [hlt, ↓reduceIte, sindex_ok s k (by omega), bind_ok]
        rw [hp1]; simp [hk1, hr]
      · rw [List.map_append, hw1, hw2, List.map_cons, List.flatMap_cons]
    · have hge : t.val ≤ k.val := by have := (UScalar.lt_equiv k t).not.mp hlt; omega
      simp only [hlt, ↓reduceIte]
      rw [seg_nil s _ _ hge]
      exact ⟨[], ⟨out, s, rfl, by simp, wrote_nil s _ (by simp at hroom; omega)⟩, rfl⟩

end Http2EngineOrigin
