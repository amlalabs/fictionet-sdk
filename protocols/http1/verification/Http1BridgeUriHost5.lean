import Http1BridgeUriHost

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem ip_literal_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.ip_literal bytes frm = ok r ∧
      r.map (·.val) = (ipLiteralLen (sbFrom bytes frm)).map (frm.val + ·) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  unfold http1.uri.ip_literal
  simp only [at_eq, lift, bind_ok]
  by_cases hb : at16 bytes.val frm.val = UScalar.cast .U16 91#u8
  · have hi := at16_inside hb
    have h1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
      wadd_val _ _ (by simp; omega)
    have hs : sbFrom bytes frm = bLBracket :: sbFrom bytes
        (core.num.Usize.wrapping_add frm 1#usize) := by
      have hd := Ip.drop_lt bytes.val frm.val hi
      have hh := (at16_eq_head _ _ _).mp hb
      change specBytes (bytes.val.drop frm.val) = _
      rw [hd] at hh ⊢
      simp only [List.head?_cons, Option.some.injEq] at hh
      simp only [sbFrom, h1]
      exact congrArg (fun x => x :: specBytes (bytes.val.drop (frm.val + 1))) hh
    have hne : ¬ (at16 bytes.val frm.val != UScalar.cast .U16 91#u8) = true := by
      simp [hb]
    rw [if_f hne]
    let inner := core.num.Usize.wrapping_add frm 1#usize
    have hv : ((decide (at16 bytes.val inner.val = UScalar.cast .U16 118#u8)) ||
        decide (at16 bytes.val inner.val = UScalar.cast .U16 86#u8)) =
        startsV (sbFrom bytes inner) := by
      cases ht : sbFrom bytes inner with
      | nil =>
        have ha := at16_eq_head bytes.val inner.val 118#u8
        have hc := at16_eq_head bytes.val inner.val 86#u8
        simp only [show specBytes (bytes.val.drop inner.val) = [] from ht,
          List.head?_nil, reduceCtorEq, iff_false] at ha hc
        simp [startsV, ha, hc]
      | cons b t =>
        have ha := at16_eq_head bytes.val inner.val 118#u8
        have hc := at16_eq_head bytes.val inner.val 86#u8
        simp only [show specBytes (bytes.val.drop inner.val) = b :: t from ht,
          List.head?_cons, Option.some.injEq] at ha hc
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.or_eq_true, decide_eq_true_eq, startsV, beq_iff_eq, ha, hc]
        rfl
    obtain ⟨a, ha, hav⟩ : ∃ a,
        (if (decide (at16 bytes.val inner.val = UScalar.cast .U16 118#u8)) ||
            decide (at16 bytes.val inner.val = UScalar.cast .U16 86#u8)
          then http1.uri.ipv_future bytes inner else http1.uri.ipv6_address bytes inner) = ok a ∧
        a.map (·.val) =
          (if startsV (sbFrom bytes inner) then
            (scanIpvFuture (sbFrom bytes inner)).map (fun p => p.1.length)
           else ipv6Len (sbFrom bytes inner)).map (inner.val + ·) := by
      rw [hv]
      cases ht : startsV (sbFrom bytes inner) with
      | false => simpa only [ht, Bool.false_eq_true, ↓reduceIte] using ipv6_address_spec bytes inner
      | true =>
        obtain ⟨a, ha, hav⟩ := ipv_future_spec bytes inner
        exact ⟨a, ha, by simpa only [ht, ↓reduceIte, Option.map_map, Function.comp_def] using hav⟩
    rw [ha]
    simp only [bind_ok]
    rcases end_cases hav with ⟨rfl, hn⟩ | ⟨e, k, rfl, hn, hev⟩
    · refine ⟨none, rfl, ?_⟩
      have hn' : (if startsV (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize)) then
          (scanIpvFuture (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize))).map (fun p => p.1.length)
          else ipv6Len (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize))) = none := hn
      simp only [ipLiteralLen, hs, beq_self_eq_true, ↓reduceIte, hn', Option.map_none]
    · have hclose : at16 bytes.val e.val = UScalar.cast .U16 93#u8 ↔
          (sbFrom bytes inner)[k]? = some bRBracket := by
        rw [at16_eq_get, hev]
        simp only [sbFrom, ← specBytes_drop', List.getElem?_drop]
        rfl
      simp only []
      have hn' : (if startsV (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize)) then
          (scanIpvFuture (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize))).map (fun p => p.1.length)
          else ipv6Len (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize))) = some k := hn
      by_cases hc : at16 bytes.val e.val = UScalar.cast .U16 93#u8
      · rw [if_t hc]
        have hei := at16_inside hc
        have he1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
          wadd_val _ _ (by simp; omega)
        have hk : (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize))[k]? =
            some bRBracket := hclose.mp hc
        refine ⟨_, rfl, ?_⟩
        simp only [ipLiteralLen, hs, beq_self_eq_true, ↓reduceIte, hn',
          hk, Option.map_some, Option.some.injEq, he1]
        dsimp only [inner] at hev
        rw [h1] at hev
        omega
      · rw [if_f hc]
        have hnc : (sbFrom bytes (core.num.Usize.wrapping_add frm 1#usize))[k]? ≠
            some bRBracket := fun h => hc (hclose.mpr h)
        refine ⟨none, rfl, ?_⟩
        simp only [ipLiteralLen, hs, beq_self_eq_true, ↓reduceIte, hn']
        rw [ite_eq_right hnc]
        rfl
  · have hne : (at16 bytes.val frm.val != UScalar.cast .U16 91#u8) = true := by
      simpa only [bne_iff_ne] using hb
    rw [if_t hne]
    refine ⟨none, rfl, ?_⟩
    cases hs : sbFrom bytes frm with
    | nil => rfl
    | cons b t =>
      have hn : b ≠ bLBracket := by
        intro h
        apply hb
        apply (at16_eq_head _ _ _).mpr
        change (sbFrom bytes frm).head? = some bLBracket
        rw [hs, h]
        rfl
      simp [ipLiteralLen, hn]

theorem host_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.host bytes frm = ok r ∧
      r.map (·.val) = (hostLen (sbFrom bytes frm)).map (frm.val + ·) := by
  have hb : (at16 bytes.val frm.val = UScalar.cast .U16 91#u8) ↔
      startsBracket (sbFrom bytes frm) = true := by
    rw [at16_eq_head]
    change (sbFrom bytes frm).head? = some bLBracket ↔ _
    cases sbFrom bytes frm <;> simp [startsBracket]
  unfold http1.uri.host
  simp only [at_eq, lift, bind_ok]
  by_cases h : at16 bytes.val frm.val = UScalar.cast .U16 91#u8
  · rw [if_t h]
    simpa only [hostLen, hb.mp h, ↓reduceIte] using ip_literal_spec bytes frm
  · rw [if_f h]
    obtain ⟨e, he, hev⟩ := reg_name_spec bytes frm
    refine ⟨some e, by simp only [he, bind_ok], ?_⟩
    have hn : startsBracket (sbFrom bytes frm) = false := by
      cases ht : startsBracket (sbFrom bytes frm) with
      | false => rfl
      | true => exact False.elim (h (hb.mpr ht))
    simp only [hostLen, hn, Bool.false_eq_true, ↓reduceIte, Option.map_some]
    exact congrArg some hev

theorem host_port_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.host_port bytes frm = ok r ∧
      r.map (fun h => (h.host_end.val, h.port.val, h.«end».val, h.colon)) =
        (hostPortM (sbFrom bytes frm)).map
          (fun q => (frm.val + q.1, frm.val + q.2.1, frm.val + q.2.2.1, q.2.2.2)) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  obtain ⟨r, hr, hrv⟩ := host_spec bytes frm
  unfold http1.uri.host_port
  simp only [hr, bind_ok]
  rcases end_cases hrv with ⟨rfl, hn⟩ | ⟨e, k, rfl, hn, hev⟩
  · exact ⟨none, rfl, by simp only [hostPortM, hn, Option.map_none]⟩
  · simp only [at_eq, lift, bind_ok]
    have hc : at16 bytes.val e.val = UScalar.cast .U16 58#u8 ↔
        (sbFrom bytes frm)[k]? = some bColon := by
      rw [at16_eq_get, hev]
      simp only [sbFrom, ← specBytes_drop', List.getElem?_drop]
      rfl
    by_cases h : at16 bytes.val e.val = UScalar.cast .U16 58#u8
    · have hne : ¬ (at16 bytes.val e.val != UScalar.cast .U16 58#u8) = true := by simp [h]
      rw [if_f hne]
      have hi := at16_inside h
      have he1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
        wadd_val _ _ (by simp; omega)
      obtain ⟨stop, hs, hsv⟩ := port_spec bytes (core.num.Usize.wrapping_add e 1#usize)
      rw [hs]
      simp only [bind_ok]
      refine ⟨_, rfl, ?_⟩
      have hd : specBytes (bytes.val.drop (core.num.Usize.wrapping_add e 1#usize).val) =
          (sbFrom bytes frm).drop (k + 1) := by
        simp only [he1, hev, sbFrom, specBytes_drop', List.drop_drop, Nat.add_assoc]
      rw [hd, he1, hev] at hsv
      simp only [hostPortM, hn, hc.mp h, ↓reduceIte, Option.map_some]
      simp only [he1, hev, hsv, Nat.add_assoc]
    · have hne : (at16 bytes.val e.val != UScalar.cast .U16 58#u8) = true := by
        simpa only [bne_iff_ne] using h
      rw [if_t hne]
      have hnc := fun ht => h (hc.mpr ht)
      refine ⟨_, rfl, ?_⟩
      simp only [hostPortM, hn]
      rw [ite_eq_right hnc]
      simp only [Option.map_some, hev]

#print axioms ip_literal_spec
#print axioms host_spec
#print axioms host_port_spec

end Http1Bridge
