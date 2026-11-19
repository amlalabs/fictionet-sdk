import Http1BridgeUriHost5

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem decimal_fold_ge (s : Bytes) (v : Nat) :
    v ≤ s.foldl (fun a x => a * 10 + digitVal x) v := by
  induction s generalizing v with
  | nil => exact Nat.le_refl _
  | cons x s ih =>
    simp only [List.foldl_cons]
    have h := ih (v * 10 + digitVal x)
    omega

theorem connect_step_val (v : U32) (b : U8) (hv : v.val ≤ 65535)
    (hb : isDigit (specByte b) = true) :
    (core.num.U32.wrapping_add (core.num.U32.wrapping_mul v 10#u32)
      (core.num.U32.wrapping_sub (UScalar.cast .U32 (UScalar.cast .U16 b)) 48#u32)).val =
      v.val * 10 + digitVal (specByte b) := by
  obtain ⟨hb1, hb2⟩ := digit_bounds b hb
  have hcast : (UScalar.cast .U32 (UScalar.cast .U16 b) : U32).val = b.val := by
    simp only [UScalar.cast_val_eq]
    norm_num [UScalarTy.numBits]
    omega
  simp only [core.num.U32.wrapping_add_val_eq, core.num.U32.wrapping_mul_val_eq,
    core.num.U32.wrapping_sub_val_eq, hcast, digitVal, specByte_val]
  norm_num [U32.size, U32.numBits]
  omega

theorem connect_port_loop_spec (bytes : Slice U8) (stop : Usize) :
    ∀ (g rest : List U8) (i : Usize) (v : U32),
      i.val + g.length = stop.val →
      bytes.val.drop i.val = g ++ rest →
      (specBytes g).all isDigit = true →
      ∃ r, http1.uri.connect_port_loop bytes stop v i = ok r ∧
        (r.val ≤ 65535 ↔ (specBytes g).foldl (fun a x => a * 10 + digitVal x) v.val ≤ 65535) := by
  intro g
  induction g with
  | nil =>
    intro rest i v hi hd hg
    have hge : ¬ i < stop := by change ¬ i.val < stop.val; simp at hi; omega
    rw [http1.uri.connect_port_loop, if_f hge]
    exact ⟨v, rfl, Iff.rfl⟩
  | cons b g ih =>
    intro rest i v hi hd hg
    have hlt : i < stop := by change i.val < stop.val; simp at hi; omega
    have hmax : stop.val ≤ Usize.max := by scalar_tac
    have hnext : (core.num.Usize.wrapping_add i 1#usize).val = i.val + 1 :=
      wadd_val _ _ (by simp; simp at hi; omega)
    have hdrop : bytes.val.drop (core.num.Usize.wrapping_add i 1#usize).val = g ++ rest := by
      simpa [hnext, List.drop_drop, Nat.add_comm] using congrArg (List.drop 1) hd
    have hat : at16 bytes.val i.val = UScalar.cast .U16 b :=
      (at16_eq_head bytes.val i.val b).mpr (by rw [hd]; rfl)
    simp only [specBytes, List.map_cons, List.all_cons, Bool.and_eq_true] at hg
    rw [http1.uri.connect_port_loop, if_t hlt]
    by_cases hv : v ≤ 65535#u32
    · rw [if_t hv]
      simp only [lift, at_eq, hat, bind_ok]
      let w := core.num.U32.wrapping_add (core.num.U32.wrapping_mul v 10#u32)
        (core.num.U32.wrapping_sub (UScalar.cast .U32 (UScalar.cast .U16 b)) 48#u32)
      obtain ⟨r, hr, hrv⟩ := ih rest (core.num.Usize.wrapping_add i 1#usize) w
        (by rw [hnext]; simp at hi; omega) hdrop hg.2
      refine ⟨r, hr, ?_⟩
      rw [hrv]
      simp only [w, connect_step_val v b hv hg.1, specBytes, List.map_cons, List.foldl_cons]
    · rw [if_f hv]
      simp only [bind_ok, lift]
      obtain ⟨r, hr, hrv⟩ := ih rest (core.num.Usize.wrapping_add i 1#usize) v
        (by rw [hnext]; simp at hi; omega) hdrop hg.2
      refine ⟨r, hr, ?_⟩
      have hvg : 65535 < v.val := by change ¬ v.val ≤ 65535 at hv; omega
      have h1 := decimal_fold_ge (specBytes g) v.val
      have h2 := decimal_fold_ge (specBytes (b :: g)) v.val
      constructor
      · intro h; have := hrv.mp h; omega
      · intro h; omega

theorem connect_port_spec (bytes : Slice U8) (frm stop : Usize)
    (h1 : frm.val ≤ stop.val) (h2 : stop.val ≤ bytes.val.length)
    (hd : (specBytes (range bytes.val frm.val stop.val)).all isDigit = true) :
    http1.uri.connect_port bytes frm stop =
      ok (connectPortB (specBytes (range bytes.val frm.val stop.val))) := by
  have hrange : range bytes.val frm.val stop.val =
      (bytes.val.drop frm.val).take (stop.val - frm.val) := by
    simp only [range, h1, h2, and_self, ↓reduceIte]
    rw [List.drop_take]
  rw [hrange] at hd ⊢
  have hlen : ((bytes.val.drop frm.val).take (stop.val - frm.val)).length = stop.val - frm.val := by
    simp only [List.length_take, List.length_drop]
    omega
  unfold http1.uri.connect_port connectPortB
  by_cases heq : stop ≤ frm
  · have hz : stop.val - frm.val = 0 := by change stop.val ≤ frm.val at heq; omega
    simp [heq, hz, specBytes]
  · rw [if_f heq]
    obtain ⟨r, hr, hrv⟩ := connect_port_loop_spec bytes stop
      ((bytes.val.drop frm.val).take (stop.val - frm.val))
      ((bytes.val.drop frm.val).drop (stop.val - frm.val)) frm 0#u32
      (by rw [hlen]; omega) (List.take_append_drop _ _).symm hd
    rw [hr]
    simp only [bind_ok]
    have hn : (specBytes ((bytes.val.drop frm.val).take (stop.val - frm.val))).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      intro hh
      have := congrArg List.length hh
      simp only [Http1ChunkLine.specBytes_length, hlen, List.length_nil] at this
      change ¬ stop.val ≤ frm.val at heq
      omega
    simp only [hn, Bool.not_false, Bool.true_and]
    congr 1
    apply decide_eq_decide.mpr
    exact hrv

theorem scalar_spec_beq (a b : U8) : decide (a = b) = (specByte a == specByte b) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
  exact Http1ChunkLine.specByte_eq_iff a b

theorem http_scheme_spec (bytes : Slice U8) (frm stop : Usize)
    (h1 : frm.val ≤ stop.val) (h2 : stop.val ≤ bytes.val.length) :
    http1.uri.http_scheme bytes frm stop =
      ok (httpSchemeB (specBytes (range bytes.val frm.val stop.val))) := by
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hn : (core.num.Usize.wrapping_sub stop frm).val = stop.val - frm.val :=
    wsub_val _ _ h1
  have hrange : range bytes.val frm.val stop.val =
      (bytes.val.drop frm.val).take (stop.val - frm.val) := by
    simp only [range, h1, h2, and_self, ↓reduceIte]
    rw [List.drop_take]
  have hword : str "http" = [0x68, 0x74, 0x74, 0x70] := by decide
  have hwords : str "https" = [0x68, 0x74, 0x74, 0x70, 0x73] := by decide
  have hlen : (specBytes (range bytes.val frm.val stop.val)).length = stop.val - frm.val := by
    rw [Http1ChunkLine.specBytes_length, hrange, List.length_take, List.length_drop]
    omega
  unfold http1.uri.http_scheme
  simp only [lift, bind_ok]
  by_cases h45 : stop.val - frm.val = 4 ∨ stop.val - frm.val = 5
  · have hf : ¬ ((core.num.Usize.wrapping_sub stop frm != 4#usize) &&
        (core.num.Usize.wrapping_sub stop frm != 5#usize)) = true := by
      rcases h45 with h | h
      · have he : core.num.Usize.wrapping_sub stop frm = 4#usize := by
          apply UScalar.eq_of_val_eq
          rw [hn]
          exact h
        rw [he]
        decide
      · have he : core.num.Usize.wrapping_sub stop frm = 5#usize := by
          apply UScalar.eq_of_val_eq
          rw [hn]
          exact h
        rw [he]
        decide
    rw [if_f hf]
    have hdlen : 4 ≤ (bytes.val.drop frm.val).length := by simp; omega
    generalize hd : bytes.val.drop frm.val = l at hdlen
    rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp at hdlen
    have h0 : at16 bytes.val frm.val = UScalar.cast .U16 a := by
      rw [← Nat.add_zero frm.val, at16_drop, hd]; rfl
    have hinc1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
      wadd_val _ _ (by simp; omega)
    have hinc2 : (core.num.Usize.wrapping_add frm 2#usize).val = frm.val + 2 :=
      wadd_val _ _ (by simp; omega)
    have hinc3 : (core.num.Usize.wrapping_add frm 3#usize).val = frm.val + 3 :=
      wadd_val _ _ (by simp; omega)
    have hinc4 : (core.num.Usize.wrapping_add frm 4#usize).val = frm.val + 4 :=
      wadd_val _ _ (by simp; omega)
    have ha1 : at16 bytes.val (frm.val + 1) = UScalar.cast .U16 b := by rw [at16_drop, hd]; rfl
    have ha2 : at16 bytes.val (frm.val + 2) = UScalar.cast .U16 c := by rw [at16_drop, hd]; rfl
    have ha3 : at16 bytes.val (frm.val + 3) = UScalar.cast .U16 d := by rw [at16_drop, hd]; rfl
    obtain ⟨la, ha, hva⟩ := lower_spec a
    obtain ⟨lb, hb, hvb⟩ := lower_spec b
    obtain ⟨lc, hc, hvc⟩ := lower_spec c
    obtain ⟨ld, hdd, hvd⟩ := lower_spec d
    simp only [at_eq, h0, hinc1, hinc2, hinc3, ha1, ha2, ha3, cast8_cast16,
      ha, hb, hc, hdd, bind_ok]
    rw [hrange, hd]
    rcases h45 with h4 | h5
    · have he4 : core.num.Usize.wrapping_sub stop frm = 4#usize := by
        apply UScalar.eq_of_val_eq; rw [hn]; exact h4
      rw [if_t he4, h4]
      simp only [List.take_succ_cons, List.take_zero, specBytes, List.map_cons, List.map_nil,
        scalar_spec_beq, hva, hvb, hvc, hvd]
      congr 1
      simp [httpSchemeB, ciEq, lowerBytes, hword, hwords, Bool.and_assoc]
      rfl
    · have he5 : core.num.Usize.wrapping_sub stop frm = 5#usize := by
        apply UScalar.eq_of_val_eq; rw [hn]; exact h5
      rw [he5]
      simp only [show ¬ (5#usize : Usize) = 4#usize from by decide, ↓reduceIte]
      have hrest : rest ≠ [] := by
        intro he
        have hl : (bytes.val.drop frm.val).length = 4 := by rw [hd, he]; rfl
        simp at hl
        omega
      cases rest with
      | nil => exact (hrest rfl).elim
      | cons e tail =>
        have he : at16 bytes.val (frm.val + 4) = UScalar.cast .U16 e := by
          rw [at16_drop, hd]; rfl
        obtain ⟨le, hlower, hve⟩ := lower_spec e
        simp only [hinc4, he, cast8_cast16, hlower, bind_ok, h5,
          List.take_succ_cons, List.take_zero, specBytes, List.map_cons, List.map_nil,
          scalar_spec_beq, hva, hvb, hvc, hvd, hve]
        congr 1
        simp [httpSchemeB, ciEq, lowerBytes, hword, hwords, Bool.and_assoc]
        rfl
  · have ht : ((core.num.Usize.wrapping_sub stop frm != 4#usize) &&
        (core.num.Usize.wrapping_sub stop frm != 5#usize)) = true := by
      have he4 : (core.num.Usize.wrapping_sub stop frm != 4#usize) = true := by
        rw [bne_iff_ne]
        intro he
        apply h45
        left
        have hh := congrArg UScalar.val he
        rw [hn] at hh
        exact hh
      have he5 : (core.num.Usize.wrapping_sub stop frm != 5#usize) = true := by
        rw [bne_iff_ne]
        intro he
        apply h45
        right
        have hh := congrArg UScalar.val he
        rw [hn] at hh
        exact hh
      rw [he4, he5]
      rfl
    rw [if_t ht]
    congr 1
    symm
    unfold httpSchemeB ciEq
    have hneq : ∀ t : Bytes, t.length = 4 ∨ t.length = 5 →
        ¬ lowerBytes (specBytes (range bytes.val frm.val stop.val)) = lowerBytes t := by
      intro t ht he
      have hh := congrArg List.length he
      simp only [lowerBytes, List.length_map, hlen] at hh
      apply h45
      omega
    simp only [beq_eq_false_iff_ne.mpr (hneq (str "http") (by rw [hword]; simp)),
      beq_eq_false_iff_ne.mpr (hneq (str "https") (by rw [hwords]; simp)), Bool.or_self]

theorem host_value_spec (bytes : Slice U8) (frm stop : Usize) :
    http1.uri.host_value bytes frm stop = ok
      (match hostPortM (specBytes ((range bytes.val 0 stop.val).drop frm.val)) with
       | some q => decide (frm.val + q.2.2.1 = stop.val)
       | none => false) := by
  obtain ⟨line, hl, hlv⟩ := part_spec bytes 0#usize stop
  have hz : (0#usize : Usize).val = 0 := by scalar_tac
  rw [hz] at hlv
  obtain ⟨r, hr, hrv⟩ := host_port_spec line frm
  unfold http1.uri.host_value
  simp only [hl, hr, bind_ok]
  simp only [sbFrom, hlv] at hrv
  cases hm : hostPortM (specBytes ((range bytes.val 0 stop.val).drop frm.val)) with
  | none =>
    rw [hm] at hrv
    cases r with
    | none => rfl
    | some found => cases hrv
  | some q =>
    rw [hm] at hrv
    cases r with
    | none => cases hrv
    | some found =>
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hrv
      have he : found.«end».val = frm.val + q.2.2.1 := hrv.2.2.1
      have heq : (found.«end» = stop) ↔ frm.val + q.2.2.1 = stop.val := by
        constructor
        · intro h
          have := congrArg UScalar.val h
          omega
        · intro h
          apply UScalar.eq_of_val_eq
          omega
      simp only [heq]

#print axioms host_value_spec
#print axioms decimal_fold_ge
#print axioms connect_step_val
#print axioms connect_port_loop_spec
#print axioms connect_port_spec
#print axioms scalar_spec_beq
#print axioms http_scheme_spec

end Http1Bridge
