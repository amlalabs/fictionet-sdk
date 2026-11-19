import Http1BridgeUriHost2
import Http1BridgeUriHost3
import Http1BridgeUriHost5

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem plain_spec (f : http1.start.Form) (e : Usize) :
    http1.start.plain f e = ok ⟨f, e, false, false, false, e, e, e, true⟩ := rfl

theorem plain_ofTarget_spec (f : http1.start.Form) (e : Usize) :
    ofTarget ⟨f, e, false, false, false, e, e, e, true⟩ = plainM f e.val := rfl

theorem hostPortM_colon_bounds {s : Http1Spec.Bytes} {he p e : Nat}
    (h : hostPortM s = some (he, p, e, true)) :
    p ≤ e ∧ e ≤ s.length ∧ ((s.drop p).take (e - p)).all isDigit = true := by
  unfold hostPortM at h
  cases hh : hostLen s with
  | none => simp [hh] at h
  | some n =>
    rw [hh] at h
    dsimp only at h
    split at h
    next hc =>
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl, _⟩
      have hn := (List.getElem?_eq_some_iff.mp hc).1
      have hlen := (List.takeWhile_sublist isDigit (l := s.drop (n + 1))).length_le
      have ht := (List.prefix_iff_eq_take.mp
        (List.takeWhile_prefix isDigit (l := s.drop (n + 1)))).symm
      refine ⟨by omega, by simp only [List.length_drop] at hlen; omega, ?_⟩
      simp only [Nat.add_sub_cancel_left]
      rw [ht]
      exact List.all_takeWhile
    next => simp at h

theorem absoluteM_scheme_bounds {s : Http1Spec.Bytes}
    {q : Nat × Bool × (Bool × Nat × Nat × Nat) × Nat}
    (h : absoluteM s = some q) : q.1 = schemeLen s ∧ q.1 ≤ s.length := by
  have hlen : schemeLen s ≤ s.length := by
    cases s with
    | nil => simp [schemeLen]
    | cons x xs =>
      have hle := (List.takeWhile_sublist isSchemeChar (l := xs)).length_le
      simp only [schemeLen, List.length_cons]
      split <;> omega
  unfold absoluteM at h
  dsimp only at h
  split at h
  next => contradiction
  next =>
    split at h
    next =>
      cases ha : authorityM (s.drop (schemeLen s + 3)) with
      | none => simp [ha] at h
      | some a =>
        rcases a with ⟨u, hs, he, ae⟩
        simp only [ha, Option.some.injEq] at h
        subst q
        exact ⟨rfl, hlen⟩
    next =>
      cases h
      exact ⟨rfl, hlen⟩

theorem authority_form_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.start.authority_form bytes frm = ok r ∧
      r.map ofTarget = (authorityFormM (sbFrom bytes frm)).map (·.shift frm.val) := by
  obtain ⟨r, hr, hmap⟩ := host_port_spec bytes frm
  unfold http1.start.authority_form
  rw [hr]
  simp only [bind_ok]
  cases hm : hostPortM (sbFrom bytes frm) with
  | none =>
    have hn : r = none := by cases r <;> simp_all
    subst r
    exact ⟨none, rfl, by simp [authorityFormM, hm]⟩
  | some hp =>
    rcases hp with ⟨he, p, e, c⟩
    cases r with
    | none => simp [hm] at hmap
    | some found =>
      simp only [Option.map_some, hm, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨hhe, hp, he, hc⟩
      cases c with
      | false =>
        simp only [hc, Bool.false_eq_true, ↓reduceIte]
        exact ⟨none, rfl, by simp [authorityFormM, hm]⟩
      | true =>
        obtain ⟨hpe, hel, hd⟩ := hostPortM_colon_bounds hm
        have hpl : found.port.val ≤ found.«end».val := by omega
        have hel' : found.«end».val ≤ bytes.val.length := by
          have hlen : (sbFrom bytes frm).length = bytes.val.length - frm.val := by
            simp [sbFrom, Http1ChunkLine.specBytes_length]
          have hnon : 0 < (sbFrom bytes frm).length := by
            unfold hostPortM at hm
            cases hh : hostLen (sbFrom bytes frm) with
            | none => simp [hh] at hm
            | some n =>
              rw [hh] at hm
              dsimp only at hm
              split at hm
              next hcolon => exact Nat.zero_lt_of_lt (List.getElem?_eq_some_iff.mp hcolon).1
              next => simp at hm
          omega
        have hs : specBytes (range bytes.val found.port.val found.«end».val) =
            ((sbFrom bytes frm).drop p).take (e - p) := by
          simp only [range, hpl, hel', and_self, ↓reduceIte, List.drop_take,
            specBytes, List.map_take, List.map_drop, sbFrom, List.drop_drop]
          rw [hp, he]
          congr 1; omega
        have hconnect := connect_port_spec bytes found.port found.«end» hpl hel'
          (by rw [hs]; exact hd)
        rw [hs] at hconnect
        simp only [hc, ↓reduceIte, plain_spec, bind_ok, hconnect]
        refine ⟨_, rfl, ?_⟩
        simp only [authorityFormM, hm, Option.map_some]
        unfold ofTarget TgtM.shift
        simp only [hhe, he, Nat.add_zero]

theorem requestTargetM_front (s : Http1Spec.Bytes) (options : Bool) :
    requestTargetM s false options =
      if s.head? = some bSlash then (originLen s).map (plainM .Origin)
      else if s.head? = some bStar then
        (if options then some (plainM .Asterisk 1) else none)
      else (absoluteM s).map (fun a =>
        ⟨.Absolute, a.2.2.2, httpSchemeB (s.take a.1), a.2.1, a.2.2.1.1,
          a.2.2.1.2.1, a.2.2.1.2.2.1, a.2.2.1.2.2.2, true⟩) := by
  cases s with
  | nil => simp [requestTargetM, absoluteM, schemeLen]
  | cons x xs => simp [requestTargetM, beq_iff_eq]

theorem request_target_spec (bytes : Slice U8) (frm : Usize) (connect options : Bool) :
    ∃ r, http1.start.request_target bytes frm connect options = ok r ∧
      r.map ofTarget =
        (requestTargetM (sbFrom bytes frm) connect options).map (·.shift frm.val) := by
  cases connect with
  | true => simpa only [http1.start.request_target, requestTargetM, ↓reduceIte] using
      authority_form_spec bytes frm
  | false =>
    have hfront (b : U8) :
        at16 bytes.val frm.val = UScalar.cast .U16 b ↔
          (sbFrom bytes frm).head? = some (specByte b) := by
      rw [at16_eq_get]
      simp only [sbFrom, specBytes, List.map_drop, List.head?_drop]
    unfold http1.start.request_target
    simp only [Bool.false_eq_true, ↓reduceIte, at_eq, bind_ok, lift]
    simp only [hfront]
    change ∃ r, (if (sbFrom bytes frm).head? = some bSlash then _ else
      if (sbFrom bytes frm).head? = some bStar then _ else _) = ok r ∧ _
    rw [requestTargetM_front]
    by_cases hs : (sbFrom bytes frm).head? = some bSlash
    · simp only [hs, ↓reduceIte]
      obtain ⟨r, hr, hmap⟩ := origin_form_spec bytes frm
      rw [hr]
      simp only [bind_ok]
      cases r with
      | none =>
        refine ⟨none, rfl, ?_⟩
        have hn : originLen (sbFrom bytes frm) = none := by
          cases ho : originLen (sbFrom bytes frm) <;> simp_all
        simp [hn]
      | some e =>
        simp only [plain_spec, bind_ok]
        refine ⟨_, rfl, ?_⟩
        have hm := congrArg (Option.map (plainM .Origin)) hmap
        simpa only [Option.map_some, Option.map_map, Function.comp_def,
          plainM, ofTarget, TgtM.shift] using hm
    · simp only [hs, ↓reduceIte]
      by_cases ht : (sbFrom bytes frm).head? = some bStar
      · simp only [ht, ↓reduceIte]
        cases options with
        | false => exact ⟨none, rfl, rfl⟩
        | true =>
          have hlt : frm.val < bytes.val.length :=
            at16_inside ((hfront 42#u8).mpr ht)
          have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
          have h1 : (core.num.Usize.wrapping_add frm 1#usize).val = frm.val + 1 :=
            wadd_val _ _ (by simp; omega)
          simp only [↓reduceIte, plain_spec, bind_ok]
          exact ⟨_, rfl, by simp only [Option.map_some, ofTarget, TgtM.shift,
            plainM, h1]⟩
      · simp only [ht, ↓reduceIte]
        obtain ⟨r, hr, hmap⟩ := absolute_form_spec bytes frm
        rw [hr]
        simp only [bind_ok]
        cases hm : absoluteM (sbFrom bytes frm) with
        | none =>
          have hn : r = none := by cases r <;> simp_all
          subst r
          exact ⟨none, rfl, by simp⟩
        | some q =>
          cases r with
          | none => simp [hm] at hmap
          | some uri =>
            obtain ⟨hse, hlen⟩ := absoluteM_scheme_bounds hm
            simp only [Option.map_some, hm, Option.some.injEq, Prod.mk.injEq] at hmap
            rcases hmap with ⟨hse', hha, ⟨hu, hhs, hhe, hae⟩, he⟩
            have hsl : frm.val ≤ uri.scheme_end.val := by omega
            have hsu : uri.scheme_end.val ≤ bytes.val.length := by
              have hcolon : (sbFrom bytes frm)[schemeLen (sbFrom bytes frm)]? = some bColon := by
                unfold absoluteM at hm
                dsimp only at hm
                split at hm
                next hf =>
                  exfalso
                  simp at hm
                next hf => exact Classical.byContradiction (fun hn => hf (Or.inr hn))
              have hinside := (List.getElem?_eq_some_iff.mp hcolon).1
              have hlength : (sbFrom bytes frm).length = bytes.val.length - frm.val := by
                simp [sbFrom, Http1ChunkLine.specBytes_length]
              omega
            have hscheme := http_scheme_spec bytes frm uri.scheme_end hsl hsu
            have hrange : specBytes (range bytes.val frm.val uri.scheme_end.val) =
                (sbFrom bytes frm).take q.1 := by
              simp only [range, hsl, hsu, and_self, ↓reduceIte, List.drop_take,
                specBytes, List.map_take, sbFrom]
              rw [hse']
              congr 2
              omega
            rw [hrange] at hscheme
            simp only [plain_spec, bind_ok, hscheme]
            refine ⟨_, rfl, ?_⟩
            simp only [Option.map_some, ofTarget, TgtM.shift,
              hha, hu, hhs, hhe, hae, he]

#print axioms plain_spec
#print axioms plain_ofTarget_spec
#print axioms hostPortM_colon_bounds
#print axioms absoluteM_scheme_bounds
#print axioms authority_form_spec
#print axioms requestTargetM_front
#print axioms request_target_spec

end Http1Bridge
