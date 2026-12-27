import Http1BridgeUriHost5
import Http1BridgeStartVersion
import Http1BridgeUriScheme

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes octet_specByte if_t if_f)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

theorem lead_at16_inside {l : List U8} {i : Nat} {b : U8}
    (h : at16 l i = UScalar.cast .U16 b) : i < l.length := by
  by_contra hn
  rw [at16_ge _ _ (by omega)] at h
  exact cast16_ne_256 b h.symm

theorem leadGo_shift (s : Http1Spec.Bytes) (base pos colon : Nat) (seen digits : Bool) :
    leadGo s (base + pos) (base + colon) seen digits =
      let q := leadGo s pos colon seen digits
      (base + q.1, base + q.2.1, q.2.2.1, q.2.2.2) := by
  induction s, pos, colon, seen, digits using leadGo.induct with
  | case1 pos colon seen digits => simp only [leadGo]
  | case2 x r pos colon seen digits hc ih =>
    simp only [leadGo, hc, ↓reduceIte]
    cases seen <;> simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_assoc] at ih ⊢ <;>
      exact ih
  | case3 x r pos colon seen digits hc hn ih =>
    simp only [leadGo, hc, hn, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
    exact ih
  | case4 x r pos colon seen digits hc hn hp ih =>
    simp only [leadGo, hc, hn, hp, Bool.false_eq_true, ↓reduceIte, Nat.add_assoc]
    exact ih
  | case5 x r pos colon seen digits hc hn hp =>
    simp only [leadGo, hc, hn, hp, Bool.false_eq_true, ↓reduceIte]

theorem lead_loop_stop (bytes : Slice U8) (e c : Usize) (s d : Bool) :
    http1.uri.lead_loop bytes e c s d false = ok (e, c, s, d) := by
  rw [http1.uri.lead_loop]
  simp only [Bool.false_eq_true, ↓reduceIte]

theorem lead_loop_spec (bytes : Slice U8) :
    ∀ (k : Nat) (e c : Usize) (s d : Bool), bytes.val.length - e.val ≤ k →
      ∃ r, http1.uri.lead_loop bytes e c s d true = ok r ∧
        (r.1.val, r.2.1.val, r.2.2.1, r.2.2.2) =
          leadGo (sbFrom bytes e) e.val c.val s d := by
  intro k
  induction k with
  | zero =>
    intro e c s d hk
    have hge : bytes.val.length ≤ e.val := by omega
    rw [http1.uri.lead_loop]
    simp only [↓reduceIte, at_eq, at16_ge _ _ hge, bind_ok, lift]
    have hn : ¬ (256#u16 : U16) = UScalar.cast .U16 58#u8 := by decide
    simp only [hn, ↓reduceIte, Ip.lt256, lead_loop_stop]
    refine ⟨(e, c, s, d), rfl, ?_⟩
    rw [show sbFrom bytes e = [] from Ip.drop_ge _ _ hge]
    simp only [leadGo]
  | succ k ih =>
    intro e c s d hk
    by_cases hlt : e.val < bytes.val.length
    · have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      have h1 : (core.num.Usize.wrapping_add e 1#usize).val = e.val + 1 :=
        wadd_val _ _ (by change e.val + 1 ≤ Usize.max; omega)
      have hd : sbFrom bytes e = specByte bytes.val[e.val] ::
          specBytes (bytes.val.drop (e.val + 1)) := Ip.drop_lt _ _ hlt
      have heq : ((UScalar.cast .U16 bytes.val[e.val] : U16) =
          UScalar.cast .U16 58#u8) ↔ specByte bytes.val[e.val] = bColon := by
        rw [cast16_eq_iff, show bColon = specByte 58#u8 from rfl]
        exact Http1ChunkLine.specByte_eq_iff _ _
      rw [http1.uri.lead_loop]
      simp only [↓reduceIte, at_eq, at16_lt _ _ hlt, bind_ok, lift, heq]
      rw [hd, leadGo]
      by_cases hc : specByte bytes.val[e.val] = bColon
      · simp only [hc, beq_self_eq_true, ↓reduceIte]
        cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_ok]
        all_goals
          obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 1#usize) _ _ _
            (by rw [h1]; omega)
          refine ⟨r, hr, ?_⟩
          simpa only [sbFrom, h1] using hrv
      · have hcb : (specByte bytes.val[e.val] == bColon) = false :=
          beq_eq_false_iff_ne.mpr hc
        simp only [hc, hcb, Bool.false_eq_true, ↓reduceIte, cast16_lt, cast8_cast16, is_name_byte_spec,
          nameByte_eq, bind_ok]
        by_cases hn : isRegChar (specByte bytes.val[e.val]) = true
        · simp only [hn, ↓reduceIte, is_digit_spec, bind_ok]
          obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 1#usize) c s
            (d && (!s || isDigit (specByte bytes.val[e.val]))) (by rw [h1]; omega)
          refine ⟨r, hr, ?_⟩
          simpa only [sbFrom, h1] using hrv
        · have hnf : isRegChar (specByte bytes.val[e.val]) = false := Bool.eq_false_iff.mpr hn
          simp only [hnf, Bool.false_eq_true, ↓reduceIte, pct_encoded_spec, bind_ok]
          by_cases hp : pctAt (sbFrom bytes e) = true
          · have h3len := pctAt_length hp
            simp only [sbFrom, Http1ChunkLine.specBytes_length, List.length_drop] at h3len
            have h3 : (core.num.Usize.wrapping_add e 3#usize).val = e.val + 3 :=
              wadd_val _ _ (by simp; omega)
            have hpd : pctAt (specByte bytes.val[e.val] ::
                specBytes (bytes.val.drop (e.val + 1))) = true := by rw [← hd]; exact hp
            simp only [hp, hpd, ↓reduceIte]
            obtain ⟨r, hr, hrv⟩ := ih (core.num.Usize.wrapping_add e 3#usize) c s
              (d && !s) (by rw [h3]; omega)
            refine ⟨r, hr, ?_⟩
            have hdrop : (specBytes (bytes.val.drop (e.val + 1))).drop 2 =
                sbFrom bytes (core.num.Usize.wrapping_add e 3#usize) := by
              rw [specBytes_drop', List.drop_drop, show e.val + 1 + 2 = e.val + 3 by omega]
              simp only [sbFrom, h3]
            rw [hdrop]
            simpa only [h3] using hrv
          · have hpf : pctAt (sbFrom bytes e) = false := Bool.eq_false_iff.mpr hp
            have hpd : pctAt (specByte bytes.val[e.val] ::
                specBytes (bytes.val.drop (e.val + 1))) = false := by rw [← hd]; exact hpf
            simp only [hpf, hpd, Bool.false_eq_true, ↓reduceIte, lead_loop_stop]
            exact ⟨(e, c, s, d), rfl, rfl⟩
    · have hge : bytes.val.length ≤ e.val := by omega
      rw [http1.uri.lead_loop]
      simp only [↓reduceIte, at_eq, at16_ge _ _ hge, bind_ok, lift]
      have hn : ¬ (256#u16 : U16) = UScalar.cast .U16 58#u8 := by decide
      simp only [hn, ↓reduceIte, Ip.lt256, lead_loop_stop]
      refine ⟨(e, c, s, d), rfl, ?_⟩
      rw [show sbFrom bytes e = [] from Ip.drop_ge _ _ hge]
      simp only [leadGo]

theorem lead_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.lead bytes frm = ok r ∧
      (r.end.val, r.colon.val, r.digits) =
        (match leadM (sbFrom bytes frm) with
        | (e, c, d) => (frm.val + e, frm.val + c, d)) := by
  obtain ⟨⟨e, c, s, d⟩, hr, hrv⟩ := lead_loop_spec bytes _ frm frm false true (Nat.le_refl _)
  have hs := leadGo_shift (sbFrom bytes frm) frm.val 0 0 false true
  simp only [Nat.add_zero] at hs
  rw [hs] at hrv
  unfold http1.uri.lead
  rw [hr]
  simp only [bind_ok]
  generalize hq : leadGo (sbFrom bytes frm) 0 0 false true = q at hrv ⊢
  rcases q with ⟨qe, qc, qs, qd⟩
  simp only [Prod.mk.injEq] at hrv
  rcases hrv with ⟨he, hc, hss, hdd⟩
  cases s
  all_goals
    refine ⟨_, rfl, ?_⟩
    simp only [leadM, hq, ← hss, ← hdd, Bool.false_eq_true, ↓reduceIte, he, hc]


theorem at16_sbFrom (bytes : Slice U8) (frm : Usize) (n : Nat) (b : U8) :
    at16 bytes.val (frm.val + n) = UScalar.cast .U16 b ↔
      (sbFrom bytes frm)[n]? = some (specByte b) := by
  rw [at16_eq_head]
  simp only [sbFrom, ← specBytes_drop', List.head?_drop, List.getElem?_drop]

theorem sbFrom_shift (bytes : Slice U8) (frm e : Usize) (n : Nat)
    (he : e.val = frm.val + n) : sbFrom bytes e = (sbFrom bytes frm).drop n := by
  simp only [sbFrom]
  rw [specBytes_drop', List.drop_drop, he]

theorem authority_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.authority bytes frm = ok r ∧
      r.map (fun a => (a.userinfo, a.host_start.val, a.host_end.val, a.end.val)) =
        (authorityM (sbFrom bytes frm)).map
          (fun q => (q.1, frm.val + q.2.1, frm.val + q.2.2.1, frm.val + q.2.2.2)) := by
  have hb : (at16 bytes.val frm.val = UScalar.cast .U16 91#u8) ↔
      startsBracket (sbFrom bytes frm) = true := by
    rw [← Nat.add_zero frm.val, at16_sbFrom]
    cases sbFrom bytes frm <;> simp [startsBracket, bLBracket, specByte]
  unfold http1.uri.authority
  simp only [at_eq, lift, bind_ok]
  by_cases hbr : startsBracket (sbFrom bytes frm) = true
  · have hread := hb.mpr hbr
    simp only [hread, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨r, hr, hrv⟩ := host_port_spec bytes frm
    rw [hr]
    simp only [bind_ok]
    have hh := congrArg
      (Option.map (fun q : Nat × Nat × Nat × Bool => (false, frm.val, q.1, q.2.2.1))) hrv
    cases r <;> refine ⟨_, rfl, ?_⟩ <;>
      simpa [authorityM, hbr, Option.map_map, Function.comp_def] using hh
  · have hread : (at16 bytes.val frm.val != UScalar.cast .U16 91#u8) = true := by
      simpa only [bne_iff_ne] using (fun h => hbr (hb.mp h))
    rw [if_t hread]
    obtain ⟨first, hf, hfv⟩ := lead_spec bytes frm
    rw [hf]
    simp only [bind_ok]
    generalize hlead : leadM (sbFrom bytes frm) = q at hfv ⊢
    rcases q with ⟨e, c, d⟩
    simp only [Prod.mk.injEq] at hfv
    rcases hfv with ⟨he, hc, hd⟩
    have hat : (at16 bytes.val first.end.val = UScalar.cast .U16 64#u8) ↔
        (sbFrom bytes frm)[e]? = some bAt := by
      rw [he, at16_sbFrom]
      rfl
    by_cases ha : (sbFrom bytes frm)[e]? = some bAt
    · have hread := hat.mpr ha
      simp only [hread, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hi := lead_at16_inside hread
      have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
      have h1 : (core.num.Usize.wrapping_add first.end 1#usize).val = frm.val + (e + 1) := by
        rw [wadd_val _ _ (by change first.end.val + 1 ≤ Usize.max; omega), he]
        simp; omega
      obtain ⟨r, hr, hrv⟩ := host_port_spec bytes
        (core.num.Usize.wrapping_add first.end 1#usize)
      rw [hr]
      simp only [bind_ok]
      have hs := sbFrom_shift bytes frm (core.num.Usize.wrapping_add first.end 1#usize)
        (e + 1) h1
      rw [hs] at hrv
      have hh := congrArg
        (Option.map (fun q : Nat × Nat × Nat × Bool =>
          (true, frm.val + (e + 1), q.1, q.2.2.1))) hrv
      have hbf : startsBracket (sbFrom bytes frm) = false := Bool.eq_false_iff.mpr hbr
      cases r <;> refine ⟨_, rfl, ?_⟩ <;>
        simpa [authorityM, hbf, hlead, ha, h1, Option.map_map, Function.comp_def,
          Nat.add_assoc] using hh
    · have hread : (at16 bytes.val first.end.val != UScalar.cast .U16 64#u8) = true := by
        simpa only [bne_iff_ne] using (fun h => ha (hat.mp h))
      rw [if_t hread]
      have hbf : startsBracket (sbFrom bytes frm) = false := Bool.eq_false_iff.mpr hbr
      cases hdig : first.digits <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        refine ⟨_, rfl, ?_⟩
        simp only [authorityM, hbf, Bool.false_eq_true, ↓reduceIte, hlead, ha, hdig,
          ← hd, Option.map_some, Option.map_none, Nat.add_zero, he, hc]


theorem absolute_form_spec (bytes : Slice U8) (frm : Usize) :
    ∃ r, http1.uri.absolute_form bytes frm = ok r ∧
      r.map (fun u => (u.scheme_end.val, u.has_authority,
        (u.authority.userinfo, u.authority.host_start.val,
          u.authority.host_end.val, u.authority.end.val), u.end.val)) =
        (absoluteM (sbFrom bytes frm)).map (fun q =>
          (frm.val + q.1, q.2.1,
            (q.2.2.1.1, frm.val + q.2.2.1.2.1,
              frm.val + q.2.2.1.2.2.1, frm.val + q.2.2.1.2.2.2),
            frm.val + q.2.2.2)) := by
  obtain ⟨se, hs, hsv⟩ := scheme_spec bytes frm
  have hmax : bytes.val.length ≤ Usize.max := by scalar_tac
  have hz : (se = frm) ↔ schemeLen (sbFrom bytes frm) = 0 := by
    constructor
    · intro h
      have he := congrArg UScalar.val h
      omega
    · intro h
      apply UScalar.eq_of_val_eq
      omega
  have hc : (at16 bytes.val se.val = UScalar.cast .U16 58#u8) ↔
      (sbFrom bytes frm)[schemeLen (sbFrom bytes frm)]? = some bColon := by
    rw [hsv, at16_sbFrom]
    rfl
  have hbad : ((decide (se = frm) ||
      (at16 bytes.val se.val != UScalar.cast .U16 58#u8)) = true) ↔
      (schemeLen (sbFrom bytes frm) = 0 ∨
        (sbFrom bytes frm)[schemeLen (sbFrom bytes frm)]? ≠ some bColon) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, hz, not_congr hc]
  unfold http1.uri.absolute_form
  simp only [hs, at_eq, lift, bind_ok]
  by_cases hstop : schemeLen (sbFrom bytes frm) = 0 ∨
      (sbFrom bytes frm)[schemeLen (sbFrom bytes frm)]? ≠ some bColon
  · rw [if_t (hbad.mpr hstop)]
    refine ⟨none, rfl, ?_⟩
    simp only [absoluteM, hstop, ↓reduceIte, Option.map_none]
  · rw [if_f (fun h => hstop (hbad.mp h))]
    have hcolon : at16 bytes.val se.val = UScalar.cast .U16 58#u8 :=
      hc.mpr (by by_contra hn; exact hstop (Or.inr hn))
    have hi := lead_at16_inside hcolon
    have h1 : (core.num.Usize.wrapping_add se 1#usize).val =
        frm.val + (schemeLen (sbFrom bytes frm) + 1) := by
      rw [wadd_val _ _ (by change se.val + 1 ≤ Usize.max; omega), hsv]
      simp; omega
    let hier := core.num.Usize.wrapping_add se 1#usize
    change hier.val = _ at h1
    have hfirst : (at16 bytes.val hier.val = UScalar.cast .U16 47#u8) ↔
        (sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 1]? = some bSlash := by
      rw [h1, at16_sbFrom]
      rfl
    have hslashes : ((decide (at16 bytes.val hier.val = UScalar.cast .U16 47#u8) &&
        decide (at16 bytes.val (core.num.Usize.wrapping_add hier 1#usize).val =
          UScalar.cast .U16 47#u8)) = true) ↔
        ((sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 1]? = some bSlash ∧
          (sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 2]? = some bSlash) := by
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      by_cases hleft : at16 bytes.val hier.val = UScalar.cast .U16 47#u8
      · have hii := lead_at16_inside hleft
        have h2 : (core.num.Usize.wrapping_add hier 1#usize).val =
            frm.val + (schemeLen (sbFrom bytes frm) + 2) := by
          rw [wadd_val _ _ (by change hier.val + 1 ≤ Usize.max; omega), h1]
          simp; omega
        rw [h2, at16_sbFrom, hfirst]
        rfl
      · have hleft' := mt hfirst.mpr hleft
        simp only [hleft, hleft', false_and]
    by_cases hslash : (sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 1]? = some bSlash ∧
        (sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 2]? = some bSlash
    · rw [if_t (hslashes.mpr hslash)]
      have hi1 := lead_at16_inside (hfirst.mpr hslash.1)
      have h2 : (core.num.Usize.wrapping_add hier 1#usize).val =
          frm.val + (schemeLen (sbFrom bytes frm) + 2) := by
        rw [wadd_val _ _ (by change hier.val + 1 ≤ Usize.max; omega), h1]
        simp; omega
      have hsecond : at16 bytes.val (core.num.Usize.wrapping_add hier 1#usize).val =
          UScalar.cast .U16 47#u8 := by
        rw [h2, at16_sbFrom]
        exact hslash.2
      have hi2 := lead_at16_inside hsecond
      have h3 : (core.num.Usize.wrapping_add hier 2#usize).val =
          frm.val + (schemeLen (sbFrom bytes frm) + 3) := by
        rw [wadd_val _ _ (by change hier.val + 2 ≤ Usize.max; omega), h1]
        simp; omega
      obtain ⟨a, ha, hav⟩ := authority_spec bytes (core.num.Usize.wrapping_add hier 2#usize)
      rw [ha]
      simp only [bind_ok]
      have hdrop := sbFrom_shift bytes frm (core.num.Usize.wrapping_add hier 2#usize)
        (schemeLen (sbFrom bytes frm) + 3) h3
      rw [hdrop] at hav
      generalize hqa : authorityM ((sbFrom bytes frm).drop
        (schemeLen (sbFrom bytes frm) + 3)) = qa at hav ⊢
      cases a with
      | none =>
        cases qa with
        | none =>
          refine ⟨none, rfl, ?_⟩
          simp [absoluteM, hstop, hslash, hqa]
        | some q => simp only [Option.map_none, Option.map_some] at hav; cases hav
      | some found =>
        cases qa with
        | none => simp only [Option.map_none, Option.map_some] at hav; cases hav
        | some q =>
          rcases q with ⟨u, hs0, he0, ae⟩
          simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hav
          rcases hav with ⟨hu, hhs, hhe, hae⟩
          simp only []
          rw [h3] at hhs hhe hae
          have hpath : (at16 bytes.val found.end.val = UScalar.cast .U16 47#u8) ↔
              (sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 3 + ae]? = some bSlash := by
            rw [hae, Nat.add_assoc, at16_sbFrom]
            rfl
          obtain ⟨pe, hpe, hpev⟩ := path_spec bytes found.end
          have hdropa := sbFrom_shift bytes frm found.end
            (schemeLen (sbFrom bytes frm) + 3 + ae) (by omega)
          rw [hdropa] at hpev
          by_cases hp : (sbFrom bytes frm)[schemeLen (sbFrom bytes frm) + 3 + ae]? = some bSlash
          · rw [if_t (hpath.mpr hp), hpe]
            simp only [bind_ok]
            obtain ⟨qe, hqe, hqev⟩ := query_part_spec bytes pe
            rw [hqe]
            simp only [bind_ok]
            have hpd : pe.val = frm.val + (schemeLen (sbFrom bytes frm) + 3 + ae +
                pctLen isPathChar ((sbFrom bytes frm).drop
                  (schemeLen (sbFrom bytes frm) + 3 + ae))) := by omega
            have hdropq := sbFrom_shift bytes frm pe _ hpd
            rw [hdropq] at hqev
            refine ⟨_, rfl, ?_⟩
            simp only [absoluteM, hstop, hslash, hqa, hp, and_self, true_and, ↓reduceIte, Option.map_some,
              Option.some.injEq, Prod.mk.injEq]
            exact ⟨hsv, ⟨hu, by omega, by omega, by omega⟩, by omega⟩
          · rw [if_f (fun h => hp (hpath.mp h))]
            simp only [bind_ok]
            obtain ⟨qe, hqe, hqev⟩ := query_part_spec bytes found.end
            rw [hqe]
            simp only [bind_ok]
            rw [hdropa] at hqev
            refine ⟨_, rfl, ?_⟩
            simp only [absoluteM, hstop, hslash, hqa, hp, and_self, true_and, ↓reduceIte, Option.map_some,
              Option.some.injEq, Prod.mk.injEq]
            exact ⟨hsv, ⟨hu, by omega, by omega, by omega⟩, by omega⟩
    · rw [if_f (fun h => hslash (hslashes.mp h))]
      obtain ⟨pe, hp, hpv⟩ := path_spec bytes hier
      rw [hp]
      simp only [bind_ok]
      obtain ⟨qe, hq, hqv⟩ := query_part_spec bytes pe
      rw [hq]
      simp only [bind_ok]
      have hdrop := sbFrom_shift bytes frm hier (schemeLen (sbFrom bytes frm) + 1) h1
      rw [hdrop] at hpv
      have hpv' : pe.val = frm.val + (schemeLen (sbFrom bytes frm) + 1 +
          pctLen isPathChar ((sbFrom bytes frm).drop (schemeLen (sbFrom bytes frm) + 1))) := by
        omega
      have hdropq := sbFrom_shift bytes frm pe _ hpv'
      rw [hdropq] at hqv
      refine ⟨_, rfl, ?_⟩
      simp only [absoluteM, hstop, hslash, ↓reduceIte, Option.map_some,
        Option.some.injEq, Prod.mk.injEq]
      exact ⟨hsv, trivial, ⟨trivial, by omega, by omega, by omega⟩, by omega⟩

#print axioms lead_spec
#print axioms authority_spec
#print axioms absolute_form_spec

#print axioms lead_at16_inside
#print axioms leadGo_shift
#print axioms lead_loop_stop
#print axioms lead_loop_spec
#print axioms at16_sbFrom
#print axioms sbFrom_shift

end Http1Bridge
