import Http1BridgeStartLine
import Http1BridgeUriStop6

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open CodecMeaning CodecInputProofs
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

theorem request_line_words_spec (line : Slice U8) (no_cr : Bool)
    (me ts stop : Usize) (t : http1.start.Target)
    (hts : ts.val = me.val + 1) (hstop : stop.val ≤ line.val.length)
    (ht : ofTarget t = plainM .Origin ts.val) :
    ∃ r : http1.start.RequestLine, (do
      let n ← http1.class.scan_listed http1.class.NotSp.Insts.Fictionet_codecAsciiClass line stop
      let e ← lift (core.num.Usize.wrapping_add stop n)
      if e = ts then
        ok ⟨false, false, me, ts, e, http1.start.Version.HTTP_11, t⟩
      else
        let v ← http1.start.version_tail line e
        match v with
        | none => ok ⟨false, false, me, ts, e, http1.start.Version.HTTP_11, t⟩
        | some v => ok ⟨no_cr, false, me, ts, e, v, t⟩) = ok r ∧
      ofRequestLine r = wordsFrom (specBytes line.val) no_cr me.val stop.val := by
  obtain ⟨n, hn, hnv⟩ := scan_listed_spec http1.class.NotSp.Insts.Fictionet_codecAsciiClass
    (fun b => specByte b != bSP) NotSp_has line stop
  have hnle := cnt_le (fun b => specByte b != bSP) (line.val.drop stop.val)
  have hmax : line.val.length ≤ Usize.max := by scalar_tac
  have he : (core.num.Usize.wrapping_add stop n).val = stop.val + n.val :=
    wadd_val _ _ (by rw [hnv]; simp only [List.length_drop] at hnle; omega)
  rw [cnt_specBytes (fun x => x != bSP), ← specBytes_drop'] at hnv
  simp only [hn, bind_ok, lift]
  unfold wordsFrom
  rw [← hnv, ← he]
  by_cases heq : core.num.Usize.wrapping_add stop n = ts
  · simp only [heq, hts, ↓reduceIte]
    refine ⟨_, rfl, ?_⟩
    simp only [ofRequestLine, badLine, ht, hts, viewVersion,
      http1.start.Version.HTTP_11, http11]
    rfl
  · have hne : (core.num.Usize.wrapping_add stop n).val ≠ me.val + 1 := by
      intro h
      apply heq
      apply UScalar.eq_of_val_eq
      exact h.trans hts.symm
    simp only [heq, hne, ↓reduceIte]
    obtain ⟨v, hv, hvv⟩ := version_tail_spec line (core.num.Usize.wrapping_add stop n)
    rw [hv]
    simp only [bind_ok]
    rw [sbFrom, ← specBytes_drop'] at hvv
    cases v with
    | none =>
      simp only [Option.map_none] at hvv
      rw [← hvv]
      refine ⟨_, rfl, ?_⟩
      simp only [ofRequestLine, badLine, ht, hts, viewVersion,
        http1.start.Version.HTTP_11, http11]
      rfl
    | some v =>
      simp only [Option.map_some] at hvv
      rw [← hvv]
      exact ⟨_, rfl, by simp only [ofRequestLine, badLine, ht, hts]⟩

theorem request_line_spec (line : Slice U8) (no_cr : Bool) :
    ∃ r, http1.start.request_line line no_cr = ok r ∧
      ofRequestLine r = requestLineM (specBytes line.val) no_cr := by
  obtain ⟨me, hme, hmev⟩ := leading_short_spec ascii.Token.Insts.Fictionet_codecAsciiClass
    (fun b => isTchar (specByte b)) Http1ChunkLine.token_spec line
  rw [cnt_specBytes] at hmev
  have hmax : line.val.length ≤ Usize.max := by scalar_tac
  have hsp : at16 line.val me.val = UScalar.cast .U16 32#u8 ↔
      (specBytes line.val)[me.val]? = some bSP := by
    simpa only [specByte_32] using at16_eq_get line.val me.val 32#u8
  have hbad : ((me = 0#usize) ||
      (at16 line.val me.val != UScalar.cast .U16 32#u8)) = true ↔
      me.val = 0 ∨ (specBytes line.val)[me.val]? ≠ some bSP := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne, UScalar.eq_equiv]
    change (me.val = 0 ∨ at16 line.val me.val ≠ UScalar.cast .U16 32#u8) ↔ _
    exact or_congr Iff.rfl (not_congr hsp)
  unfold http1.start.request_line requestLineM
  simp only [hme, bind_ok, lift, plain_spec, at_eq]
  rw [← hmev]
  generalize htsdef : core.num.Usize.wrapping_add me 1#usize = ts
  let t : http1.start.Target := ⟨.Origin, ts, false, false, false, ts, ts, ts, true⟩
  have ht : ofTarget t = plainM .Origin ts.val := rfl
  by_cases hb : me.val = 0 ∨ (specBytes line.val)[me.val]? ≠ some bSP
  · rw [ite_eq_left (hbad.mpr hb), ite_eq_left hb]
    refine ⟨_, rfl, ?_⟩
    have hwrap : ts.val = wrapPos (me.val + 1) := by
      rw [← htsdef]
      simp [wrapPos, core.num.Usize.wrapping_add_val_eq,
        UScalar.size_UScalarTyUsize, usize_size]
    simp only [ofRequestLine, badLine, viewVersion, http1.start.Version.HTTP_11,
      http11, ← hwrap]
    rfl
  · have hgood : ¬ ((me = 0#usize) ||
        (at16 line.val me.val != UScalar.cast .U16 32#u8)) = true :=
      fun h => hb (hbad.mp h)
    rw [ite_eq_right hgood, ite_eq_right hb]
    have hread : (specBytes line.val)[me.val]? = some bSP := by tauto
    have hinside := (List.getElem?_eq_some_iff.mp hread).1
    rw [Http1ChunkLine.specBytes_length] at hinside
    have hts : ts.val = me.val + 1 := by
      rw [← htsdef]
      exact wadd_val _ _ (by simp; omega)
    obtain ⟨method, hmethod, hmethodv⟩ := part_spec line 0#usize me
    have hmeth : method.val = line.val.take me.val := by
      rw [hmethodv]
      change range line.val 0 me.val = _
      simp [range, hinside.le]
    have hmethsb : specBytes method.val = (specBytes line.val).take me.val := by
      simp only [hmeth, specBytes, List.map_take]
    have hcmp (word : Slice U8) : decide (method.val = word.val) =
        (specBytes method.val == specBytes word.val) := by
      rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
      exact ⟨congrArg specBytes, specBytes_inj⟩
    simp only [hmethod, bind_ok, exact_spec]
    have hc : decide (method.val = (Array.to_slice (Array.make 7#usize
          [67#u8, 79#u8, 78#u8, 78#u8, 69#u8, 67#u8, 84#u8])).val) =
        ((specBytes line.val).take me.val == str "CONNECT") := by
      rw [hcmp, hmethsb]
      rfl
    have ho : decide (method.val = (Array.to_slice (Array.make 7#usize
          [79#u8, 80#u8, 84#u8, 73#u8, 79#u8, 78#u8, 83#u8])).val) =
        ((specBytes line.val).take me.val == str "OPTIONS") := by
      rw [hcmp, hmethsb]
      rfl
    rw [hc, ho]
    obtain ⟨target, htarget, htargetv⟩ := request_target_spec line ts
      ((specBytes line.val).take me.val == str "CONNECT")
      ((specBytes line.val).take me.val == str "OPTIONS")
    change ∃ r, (do
      let o ← http1.start.request_target line ts _ _
      _) = ok r ∧ _
    rw [htarget]
    simp only [bind_ok]
    have hfrom : sbFrom line ts = (specBytes line.val).drop (me.val + 1) := by
      rw [sbFrom, ← specBytes_drop', hts]
    rw [hfrom] at htargetv
    cases htm : requestTargetM ((specBytes line.val).drop (me.val + 1))
        ((specBytes line.val).take me.val == str "CONNECT")
        ((specBytes line.val).take me.val == str "OPTIONS") with
    | none =>
      have hn : target = none := by cases target <;> simp_all
      subst target
      dsimp only
      obtain ⟨r, hr, hm⟩ := request_line_words_spec line no_cr me ts ts t hts (by omega) ht
      refine ⟨r, ?_, by simpa only [hts] using hm⟩
      simp only [t, lift, bind_ok] at hr
      convert hr using 1
    | some m =>
      cases target with
      | none => simp [htm] at htargetv
      | some target =>
        dsimp only
        simp only [Option.map_some, htm, Option.some.injEq] at htargetv
        have hend : target.end.val = me.val + 1 + m.stop := by
          have h := congrArg TgtM.stop htargetv
          simpa only [ofTarget, TgtM.shift, hts] using h
        have hmle := requestTargetM_le _ _ _ m htm
        simp only [List.length_drop, Http1ChunkLine.specBytes_length] at hmle
        have htargetle : target.end.val ≤ line.val.length := by omega
        obtain ⟨v, hv, hvv⟩ := version_tail_spec line target.end
        rw [hv]
        simp only [bind_ok]
        have hvfrom : sbFrom line target.end =
            (specBytes line.val).drop (me.val + 1 + m.stop) := by
          rw [sbFrom, ← specBytes_drop', hend]
        rw [hvfrom] at hvv
        cases v with
        | none =>
          simp only [Option.map_none] at hvv
          rw [← hvv]
          obtain ⟨r, hr, hm⟩ :=
            request_line_words_spec line no_cr me ts target.end t hts htargetle ht
          refine ⟨r, ?_, by simpa only [hend] using hm⟩
          simp only [t, lift, bind_ok] at hr
          convert hr using 1
        | some v =>
          simp only [Option.map_some] at hvv
          rw [← hvv]
          refine ⟨_, rfl, ?_⟩
          simp only [ofRequestLine, hts, hend, htargetv]

#print axioms request_line_words_spec
#print axioms request_line_spec

end Http1Bridge
