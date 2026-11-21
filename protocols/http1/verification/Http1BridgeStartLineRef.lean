import Http1BridgeStartLineSpec
import Http1BridgeIpLiteral
import Http1BridgeTargetWord3
import Http1BridgeHead

/-! # Bridge: `start::request_line` reads the request-line the reference reads

The translated `request_line` is `requestLineM` (`request_line_spec`). Here
`requestLineM` is tied to `parseRequestLine`: the line is valid exactly when
the reference reads it (`requestLineM_valid`), and then the method, the
version and the target are the reference's (`requestLineM_of_parse`). On the
translation this gives what `head.rs`'s bridge asks: `request_line_valid` and
`request_line_agrees` (`Http1Bridge.Head.LineAgrees`). -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1
open Http1ChunkLine (specByte specBytes)
open Http1Spec Http1Spec.Ref

namespace Http1Bridge

set_option autoImplicit false

/-! ## The method -/

theorem sp_not_tchar : isTchar bSP = false := by decide

theorem takeWhile_tchar {m : Http1Spec.Bytes} (hm : m.all isTchar = true) (r : Http1Spec.Bytes) :
    (m ++ bSP :: r).takeWhile isTchar = m := by
  rw [List.takeWhile_append_of_pos (fun a ha => List.all_eq_true.mp hm a ha)]
  simp [sp_not_tchar]

theorem take_takeWhile (p : Http1Spec.Byte → Bool) (s : Http1Spec.Bytes) :
    s.take (s.takeWhile p).length = s.takeWhile p := by
  have e := List.takeWhile_append_dropWhile (p := p) (l := s)
  calc s.take (s.takeWhile p).length
      = (s.takeWhile p ++ s.dropWhile p).take (s.takeWhile p).length := by rw [e]
    _ = s.takeWhile p := List.take_left

theorem add_bne_self (a : Nat) (l : Http1Spec.Bytes) : (a + l.length != a) = !l.isEmpty := by
  cases l with
  | nil => simp
  | cons x l =>
    rw [bne_iff_ne.mpr (by simp only [List.length_cons]; omega)]
    rfl

/-! ## A line the reference reads -/

theorem words_of_parse {s : Http1Spec.Bytes} {rl : RequestLine}
    (h : parseRequestLine s = some rl) :
    ∃ t, parseRequestWords s = some (rl.method, t, rl.version) ∧
      parseTarget rl.method t = some rl.target := by
  unfold parseRequestLine at h
  cases hw : parseRequestWords s with
  | none =>
    rw [hw] at h
    cases h
  | some q =>
    obtain ⟨m, t, v⟩ := q
    rw [hw] at h
    simp only at h
    cases ht : parseTarget m t with
    | none =>
      rw [ht] at h
      cases h
    | some tg =>
      rw [ht] at h
      simp only [Option.map_some, Option.some.injEq] at h
      subst h
      exact ⟨t, rfl, ht⟩

/-- On a line the reference reads as `rl`, `requestLineM` reads the same
method, version and target. -/
theorem requestLineM_of_parse {s : Http1Spec.Bytes} {rl : RequestLine}
    (h : parseRequestLine s = some rl) (noCr : Bool) :
    ∃ T, requestTargetM (s.drop (rl.method.length + 1)) (rl.method == str "CONNECT")
        (rl.method == str "OPTIONS") = some T ∧ TgtAgrees T rl.target ∧
      requestLineM s noCr =
        ⟨true, true, rl.method.length, rl.method.length + 1,
          rl.method.length + 1 + T.stop, rl.version, T.shift (rl.method.length + 1)⟩ := by
  obtain ⟨t, hw, ht⟩ := words_of_parse h
  obtain ⟨hm, -, hv, -, -, hs⟩ := (parseRequestWords_iff _ _ _ _).mp hw
  obtain ⟨hmne, hmall⟩ := (token_iff _).mp hm
  obtain ⟨T, hT, hstop, hagree⟩ := target_word_complete ipLitAgrees _ _ _ ht
  have hs' : s = rl.method ++ bSP :: (t ++ bSP :: rl.version.render) := by
    rw [hs]
    simp
  have hme : (s.takeWhile isTchar).length = rl.method.length := by
    rw [hs', takeWhile_tchar hmall]
  have hat : s[rl.method.length]? = some bSP := by
    rw [hs']
    simp
  have hne : rl.method.length ≠ 0 := by
    intro e
    exact hmne (List.eq_nil_of_length_eq_zero e)
  have htake : s.take rl.method.length = rl.method := by
    rw [hs']
    simp
  have hdrop : s.drop (rl.method.length + 1) = t ++ bSP :: rl.version.render := by
    rw [hs']
    simp
  have hT' : requestTargetM (s.drop (rl.method.length + 1)) (rl.method == str "CONNECT")
      (rl.method == str "OPTIONS") = some T := by
    rw [hdrop, requestTargetM_stop _ _ _ stop_sp]
    exact hT
  have hver : tailVersion (s.drop (rl.method.length + 1 + T.stop)) = some rl.version := by
    rw [← List.drop_drop, hdrop, hstop, List.drop_left]
    exact (parseVersion_iff _ _).mpr ⟨hv, rfl⟩
  refine ⟨T, hT', hagree, ?_⟩
  unfold requestLineM
  simp only [hme]
  rw [ite_eq_right (by simp [hne, hat]), htake, hT']
  simp only [hver]

/-- `requestLineM` finds a valid line only where the reference reads one. -/
theorem parse_of_requestLineM {s : Http1Spec.Bytes} {noCr : Bool}
    (h : (requestLineM s noCr).valid = true) : ∃ rl, parseRequestLine s = some rl := by
  unfold requestLineM at h
  simp only at h
  split at h
  · cases h
  rename_i hearly
  simp only [not_or, ne_eq, Decidable.not_not] at hearly
  obtain ⟨hne, hat⟩ := hearly
  split at h
  · simp only [wordsFrom] at h
    split at h
    · cases h
    · split at h <;> cases h
  rename_i T hT
  split at h
  swap
  · simp only [wordsFrom] at h
    split at h
    · cases h
    · split at h <;> cases h
  rename_i v hv
  generalize hme : (s.takeWhile isTchar).length = me at hne hat hT hv
  generalize hW : s.drop (me + 1) = W at hT
  have hle := requestTargetM_le _ _ _ _ hT
  -- what follows the target: SP and the version
  have hdW : W.drop T.stop = s.drop (me + 1 + T.stop) := by
    rw [← hW, List.drop_drop]
  cases hq : s.drop (me + 1 + T.stop) with
  | nil =>
    rw [hq] at hv
    cases hv
  | cons c vr =>
    rw [hq] at hv
    have hc : c = bSP := by
      unfold tailVersion at hv
      by_contra hc
      simp [hc] at hv
    subst hc
    have hpv : parseVersion vr = some v := by simpa [tailVersion] using hv
    obtain ⟨hvv, hvr⟩ := (parseVersion_iff _ _).mp hpv
    have hWs : W = W.take T.stop ++ bSP :: vr := by
      rw [← hq, ← hdW, List.take_append_drop]
    have hlen : (W.take T.stop).length = T.stop := by
      simp only [List.length_take]
      omega
    have hTw : requestTargetM (W.take T.stop) (s.take me == str "CONNECT")
        (s.take me == str "OPTIONS") = some T := by
      rw [← requestTargetM_stop _ vr _ stop_sp, ← hWs]
      exact hT
    obtain ⟨tg, htg⟩ := target_word_sound ipLitAgrees _ _ _ hTw hlen.symm
    obtain ⟨htv, -, hren⟩ := parseTarget_sound htg
    have hmt : s.take me = s.takeWhile isTchar := by
      rw [← hme, take_takeWhile]
    have hmall : (s.take me).all isTchar = true := by
      rw [hmt]
      exact List.all_takeWhile
    have hmne : s.take me ≠ [] := by
      intro e
      have := congrArg List.length e
      simp only [List.length_take, List.length_nil] at this
      have hlt : me < s.length := by
        by_contra hc
        rw [List.getElem?_eq_none (by omega)] at hat
        cases hat
      omega
    have hsW : s = s.take me ++ bSP :: W := by
      have e1 : s.drop me = bSP :: s.drop (me + 1) := by
        have h1 : (s.drop me)[0]? = some bSP := by simpa using hat
        cases hd : s.drop me with
        | nil =>
          rw [hd] at h1
          cases h1
        | cons z q =>
          rw [hd] at h1
          have hz : z = bSP := by simpa using h1
          have hq' : s.drop (me + 1) = q := by
            have h2 := congrArg (List.drop 1) hd
            simpa using h2
          rw [hz, hq']
      rw [← hW, ← e1, List.take_append_drop]
    have hwords : parseRequestWords s = some (s.take me, W.take T.stop, v) := by
      rw [parseRequestWords_iff]
      refine ⟨(token_iff _).mpr ⟨hmne, hmall⟩, ?_, hvv, ?_, ?_, ?_⟩
      · rw [← hren]
        exact target_render_ne tg htv
      · rw [← hren]
        exact all_ne_of_not_mem (target_render_avoids (Or.inl rfl) tg htv)
      · rw [← hren]
        exact target_render_avoids (Or.inr (Or.inl rfl)) tg htv
      · rw [hvr]
        conv_lhs => rw [hsW, hWs]
        simp
    refine ⟨⟨s.take me, tg, v⟩, ?_⟩
    simp only [parseRequestLine, hwords, htg, Option.map_some]

/-- `requestLineM` finds a valid line exactly where the reference reads one. -/
theorem requestLineM_valid (s : Http1Spec.Bytes) (noCr : Bool) :
    (requestLineM s noCr).valid = (parseRequestLine s).isSome := by
  cases hp : parseRequestLine s with
  | none =>
    cases hv : (requestLineM s noCr).valid with
    | false => rfl
    | true =>
      obtain ⟨rl, hrl⟩ := parse_of_requestLineM hv
      rw [hp] at hrl
      cases hrl
  | some rl =>
    obtain ⟨T, -, -, he⟩ := requestLineM_of_parse hp noCr
    rw [he]
    rfl

/-! ## On the translation -/

/-- A request-target reader's result that is not absolute-form has no
"http" or "https" scheme. -/
theorem requestTargetM_http {s : Http1Spec.Bytes} {c o : Bool} {T : TgtM}
    (h : requestTargetM s c o = some T) (hf : T.form ≠ .Absolute) : T.http = false := by
  unfold requestTargetM at h
  split at h
  · unfold authorityFormM at h
    split at h
    · cases h
      rfl
    · cases h
  · split at h
    · split at h
      · simp only [Option.map_eq_some_iff] at h
        obtain ⟨_, -, rfl⟩ := h
        rfl
      · split at h
        · split at h
          · cases h
            rfl
          · cases h
        · simp only [Option.map_eq_some_iff] at h
          obtain ⟨_, -, rfl⟩ := h
          exact absurd rfl hf
    · cases h

/-- `start::request_line` finds a valid line exactly where `parseRequestLine`
reads one. -/
theorem request_line_valid (line : Slice U8) (no_cr : Bool) :
    ∃ r, http1.start.request_line line no_cr = ok r ∧
      r.valid = (parseRequestLine (specBytes line.val)).isSome := by
  obtain ⟨r, hr, he⟩ := request_line_spec line no_cr
  refine ⟨r, hr, ?_⟩
  have := congrArg RLM.valid he
  rw [← requestLineM_valid _ no_cr, ← this]
  rfl

/-- On a line `parseRequestLine` reads as `rl`, `start::request_line` gives
what `head.rs`'s bridge reads of it (`Head.LineAgrees`). -/
theorem request_line_agrees (line : Slice U8) (no_cr : Bool) (rl : RequestLine)
    (h : parseRequestLine (specBytes line.val) = some rl) :
    ∃ r, http1.start.request_line line no_cr = ok r ∧ r.valid = true ∧
      Head.LineAgrees r rl := by
  obtain ⟨r, hr, he⟩ := request_line_spec line no_cr
  obtain ⟨T, hT, hagree, hm⟩ := requestLineM_of_parse h no_cr
  rw [hm] at he
  simp only [ofRequestLine, RLM.mk.injEq] at he
  obtain ⟨-, hvalid, hme, -, -, hver, htgt⟩ := he
  simp only [ofTarget, TgtM.shift, TgtM.mk.injEq] at htgt
  obtain ⟨hform, -, hhttp, hauth, huser, hhs, hhe, -, hport⟩ := htgt
  have hne : (r.target.host_end != r.target.host_start) = (T.hostEnd != T.hostStart) := by
    have e1 : r.target.host_end.val = rl.method.length + 1 + T.hostEnd := hhe
    have e2 : r.target.host_start.val = rl.method.length + 1 + T.hostStart := hhs
    by_cases hh : T.hostEnd = T.hostStart
    · have : r.target.host_end = r.target.host_start := by
        apply UScalar.eq_of_val_eq
        omega
      simp [this, hh]
    · have : r.target.host_end ≠ r.target.host_start := by
        intro e
        rw [e] at e1
        omega
      rw [bne_iff_ne.mpr this, bne_iff_ne.mpr hh]
  refine ⟨r, hr, hvalid, ⟨?_, ?_, ?_, hme, ?_⟩⟩
  · rw [hform, hport]
    cases htg : rl.target with
    | origin p q =>
      rw [htg] at hagree
      simp only [TgtAgrees] at hagree
      simp [hagree, Head.isAuthority, Head.connectPortBad]
    | asterisk =>
      rw [htg] at hagree
      simp only [TgtAgrees] at hagree
      simp [hagree, Head.isAuthority, Head.connectPortBad]
    | authority hh p =>
      rw [htg] at hagree
      obtain ⟨hf, hp, -, -⟩ := hagree
      simp [hf, hp, Head.isAuthority, Head.connectPortBad]
    | absolute u =>
      rw [htg] at hagree
      obtain ⟨hf, -⟩ := hagree
      simp [hf, Head.isAuthority, Head.connectPortBad]
  · rw [hhttp, hauth, hne]
    cases htg : rl.target with
    | absolute u =>
      rw [htg] at hagree
      obtain ⟨-, hh, ha, -, hlen⟩ := hagree
      rw [hh, ha, hlen]
      simp only [Head.httpHostBad, httpHostOkB]
      cases u.isHttpOrHttps <;> cases hau : u.authority <;> simp [add_bne_self]
    | origin p q =>
      rw [htg] at hagree
      rw [requestTargetM_http hT (fun hf => by simp only [TgtAgrees] at hagree; rw [hagree] at hf; cases hf)]
      simp [Head.httpHostBad]
    | asterisk =>
      rw [htg] at hagree
      rw [requestTargetM_http hT (fun hf => by simp only [TgtAgrees] at hagree; rw [hagree] at hf; cases hf)]
      simp [Head.httpHostBad]
    | authority hh p =>
      rw [htg] at hagree
      rw [requestTargetM_http hT (fun hf => by rw [hagree.1] at hf; cases hf)]
      simp [Head.httpHostBad]
  · rw [← hver]
    rfl
  · rw [hhttp, huser]
    cases htg : rl.target with
    | absolute u =>
      rw [htg] at hagree
      obtain ⟨-, hh, -, hu, -⟩ := hagree
      rw [hh, hu]
      simp only [targetUserinfoB]
      cases u.isHttpOrHttps <;> cases hau : u.authority <;> simp
    | origin p q =>
      rw [htg] at hagree
      rw [requestTargetM_http hT (fun hf => by simp only [TgtAgrees] at hagree; rw [hagree] at hf; cases hf)]
      simp [targetUserinfoB]
    | asterisk =>
      rw [htg] at hagree
      rw [requestTargetM_http hT (fun hf => by simp only [TgtAgrees] at hagree; rw [hagree] at hf; cases hf)]
      simp [targetUserinfoB]
    | authority hh p =>
      rw [htg] at hagree
      rw [requestTargetM_http hT (fun hf => by rw [hagree.1] at hf; cases hf)]
      simp [targetUserinfoB]

#print axioms requestLineM_of_parse
#print axioms parse_of_requestLineM
#print axioms requestLineM_valid
#print axioms request_line_valid
#print axioms request_line_agrees

end Http1Bridge
