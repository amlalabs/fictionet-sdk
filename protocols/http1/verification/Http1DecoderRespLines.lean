import Http1RfcLinesClient
import Http1DecoderHeadRun
import Http1DecoderRespRead

/-! # The response head a client reads, and where its lines are

The client's head bounds (`fn bounds` with server false, head true) count the
whole head against `max_response`: `max_method + max_target + max_header +
11` octets, one more octet read past them (`cltB`, `respMax`). A response
head the client reads (`ClientHead`) is a complete head in the RFC
reference's words (`headOf ch false`), its status-line read
(`parseStatusLine`), its field lines read with each obs-fold replaced
(`parseFieldsFold`), its body framed for the request method (`framingF`),
a Content-Length the client can count, and the head within `respMax`
octets. Every head whose status-line is no longer than a request-line within
the limits and whose header section is within `maxHeader` octets is
(`respMax_of_within`).

`clt_lines`: when the reference of the lines ends a response head, the
start-line is at octet 0 and each field line `i` at `|start| + 2 + off fls
i`, with a CR after it. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_http1 fictionet_codec
open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts
open Http1BridgeLinesFacts Http1BridgeLines Http1BridgeLinesModel Http1Rfc.Lines
open Http1Bridge (sb)

set_option autoImplicit false

namespace Http1Rfc

/-- The limits with the header limit the client counts a whole response
head against (`max_response`). -/
def respLim (lim : Limits) : Limits :=
  { lim with maxHeader := lim.maxMethod + lim.maxTarget + lim.maxHeader + 11 }

/-- The bounds the client's scanner reads a response head with. -/
def cltB (lim : Limits) : LB := cltLB (respLim lim) Usize.max

/-- The most octets a response head the client reads has: a status-line as
long as a request-line within the limits (`maxMethod + maxTarget + 10`),
its CRLF, and a header section of `maxHeader` octets. -/
def respMax (lim : Limits) : Nat := lim.maxMethod + lim.maxTarget + lim.maxHeader + 12

/-- A complete response head with a status-line no longer than a
request-line within the limits and a header section, with the empty line
that ends it, within `maxHeader` octets (as `ResponseWithin` measures it) is
within `respMax`. -/
theorem respMax_of_within (lim : Limits) (ch : Choices) (h0 : ch.emptyLinesBeforeResponse = 0)
    (w st : Bytes) (fls : List Bytes) (ah : Bytes)
    (hc : headOf ch false w = .complete st fls ah)
    (hst : st.length ≤ lim.maxMethod + lim.maxTarget + 10)
    (hsec : (joinLines fls ++ CRLF).length ≤ lim.maxHeader) :
    w.length - ah.length ≤ respMax lim := by
  rw [headOf_client ch h0, scanHead_complete_iff] at hc
  obtain ⟨-, -, hw⟩ := hc
  rw [hw]
  simp only [List.length_append, List.length_cons, CRLF, List.length_nil] at hsec ⊢
  unfold respMax
  omega

/-- The client's head bounds, as the reference of the lines reads them. -/
theorem lbOf_client (limits : http1.head.Limits) (bd : http1.lines.Bounds) (lim : Limits)
    (h : http1.decoder.bounds limits false true = ok bd)
    (hfit : limits.max_method.val + limits.max_target.val + limits.max_header.val + 11 ≤
      Usize.max)
    (hT : limits.max_target.val = lim.maxTarget) (hM : limits.max_method.val = lim.maxMethod)
    (hH : limits.max_header.val = lim.maxHeader) : lbOf true bd = cltB lim := by
  obtain ⟨r, hr, hrv⟩ := Http1BridgeDecoder.max_response_spec limits
  have hr' := hrv (by unfold Http1BridgeDecoder.respLimit; omega)
  unfold http1.decoder.bounds at h
  simp only [hr, Bool.false_eq_true, ↓reduceIte, bind_ok, Result.ok.injEq] at h
  subst h
  unfold Http1BridgeDecoder.respLimit at hr'
  simp [lbOf, cltB, cltLB, respLim, hr', hT, hM, hH]

/-! ## Where the lines of a response head are -/

theorem off_succ (ls : List Bytes) (i : Nat) (hi : i < ls.length) :
    off ls (i + 1) = off ls i + ls[i].length + 2 := by
  unfold off
  simp only [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  omega

theorem joinLines_drop_off (ls : List Bytes) (i : Nat) (hi : i < ls.length) :
    (joinLines ls).drop (off ls i) = ls[i] ++ CRLF ++ joinLines (ls.drop (i + 1)) := by
  have e : joinLines ls = joinLines (ls.take i) ++ joinLines (ls.drop i) := by
    rw [← joinLines_append, List.take_append_drop]
  rw [off_eq_join, e, List.drop_left, List.drop_eq_getElem_cons hi]
  rfl

/-- When the reference of the lines ends a response head after `n` octets:
the start-line `st` is at octet 0, the octets hold a complete head of `st`
and the field lines `fls` the reference kept, and field line `i` is at
`|st| + 2 + off fls i`, a CR right after it. -/
theorem clt_lines (L : Limits) (m : Nat) (ch : Choices) (h0 : ch.emptyLinesBeforeResponse = 0)
    (w : Bytes) (n : Nat) (h : (ref (cltLB L m) w).out = .done n) :
    ∃ st, (ref (cltLB L m) w).start = some (0, st) ∧
      headOf ch false w = .complete st ((ref (cltLB L m) w).fields.map Prod.snd) (w.drop n) ∧
      ∀ i (hi : i < (ref (cltLB L m) w).fields.length),
        (ref (cltLB L m) w).fields[i] = (st.length + 2 +
          off ((ref (cltLB L m) w).fields.map Prod.snd) i, (ref (cltLB L m) w).fields[i].2) ∧
        w[st.length + 2 + off ((ref (cltLB L m) w).fields.map Prod.snd) i +
          (ref (cltLB L m) w).fields[i].2.length]? = some bCR := by
  obtain ⟨-, -, st, hst, hc⟩ := clt_done L m ch h0 w n h
  refine ⟨st, hst, hc, ?_⟩
  obtain ⟨-, -, -, hfirst, hnext, -⟩ := srv_lines (cltLB L m) w
  generalize hF : (ref (cltLB L m) w).fields = F at hfirst hnext hc ⊢
  have hpos : ∀ i (hi : i < F.length), F[i].1 = st.length + 2 + off (F.map Prod.snd) i := by
    intro i
    induction i with
    | zero =>
      intro hi
      have := hfirst 0 st F[0].1 F[0].2 hst (by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hi])
      simp [off, this]
    | succ i ih =>
      intro hi
      have h1 := hnext i F[i] F[i + 1] (List.getElem?_eq_getElem (by omega))
        (List.getElem?_eq_getElem hi)
      rw [off_succ _ i (by simp; omega), ← h1, ih (by omega)]
      simp
      omega
  intro i hi
  refine ⟨by rw [← hpos i hi], ?_⟩
  rw [headOf_client ch h0, scanHead_complete_iff] at hc
  obtain ⟨-, -, hw⟩ := hc
  generalize hfls : F.map Prod.snd = fls at hw ⊢
  have hil : i < fls.length := by rw [← hfls]; simp; omega
  have hl : fls[i] = F[i].2 := by subst hfls; simp
  have hZ : ∀ (Z : Bytes) (j : Nat), (st ++ bCR :: bLF :: Z)[st.length + 2 + j]? = Z[j]? := by
    intro Z j
    rw [List.getElem?_append_right (by omega),
      show st.length + 2 + j - st.length = j + 2 by omega]
    rfl
  have hle : off fls i ≤ (joinLines fls).length := by
    rw [off_eq_join, join_take_drop fls i]; omega
  rw [hw, show st.length + 2 + off fls i + F[i].2.length =
    st.length + 2 + (off fls i + F[i].2.length) by omega, hZ, ← List.getElem?_drop,
    List.drop_append_of_le_length hle, joinLines_drop_off fls i hil, hl]
  simp [CRLF]

/-! ## The response head a client reads -/

/-- The octets `w` begin with a response head the client reads, answering a
request with method `method`: a complete head (`headOf ch false`), its
status-line `sl`, its fields `fs` with each obs-fold replaced, its body kind
`kind` (`framingF`) with a Content-Length the client can count, `ah` the
octets after it, and at most `respMax lim` octets in all. -/
def ClientHead (lim : Limits) (ch : Choices) (method w : Bytes) (sl : StatusLine) (fs : List Field)
    (kind : BodyKind) (ah : Bytes) : Prop :=
  ∃ start fls, headOf ch false w = .complete start fls ah ∧ parseStatusLine start = some sl ∧
    parseFieldsFold fls = some fs ∧ framingF ch ⟨false, method, sl.code, fs⟩ = .ok kind ∧
    Http1Bridge.Head.overCountB kind = false ∧ w.length - ah.length ≤ respMax lim

/-- `ClientHead` in the words of `readResponse` of `Http1Decode`: the head
`readResponse` reads, within the client's limit. -/
theorem clientHead_iff (lim : Limits) (ch : Choices) (b : BodyLimits) (method w : Bytes) :
    (∃ sl fs kind ah, ClientHead lim ch method w sl fs kind ah) ↔
      ∃ r kind run start fls ah, readResponse ch b method w = some (r, kind, run) ∧
        headOf ch false w = .complete start fls ah ∧
        Http1Bridge.Head.overCountB kind = false ∧ w.length - ah.length ≤ respMax lim := by
  constructor
  · rintro ⟨sl, fs, kind, ah, start, fls, hc, hs, hf, hk, ho, hl⟩
    refine ⟨respOf sl fs kind, kind, bodyRun false b kind ah, start, fls, ah, ?_, hc, ho, hl⟩
    unfold readResponse
    simp [hc, hs, hf, hk, respOf]
  · rintro ⟨r, kind, run, start, fls, ah, hr, hc, ho, hl⟩
    obtain ⟨start', fls', ah', sl, fs, hc', hs, hf, hk, -, -⟩ := DecodeFacts.readResponse_some hr
    rw [hc] at hc'
    simp only [HeadScan.complete.injEq] at hc'
    obtain ⟨rfl, rfl, rfl⟩ := hc'
    exact ⟨sl, fs, kind, ah, start, fls, hc, hs, hf, hk, ho, hl⟩

theorem clientHead_append {lim : Limits} {ch : Choices} {method w : Bytes} {sl : StatusLine}
    {fs : List Field} {kind : BodyKind} {ah : Bytes} (X : Bytes)
    (h : ClientHead lim ch method w sl fs kind ah) :
    ClientHead lim ch method (w ++ X) sl fs kind (ah ++ X) := by
  obtain ⟨start, fls, hc, hs, hf, hk, ho, hl⟩ := h
  refine ⟨start, fls, headOf_complete_append ch false w X start fls ah hc, hs, hf, hk, ho, ?_⟩
  simp only [List.length_append]
  omega

/-- A head the client reads is one the reference of the lines ends where it
ends. -/
theorem clientHead_done {lim : Limits} {ch : Choices} (h0 : ch.emptyLinesBeforeResponse = 0)
    (hU : respMax lim ≤ Usize.max) {method w : Bytes} {sl : StatusLine} {fs : List Field}
    {kind : BodyKind} {ah : Bytes} (h : ClientHead lim ch method w sl fs kind ah) :
    (ref (cltB lim) w).out = .done (w.length - ah.length) := by
  obtain ⟨start, fls, hc, -, -, -, -, hl⟩ := h
  exact clt_complete (respLim lim) Usize.max ch h0 w start fls ah hc
    (by simp only [respLim]; unfold respMax at hl; omega)
    (by simp only [respLim]; unfold respMax at hU; omega)

theorem not_clientHead_of_more {lim : Limits} {ch : Choices} (h0 : ch.emptyLinesBeforeResponse = 0)
    (hU : respMax lim ≤ Usize.max) {method w : Bytes} (h : (ref (cltB lim) w).out = .more) :
    ¬ ∃ sl fs kind ah, ClientHead lim ch method w sl fs kind ah := by
  rintro ⟨sl, fs, kind, ah, hh⟩
  rw [clientHead_done h0 hU hh] at h
  cases h

/-- The client's reference of the lines gives up on no line for its length
alone while the octets are within `usize`. -/
theorem clt_endVerdict (lim : Limits) (P : Bytes) (hP : P.length ≤ Usize.max) :
    endVerdict (cltB lim) P ≠ .tooLarge := by
  unfold endVerdict
  split
  · rename_i ls t hsp
    have hlen := split_length P ls t hsp
    have hc : clean t ≤ t.length := by
      unfold clean
      exact (List.takeWhile_sublist _).length_le
    have hlo : Http1BridgeLinesFacts.lineOver (cltB lim) ls t = false := by
      unfold Http1BridgeLinesFacts.lineOver
      have : ¬ clean t > (cltB lim).maxLine := by simp only [cltB, clt_maxLine]; omega
      simp [this]
    simp [hlo]
  · simp

/-- Octets the reference of the lines settles begin with a head the client
reads exactly when they do with more octets after them. -/
theorem clientHead_settled_iff {lim : Limits} {ch : Choices} (h0 : ch.emptyLinesBeforeResponse = 0)
    (hU : respMax lim ≤ Usize.max) (method P X : Bytes)
    (hP : (ref (cltB lim) P).out ≠ .more) :
    (∃ sl fs kind ah, ClientHead lim ch method P sl fs kind ah) ↔
      (∃ sl fs kind ah, ClientHead lim ch method (P ++ X) sl fs kind ah) := by
  constructor
  · rintro ⟨sl, fs, kind, ah, h⟩
    exact ⟨sl, fs, kind, _, clientHead_append X h⟩
  · rintro ⟨sl, fs, kind, ah, h⟩
    have hd := clientHead_done h0 hU h
    obtain ⟨start, fls, hc, hs, hf, hk, ho, hl⟩ := h
    cases hfP : first (cltB lim) P with
    | none =>
      -- nothing settled in `P`: then `P` is within the limit, so no line of
      -- it is over the line limit, and the reference would say `more`
      exfalso
      obtain ⟨k, v, hfk⟩ := first_of_done (cltB lim) (P ++ X) _ (Or.inl hd)
      have hks := settledAt_some hfk
      obtain ⟨-, hset, -⟩ := clt_done (respLim lim) Usize.max ch h0 (P ++ X) _ hd
      have hkm : k ≤ respMax lim := by
        unfold cltB at hks; rw [hks] at hset; omega
      obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff _ _ _ _).mp hfk
      by_cases hkP : k ≤ P.length
      · have : first (cltB lim) P = some (k, v) := by
          apply (first_some_iff _ _ _ _).mpr
          refine ⟨h1, hkP, ?_, fun i hi1 hi2 => ?_⟩
          · rw [List.take_append_of_le_length hkP] at h3; exact h3
          · have := h4 i hi1 hi2
            rw [List.take_append_of_le_length (by omega)] at this; exact this
        rw [hfP] at this; cases this
      · rw [ref_none hfP] at hP
        simp only at hP
        rcases endVerdict_cases (cltB lim) P with e | e
        · exact clt_endVerdict lim P (by omega) e
        · exact hP e
    | some kv =>
      obtain ⟨k, v⟩ := kv
      have hf' := first_append (cltB lim) P X hfP
      have href : ref (cltB lim) (P ++ X) = ref (cltB lim) P := by
        rw [ref_some hfP, ref_some hf', List.take_append_of_le_length
          ((first_some_iff _ _ k v).mp hfP).2.1]
      rw [href] at hd
      obtain ⟨hnP, -, st', -, hcP⟩ := clt_done (respLim lim) Usize.max ch h0 P _ hd
      have hc' := headOf_complete_append ch false P X _ _ _ hcP
      rw [hc] at hc'
      simp only [HeadScan.complete.injEq] at hc'
      obtain ⟨rfl, rfl, hah⟩ := hc'
      refine ⟨sl, fs, kind, _, start, _, hcP, hs, hf, hk, ho, ?_⟩
      have := congrArg List.length hah
      simp only [List.length_append, List.length_drop] at this hl ⊢
      omega

end Http1Rfc

#print axioms Http1Rfc.respMax_of_within
#print axioms Http1Rfc.lbOf_client
#print axioms Http1Rfc.clt_lines
#print axioms Http1Rfc.clientHead_iff
#print axioms Http1Rfc.clientHead_done
#print axioms Http1Rfc.clientHead_settled_iff
