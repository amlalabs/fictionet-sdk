import Http1Satisfiable.Fields

/-!
# A complete Content-Length message has its length

The decoder reports a head with its kind, and states a complete message
through the server's or client's outcome on the same octets, which parses the
head again. Delivery keeps Content-Length and the presence of
Transfer-Encoding (`Fields`), so both parses frame by the same length: the
content of a complete `length n` message has `n` octets and it has no
trailers (RFC 9112 6.3 item 6, 7.1.2).
-/

namespace Http1Spec

set_option autoImplicit false

theorem ciEq_comm (a b : Bytes) : ciEq a b = ciEq b a := by
  unfold ciEq
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq]
  exact ⟨fun e => e.symm, fun e => e.symm⟩

theorem readBody_length {ch : Choices} {fold : Bool} {conn : ConnEnd} {n : Nat} {s c : Bytes}
    {t : List Field} {next : Option Bytes} {tl : Nat}
    (h : ReadBody ch fold conn (.length n) s c t next tl) : c.length = n ∧ t = [] := by
  cases h with
  | length hb => exact ⟨hb, rfl⟩

/-- The fields `Delivers` gives a request, with the skip set it uses. -/
theorem delivers_fields {defs : FieldDefs} {r d : Request} (h : Delivers defs r d) :
    ∃ norm skip, NormalizeContentLength True r.headers norm ∧
      FieldsDelivered defs skip norm r.trailers d.headers d.trailers ∧
      skip nameCL = false ∧ skip nameTE = false := by
  obtain ⟨_, _, _, _, _, ⟨norm, hn, hm⟩, _, _⟩ := h
  split at hm
  · exact ⟨norm, _, hn, hm.1, cl_not_host, te_not_host⟩
  · exact ⟨norm, fun _ => false, hn, hm, rfl, rfl⟩

theorem refresh_values {now : Option HttpDate} {rcv dlv : List Field}
    (h : RefreshResponseDate now rcv dlv) {n : Bytes} (hn : ciEq n (str "Date") = false) :
    valuesOf dlv n = valuesOf rcv n := by
  rcases h with rfl | ⟨_, _, _, he⟩
  · rfl
  · induction he with
    | nil => rfl
    | @cons f g fs gs hfg _ ih =>
      have hd : ∀ x : Field, ciEq x.name (str "Date") = true → ciEq x.name n = false := by
        intro x hx
        rw [ciEq_congr n hx, ciEq_comm]; exact hn
      unfold valuesOf at ih ⊢
      rcases hfg with rfl | ⟨hdate, _, rfl⟩
      · simp only [List.filter_cons]
        split <;> simp [ih]
      · simp only [List.filter_cons, hd f hdate]
        simp [ih]

theorem trim_framing {cl : ClientFieldLimit} {p : Prop} {rs ds : List Field}
    (h : TrimFields cl p rs ds) {n : Bytes} (hn : framingField n = true) :
    valuesOf ds n = valuesOf rs n := by
  have hnot : ∀ f : Field, cl.mayTrim f = true → ciEq f.name n = false := by
    intro f hf
    cases hc : ciEq f.name n
    · rfl
    · have := framing_of_ciEq hn hc
      unfold ClientFieldLimit.mayTrim at hf
      simp [this] at hf
  induction h with
  | nil => rfl
  | @keep f rs ds _ ih =>
    unfold valuesOf at ih ⊢
    simp only [List.filter_cons]
    split <;> simp [ih]
  | @drop f rs ds _ hm _ ih =>
    unfold valuesOf at ih ⊢
    simp only [List.filter_cons, hnot f hm]
    simpa using ih
  | @truncate f v rs ds hm _ _ ih =>
    unfold valuesOf at ih ⊢
    have h1 := hnot f hm
    simp only [List.filter_cons, h1]
    simpa using ih

theorem trim_nil {cl : ClientFieldLimit} {p : Prop} {ds : List Field}
    (h : TrimFields cl p [] ds) : ds = [] := by
  cases h; rfl

/-- The fields `DeliversResponse` gives, through normalization, the Date
refresh and trimming, keep Content-Length and the presence of
Transfer-Encoding of the normalized fields. -/
theorem deliversResponse_fields {cl : ClientFieldLimit} {defs : FieldDefs} {method : Bytes}
    {rf : List Field} {r d : Response} (h : DeliversResponse cl defs method rf r d) :
    ∃ norm, NormalizeContentLength (method ≠ str "HEAD" ∧ isInformational r.status = false ∧
        r.status ≠ 204 ∧ r.status ≠ 304 ∧
        ¬ (method = str "CONNECT" ∧ isSuccessful r.status = true)) r.headers norm ∧
      valuesOf d.headers nameCL = valuesOf norm nameCL ∧
      (valuesOf norm nameTE = [] ↔ valuesOf d.headers nameTE = []) ∧
      (r.trailers = [] → d.trailers = []) := by
  obtain ⟨_, _, _, _, ⟨norm, refreshed, hh, tt, hn, hr, ht, htt, hfd⟩, _, _⟩ := h
  refine ⟨norm, hn, ?_, ?_, ?_⟩
  · rw [fieldsDelivered_cl hfd rfl, trim_framing ht cl_framing, refresh_values hr cl_not_date]
  · rw [← fieldsDelivered_te hfd rfl, trim_framing ht te_framing, refresh_values hr te_not_date]
  · intro hrt
    rw [hrt] at htt
    have := trim_nil htt
    subst this
    exact fieldsDelivered_no_trailers hfd

open Interface in
/-- RFC 9112 6.3 item 6: the request content of a complete `length n` request
has `n` octets, and it has no trailers. -/
theorem server_whole_length {cfg : DecoderConfig} {input : Bytes} {conn : ConnEnd}
    {r : Request} {n : Nat} {content : Bytes} {trailers : List Field} {rest : Bytes} {close : Bool}
    (hhead : RequestHeadOk cfg input conn r (.length n))
    (hacc : ServerOk cfg input conn (.accept { r with content, trailers } rest close)) :
    content.length = n ∧ trailers = [] := by
  obtain ⟨rl, fs, ah, _, hfr, hdel1, _⟩ := hhead
  have hrecv : ∃ req mc, RecvRequest cfg.limits cfg.choices input conn req rest mc ∧
      Delivers cfg.defs req { r with content, trailers } := by
    unfold ServerOk ServerAllowedUnder at hacc
    rcases hacc with ⟨req, rest', mc, d, close', hr, _, hout, hd, _⟩ | h | h | h | h | h | h | h
    · simp only [ServerOutcome.accept.injEq] at hout
      obtain ⟨rfl, rfl, rfl⟩ := hout
      exact ⟨req, mc, hr, hd⟩
    · obtain ⟨_, _, _, _, _, h⟩ := h
      simp [AnswersError] at h
    · obtain ⟨_, _, _, _, _, _, _, _, h⟩ := h
      cases h
    · cases h.1
    · obtain ⟨_, _, _, _, _, h⟩ := h
      cases h
    · cases h.2.2.2
    · cases h.2.1
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := h
      cases h
  obtain ⟨req, mc, hrecv, hdel2⟩ := hrecv
  obtain ⟨_, _, ah2, rl2, kind2, tlen, _, _, _, _, _, _, _, _, _, _, _, _, hfr2, hrb, _⟩ := hrecv
  obtain ⟨n1, s1, hn1, hfd1, hs1, ht1⟩ := delivers_fields hdel1
  obtain ⟨n2, s2, hn2, hfd2, hs2, ht2⟩ := delivers_fields hdel2
  have hk : kind2 = .length n := by
    refine framing_length_agree (c := ⟨true, [], 0, fs⟩) (d := ⟨true, [], 0, req.headers⟩)
      hfr hfr2 rfl rfl rfl ?_ hn1 hn2 ?_
    · simp only
      have a1 := normalize_other hn1 te_not_cl
      have a2 := normalize_other hn2 te_not_cl
      have b1 := fieldsDelivered_te hfd1 ht1
      have b2 := fieldsDelivered_te hfd2 ht2
      simp only [headRequest] at a1 b1
      rw [← a1, b1, ← a2, b2]
    · rw [← fieldsDelivered_cl hfd1 hs1, ← fieldsDelivered_cl hfd2 hs2]
  subst hk
  obtain ⟨hb, htr⟩ := readBody_length hrb
  obtain ⟨_, _, _, _, _, _, hc, _⟩ := hdel2
  refine ⟨?_, ?_⟩
  · simp only at hc; rw [hc]; exact hb
  · rw [htr] at hfd2
    exact fieldsDelivered_no_trailers hfd2

open Interface in
/-- RFC 9112 6.3 item 6: the content of a complete `length n` response has `n`
octets, and it has no trailers. -/
theorem client_whole_length {cfg : DecoderConfig} {method : Bytes} {rf : List Field}
    {input : Bytes} {conn : ConnEnd} {r : Response} {n : Nat} {content : Bytes}
    {trailers : List Field} {t : Nat} {a : After}
    (hhead : ResponseHeadOk cfg method rf input r (.length n))
    (hresp : ClientOk cfg method rf input conn (.response { r with content, trailers } t a)) :
    content.length = n ∧ trailers = [] := by
  obtain ⟨sl, fs, ah, _, hfr, hdel1⟩ := hhead
  have hrecv : ∃ r' a', RecvResponse cfg.choices method input conn r' a' ∧
      DeliversResponse cfg.fieldLimit cfg.defs method rf r' { r with content, trailers } := by
    unfold ClientOk ClientAllowedUnder at hresp
    rcases hresp.2.2 with ⟨r', a', d, t', hr, hout, hd, _⟩ | h | h | h | h | h | h | h
    · simp only [ClientOutcome.response.injEq] at hout
      obtain ⟨rfl, rfl, rfl⟩ := hout
      exact ⟨r', _, hr, hd⟩
    · cases h.1
    · obtain ⟨_, _, _, _, _, _, h⟩ := h
      cases h
    · obtain ⟨_, _, _, _, h⟩ := h
      cases h
    · obtain ⟨_, _, _, _, _, _, _, h⟩ := h
      cases h
    · cases h.2.2
    · cases h.2.2.2.2
    · cases h.2.2.2.2.2
  obtain ⟨r', a', hrecv, hdel2⟩ := hrecv
  obtain ⟨_, _, ah2, sl2, kind2, next, _, _, _, _, hst, _, hfr2, ⟨tlen, hrb⟩, _⟩ := hrecv
  obtain ⟨n1, hn1, hcl1, hte1, _⟩ := deliversResponse_fields hdel1
  obtain ⟨n2, hn2, hcl2, hte2, htr2⟩ := deliversResponse_fields hdel2
  have hcode : sl2.code = sl.code := by
    obtain ⟨_, _, hs1, _⟩ := hdel1
    obtain ⟨_, _, hs2, _⟩ := hdel2
    simp only at hs1 hs2
    rw [← hst, ← hs2, hs1]
  rw [hst, hcode] at hn2
  have hk : kind2 = .length n := by
    refine framing_length_agree (c := ⟨false, method, sl.code, fs⟩)
      (d := ⟨false, method, sl2.code, r'.headers⟩) hfr hfr2 rfl rfl hcode ?_ hn1 hn2 ?_
    · simp only
      have a1 := normalize_other hn1 te_not_cl
      have a2 := normalize_other hn2 te_not_cl
      simp only at a1 hte1 hte2
      rw [← a1, hte1, ← a2, hte2]
    · simp only at hcl1 hcl2
      rw [← hcl1, ← hcl2]
  subst hk
  obtain ⟨hb, htr⟩ := readBody_length hrb
  obtain ⟨_, _, _, _, _, hc, _⟩ := hdel2
  refine ⟨?_, htr2 htr⟩
  simp only at hc; rw [hc]; exact hb

end Http1Spec
