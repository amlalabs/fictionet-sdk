import Http1EngineSpec

/-!
# Field facts the satisfying engine needs

The decoder may parse one head in more than one way (obs-fold replacement
chooses the number of spaces), and the protocol contract states a complete
message's content through its own parse. This file shows that every such
parse agrees on what the engine relies on: a head framed by Content-Length
`n` has a complete body of exactly `n` octets with no trailers. The argument
goes through the delivered fields only (`Delivers`, `DeliversResponse`): the
fields that frame a message are delivered unchanged (RFC 9110 5.3, 8.6; RFC
9112 6.3).
-/

namespace Http1Spec

set_option autoImplicit false

/-! ## Names and values -/

theorem ciEq_congr {a b : Bytes} (c : Bytes) (h : ciEq a b = true) : ciEq a c = ciEq b c := by
  unfold ciEq at *
  have : lowerBytes a = lowerBytes b := by simpa using h
  rw [this]

theorem valuesOf_eq_nil {fs : List Field} {n : Bytes} :
    valuesOf fs n = [] ↔ ∀ f ∈ fs, ciEq f.name n = false := by
  unfold valuesOf
  simp [List.filter_eq_nil_iff]

theorem combinedValue_eq_none {fs : List Field} {n : Bytes} :
    combinedValue fs n = none ↔ valuesOf fs n = [] := by
  unfold combinedValue
  split <;> simp_all

theorem combinedValue_congr {fs gs : List Field} {n : Bytes}
    (h : valuesOf fs n = valuesOf gs n) : combinedValue fs n = combinedValue gs n := by
  unfold combinedValue
  rw [h]

abbrev nameCL : Bytes := str "Content-Length"
abbrev nameTE : Bytes := str "Transfer-Encoding"

theorem te_not_cl : ciEq nameTE nameCL = false := by decide
theorem cl_not_host : ciEq nameCL (str "Host") = false := by decide
theorem te_not_host : ciEq nameTE (str "Host") = false := by decide
theorem cl_not_date : ciEq nameCL (str "Date") = false := by decide
theorem te_not_date : ciEq nameTE (str "Date") = false := by decide
theorem cl_singleton (other : Bytes → Bool) : listBasedKnown other nameCL = false := by
  unfold listBasedKnown
  rw [ite_eq_left (by decide)]
theorem cl_framing : framingField nameCL = true := by decide
theorem te_framing : framingField nameTE = true := by decide

/-- A field named like a header-only field is header-only. -/
theorem headerOnly_of_ciEq {f : Field} {n : Bytes} (hn : headerOnlyField n = true)
    (h : ciEq f.name n = true) : headerOnlyField f.name = true := by
  unfold headerOnlyField at *
  simp only [ciEq_congr _ h]
  exact hn

theorem framing_of_ciEq {a n : Bytes} (hn : framingField n = true)
    (h : ciEq a n = true) : framingField a = true := by
  unfold framingField at *
  simp only [ciEq_congr _ h]
  exact hn

/-- Fields allowed to merge never carry a header-only name. -/
theorem valuesOf_merged {merged : List Field} {defs : FieldDefs} {n : Bytes}
    (hm : ∀ f ∈ merged, headerOnlyField f.name = false ∧ defs.mergeable f.name = true)
    (hn : headerOnlyField n = true) : valuesOf merged n = [] := by
  rw [valuesOf_eq_nil]
  intro f hf
  cases h : ciEq f.name n
  · rfl
  · have := headerOnly_of_ciEq hn h
    rw [(hm f hf).1] at this
    cases this

theorem cl_headerOnly : headerOnlyField nameCL = true := by decide
theorem te_headerOnly : headerOnlyField nameTE = true := by decide

/-! ## Delivery keeps the framing fields -/

/-- `FieldsDelivered` keeps the values of a singleton header-only field and the
presence of a header-only field. -/
theorem fieldsDelivered_cl {defs : FieldDefs} {skip : Bytes → Bool} {rh rt dh dt : List Field}
    {preserve : Prop} (h : FieldsDelivered defs skip rh rt dh dt preserve)
    (hs : skip nameCL = false) : valuesOf dh nameCL = valuesOf rh nameCL := by
  obtain ⟨_, merged, _, _, hm, he, _⟩ := h
  have hskip : (skip nameCL || !(valuesOf merged nameCL).isEmpty) = false := by
    rw [hs, valuesOf_merged hm cl_headerOnly]; rfl
  obtain ⟨hpres, hvals⟩ := he nameCL hskip
  by_cases hne : valuesOf rh nameCL = []
  · rw [hne]; exact hpres.mp hne
  · exact (hvals hne).2 (cl_singleton _)

theorem fieldsDelivered_te {defs : FieldDefs} {skip : Bytes → Bool} {rh rt dh dt : List Field}
    {preserve : Prop} (h : FieldsDelivered defs skip rh rt dh dt preserve)
    (hs : skip nameTE = false) : valuesOf rh nameTE = [] ↔ valuesOf dh nameTE = [] := by
  obtain ⟨_, merged, _, _, hm, he, _⟩ := h
  have hskip : (skip nameTE || !(valuesOf merged nameTE).isEmpty) = false := by
    rw [hs, valuesOf_merged hm te_headerOnly]; rfl
  exact (he nameTE hskip).1

/-- Without received trailers no trailer is delivered. -/
theorem fieldsDelivered_no_trailers {defs : FieldDefs} {skip : Bytes → Bool} {rh dh dt : List Field}
    {preserve : Prop} (h : FieldsDelivered defs skip rh [] dh dt preserve) : dt = [] := by
  obtain ⟨kept, merged, hp, hk, _⟩ := h
  cases hp
  cases dt with
  | nil => rfl
  | cons f fs =>
    have := (hk f.name rfl).1
    have hnil : valuesOf ([] : List Field) f.name = [] := rfl
    have hd := this.mp hnil
    rw [valuesOf_eq_nil] at hd
    have := hd f (List.mem_cons_self)
    unfold ciEq at this
    simp at this

/-! ## Content-Length normalization -/

theorem normalize_other {act : Prop} {fs norm : List Field} (h : NormalizeContentLength act fs norm)
    {n : Bytes} (hn : ciEq n nameCL = false) : valuesOf norm n = valuesOf fs n := by
  rcases h with ⟨_, rfl⟩ | ⟨_, _, _, _, _, _, hrest⟩
  · rfl
  · exact hrest n hn

/-- The first run of digits in a value. -/
def firstDigits (s : Bytes) : Bytes := (s.dropWhile (fun x => !isDigit x)).takeWhile isDigit

theorem contentLengthValue_all {s : Bytes} (h : contentLengthValue s) :
    s ≠ [] ∧ s.all isDigit = true := by
  obtain ⟨n, hn, hr⟩ := h
  induction n generalizing s with
  | zero => cases hn
  | succ k ih =>
    obtain ⟨x, y, rfl, ⟨c, rfl, hc⟩, hy⟩ := hr
    refine ⟨by simp, ?_⟩
    cases k with
    | zero =>
      have : y = [] := hy
      subst this; simp [hc]
    | succ k =>
      have := (ih (by omega) hy).2
      simp [hc, this]

theorem ows_all {s : Bytes} (h : OWS s) : s.all isWsp = true := by
  obtain ⟨n, hr⟩ := h
  induction n generalizing s with
  | zero => cases hr; rfl
  | succ k ih =>
    obtain ⟨x, y, rfl, ⟨c, rfl, hc⟩, hy⟩ := hr
    simp [hc, ih hy]

theorem wsp_not_digit {x : Byte} (h : isWsp x = true) : isDigit x = false := by
  unfold isWsp bSP bHTAB at h
  unfold isDigit
  revert h
  generalize x = y
  revert y
  decide

private theorem dropWhile_nondigit_of_all {s rest : Bytes} (h : s.all (fun x => !isDigit x) = true) :
    (s ++ rest).dropWhile (fun x => !isDigit x) = rest.dropWhile (fun x => !isDigit x) := by
  induction s with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [h.1, ih h.2]

private theorem takeWhile_digits {x rest : Bytes} (hx : x.all isDigit = true)
    (hr : ∀ y, rest.head? = some y → isDigit y = false) :
    (x ++ rest).takeWhile isDigit = x := by
  induction x with
  | nil =>
    cases rest with
    | nil => rfl
    | cons y ys => simp [hr y rfl]
  | cons y ys ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hx
    simp [hx.1, ih hx.2]

private theorem firstDigits_of_digits {x rest : Bytes} (hne : x ≠ []) (hx : x.all isDigit = true)
    (hr : ∀ y, rest.head? = some y → isDigit y = false) : firstDigits (x ++ rest) = x := by
  unfold firstDigits
  cases x with
  | nil => exact absurd rfl hne
  | cons y ys =>
    have hy : isDigit y = true := by simp only [List.all_cons, Bool.and_eq_true] at hx; exact hx.1
    have : (y :: ys ++ rest).dropWhile (fun x => !isDigit x) = y :: ys ++ rest := by
      simp [hy]
    rw [this]
    exact takeWhile_digits hx hr

private theorem tail_head_nondigit {rest : Bytes} {es : List Bytes}
    (h : RecipientListTail contentLengthValue rest es) :
    ∀ y, rest.head? = some y → isDigit y = false := by
  cases h with
  | nil => intro y hy; cases hy
  | @cons w1 w2 x r e es hw1 _ _ _ =>
    intro y hy
    have hw := ows_all hw1
    cases w1 with
    | nil => simp [bComma] at hy; subst hy; decide
    | cons z zs =>
      simp at hy; subst hy
      simp only [List.all_cons, Bool.and_eq_true] at hw
      exact wsp_not_digit hw.1

private theorem firstDigits_tail {rest : Bytes} {es : List Bytes}
    (h : RecipientListTail contentLengthValue rest es) :
    ∀ e, es.head? = some e → e = firstDigits rest := by
  induction h with
  | nil => intro e he; cases he
  | @cons w1 w2 x r e es hw1 hw2 hx ht ih =>
    intro e' he
    have hpre : (w1 ++ [bComma] ++ w2).all (fun x => !isDigit x) = true := by
      have h1 := ows_all hw1
      have h2 := ows_all hw2
      simp only [List.all_append, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true]
      refine ⟨⟨?_, by decide⟩, ?_⟩
      · rw [List.all_eq_true] at h1 ⊢
        intro y hy; simp [wsp_not_digit (h1 y hy)]
      · rw [List.all_eq_true] at h2 ⊢
        intro y hy; simp [wsp_not_digit (h2 y hy)]
    have hshape : w1 ++ [bComma] ++ w2 ++ x ++ r = (w1 ++ [bComma] ++ w2) ++ (x ++ r) := by
      simp [List.append_assoc]
    have hd : firstDigits (w1 ++ [bComma] ++ w2 ++ x ++ r) = firstDigits (x ++ r) := by
      unfold firstDigits
      rw [hshape, dropWhile_nondigit_of_all hpre]
    rw [hd]
    rcases hx with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
    · exact ih e' he
    · simp at he
      rw [← he]
      obtain ⟨_, hall⟩ := contentLengthValue_all hp
      exact (firstDigits_of_digits hne hall (tail_head_nondigit ht)).symm

/-- The first element of a Content-Length list is the value's first run of digits. -/
theorem recipientList_cl_head {s : Bytes} {es : List Bytes}
    (h : RecipientList contentLengthValue s es) : ∀ e, es.head? = some e → e = firstDigits s := by
  obtain ⟨x, rest, e0, es', rfl, hx, ht, rfl⟩ := h
  rcases hx with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
  · exact firstDigits_tail ht
  · intro e he
    simp at he
    rw [← he]
    obtain ⟨_, hall⟩ := contentLengthValue_all hp
    exact (firstDigits_of_digits hne hall (tail_head_nondigit ht)).symm

/-- A Content-Length list whose members share a value determines that value. -/
theorem recipientList_cl_value {s : Bytes} {es es' : List Bytes} {n n' : Nat}
    (h : RecipientList contentLengthValue s es) (hne : es ≠ []) (hv : ∀ e ∈ es, decValue e = n)
    (h' : RecipientList contentLengthValue s es') (hne' : es' ≠ [])
    (hv' : ∀ e ∈ es', decValue e = n') : n = n' := by
  cases es with
  | nil => exact absurd rfl hne
  | cons e r =>
    cases es' with
    | nil => exact absurd rfl hne'
    | cons e' r' =>
      have h1 := recipientList_cl_head h e rfl
      have h2 := recipientList_cl_head h' e' rfl
      rw [← hv e List.mem_cons_self, ← hv' e' List.mem_cons_self, h1, h2]

/-- `ContentLength` is a function of the combined Content-Length value. -/
theorem contentLength_unique {ch : Choices} {fs gs : List Field} {a b : ClResult}
    (ha : ContentLength ch fs a) (hb : ContentLength ch gs b)
    (he : valuesOf fs nameCL = valuesOf gs nameCL) : a = b := by
  unfold ContentLength at ha hb
  rw [combinedValue_congr he] at ha
  split at ha
  · rename_i hn
    rw [hn] at hb; exact ha.trans hb.symm
  · rename_i v hv
    rw [hv] at hb
    rcases ha with ⟨hc, rfl⟩ | ⟨hc, hl⟩
    · rcases hb with ⟨_, rfl⟩ | ⟨hc', _⟩
      · rfl
      · exact absurd hc hc'
    · rcases hb with ⟨hc', _⟩ | ⟨_, hl'⟩
      · exact absurd hc' hc
      rcases hl with ⟨es, n, hr, hne, hv1, hch⟩ | ⟨hno, rfl⟩
      · rcases hl' with ⟨es', n', hr', hne', hv2, hch'⟩ | ⟨hno', _⟩
        · have := recipientList_cl_value hr hne hv1 hr' hne' hv2
          subst this
          rcases hch with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> rcases hch' with ⟨h2, rfl⟩ | ⟨h2, rfl⟩
          · rfl
          · rw [h1] at h2; cases h2
          · rw [h1] at h2; cases h2
          · rfl
        · exact absurd ⟨es, n, hr, hne, hv1⟩ hno'
      · rcases hl' with ⟨es', n', hr', hne', hv2, _⟩ | ⟨_, rfl⟩
        · exact absurd ⟨es', n', hr', hne', hv2⟩ hno
        · rfl

/-! ## Framing by Content-Length -/

/-- Framing `length n` comes from a valid Content-Length without
Transfer-Encoding, outside RFC 9112 6.3 items 1 and 2. -/
theorem framing_length {ch : Choices} {c : FramingCtx} {n : Nat}
    (h : Framing ch c (.ok (.length n))) :
    ¬ (c.isRequest = false ∧ (c.requestMethod = str "HEAD" ∨ isInformational c.status = true ∨
      c.status = 204 ∨ c.status = 304)) ∧
    ¬ (c.isRequest = false ∧ c.requestMethod = str "CONNECT" ∧ isSuccessful c.status = true) ∧
    valuesOf c.fields nameTE = [] ∧ ContentLength ch c.fields (.value n) := by
  unfold Framing at h
  split at h
  · split at h
    · cases h
    · split at h <;> cases h
  · rename_i h1
    split at h
    · cases h
    · rename_i h2
      refine ⟨h1, h2, ?_⟩
      cases hte : combinedValue c.fields (str "Transfer-Encoding") with
      | some tv =>
        rw [hte] at h
        simp at h
      | none =>
        rw [hte] at h
        refine ⟨combinedValue_eq_none.mp hte, ?_⟩
        obtain ⟨cl, hcl, hm⟩ := h
        cases cl with
        | invalid => cases hm
        | rejected => cases hm
        | value m => cases hm; exact hcl
        | absent => simp at hm

/-- A context outside items 1 and 2, without Transfer-Encoding, frames by its
Content-Length result. -/
theorem framing_cl {ch : Choices} {c : FramingCtx} {k : BodyKind}
    (h : Framing ch c (.ok k))
    (h1 : ¬ (c.isRequest = false ∧ (c.requestMethod = str "HEAD" ∨ isInformational c.status = true ∨
      c.status = 204 ∨ c.status = 304)))
    (h2 : ¬ (c.isRequest = false ∧ c.requestMethod = str "CONNECT" ∧ isSuccessful c.status = true))
    (hte : valuesOf c.fields nameTE = []) {n : Nat} (hcl : ContentLength ch c.fields (.value n)) :
    k = .length n := by
  unfold Framing at h
  rw [ite_eq_right h1, ite_eq_right h2] at h
  have hnone : combinedValue c.fields (str "Transfer-Encoding") = none :=
    combinedValue_eq_none.mpr hte
  rw [hnone] at h
  obtain ⟨cl, hcl', hm⟩ := h
  have := contentLength_unique hcl hcl' rfl
  subst this
  cases hm; rfl

/-- Normalized Content-Length lines: kept, or one numeral of the list's value. -/
theorem normalize_cl {act : Prop} {fs norm : List Field} (h : NormalizeContentLength act fs norm) :
    (valuesOf norm nameCL = valuesOf fs nameCL ∧ ¬ ∃ n, NeedsClNormalization act fs n) ∨
    (∃ n v, NeedsClNormalization act fs n ∧ contentLengthValue v ∧ decValue v = n ∧
      valuesOf norm nameCL = [v]) := by
  rcases h with ⟨hn, rfl⟩ | ⟨n, v, hneed, hv, hd, hvals, _⟩
  · exact .inl ⟨rfl, hn⟩
  · exact .inr ⟨n, v, hneed, hv, hd, hvals⟩

theorem contentLength_single {ch : Choices} {fs : List Field} {v : Bytes}
    (hv : valuesOf fs nameCL = [v]) (hc : contentLengthValue v) :
    ContentLength ch fs (.value (decValue v)) := by
  unfold ContentLength combinedValue
  rw [hv]
  exact .inl ⟨hc, rfl⟩

theorem needs_contentLength {ch : Choices} {act : Prop} {fs : List Field} {n : Nat} {cl : ClResult}
    (h : NeedsClNormalization act fs n) (hc : ContentLength ch fs cl) (hr : cl ≠ .rejected) :
    cl = .value n := by
  obtain ⟨_, _, v, es, hv, hnc, hr', hne, hall⟩ := h
  unfold ContentLength at hc
  rw [hv] at hc
  rcases hc with ⟨hc, _⟩ | ⟨_, hl⟩
  · exact absurd hc hnc
  · rcases hl with ⟨es', m, hr2, hne', hall', hch⟩ | ⟨hno, _⟩
    · have := recipientList_cl_value hr' hne hall hr2 hne' hall'
      subst this
      rcases hch with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · rfl
      · exact absurd rfl hr
    · exact absurd ⟨es, n, hr', hne, hall⟩ hno

/-- Two parses whose normalized Content-Length lines agree, and which agree on
the absence of Transfer-Encoding, frame a Content-Length body alike. -/
theorem framing_length_agree {ch : Choices} {c d : FramingCtx} {n : Nat} {k : BodyKind}
    {act : Prop} {nc nd : List Field}
    (hc : Framing ch c (.ok (.length n))) (hd : Framing ch d (.ok k))
    (hreq : d.isRequest = c.isRequest) (hm : d.requestMethod = c.requestMethod)
    (hs : d.status = c.status) (hte : valuesOf c.fields nameTE = [] ↔ valuesOf d.fields nameTE = [])
    (hnc : NormalizeContentLength act c.fields nc) (hnd : NormalizeContentLength act d.fields nd)
    (hcl : valuesOf nc nameCL = valuesOf nd nameCL) : k = .length n := by
  obtain ⟨h1, h2, hte1, hcl1⟩ := framing_length hc
  have h1' : ¬ (d.isRequest = false ∧ (d.requestMethod = str "HEAD" ∨
      isInformational d.status = true ∨ d.status = 204 ∨ d.status = 304)) := by
    rw [hreq, hm, hs]; exact h1
  have h2' : ¬ (d.isRequest = false ∧ d.requestMethod = str "CONNECT" ∧
      isSuccessful d.status = true) := by
    rw [hreq, hm, hs]; exact h2
  have hte2 := hte.mp hte1
  -- the Content-Length result of `d`
  have hdk := hd
  unfold Framing at hdk
  rw [ite_eq_right h1', ite_eq_right h2', combinedValue_eq_none.mpr hte2] at hdk
  obtain ⟨cl, hcl2, hk⟩ := hdk
  have hcl2' : cl ≠ .rejected := by rintro rfl; cases hk
  suffices cl = .value n by subst this; cases hk; rfl
  rcases normalize_cl hnd with ⟨hd1, hnd'⟩ | ⟨m, v, hneed, hv, hdv, hd1⟩
  · rcases normalize_cl hnc with ⟨hc1, _⟩ | ⟨m', v', hneed', hv', hdv', hc1⟩
    · exact (contentLength_unique hcl1 hcl2 (hc1.symm.trans (hcl.trans hd1))).symm
    · have hvd : valuesOf d.fields nameCL = [v'] := by rw [← hd1, ← hcl, hc1]
      have e1 := contentLength_unique (contentLength_single (ch := ch) hvd hv') hcl2 rfl
      have e2 := needs_contentLength hneed' hcl1 (by simp)
      simp only [ClResult.value.injEq] at e2
      rw [← e1, hdv', e2]
  · have h5 := needs_contentLength hneed hcl2 hcl2'
    rw [h5]
    rcases normalize_cl hnc with ⟨hc1, _⟩ | ⟨m', v', hneed', hv', hdv', hc1⟩
    · have hvc : valuesOf c.fields nameCL = [v] := by rw [← hc1, hcl, hd1]
      have e := contentLength_unique (contentLength_single (ch := ch) hvc hv) hcl1 rfl
      simp only [ClResult.value.injEq] at e
      rw [← hdv, e]
    · have hvv : v' = v := by
        have := hc1.symm.trans (hcl.trans hd1)
        simpa using this
      subst hvv
      have e := needs_contentLength hneed' hcl1 (by simp)
      simp only [ClResult.value.injEq] at e
      rw [← hdv, hdv', e]

end Http1Spec
