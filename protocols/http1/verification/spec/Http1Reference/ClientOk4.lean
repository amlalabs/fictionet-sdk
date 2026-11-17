import Http1Reference.ClientOk2
import Http1Reference.ClientOk3

/-!
# The spec's client outcomes for a head the function decodes

Building blocks for `responseOpen_ok` and `responseEnd_ok` of `ClientOk.lean`:
identity delivery, what follows a response, each alternative of
`ClientAllowedUnder`, and, for a head the function decodes and frames
(`Decoded`), that every other decoding of it frames the body the same way.
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace ClientFacts

/-- The parts of `StrictClient` the report proofs use. -/
structure Profile (ch : Choices) : Prop where
  lines : StrictLines ch
  lenient : ch.lenientStartLine = false
  fold : ch.obsFold = .replaceWithSP
  repeated : ch.repeatedCl = .reject
  noRequestLines : ch.emptyLinesBeforeRequest = 0

/-! ## Identity delivery -/

theorem joinRel_exists : ∀ (v : Bytes) (vs : List Bytes), ∃ c, JoinRel (v :: vs) c
  | v, [] => ⟨v, .one v⟩
  | v, w :: vs =>
    let ⟨c, hc⟩ := joinRel_exists w vs
    ⟨v ++ [bComma] ++ [] ++ c, .more ⟨0, rfl⟩ hc⟩

theorem fieldsEquiv_refl (lb skip : Bytes → Bool) (fs : List Field) :
    FieldsEquiv lb skip fs fs := by
  intro n _
  refine ⟨Iff.rfl, fun hne => ⟨fun _ => ?_, fun _ => rfl⟩⟩
  cases hv : valuesOf fs n with
  | nil => exact absurd hv hne
  | cons v vs =>
    obtain ⟨c, hc⟩ := joinRel_exists v vs
    exact ⟨c, hc, hc⟩

theorem trimFields_refl (cl : ClientFieldLimit) (P : Prop) : ∀ fs : List Field,
    TrimFields cl P fs fs
  | [] => .nil
  | _ :: fs => .keep (trimFields_refl cl P fs)

theorem trailerPartition_keep (P : Prop) : ∀ ts : List Field, TrailerPartition P ts ts []
  | [] => .nil
  | _ :: ts => .keep (trailerPartition_keep P ts)

theorem fieldsDelivered_refl (defs : FieldDefs) (fs ts : List Field) (P : Prop) :
    FieldsDelivered defs (fun _ => false) fs ts fs ts P := by
  refine ⟨ts, [], trailerPartition_keep P ts, fieldsEquiv_refl _ _ ts, ?_,
    fieldsEquiv_refl _ _ fs, ?_⟩
  · intro f hf
    cases hf
  · intro n _ h
    exact absurd rfl h

/-- A response is a delivery of itself when its fields are safe and its
Content-Length needs no normalization. -/
theorem deliversResponse_refl (cl : ClientFieldLimit) (defs : FieldDefs) (method : Bytes)
    (rf : List Field) (r : Response) (hsafe : FieldsSafe defs (r.headers ++ r.trailers))
    (hn : ¬ ∃ n, NeedsClNormalization (method ≠ str "HEAD" ∧ isInformational r.status = false ∧
      r.status ≠ 204 ∧ r.status ≠ 304 ∧
      ¬ (method = str "CONNECT" ∧ isSuccessful r.status = true)) r.headers n) :
    DeliversResponse cl defs method rf r r :=
  ⟨hsafe, rfl, rfl, rfl,
    ⟨r.headers, r.headers, r.headers, r.trailers, Or.inl ⟨hn, rfl⟩, Or.inl rfl,
      trimFields_refl cl _ _, trimFields_refl cl _ _, fieldsDelivered_refl defs _ _ _⟩, rfl, rfl⟩

/-- A response whose framing is valid, for a client that rejects a repeated
Content-Length, needs no Content-Length normalization. -/
theorem no_cl_normalization (ch : Choices) (hrep : ch.repeatedCl = .reject) (method : Bytes)
    (code : Nat) (fs : List Field) (kind : BodyKind)
    (hF : Framing ch ⟨false, method, code, fs⟩ (.ok kind)) :
    ¬ ∃ n, NeedsClNormalization (method ≠ str "HEAD" ∧ isInformational code = false ∧
      code ≠ 204 ∧ code ≠ 304 ∧ ¬ (method = str "CONNECT" ∧ isSuccessful code = true)) fs n := by
  rintro ⟨n, ⟨hm, hi, h204, h304, hc⟩, hte, v, es, hcl, hnv, hlist, hne, hall⟩
  unfold Framing at hF
  dsimp only at hF
  have c1 : ¬ (false = false ∧ (method = str "HEAD" ∨ isInformational code = true ∨ code = 204 ∨
      code = 304)) := by
    rintro ⟨-, h | h | h | h⟩
    · exact hm h
    · rw [hi] at h; cases h
    · exact h204 h
    · exact h304 h
  have c2 : ¬ (false = false ∧ method = str "CONNECT" ∧ isSuccessful code = true) :=
    fun h => hc h.2
  rw [ite_eq_right c1, ite_eq_right c2, hte] at hF
  obtain ⟨clr, hclr, hm'⟩ := hF
  unfold ContentLength at hclr
  rw [hcl] at hclr
  rcases hclr with ⟨hv, -⟩ | ⟨-, ⟨es', n', -, -, -, (⟨ha, -⟩ | ⟨-, rfl⟩)⟩ | ⟨hno, -⟩⟩
  · exact hnv hv
  · rw [hrep] at ha; cases ha
  · simp at hm'
  · exact hno ⟨es, n, hlist, hne, hall⟩

/-! ## What follows a response -/

/-- The spec's rule for what follows a response (the last clause of
`RecvResponse`). -/
def AfterOk (ch : Choices) (sl : StatusLine) (fs : List Field) (kind : BodyKind)
    (next : Option Bytes) (after : After) : Prop :=
  if sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0 then after = .close
  else match kind, next with
    | .tunnel, some r => after = .tunnel r
    | .switched, some r => after = .switched r
    | _, none => after = .close
    | _, some r =>
      let keep := persists ch sl.version fs ∧
        ¬ (sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0)
      (keep → after = .next r) ∧ (¬ keep → after = .close)

theorem faulty_iff (sl : StatusLine) (fs : List Field) :
    faultyFramingB sl fs = true ↔
      sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0 := by
  simp [faultyFramingB]

theorem afterOk_none (ch : Choices) (sl : StatusLine) (fs : List Field) (kind : BodyKind) :
    AfterOk ch sl fs kind none .close := by
  unfold AfterOk
  split
  · rfl
  · cases kind <;> rfl

theorem afterOk_message (ch : Choices) (sl : StatusLine) (fs : List Field) (kind : BodyKind)
    (r : Bytes) (ht : kind ≠ .tunnel) (hs : kind ≠ .switched) :
    AfterOk ch sl fs kind (some r) (afterMessage ch sl fs r) := by
  unfold AfterOk afterMessage
  by_cases hv : sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0
  · rw [ite_eq_left hv, ite_eq_left ((faulty_iff sl fs).mpr hv)]
  · have hfalse : ¬ faultyFramingB sl fs = true := fun h => hv ((faulty_iff sl fs).mp h)
    rw [ite_eq_right hv, ite_eq_right hfalse]
    have hp := persistsB_iff ch sl.version fs
    have key : (persists ch sl.version fs ∧
          ¬ (sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0) →
          (if persistsB ch sl.version fs = true then After.next r else After.close) = .next r) ∧
        (¬ (persists ch sl.version fs ∧
          ¬ (sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0)) →
          (if persistsB ch sl.version fs = true then After.next r else After.close) = .close) := by
      constructor
      · intro hk
        rw [ite_eq_left (hp.mpr hk.1)]
      · intro hk
        rw [ite_eq_right (fun hb => hk ⟨hp.mp hb, hv⟩)]
    cases kind with
    | tunnel => exact absurd rfl ht
    | switched => exact absurd rfl hs
    | _ => exact key

theorem afterOk_tunnel (ch : Choices) (sl : StatusLine) (fs : List Field) (r : Bytes) :
    AfterOk ch sl fs .tunnel (some r) (if faultyFramingB sl fs then .close else .tunnel r) := by
  unfold AfterOk
  by_cases hv : sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0
  · rw [ite_eq_left hv, ite_eq_left ((faulty_iff sl fs).mpr hv)]
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv ((faulty_iff sl fs).mp h))]

theorem afterOk_switched (ch : Choices) (sl : StatusLine) (fs : List Field) (r : Bytes) :
    AfterOk ch sl fs .switched (some r) (if faultyFramingB sl fs then .close else .switched r) := by
  unfold AfterOk
  by_cases hv : sl.version = http10 ∧ countOf fs (str "Transfer-Encoding") > 0
  · rw [ite_eq_left hv, ite_eq_left ((faulty_iff sl fs).mpr hv)]
  · rw [ite_eq_right hv, ite_eq_right (fun h => hv ((faulty_iff sl fs).mp h))]

/-! ## The alternatives of `ClientAllowedUnder` -/

section Allowed

variable {ch : Choices} {known : Nat → Bool} {cl : ClientFieldLimit} {defs : FieldDefs}
  {method : Bytes} {rf : List Field} {input : Bytes} {conn : ConnEnd}

theorem allowed_response (h1 : ch.obsFold = .replaceWithSP) (h2 : ch.emptyLinesBeforeRequest = 0)
    {r d : Response} {a : After} {t : Nat} (hr : RecvResponse ch method input conn r a)
    (hd : DeliversResponse cl defs method rf r d) (ht : StatusTreatment known r.status t) :
    ClientAllowedUnder ch known cl defs method rf input conn (.response d t a) := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2, Or.inl ⟨r, a, d, t, hr, rfl, hd, ht⟩⟩

theorem allowed_abort (h1 : ch.obsFold = .replaceWithSP) (h2 : ch.emptyLinesBeforeRequest = 0)
    (hne : ¬ ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.error e))
    (hnb : ¬ ∃ sl fs ah others, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧ ChunkedBroken ch true ah)
    (hc : conn = .open ∨ ∃ r a, RecvResponse ch method input conn r a) :
    ClientAllowedUnder ch known cl defs method rf input conn .abort := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2, Or.inr (Or.inl ⟨rfl, hne, hnb, hc⟩)⟩

theorem allowed_discard_framing (h1 : ch.obsFold = .replaceWithSP)
    (h2 : ch.emptyLinesBeforeRequest = 0) {sl : StatusLine} {fs : List Field} {ah : Bytes}
    {e : FramingError} (hd : respHeadDecodes ch input sl fs ah)
    (hF : Framing ch ⟨false, method, sl.code, fs⟩ (.error e)) :
    ClientAllowedUnder ch known cl defs method rf input conn .discard := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2, Or.inr (Or.inr (Or.inl ⟨sl, fs, ah, e, hd, hF, rfl⟩))⟩

theorem allowed_incomplete_broken (h1 : ch.obsFold = .replaceWithSP)
    (h2 : ch.emptyLinesBeforeRequest = 0) {sl : StatusLine} {fs : List Field} {ah : Bytes}
    {others : List TransferCoding} (hd : respHeadDecodes ch input sl fs ah)
    (hF : Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)))
    (hb : ChunkedBroken ch true ah) :
    ClientAllowedUnder ch known cl defs method rf input conn .incomplete := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨sl, fs, ah, others, hd, hF, hb, rfl⟩))))⟩

theorem allowed_discard_malformed (h1 : ch.obsFold = .replaceWithSP)
    (h2 : ch.emptyLinesBeforeRequest = 0)
    (hc : ClientAllowedUnder.headCompleteResp ch input)
    (hn : ¬ ∃ sl fs ah, respHeadDecodes ch input sl fs ah) :
    ClientAllowedUnder ch known cl defs method rf input conn .discard := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hn, rfl⟩)))))⟩

theorem allowed_incomplete_closed (h1 : ch.obsFold = .replaceWithSP)
    (h2 : ch.emptyLinesBeforeRequest = 0) (hc : conn ≠ .open)
    (hnr : ¬ ∃ r a, RecvResponse ch method input conn r a)
    (hne : ¬ ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.error e))
    (hd : ClientAllowedUnder.headCompleteResp ch input →
      ∃ sl fs ah, respHeadDecodes ch input sl fs ah) :
    ClientAllowedUnder ch known cl defs method rf input conn .incomplete := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hc, hnr, hne, hd, rfl⟩))))))⟩

theorem allowed_wait (h1 : ch.obsFold = .replaceWithSP) (h2 : ch.emptyLinesBeforeRequest = 0)
    (hc : conn = .open) (hnr : ¬ ∃ r a, RecvResponse ch method input conn r a)
    (hnb : ¬ ∃ sl fs ah others, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.ok (.chunked others)) ∧ ChunkedBroken ch true ah)
    (hne : ¬ ∃ sl fs ah e, respHeadDecodes ch input sl fs ah ∧
      Framing ch ⟨false, method, sl.code, fs⟩ (.error e))
    (hd : ClientAllowedUnder.headCompleteResp ch input →
      ∃ sl fs ah, respHeadDecodes ch input sl fs ah) :
    ClientAllowedUnder ch known cl defs method rf input conn .wait := by
  unfold ClientAllowedUnder
  exact ⟨h1, h2,
    Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hc, hnr, hnb, hne, hd, rfl⟩))))))⟩

end Allowed

/-! ## A head the function decodes and frames -/

/-- The octets `p` hold a complete head that the function decodes and frames. -/
structure Decoded (cfg : DecoderConfig) (method p start : Bytes) (fls : List Bytes) (ah : Bytes)
    (sl : StatusLine) (fs : List Field) (kind : BodyKind) : Prop where
  prof : Profile cfg.choices
  hh : headOf cfg.choices false p = .complete start fls ah
  hs : parseStatusLine start = some sl
  hf : parseFieldsFold fls = some fs
  hk : framingF cfg.choices ⟨false, method, sl.code, fs⟩ = .ok kind

section Decoded

variable {cfg : DecoderConfig} {method p start : Bytes} {fls : List Bytes} {ah : Bytes}
  {sl : StatusLine} {fs : List Field} {kind : BodyKind}

theorem Decoded.decodes (d : Decoded cfg method p start fls ah sl fs kind) :
    respHeadDecodes cfg.choices p sl fs ah :=
  respHeadDecodes_of' cfg.choices d.prof.lines d.prof.lenient p start fls ah sl fs d.hh d.hs d.hf

theorem Decoded.framing (d : Decoded cfg method p start fls ah sl fs kind) :
    Framing cfg.choices ⟨false, method, sl.code, fs⟩ (.ok kind) :=
  (framingF_iff _ _ _).mpr d.hk.symm

theorem Decoded.headComplete (d : Decoded cfg method p start fls ah sl fs kind) :
    ClientAllowedUnder.headCompleteResp cfg.choices p →
      ∃ sl fs ah, respHeadDecodes cfg.choices p sl fs ah :=
  fun _ => ⟨sl, fs, ah, d.decodes⟩

/-- Every decoding of the head has the function's status-line and octets after
the head, and fields that agree with the function's. -/
theorem Decoded.other (d : Decoded cfg method p start fls ah sl fs kind) {sl' : StatusLine}
    {fs' : List Field} {ah' : Bytes} (h : respHeadDecodes cfg.choices p sl' fs' ah') :
    sl' = sl ∧ ah' = ah ∧ FoldAgree fs fs' := by
  obtain ⟨e1, e2, start', fls', -, -, f1, f2⟩ :=
    respHeadDecodes_same cfg.choices d.prof.lines d.prof.lenient p sl sl' fs fs' ah ah' d.decodes h
  exact ⟨e1, e2, recvFieldSection_agree cfg.choices d.prof.lines fls' fs fs' f1 f2⟩

/-- No decoding of the head has a framing error. -/
theorem Decoded.no_error (d : Decoded cfg method p start fls ah sl fs kind) :
    ¬ ∃ sl' fs' ah' e, respHeadDecodes cfg.choices p sl' fs' ah' ∧
      Framing cfg.choices ⟨false, method, sl'.code, fs'⟩ (.error e) := by
  rintro ⟨sl', fs', ah', e, hd, hF⟩
  obtain ⟨e1, -, ha⟩ := d.other hd
  subst e1
  have h1 := (framingF_iff _ _ _).mp hF
  have h2 := framingF_shape cfg.choices method sl'.code ha
  rw [d.hk, ← h1] at h2
  cases h2

/-- Every decoding of the head frames the body with a kind of the function's
shape. -/
theorem Decoded.kinds (d : Decoded cfg method p start fls ah sl fs kind) {sl' : StatusLine}
    {fs' : List Field} {ah' : Bytes} {k' : BodyKind}
    (hd : respHeadDecodes cfg.choices p sl' fs' ah')
    (hF : Framing cfg.choices ⟨false, method, sl'.code, fs'⟩ (.ok k')) :
    ah' = ah ∧ kindShape kind = kindShape k' := by
  obtain ⟨e1, e2, ha⟩ := d.other hd
  subst e1
  have h1 := (framingF_iff _ _ _).mp hF
  have h2 := framingF_shape cfg.choices method sl'.code ha
  rw [d.hk, ← h1] at h2
  simp only [resShape, Except.ok.injEq] at h2
  exact ⟨e2, h2⟩

/-- No decoding of the head has a chunked body that is broken, unless the
function's has. -/
theorem Decoded.no_broken (d : Decoded cfg method p start fls ah sl fs kind)
    (hnb : (∃ o, kind = .chunked o) → ¬ ChunkedBroken cfg.choices true ah) :
    ¬ ∃ sl' fs' ah' others, respHeadDecodes cfg.choices p sl' fs' ah' ∧
      Framing cfg.choices ⟨false, method, sl'.code, fs'⟩ (.ok (.chunked others)) ∧
      ChunkedBroken cfg.choices true ah' := by
  rintro ⟨sl', fs', ah', o, hd, hF, hb⟩
  obtain ⟨e, hsh⟩ := d.kinds hd hF
  subst e
  refine hnb ?_ hb
  cases kind <;> simp [kindShape] at hsh
  exact ⟨_, rfl⟩

/-- No response is complete on the octets when no kind of the function's shape
reads a body from the octets after the head. -/
theorem Decoded.no_recv (d : Decoded cfg method p start fls ah sl fs kind) (conn : ConnEnd)
    (hno : ∀ k', kindShape kind = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody cfg.choices true conn k' ah c t next tlen) :
    ¬ ∃ r a, RecvResponse cfg.choices method p conn r a := by
  rintro ⟨r, a, start', fls', ah', sl', k', next, hsplit, hsl, hfs, -, -, -, hF, ⟨tlen, hrb⟩, -, -⟩
  have hd : respHeadDecodes cfg.choices p sl' r.headers ah' := ⟨start', fls', hsplit, hsl, hfs⟩
  obtain ⟨e, hsh⟩ := d.kinds hd hF
  subst e
  exact hno k' hsh _ _ _ _ hrb

/-- The function's decoding, with a body read from the octets after the head,
is a complete response. -/
theorem Decoded.recv (d : Decoded cfg method p start fls ah sl fs kind) (conn : ConnEnd)
    {content : Bytes} {trailers : List Field} {next : Option Bytes} {tlen : Nat} {a : After}
    (hrb : ReadBody cfg.choices true conn kind ah content trailers next tlen)
    (ha : AfterOk cfg.choices sl fs kind next a) :
    RecvResponse cfg.choices method p conn
      ⟨sl.version, sl.code, sl.reason, fs, content, respCodingsOf kind, trailers⟩ a := by
  obtain ⟨start', fls', hsplit, hsl, hfs⟩ := d.decodes
  exact ⟨start', fls', ah, sl, kind, next, hsplit, hsl, hfs, rfl, rfl, rfl, d.framing,
    ⟨tlen, hrb⟩, rfl, ha⟩

theorem fieldsSafe_append {defs : FieldDefs} {a b : List Field} (ha : FieldsSafe defs a)
    (hb : FieldsSafe defs b) : FieldsSafe defs (a ++ b) :=
  fun f hf => (List.mem_append.mp hf).elim (ha f) (hb f)

theorem fieldsSafe_nil (defs : FieldDefs) : FieldsSafe defs [] := fun _ hf => by cases hf

/-- The complete response is one the client may deliver as it is. -/
theorem Decoded.clientOk_response (d : Decoded cfg method p start fls ah sl fs kind)
    (rf : List Field) (conn : ConnEnd)
    {content : Bytes} {trailers : List Field} {next : Option Bytes} {tlen : Nat} {a : After}
    (hrb : ReadBody cfg.choices true conn kind ah content trailers next tlen)
    (ha : AfterOk cfg.choices sl fs kind next a) (hsafe : FieldsSafe cfg.defs trailers) :
    ∃ t, ClientOk cfg method rf p conn
      (.response ⟨sl.version, sl.code, sl.reason, fs, content, respCodingsOf kind, trailers⟩ t a) :=
  ⟨if cfg.knownStatus sl.code then sl.code else sl.code / 100 * 100,
    allowed_response d.prof.fold d.prof.noRequestLines (d.recv conn hrb ha)
      (deliversResponse_refl _ _ _ _ _
        (fieldsSafe_append (parseFieldsFold_safe cfg.defs fls fs d.hf) hsafe)
        (no_cl_normalization cfg.choices d.prof.repeated method sl.code fs kind d.framing))
      (fun _ => rfl)⟩

/-- The head the function delivers is one the spec allows. -/
theorem Decoded.headOk (d : Decoded cfg method p start fls ah sl fs kind) (rf : List Field) :
    ResponseHeadOk cfg method rf p (deliverResponse sl fs kind) kind :=
  ⟨sl, fs, ah, d.decodes, d.framing,
    deliversResponse_refl _ _ _ _ _
      (fieldsSafe_append (parseFieldsFold_safe cfg.defs fls fs d.hf) (fieldsSafe_nil _))
      (no_cl_normalization cfg.choices d.prof.repeated method sl.code fs kind d.framing)⟩

/-- Content the function reports is content of the body. -/
theorem Decoded.contentPrefix (d : Decoded cfg method p start fls ah sl fs kind) {c : Bytes}
    (h : BodyContentPrefix cfg.choices kind ah c) : ResponseContentPrefix cfg method p kind c :=
  ⟨sl, fs, ah, d.decodes, d.framing, h⟩

/-- The client may wait: no response is complete, and the body is not broken. -/
theorem Decoded.clientOk_wait (d : Decoded cfg method p start fls ah sl fs kind) (rf : List Field)
    (hno : ∀ k', kindShape kind = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody cfg.choices true .open k' ah c t next tlen)
    (hnb : (∃ o, kind = .chunked o) → ¬ ChunkedBroken cfg.choices true ah) :
    ClientOk cfg method rf p .open .wait :=
  allowed_wait d.prof.fold d.prof.noRequestLines rfl (d.no_recv .open hno) (d.no_broken hnb)
    d.no_error d.headComplete

/-- The stream ended before the response was complete: incomplete. -/
theorem Decoded.clientOk_incomplete (d : Decoded cfg method p start fls ah sl fs kind)
    (rf : List Field) (conn : ConnEnd) (hc : conn ≠ .open)
    (hno : ∀ k', kindShape kind = kindShape k' → ∀ c t next tlen,
      ¬ ReadBody cfg.choices true conn k' ah c t next tlen) :
    ClientOk cfg method rf p conn .incomplete :=
  allowed_incomplete_closed d.prof.fold d.prof.noRequestLines hc (d.no_recv conn hno) d.no_error
    d.headComplete

end Decoded

end ClientFacts

end Http1Spec.Ref
