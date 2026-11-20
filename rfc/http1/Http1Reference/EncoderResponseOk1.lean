import Http1Reference.Encoder

/-!
# The response head check, rule by rule (RFC 9112 4-7, 9; RFC 9110 6.6.1, 7.6.1, 7.8, 8.6)

`responseHeadB` is a conjunction that mirrors `ResponseSendRecommended`. This
file states what the head settles as a proposition in the spec's own terms
(`HeadOk`) and proves the check holds exactly when it does (`head_iff`); the
same for the check on trailer fields (`TrailersOk`, `trailers_iff`).
-/

namespace Http1Spec.Ref

open Interface

set_option autoImplicit false

namespace EncResp

/-! ## Small facts about the spec's field functions -/

theorem combined_none_iff (fs : List Field) (n : Bytes) :
    combinedValue fs n = none ↔ countOf fs n = 0 := by
  unfold combinedValue countOf
  cases valuesOf fs n <;> simp

theorem combined_some_count {fs : List Field} {n v : Bytes} (h : combinedValue fs n = some v) :
    countOf fs n > 0 := by
  rcases Nat.eq_zero_or_pos (countOf fs n) with h0 | h0
  · rw [(combined_none_iff fs n).mpr h0] at h
    cases h
  · exact h0

theorem sender_unique {tv : Bytes} {a b : List TransferCoding}
    (ha : SenderTransferEncoding tv a) (hb : SenderTransferEncoding tv b) : a = b := by
  rw [← parseSenderTransferEncoding_iff] at ha hb
  rw [ha] at hb
  exact Option.some.inj hb

theorem recv_unique {tv : Bytes} {a b : List TransferCoding}
    (ha : TransferEncodingValue tv a) (hb : TransferEncodingValue tv b) : a = b := by
  rw [← parseTransferEncoding_iff] at ha hb
  rw [ha] at hb
  exact Option.some.inj hb

/-! ## One lemma per conjunct of `responseHeadB` -/

theorem not_or_imp (A B : Prop) [Decidable A] : (¬ A ∨ B) ↔ (A → B) :=
  ⟨fun h a => h.resolve_left (fun n => n a), fun h =>
    if a : A then Or.inr (h a) else Or.inl a⟩

theorem framingB_iff (c : FramingCtx) (kind : BodyKind) :
    (match framingF strictChoices c with
     | .ok k => k == kind
     | .error _ => false) = true ↔ Framing strictChoices c (.ok kind) := by
  rw [framingF_iff]
  cases framingF strictChoices c with
  | ok k =>
    simp only [beq_iff_eq]
    constructor
    · rintro rfl
      rfl
    · intro h
      cases h
      rfl
  | error e =>
    simp only []
    constructor
    · intro h
      cases h
    · intro h
      cases h

theorem line_iff (v : Version) (s : Nat) (reason : Bytes) :
    (decide (v.major ≤ 9) = true ∧ decide (v.minor ≤ 9) = true ∧ decide (s < 1000) = true ∧
      reasonB reason = true) ↔ (StatusLine.mk v s reason).Valid := by
  simp only [decide_eq_true_eq, reasonB_iff, StatusLine.Valid, Version.Valid, and_assoc]

theorem version_iff (v rv : Version) (d : Bool) :
    (v == http11 || (v == http10 && (rv == http10 || d))) = true ↔
      (v = http11 ∨ (v = http10 ∧ (rv = http10 ∨ d = true))) := by
  simp

theorem info_iff (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
  cases a <;> simp

theorem te_iff (te : Option Bytes) (info succ a b : Bool) (m : Bytes) (st cnt : Nat) :
    (te.isNone || (!info && st != 204 && !(m == str "CONNECT" && succ) && a && b &&
        !decide (cnt > 0))) = true ↔
      (te ≠ none → info = false ∧ st ≠ 204 ∧ ¬ (m = str "CONNECT" ∧ succ = true) ∧
        a = true ∧ b = true ∧ ¬ cnt > 0) := by
  cases te with
  | none => simp
  | some tv =>
    simp [and_assoc]
    intros
    exact not_or_imp _ _

theorem senderMatch_iff (te : Option Bytes) (P : List TransferCoding → Bool) :
    (match te.bind parseSenderTransferEncoding with
     | some tcs => P tcs
     | none => false) = true ↔
      ∃ tv tcs, te = some tv ∧ SenderTransferEncoding tv tcs ∧ P tcs = true := by
  cases te with
  | none =>
    constructor
    · intro h
      cases h
    · rintro ⟨_, _, h, _⟩
      cases h
  | some tv =>
    have hb : (some tv).bind parseSenderTransferEncoding = parseSenderTransferEncoding tv := rfl
    rw [hb]
    cases hp : parseSenderTransferEncoding tv with
    | none =>
      constructor
      · intro h
        cases h
      · rintro ⟨tv', tcs, htv, hs, _⟩
        cases htv
        rw [← parseSenderTransferEncoding_iff, hp] at hs
        cases hs
    | some tcs =>
      constructor
      · intro h
        exact ⟨tv, tcs, rfl, (parseSenderTransferEncoding_iff tv tcs).mp hp, h⟩
      · rintro ⟨tv', tcs', htv, hs, h⟩
        cases htv
        rw [← parseSenderTransferEncoding_iff, hp] at hs
        cases hs
        exact h

theorem acceptable_iff (te : Option Bytes) (rf : List Field) :
    (match te.bind parseSenderTransferEncoding with
     | some tcs =>
       decide ((tcs.filter isChunked).length ≤ 1) && tcs.all (acceptableCodingB rf)
     | none => true) = true ↔
      ∀ tv tcs, te = some tv → SenderTransferEncoding tv tcs →
        (tcs.filter isChunked).length ≤ 1 ∧ ∀ tc ∈ tcs, acceptableCoding rf tc := by
  cases te with
  | none =>
    constructor
    · intro _ tv tcs h
      cases h
    · intro _
      rfl
  | some tv =>
    have hb : (some tv).bind parseSenderTransferEncoding = parseSenderTransferEncoding tv := rfl
    rw [hb]
    cases hp : parseSenderTransferEncoding tv with
    | none =>
      constructor
      · intro _ tv' tcs htv hs
        cases htv
        rw [← parseSenderTransferEncoding_iff, hp] at hs
        cases hs
      · intro _
        rfl
    | some tcs =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, acceptableCodingB_iff]
      constructor
      · intro h tv' tcs' htv hs
        cases htv
        rw [← parseSenderTransferEncoding_iff, hp] at hs
        cases hs
        exact h
      · intro h
        exact h tv tcs rfl ((parseSenderTransferEncoding_iff tv tcs).mp hp)

theorem cl_iff (info succ : Bool) (m : Bytes) (st cnt : Nat) :
    (!decide (cnt > 0) || (!info && st != 204 && !(m == str "CONNECT" && succ))) = true ↔
      (cnt > 0 → info = false ∧ st ≠ 204 ∧ ¬ (m = str "CONNECT" ∧ succ = true)) := by
  by_cases h : cnt > 0
  · simp [h, and_assoc]
    intros
    exact not_or_imp _ _
  · simp [h]

theorem clValue_iff (cv : Option Bytes) (m : Bytes) (st : Nat) (gl : Option Nat)
    (kind : BodyKind) :
    (match cv with
     | some v =>
       contentLengthValueB v &&
         (if (m == str "HEAD" || st == 304) = true then gl == some (decValue v)
          else match kind with
            | .length n => decValue v == n
            | _ => false)
     | none => true) = true ↔
      ∀ v, cv = some v → contentLengthValue v ∧
        (if m = str "HEAD" ∨ st = 304 then gl = some (decValue v)
         else kind = .length (decValue v)) := by
  cases cv with
  | none =>
    constructor
    · intro _ v h
      cases h
    · intro _
      rfl
  | some v =>
    simp only [Option.some.injEq, forall_eq', Bool.and_eq_true, contentLengthValueB_iff]
    refine and_congr Iff.rfl ?_
    by_cases hc : m = str "HEAD" ∨ st = 304
    · have hb : (m == str "HEAD" || st == 304) = true := by simpa using hc
      rw [ite_eq_left hb, ite_eq_left hc]
      exact beq_iff_eq
    · have hb : ¬ (m == str "HEAD" || st == 304) = true := by simpa using hc
      rw [ite_eq_right hb, ite_eq_right hc]
      cases kind with
      | length n =>
        simp only [beq_iff_eq, BodyKind.length.injEq]
        exact eq_comm
      | _ => simp

/-- What the head settles about the codings left on the content, the kind and
closing (RFC 9112 6.1, 6.3; RFC 9110 15.3.6). `NB`: the response has no body
(item 1 or 2 of RFC 9112 6.3). -/
def CodingsOk (NB : Prop) (te : Option Bytes) (cod : Option (List TransferCoding)) (st : Nat)
    (kind : BodyKind) (closes : Bool) : Prop :=
  (NB → cod = some []) ∧
  (¬ NB →
    match kind with
    | .chunked _ => ∃ tv tcs, te = some tv ∧ SenderTransferEncoding tv tcs ∧
        cod = some tcs.dropLast
    | .untilClose _ => closes = true ∧
        ((∃ tv tcs, te = some tv ∧ SenderTransferEncoding tv tcs ∧ cod = some tcs) ∨
          (te = none ∧ cod = some []))
    | .length n => cod = some [] ∧ (st = 205 → n = 0)
    | _ => False)

theorem codings_iff (nb : Bool) (NB : Prop) (hnb : nb = true ↔ NB) (te : Option Bytes)
    (cod : Option (List TransferCoding)) (st : Nat) (kind : BodyKind) (closes : Bool) :
    (if nb = true then cod == some []
     else
       (match kind with
        | .chunked _ =>
          (match te.bind parseSenderTransferEncoding with
           | some tcs => cod == some tcs.dropLast
           | none => false)
        | .untilClose _ =>
          closes &&
            (match te with
             | some _ =>
               (match te.bind parseSenderTransferEncoding with
                | some tcs => cod == some tcs
                | none => false)
             | none => cod == some [])
        | .length n => cod == some [] && (st != 205 || n == 0)
        | _ => false)) = true ↔ CodingsOk NB te cod st kind closes := by
  unfold CodingsOk
  cases nb with
  | true =>
    have h : NB := hnb.mp rfl
    simp [h]
  | false =>
    have hn : ¬ NB := fun h => Bool.noConfusion (hnb.mpr h)
    have hsplit : ∀ Q : Prop, ((NB → cod = some []) ∧ (¬ NB → Q)) ↔ Q := fun Q =>
      ⟨fun h => h.2 hn, fun q => ⟨fun h => absurd h hn, fun _ => q⟩⟩
    rw [hsplit, ite_eq_right (by simp)]
    cases kind with
    | chunked o =>
      simp only []
      rw [senderMatch_iff]
      simp only [beq_iff_eq]
    | untilClose o =>
      simp only [Bool.and_eq_true]
      refine and_congr Iff.rfl ?_
      cases te with
      | none => simp
      | some tv =>
        simp only []
        rw [senderMatch_iff]
        simp
    | length n =>
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, bne_iff_ne]
      refine and_congr Iff.rfl ?_
      by_cases h : st = 205 <;> simp [h]
    | none => simp
    | tunnel => simp
    | switched => simp
    | untilCloseOpaque => simp

theorem nb_iff (m : Bytes) (st : Nat) :
    ((m == str "HEAD" || isInformational st || st == 204 || st == 304) ||
        (m == str "CONNECT" && isSuccessful st)) = true ↔
      ((m = str "HEAD" ∨ isInformational st = true ∨ st = 204 ∨ st = 304) ∨
        (m = str "CONNECT" ∧ isSuccessful st = true)) := by
  simp [or_assoc]

theorem pairwise_not (f : Bytes → Bytes → Bool) (ps : List Bytes) :
    pairwiseB (fun p q => !f q p) ps = true ↔ ps.Pairwise (fun p q => f q p = false) := by
  rw [pairwiseB_iff]
  constructor <;> intro h <;> exact h.imp (fun hab => by simpa using hab)

theorem upgrade101_iff (ctx : ServerSendCtx) (fs : List Field) :
    upgrade101B ctx fs = true ↔
      (ctx.requestVersion.atLeast11 = true ∧
        ∃ ps, upgradeList fs ps ∧ ps ≠ [] ∧
          ps.Pairwise (fun p q => ctx.layerBelow p q = true) ∧
          (ctx.method = str "OPTIONS" ∨ ctx.honorsRequest ps = true) ∧
          ∃ cps, upgradeList ctx.requestFields cps ∧
            ∀ p ∈ ps, ∃ q ∈ cps, ProtocolMatches p q) := by
  unfold upgrade101B
  simp only [Bool.and_eq_true]
  refine and_congr Iff.rfl ?_
  simp only [← upgradeListOf_iff]
  cases upgradeListOf fs with
  | none => simp
  | some ps =>
    cases upgradeListOf ctx.requestFields with
    | none => simp
    | some cps => simp [pairwiseB_iff, protocolMatchesB_iff, and_assoc]

theorem upgrade426_iff (ctx : ServerSendCtx) (fs : List Field) :
    upgrade426B ctx fs = true ↔
      ∃ ps, upgradeList fs ps ∧ ps ≠ [] ∧
        (∀ p ∈ ps, ∃ a ∈ ctx.upgradeAcceptable, ProtocolMatches p a) ∧
        (∀ a ∈ ctx.upgradeAcceptable, ∃ p ∈ ps, ProtocolMatches p a) ∧
        ps.Pairwise (fun p q => ctx.prefers q p = false) := by
  unfold upgrade426B
  simp only [← upgradeListOf_iff]
  cases upgradeListOf fs with
  | none => simp
  | some ps => simp [pairwise_not, protocolMatchesB_iff, and_assoc]

theorem upgradeOther_iff (ctx : ServerSendCtx) (fs : List Field) :
    upgradeOtherB ctx fs = true ↔
      ∀ ps, upgradeList fs ps → ps.Pairwise (fun p q => ctx.prefers q p = false) := by
  unfold upgradeOtherB
  simp only [← upgradeListOf_iff]
  cases upgradeListOf fs with
  | none => simp
  | some ps => simp [pairwise_not]

theorem upgradeSel_iff (st : Nat) (a b c : Bool) :
    (if (st == 101) = true then a else if (st == 426) = true then b else c) = true ↔
      ((st = 101 → a = true) ∧ (st = 426 → b = true) ∧
        (st ≠ 101 → st ≠ 426 → c = true)) := by
  by_cases h1 : st = 101
  · subst h1
    simp
  · by_cases h2 : st = 426
    · subst h2
      simp
    · simp [h1, h2]

theorem upConn_iff (fs : List Field) (name : Bytes) (cnt : Nat) :
    (decide (cnt = 0) || hasConnOptB fs name) = true ↔
      (cnt > 0 → hasConnectionOption fs name) := by
  rw [← hasConnOptB_iff]
  by_cases h : cnt = 0
  · simp [h]
  · have h' : cnt > 0 := Nat.pos_of_ne_zero h
    simp [h, h']

theorem persistent_iff (fs : List Field) (p info : Bool) :
    (p || info || hasConnOptB fs (str "close")) = true ↔
      (p = false ∧ info = false → hasConnectionOption fs (str "close")) := by
  rw [← hasConnOptB_iff]
  cases p <;> cases info <;> simp

theorem closeCloses_iff (fs : List Field) (closes : Bool) :
    (!hasConnOptB fs (str "close") || closes) = true ↔
      (hasConnectionOption fs (str "close") → closes = true) := by
  rw [← hasConnOptB_iff]
  cases hasConnOptB fs (str "close") <;> simp

theorem date_iff (hc : Bool) (st cnt : Nat) :
    (!hc || !(decide (200 ≤ st) && decide (st ≤ 499)) || decide (cnt ≥ 1)) = true ↔
      (hc = true → 200 ≤ st → st ≤ 499 → cnt ≥ 1) := by
  cases hc with
  | false => simp
  | true =>
    by_cases h1 : 200 ≤ st <;> by_cases h2 : st ≤ 499 <;> by_cases h3 : cnt ≥ 1 <;>
      simp [h1, h2, h3]

theorem noDate_iff (hc : Bool) (cnt : Nat) :
    (hc || decide (cnt = 0)) = true ↔ (hc = false → cnt = 0) := by
  cases hc <;> simp

theorem dateNow_iff (now? : Option HttpDate) (vs : List Bytes) :
    (match now? with
     | some now => vs.all (fun v => v == now.renderImf)
     | none => true) = true ↔
      ∀ now, now? = some now → ∀ v ∈ vs, v = now.renderImf := by
  cases now? <;> simp

theorem announce_iff (fs : List Field) (b info closes : Bool) :
    (!b || info || !closes || hasConnOptB fs (str "close")) = true ↔
      (b = true → info = false → closes = true → hasConnectionOption fs (str "close")) := by
  rw [← hasConnOptB_iff]
  cases b <;> cases info <;> cases closes <;> simp

/-! ## The head -/

/-- Every rule of `ResponseSendRecommended` that the head settles, in the
spec's terms, for a response framed as `kind`. -/
structure HeadOk (ctx : ServerSendCtx) (r : Response) (kind : BodyKind) (closes : Bool) :
    Prop where
  framing : Framing strictChoices ⟨false, ctx.method, r.status, r.headers⟩ (.ok kind)
  line : (StatusLine.mk r.version r.status r.reason).Valid
  status : statusValid r.status = true
  version : r.version = http11 ∨
    (r.version = http10 ∧ (ctx.requestVersion = http10 ∨ ctx.clientNeedsDowngrade = true))
  fields : r.headers.all sendFieldB = true
  known : r.headers.all knownFieldB = true
  repeats : NoForbiddenRepeats (listBasedKnown ctx.listBased) r.headers
  info : isInformational r.status = true → ctx.requestVersion.atLeast11 = true
  te : combinedValue r.headers (str "Transfer-Encoding") ≠ none →
    isInformational r.status = false ∧ r.status ≠ 204 ∧
      ¬ (ctx.method = str "CONNECT" ∧ isSuccessful r.status = true) ∧
      ctx.requestVersion.atLeast11 = true ∧ r.version.atLeast11 = true ∧
      ¬ countOf r.headers (str "Content-Length") > 0
  acceptable : ∀ tv tcs, combinedValue r.headers (str "Transfer-Encoding") = some tv →
    SenderTransferEncoding tv tcs →
      (tcs.filter isChunked).length ≤ 1 ∧ ∀ tc ∈ tcs, acceptableCoding ctx.requestFields tc
  cl : countOf r.headers (str "Content-Length") > 0 →
    isInformational r.status = false ∧ r.status ≠ 204 ∧
      ¬ (ctx.method = str "CONNECT" ∧ isSuccessful r.status = true)
  clValue : ∀ v, combinedValue r.headers (str "Content-Length") = some v →
    contentLengthValue v ∧
      (if ctx.method = str "HEAD" ∨ r.status = 304 then ctx.getLength = some (decValue v)
       else kind = .length (decValue v))
  codings : CodingsOk
    ((ctx.method = str "HEAD" ∨ isInformational r.status = true ∨ r.status = 204 ∨
        r.status = 304) ∨ (ctx.method = str "CONNECT" ∧ isSuccessful r.status = true))
    (combinedValue r.headers (str "Transfer-Encoding")) r.codings r.status kind closes
  up101 : r.status = 101 →
    ctx.requestVersion.atLeast11 = true ∧
      ∃ ps, upgradeList r.headers ps ∧ ps ≠ [] ∧
        ps.Pairwise (fun p q => ctx.layerBelow p q = true) ∧
        (ctx.method = str "OPTIONS" ∨ ctx.honorsRequest ps = true) ∧
        ∃ cps, upgradeList ctx.requestFields cps ∧ ∀ p ∈ ps, ∃ q ∈ cps, ProtocolMatches p q
  up426 : r.status = 426 →
    ∃ ps, upgradeList r.headers ps ∧ ps ≠ [] ∧
      (∀ p ∈ ps, ∃ a ∈ ctx.upgradeAcceptable, ProtocolMatches p a) ∧
      (∀ a ∈ ctx.upgradeAcceptable, ∃ p ∈ ps, ProtocolMatches p a) ∧
      ps.Pairwise (fun p q => ctx.prefers q p = false)
  upOther : r.status ≠ 101 → r.status ≠ 426 → ∀ ps, upgradeList r.headers ps →
    ps.Pairwise (fun p q => ctx.prefers q p = false)
  upConn : countOf r.headers (str "Upgrade") > 0 →
    hasConnectionOption r.headers (str "Upgrade")
  connOpts : ConnectionOptionsOk ctx.connectionSpecific ctx.endToEnd r.headers []
  persistent : ctx.persistent = false ∧ isInformational r.status = false →
    hasConnectionOption r.headers (str "close")
  closeCloses : hasConnectionOption r.headers (str "close") → closes = true
  date : ctx.hasClock = true → 200 ≤ r.status → r.status ≤ 499 →
    countOf r.headers (str "Date") ≥ 1
  noDate : ctx.hasClock = false → countOf r.headers (str "Date") = 0
  dateNow : ∀ now, ctx.clockNow = some now → ∀ v ∈ valuesOf r.headers (str "Date"),
    v = now.renderImf
  announce : ctx.beforeContentRead = true → isInformational r.status = false →
    closes = true → hasConnectionOption r.headers (str "close")

theorem head_iff (ctx : ServerSendCtx) (r : Response) (kind : BodyKind) (closes : Bool) :
    responseHeadB ctx r kind closes = true ↔ HeadOk ctx r kind closes := by
  simp only [responseHeadB, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25⟩
    have hu := (upgradeSel_iff _ _ _ _).mp h17
    exact {
      framing := (framingB_iff _ _).mp h1
      line := (line_iff _ _ _).mp ⟨h2, h3, h4, h5⟩
      status := h6
      version := (version_iff _ _ _).mp h7
      fields := h8
      known := h9
      repeats := (noForbiddenRepeatsB_iff _ _).mp h10
      info := (info_iff _ _).mp h11
      te := (te_iff _ _ _ _ _ _ _ _).mp h12
      acceptable := (acceptable_iff _ _).mp h13
      cl := (cl_iff _ _ _ _ _).mp h14
      clValue := (clValue_iff _ _ _ _ _).mp h15
      codings := (codings_iff _ _ (nb_iff _ _) _ _ _ _ _).mp h16
      up101 := fun h => (upgrade101_iff _ _).mp (hu.1 h)
      up426 := fun h => (upgrade426_iff _ _).mp (hu.2.1 h)
      upOther := fun h1 h2 => (upgradeOther_iff _ _).mp (hu.2.2 h1 h2)
      upConn := (upConn_iff _ _ _).mp h18
      connOpts := (connectionOptionsOkB_iff _ _ _ _).mp h19
      persistent := (persistent_iff _ _ _).mp h20
      closeCloses := (closeCloses_iff _ _).mp h21
      date := (date_iff _ _ _).mp h22
      noDate := (noDate_iff _ _).mp h23
      dateNow := (dateNow_iff _ _).mp h24
      announce := (announce_iff _ _ _ _).mp h25 }
  · intro h
    obtain ⟨h2, h3, h4, h5⟩ := (line_iff _ _ _).mpr h.line
    exact ⟨(framingB_iff _ _).mpr h.framing, h2, h3, h4, h5, h.status,
      (version_iff _ _ _).mpr h.version, h.fields, h.known,
      (noForbiddenRepeatsB_iff _ _).mpr h.repeats, (info_iff _ _).mpr h.info,
      (te_iff _ _ _ _ _ _ _ _).mpr h.te, (acceptable_iff _ _).mpr h.acceptable,
      (cl_iff _ _ _ _ _).mpr h.cl, (clValue_iff _ _ _ _ _).mpr h.clValue,
      (codings_iff _ _ (nb_iff _ _) _ _ _ _ _).mpr h.codings,
      (upgradeSel_iff _ _ _ _).mpr
        ⟨fun e => (upgrade101_iff _ _).mpr (h.up101 e),
          fun e => (upgrade426_iff _ _).mpr (h.up426 e),
          fun e1 e2 => (upgradeOther_iff _ _).mpr (h.upOther e1 e2)⟩,
      (upConn_iff _ _ _).mpr h.upConn, (connectionOptionsOkB_iff _ _ _ _).mpr h.connOpts,
      (persistent_iff _ _ _).mpr h.persistent, (closeCloses_iff _ _).mpr h.closeCloses,
      (date_iff _ _ _).mpr h.date, (noDate_iff _ _).mpr h.noDate,
      (dateNow_iff _ _).mpr h.dateNow, (announce_iff _ _ _ _).mpr h.announce⟩

/-! ## The trailer fields -/

/-- Every rule of `ResponseSendRecommended` that looks at the trailer fields. -/
structure TrailersOk (ctx : ServerSendCtx) (fs trailers : List Field) : Prop where
  fields : trailers.all sendFieldB = true
  known : trailers.all knownFieldB = true
  repeats : NoForbiddenRepeats (listBasedKnown ctx.listBased) (fs ++ trailers)
  allowed : ∀ f ∈ trailers, headerOnlyField f.name = false ∧ ctx.trailerAllowed f.name = true
  connOpts : ConnectionOptionsOk ctx.connectionSpecific ctx.endToEnd fs trailers
  noDate : ctx.hasClock = false → countOf trailers (str "Date") = 0

theorem allowed_iff (h a : Bytes → Bool) (tr : List Field) :
    tr.all (fun f => !h f.name && a f.name) = true ↔
      ∀ f ∈ tr, h f.name = false ∧ a f.name = true := by
  simp [List.all_eq_true]

theorem trailers_iff (ctx : ServerSendCtx) (r : Response) (tr : List Field) :
    responseTrailersB ctx r tr = true ↔ TrailersOk ctx r.headers tr := by
  simp only [responseTrailersB, Bool.and_eq_true, and_assoc]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1, h2, (noForbiddenRepeatsB_iff _ _).mp h3, (allowed_iff _ _ _).mp h4,
      (connectionOptionsOkB_iff _ _ _ _).mp h5, (noDate_iff _ _).mp h6⟩
  · intro h
    exact ⟨h.fields, h.known, (noForbiddenRepeatsB_iff _ _).mpr h.repeats,
      (allowed_iff _ _ _).mpr h.allowed, (connectionOptionsOkB_iff _ _ _ _).mpr h.connOpts,
      (noDate_iff _ _).mpr h.noDate⟩

/-- No trailer fields: nothing beyond what the head settles. -/
theorem trailers_nil {ctx : ServerSendCtx} {r : Response} {kind : BodyKind} {closes : Bool}
    (h : HeadOk ctx r kind closes) : TrailersOk ctx r.headers [] :=
  ⟨rfl, rfl, (by simpa using h.repeats), fun _ hf => (nomatch hf), h.connOpts, fun _ => rfl⟩

end EncResp

end Http1Spec.Ref
