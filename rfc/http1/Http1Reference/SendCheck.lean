import Http1Reference.Framing
import Http1Reference.Te
import Http1Reference.Expect
import Http1Reference.Date
import Http1Reference.FieldValue
import Http1Reference.ContentRange

/-!
# Deciding what a sender may generate (RFC 9110 2.2, 5.3, 5.6, 7.6.1, 7.8)

The spec's sender rules (`RequestSendOk`, `ResponseSendOk`) are propositions over
a message's fields. Each rule that looks at the fields is decided here by a
function, tied to the rule by an `_iff` theorem.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- The line a sender writes for a field: name, colon, one SP, value. -/
def fieldLineOf (f : Field) : Bytes := f.name ++ [bColon, bSP] ++ f.value

def fieldLinesOf (fs : List Field) : List Bytes := fs.map fieldLineOf

/-- A field a sender can write a line for (RFC 9112 5). -/
def sendFieldB (f : Field) : Bool := tokenB f.name && fieldValueB f.value

theorem sendFieldB_iff (f : Field) : sendFieldB f = true ↔ token f.name ∧ fieldValue f.value := by
  unfold sendFieldB
  rw [Bool.and_eq_true, tokenB_iff, fieldValueB_iff]

theorem sendFields_canonical (fs : List Field) (h : fs.all sendFieldB = true) :
    SendFields FieldLine (fieldLinesOf fs) fs := by
  induction fs with
  | nil => exact .nil
  | cons f fs ih =>
    rw [List.all_cons, Bool.and_eq_true] at h
    show Each2 FieldLine (fieldLineOf f :: fieldLinesOf fs) (f :: fs)
    exact .cons ((fieldLine_canonical f).mpr ((sendFieldB_iff f).mp h.1)) (ih h.2)

/-- Some lines are a sender's lines for these fields exactly when each field
passes the check, and then the lines of `fieldLinesOf` are such lines. -/
theorem sendFields_iff (fs : List Field) :
    (∃ lines, SendFields FieldLine lines fs) ↔ fs.all sendFieldB = true := by
  constructor
  · intro ⟨lines, h⟩
    unfold SendFields at h
    induction h with
    | nil => rfl
    | cons hr _ ih =>
      rw [List.all_cons, Bool.and_eq_true]
      exact ⟨(sendFieldB_iff _).mpr (fieldLine_some hr), ih⟩
  · intro h
    exact ⟨fieldLinesOf fs, sendFields_canonical fs h⟩

/-- One field's value matches the grammar of the field, for the fields the spec
knows; and the field is not named Close (RFC 9110 2.2; RFC 9112 9.6). -/
def knownFieldB (f : Field) : Bool :=
  (!ciEq f.name (str "Host") || hostValueB f.value) &&
  (!ciEq f.name (str "Content-Type") || mediaTypeB f.value) &&
  (!ciEq f.name (str "Content-Length") || contentLengthValueB f.value) &&
  (!ciEq f.name (str "Transfer-Encoding") || (parseSenderTransferEncoding f.value).isSome) &&
  (!ciEq f.name (str "Connection") || senderTokenListB f.value) &&
  (!ciEq f.name (str "TE") || (parseSenderTE f.value).isSome) &&
  (!ciEq f.name (str "Upgrade") || senderUpgradeB f.value) &&
  (!ciEq f.name (str "Trailer") || senderTokenListB f.value) &&
  (!ciEq f.name (str "Date") || (parseImfFixdate f.value).isSome) &&
  (!ciEq f.name (str "Expect") || senderExpectB f.value) &&
  (!ciEq f.name (str "Allow") || senderTokenListB f.value) &&
  (!ciEq f.name (str "Content-Range") || contentRangeB f.value) &&
  !ciEq f.name (str "Close")

/-- A property of every value of the lines named `n` is a property of every
line with that name. -/
theorem forall_valuesOf (fs : List Field) (n : Bytes) (P : Bytes → Prop) :
    (∀ v ∈ valuesOf fs n, P v) ↔ ∀ f ∈ fs, ciEq f.name n = true → P f.value := by
  constructor
  · intro h f hf hc
    exact h _ (List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, hc⟩, rfl⟩)
  · intro h v hv
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hv
    obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
    exact h f hf1 hf2

theorem countOf_zero (fs : List Field) (n : Bytes) :
    countOf fs n = 0 ↔ ∀ f ∈ fs, ciEq f.name n = false := by
  unfold countOf
  rw [List.length_eq_zero_iff]
  constructor
  · intro h f hf
    cases hc : ciEq f.name n with
    | false => rfl
    | true =>
      have hm : f.value ∈ valuesOf fs n :=
        List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, hc⟩, rfl⟩
      rw [h] at hm
      cases hm
  · intro h
    cases hv : valuesOf fs n with
    | nil => rfl
    | cons v vs =>
      have hm : v ∈ valuesOf fs n := by rw [hv]; exact List.mem_cons_self
      obtain ⟨f, hf, _⟩ := List.mem_map.mp hm
      obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
      rw [h f hf1] at hf2
      cases hf2

/-- A check guarded by a name test. -/
theorem guard_iff {c b : Bool} {P : Prop} (h : b = true ↔ P) :
    (c = false ∨ b = true) ↔ (c = true → P) := by
  cases c <;> simp [h]

theorem isSome_iff {α : Type} {o : Option α} {P : α → Prop} (h : ∀ a, o = some a ↔ P a) :
    o.isSome = true ↔ ∃ a, P a := by
  cases o with
  | none =>
    constructor
    · intro hs; cases hs
    · intro ⟨a, ha⟩; cases (h a).mpr ha
  | some a =>
    constructor
    · intro _; exact ⟨a, (h a).mp rfl⟩
    · intro _; rfl

theorem knownFieldB_iff (f : Field) :
    knownFieldB f = true ↔
      (ciEq f.name (str "Host") = true → hostValue f.value) ∧
      (ciEq f.name (str "Content-Type") = true → mediaType f.value) ∧
      (ciEq f.name (str "Content-Length") = true → contentLengthValue f.value) ∧
      (ciEq f.name (str "Transfer-Encoding") = true →
        ∃ tcs, SenderTransferEncoding f.value tcs) ∧
      (ciEq f.name (str "Connection") = true → ∃ es, SenderList token f.value es) ∧
      (ciEq f.name (str "TE") = true →
        ∃ raws ms, SenderList (fun r => ∃ m, TEMemberParseB (lit []) r m) f.value raws ∧
          Each2 (TEMemberParseB (lit [])) raws ms) ∧
      (ciEq f.name (str "Upgrade") = true → ∃ es, SenderList protocol f.value es) ∧
      (ciEq f.name (str "Trailer") = true → ∃ es, SenderList fieldName f.value es) ∧
      (ciEq f.name (str "Date") = true → ∃ d, ImfFixdate f.value d) ∧
      (ciEq f.name (str "Expect") = true → ∃ es, SenderList expectation f.value es) ∧
      (ciEq f.name (str "Allow") = true → ∃ es, SenderList token f.value es) ∧
      (ciEq f.name (str "Content-Range") = true →
        ∃ cr, ContentRangeValue f.value cr ∧ cr.Valid) ∧
      ciEq f.name (str "Close") = false := by
  unfold knownFieldB
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', and_assoc]
  exact and_congr (guard_iff (hostValueB_iff _))
    (and_congr (guard_iff (mediaTypeB_iff _))
    (and_congr (guard_iff (contentLengthValueB_iff _))
    (and_congr (guard_iff (isSome_iff (parseSenderTransferEncoding_iff _)))
    (and_congr (guard_iff (senderTokenListB_iff _))
    (and_congr (guard_iff (parseSenderTE_iff _))
    (and_congr (guard_iff (senderUpgradeB_iff _))
    (and_congr (guard_iff (senderTokenListB_iff _))
    (and_congr (guard_iff (isSome_iff (parseImfFixdate_iff _)))
    (and_congr (guard_iff (senderExpectB_iff _))
    (and_congr (guard_iff (senderTokenListB_iff _))
    (and_congr (guard_iff (contentRangeB_iff _)) Iff.rfl)))))))))))

theorem knownFields_iff (fs : List Field) :
    fs.all knownFieldB = true ↔ KnownFieldsGrammar fs := by
  unfold KnownFieldsGrammar
  constructor
  · intro h
    have h' := fun f hf => (knownFieldB_iff f).mp (List.all_eq_true.mp h f hf)
    exact ⟨(forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.2.2.2.2.1,
      (forall_valuesOf _ _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.2.2.2.2.2.1,
      (countOf_zero _ _).mpr fun f hf => (h' f hf).2.2.2.2.2.2.2.2.2.2.2.2⟩
  · intro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩
    apply List.all_eq_true.mpr
    intro f hf
    exact (knownFieldB_iff f).mpr ⟨(forall_valuesOf _ _ _).mp h1 f hf,
      (forall_valuesOf _ _ _).mp h2 f hf, (forall_valuesOf _ _ _).mp h3 f hf,
      (forall_valuesOf _ _ _).mp h4 f hf, (forall_valuesOf _ _ _).mp h5 f hf,
      (forall_valuesOf _ _ _).mp h6 f hf, (forall_valuesOf _ _ _).mp h7 f hf,
      (forall_valuesOf _ _ _).mp h8 f hf, (forall_valuesOf _ _ _).mp h9 f hf,
      (forall_valuesOf _ _ _).mp h10 f hf, (forall_valuesOf _ _ _).mp h11 f hf,
      (forall_valuesOf _ _ _).mp h12 f hf, (countOf_zero _ _).mp h13 f hf⟩

/-- RFC 9110 5.3: no field name on several lines unless the field is list-based
or is Set-Cookie. -/
def noForbiddenRepeatsB (listBased : Bytes → Bool) (fs : List Field) : Bool :=
  fs.all (fun f => decide (countOf fs f.name < 2) || listBased f.name ||
    ciEq f.name (str "Set-Cookie"))

theorem noForbiddenRepeatsB_iff (listBased : Bytes → Bool) (fs : List Field) :
    noForbiddenRepeatsB listBased fs = true ↔ NoForbiddenRepeats listBased fs := by
  unfold noForbiddenRepeatsB NoForbiddenRepeats
  rw [List.all_eq_true]
  constructor
  · intro h f hf h2
    have h' := h f hf
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h'
    rcases h' with (h' | h') | h'
    · omega
    · exact .inl h'
    · exact .inr h'
  · intro h f hf
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    by_cases h2 : countOf fs f.name < 2
    · exact .inl (.inl h2)
    · rcases h f hf (by omega) with h' | h'
      · exact .inl (.inr h')
      · exact .inr h'

/-- RFC 9110 7.6.1: connection-specific fields are named in Connection, and no
end-to-end field is. -/
def connectionOptionsOkB (connSpecific endToEnd : Bytes → Bool) (fs trailers : List Field) :
    Bool :=
  (fs ++ trailers).all (fun f => !connectionSpecificKnown connSpecific f.name ||
    ciEq f.name (str "Connection") || hasConnOptB fs f.name) &&
  match combinedValue fs (str "Connection") with
  | some v =>
    (match parseConnection v with
     | some opts => opts.all (fun o => !endToEndKnown endToEnd o)
     | none => true)
  | none => true

theorem connectionOptionsOkB_iff (connSpecific endToEnd : Bytes → Bool)
    (fs trailers : List Field) :
    connectionOptionsOkB connSpecific endToEnd fs trailers = true ↔
      ConnectionOptionsOk connSpecific endToEnd fs trailers := by
  unfold connectionOptionsOkB ConnectionOptionsOk
  rw [Bool.and_eq_true, List.all_eq_true]
  apply and_congr
  · constructor
    · intro h f hf hc hn
      have h' := h f hf
      simp only [Bool.or_eq_true, Bool.not_eq_true'] at h'
      rcases h' with (h' | h') | h'
      · rw [h'] at hc; cases hc
      · rw [h'] at hn; cases hn
      · exact (hasConnOptB_iff _ _).mp h'
    · intro h f hf
      simp only [Bool.or_eq_true, Bool.not_eq_true']
      cases hc : connectionSpecificKnown connSpecific f.name with
      | false => exact .inl (.inl rfl)
      | true =>
        cases hn : ciEq f.name (str "Connection") with
        | true => exact .inl (.inr rfl)
        | false => exact .inr ((hasConnOptB_iff _ _).mpr (h f hf hc hn))
  · cases hcv : combinedValue fs (str "Connection") with
    | none =>
      constructor
      · intro _ v opts hv; cases hv
      · intro _; rfl
    | some v =>
      dsimp only
      cases hp : parseConnection v with
      | none =>
        constructor
        · intro _ v' opts hv hC
          cases hv
          rw [(parseConnection_iff _ _).mpr hC] at hp
          cases hp
        · intro _; rfl
      | some opts =>
        dsimp only
        rw [List.all_eq_true]
        constructor
        · intro h v' opts' hv hC o ho
          cases hv
          have he := (parseConnection_iff _ _).mpr hC
          rw [hp] at he
          cases he
          simpa using h o ho
        · intro h o ho
          simpa using h v opts rfl ((parseConnection_iff _ _).mp hp) o ho

/-- RFC 9112 7.4: no "chunked" in TE, and TE goes with the "TE" connection
option. -/
def teFieldOkB (fs : List Field) : Bool :=
  match combinedValue fs (str "TE") with
  | some tv =>
    (match parseTE tv with
     | some ms =>
       ms.all (fun m => match m with
         | .coding tc _ => !isChunked tc
         | .trailers => true) && hasConnOptB fs (str "TE")
     | none => true)
  | none => true

theorem teFieldOkB_iff (fs : List Field) :
    teFieldOkB fs = true ↔
      ∀ tv ms, combinedValue fs (str "TE") = some tv → TEValue tv ms →
        (∀ tc w, TEMember.coding tc w ∈ ms → isChunked tc = false) ∧
        hasConnectionOption fs (str "TE") := by
  unfold teFieldOkB
  cases hcv : combinedValue fs (str "TE") with
  | none =>
    constructor
    · intro _ tv ms hv; cases hv
    · intro _; rfl
  | some tv =>
    dsimp only
    cases hp : parseTE tv with
    | none =>
      constructor
      · intro _ tv' ms hv hT
        cases hv
        rw [(parseTE_iff _ _).mpr hT] at hp
        cases hp
      · intro _; rfl
    | some ms =>
      dsimp only
      rw [Bool.and_eq_true, List.all_eq_true, hasConnOptB_iff]
      constructor
      · intro ⟨h1, h2⟩ tv' ms' hv hT
        cases hv
        have he := (parseTE_iff _ _).mpr hT
        rw [hp] at he
        cases he
        exact ⟨fun tc w hm => by simpa using h1 _ hm, h2⟩
      · intro h
        obtain ⟨h1, h2⟩ := h tv ms rfl ((parseTE_iff _ _).mp hp)
        refine ⟨fun m hm => ?_, h2⟩
        cases m with
        | trailers => rfl
        | coding tc w => simpa using h1 tc w hm

/-- RFC 9112 7.4: the coding is acceptable to the client that sent these request
fields. -/
def acceptableCodingB (reqFields : List Field) (tc : TransferCoding) : Bool :=
  isChunked tc ||
    match combinedValue reqFields (str "TE") with
    | some tv =>
      (match parseTE tv with
       | some ms =>
         let ws := ms.filterMap (fun m => match m with
           | .coding tc' w => if ciEq tc'.name tc.name then some w else none
           | .trailers => none)
         !ws.isEmpty && ws.all (fun w => w != some 0)
       | none => false)
    | none => false

/-- The weights a TE list gives a coding name. -/
theorem mem_weights (ms : List TEMember) (tc : TransferCoding) (w : Option Nat) :
    w ∈ ms.filterMap (fun m => match m with
      | .coding tc' w => if ciEq tc'.name tc.name then some w else none
      | .trailers => none) ↔
    ∃ tc', TEMember.coding tc' w ∈ ms ∧ ciEq tc'.name tc.name = true := by
  rw [List.mem_filterMap]
  constructor
  · intro ⟨m, hm, hg⟩
    cases m with
    | trailers => cases hg
    | coding tc' w' =>
      dsimp only at hg
      cases hc : ciEq tc'.name tc.name with
      | false => rw [hc] at hg; cases hg
      | true =>
        rw [hc] at hg
        cases hg
        exact ⟨tc', hm, hc⟩
  · intro ⟨tc', hm, hc⟩
    refine ⟨_, hm, ?_⟩
    dsimp only
    rw [hc]
    rfl

theorem weights_ok (ws : List (Option Nat)) (ms : List TEMember) (tc : TransferCoding)
    (hW : ∀ w, w ∈ ws ↔ ∃ tc', TEMember.coding tc' w ∈ ms ∧ ciEq tc'.name tc.name = true) :
    (!ws.isEmpty && ws.all (fun w => w != some 0)) = true ↔
      (∃ tc' w, TEMember.coding tc' w ∈ ms ∧ ciEq tc'.name tc.name = true ∧ w ≠ some 0) ∧
      (∀ tc' w, TEMember.coding tc' w ∈ ms → ciEq tc'.name tc.name = true → w ≠ some 0) := by
  rw [Bool.and_eq_true, List.all_eq_true]
  constructor
  · intro ⟨hne, hall⟩
    cases ws with
    | nil => cases hne
    | cons w0 ws' =>
      have hm0 : w0 ∈ w0 :: ws' := List.mem_cons_self
      obtain ⟨tc', hm, hc⟩ := (hW w0).mp hm0
      have hn : w0 ≠ some 0 := by simpa using hall w0 hm0
      exact ⟨⟨tc', w0, hm, hc, hn⟩, fun tc'' w hm' hc' => by
        simpa using hall w ((hW w).mpr ⟨tc'', hm', hc'⟩)⟩
  · intro ⟨⟨tc', w, hm, hc, _⟩, hall⟩
    have hw := (hW w).mpr ⟨tc', hm, hc⟩
    refine ⟨?_, fun w' hw' => ?_⟩
    · cases ws with
      | nil => cases hw
      | cons _ _ => rfl
    · obtain ⟨tc'', hm', hc'⟩ := (hW w').mp hw'
      simpa using hall tc'' w' hm' hc'

theorem acceptableCodingB_iff (reqFields : List Field) (tc : TransferCoding) :
    acceptableCodingB reqFields tc = true ↔ acceptableCoding reqFields tc := by
  unfold acceptableCodingB acceptableCoding
  rw [Bool.or_eq_true]
  apply or_congr Iff.rfl
  cases hcv : combinedValue reqFields (str "TE") with
  | none =>
    constructor
    · intro h; cases h
    · intro ⟨_, _, hv, _⟩; cases hv
  | some tv =>
    dsimp only
    cases hp : parseTE tv with
    | none =>
      constructor
      · intro h; cases h
      · intro ⟨tv', ms, hv, hT, _⟩
        cases hv
        rw [(parseTE_iff _ _).mpr hT] at hp
        cases hp
    | some ms =>
      constructor
      · intro h
        exact ⟨tv, ms, rfl, (parseTE_iff _ _).mp hp,
          (weights_ok _ ms tc (mem_weights ms tc)).mp h⟩
      · intro ⟨tv', ms', hv, hT, hrest⟩
        cases hv
        have he := (parseTE_iff _ _).mpr hT
        rw [hp] at he
        cases he
        exact (weights_ok _ _ tc (mem_weights _ tc)).mpr hrest

/-- Every pair, earlier before later, is related. -/
def pairwiseB {α : Type} (r : α → α → Bool) : List α → Bool
  | [] => true
  | a :: l => l.all (r a) && pairwiseB r l

theorem pairwiseB_iff {α : Type} (r : α → α → Bool) (l : List α) :
    pairwiseB r l = true ↔ l.Pairwise (fun a b => r a b = true) := by
  induction l with
  | nil => exact ⟨fun _ => .nil, fun _ => rfl⟩
  | cons a l ih =>
    rw [List.pairwise_cons, ← ih]
    show (l.all (r a) && pairwiseB r l) = true ↔ _
    rw [Bool.and_eq_true, List.all_eq_true]

/-- reason-phrase, or absent (RFC 9112 4). -/
def reasonB (s : Bytes) : Bool := s.all (fun x => isWsp x || isVchar x || isObsText x)

theorem reasonB_iff (s : Bytes) : reasonB s = true ↔ (s = [] ∨ reasonPhrase s) := by
  unfold reasonB reasonPhrase
  rw [repMin_oneOf_iff]
  cases s with
  | nil => exact ⟨fun _ => .inl rfl, fun _ => rfl⟩
  | cons x r =>
    constructor
    · intro h; exact .inr ⟨Nat.succ_le_succ (Nat.zero_le _), h⟩
    · intro h
      rcases h with h | h
      · cases h
      · exact h.2

/-- The method fits the target's form (RFC 9112 3.2.3, 3.2.4; RFC 9110 9.3.6). -/
def fitsMethodB (m : Bytes) : Target → Bool
  | .authority _ _ => m == str "CONNECT"
  | .asterisk => m == str "OPTIONS"
  | _ => m != str "CONNECT"

theorem fitsMethodB_iff (m : Bytes) (t : Target) : fitsMethodB m t = true ↔ t.fitsMethod m := by
  cases t with
  | origin p q => exact bne_iff_ne
  | absolute u => exact bne_iff_ne
  | authority h p => exact beq_iff_eq
  | asterisk => exact beq_iff_eq

/-- request-line validity (RFC 9112 3). -/
def requestLineValidB (rl : RequestLine) : Bool :=
  tokenB rl.method && targetValidB rl.target && decide (rl.version.major ≤ 9) &&
    decide (rl.version.minor ≤ 9) && fitsMethodB rl.method rl.target

theorem requestLineValidB_iff (rl : RequestLine) : requestLineValidB rl = true ↔ rl.Valid := by
  unfold requestLineValidB RequestLine.Valid Version.Valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, tokenB_iff, targetValidB_iff, fitsMethodB_iff,
    and_assoc]

theorem each2_map {α β : Type} {r s : α → β → Prop} (h : ∀ a b, r a b → s a b) {as : List α}
    {bs : List β} (he : Each2 r as bs) : Each2 s as bs := by
  induction he with
  | nil => exact .nil
  | cons hr _ ih => exact .cons (h _ _ hr) ih

/-- Parameters written without BWS are parameters a recipient reads. -/
theorem transferParams_recv {s : Bytes} {ps : List (Bytes × Bytes)}
    (h : TransferParams (lit []) s ps) : TransferParams BWS s ps := by
  induction h with
  | nil => exact .nil
  | cons h1 h2 hp _ ih =>
    obtain ⟨n, w1, w2, raw, v, e, ht, hw1, hw2, hq, hnv⟩ := hp
    have hb1 : BWS w1 := by cases hw1; exact ows_nil
    have hb2 : BWS w2 := by cases hw2; exact ows_nil
    exact .cons h1 h2 ⟨n, w1, w2, raw, v, e, ht, hb1, hb2, hq, hnv⟩ ih

theorem transferCoding_recv {r : Bytes} {tc : TransferCoding}
    (h : TransferCodingParseB (lit []) r tc) : TransferCodingParse r tc := by
  obtain ⟨rest, e, ht, hp⟩ := h
  exact ⟨rest, e, ht, transferParams_recv hp⟩

theorem transferCoding_ne {r : Bytes} {tc : TransferCoding}
    (h : TransferCodingParseB (lit []) r tc) : r ≠ [] := by
  obtain ⟨rest, e, ht, _⟩ := h
  have hb := (tokenB_iff _).mpr ht
  intro hr
  rw [hr] at e
  cases hn : tc.name with
  | nil => rw [hn] at hb; cases hb
  | cons x t => rw [hn] at e; cases e

/-- A sender's list is a list a recipient reads, when no element is empty. -/
theorem senderTail_recv {p q : Lang} (hpq : ∀ r, p r → q r) (hne : ∀ r, p r → r ≠ [])
    {s : Bytes} {es : List Bytes} (h : SenderListTail p s es) : RecipientListTail q s es := by
  induction h with
  | nil => exact .nil
  | @cons w1 w2 x rest es hw1 hw2 hp _ ih =>
    exact RecipientListTail.cons (e := some x) hw1 hw2 (.inr ⟨hne x hp, hpq x hp, rfl⟩) ih

theorem senderList_recv {p q : Lang} (hpq : ∀ r, p r → q r) (hne : ∀ r, p r → r ≠ [])
    {s : Bytes} {es : List Bytes} (h : SenderList p s es) : RecipientList q s es := by
  rcases h with ⟨rfl, rfl⟩ | ⟨x, rest, es', rfl, hp, hT, rfl⟩
  · exact ⟨[], [], none, [], rfl, .inl ⟨rfl, rfl⟩, .nil, rfl⟩
  · exact ⟨x, rest, some x, es', rfl, .inr ⟨hne x hp, hpq x hp, rfl⟩,
      senderTail_recv hpq hne hT, rfl⟩

/-- A sender's Transfer-Encoding codings are also what a recipient reads. -/
theorem senderTransferEncoding_recv {tv : Bytes} {tcs : List TransferCoding}
    (h : SenderTransferEncoding tv tcs) : TransferEncodingValue tv tcs := by
  obtain ⟨raws, hS, hE⟩ := h
  refine ⟨raws, ?_, each2_map (fun _ _ => transferCoding_recv) hE⟩
  exact senderList_recv (q := transferCoding) (fun r ⟨tc, h⟩ => ⟨tc, transferCoding_recv h⟩)
    (fun r ⟨_, h⟩ => transferCoding_ne h) hS

end Http1Spec.Ref
