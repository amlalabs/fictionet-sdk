import Http1Reference.Token
import Http1Reference.ListSyntax

/-!
# The fields the spec knows: Connection, Upgrade, Trailer, Content-Length

RFC 9110 7.6.1 (Connection), 7.8 (Upgrade), 6.6.2 (Trailer: a list of field
names), 8.6 (Content-Length), and RFC 9112 6.3 item 5 (a Content-Length that is
a list of identical values). Each field value is read in one forward pass by the
list parser of `ListSyntax` with a scanner for one element.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-! ## Facts the proofs share -/

namespace Fields

/-- The longest run of a class at the front is in the class. -/
theorem run_all (p : Byte → Bool) : ∀ s : Bytes, (s.takeWhile p).all p = true
  | [] => rfl
  | x :: r => by
    by_cases h : p x = true
    · simp [h, run_all p r]
    · simp [h]

/-- What follows the longest run does not start in the class. -/
theorem run_stop (p : Byte → Bool) :
    ∀ (s : Bytes) (x : Byte) (r : Bytes), s.dropWhile p = x :: r → p x = false
  | [], _, _, h => by cases h
  | y :: t, x, r, h => by
    by_cases hy : p y = true
    · rw [List.dropWhile_cons, ite_eq_left hy] at h
      exact run_stop p t x r h
    · rw [List.dropWhile_cons, ite_eq_right hy] at h
      cases h
      simpa using hy

/-- A string of the class followed by something that does not start in the class
is split there. -/
theorem run_append (p : Byte → Bool) :
    ∀ (a rest : Bytes), a.all p = true → (∀ x r, rest = x :: r → p x = false) →
      (a ++ rest).takeWhile p = a ∧ (a ++ rest).dropWhile p = rest
  | [], rest, _, h => by
    cases rest with
    | nil => exact ⟨rfl, rfl⟩
    | cons x r => simp [h x r rfl]
  | y :: a, rest, ha, h => by
    simp only [List.all_cons, Bool.and_eq_true] at ha
    obtain ⟨h1, h2⟩ := run_append p a rest ha.2 h
    simp [ha.1, h1, h2]

theorem token_iff (s : Bytes) : token s ↔ s ≠ [] ∧ s.all isTchar = true := by
  unfold token
  rw [repMin_oneOf_iff]
  cases s <;> simp

theorem ows_iff (w : Bytes) : OWS w ↔ w.all isWsp = true := star_oneOf_iff isWsp w

theorem digits_iff (s : Bytes) : contentLengthValue s ↔ s ≠ [] ∧ s.all isDigit = true := by
  unfold contentLengthValue DIGIT
  rw [repMin_oneOf_iff]
  cases s <;> simp

theorem tchar_not_sep : ∀ x : Byte, isTchar x = true →
    x ≠ bComma ∧ isWsp x = false ∧ x ≠ bSlash := by decide

theorem digit_not_sep : ∀ x : Byte, isDigit x = true → x ≠ bComma ∧ isWsp x = false := by
  decide

/-- What may follow a list element: the end, or optional whitespace and a comma.
It starts with a comma or whitespace. -/
theorem after_elem_head {rest : Bytes}
    (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest = x :: r → x = bComma ∨ isWsp x = true := by
  intro x r hx
  rcases h with rfl | ⟨w, t, hw, rfl⟩
  · cases hx
  · cases w with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hx
      exact .inl hx.1.symm
    | cons a w =>
      have ha := (ows_iff _).mp hw
      simp only [List.all_cons, Bool.and_eq_true] at ha
      simp only [List.cons_append, List.cons.injEq] at hx
      exact .inr (hx.1 ▸ ha.1)

theorem after_elem_not_tchar {rest : Bytes}
    (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest = x :: r → isTchar x = false := by
  intro x r hx
  cases ht : isTchar x with
  | false => rfl
  | true =>
    obtain ⟨h1, h2, _⟩ := tchar_not_sep x ht
    rcases after_elem_head h x r hx with hc | hw
    · exact absurd hc h1
    · rw [h2] at hw; cases hw

theorem after_elem_not_digit {rest : Bytes}
    (h : rest = [] ∨ ∃ w r, OWS w ∧ rest = w ++ bComma :: r) :
    ∀ x r, rest = x :: r → isDigit x = false := by
  intro x r hx
  cases ht : isDigit x with
  | false => rfl
  | true =>
    obtain ⟨h1, h2⟩ := digit_not_sep x ht
    rcases after_elem_head h x r hx with hc | hw
    · exact absurd hc h1
    · rw [h2] at hw; cases hw

/-- A non-empty list tail starts with a comma or whitespace. -/
theorem tail_head {p : Lang} {t : Bytes} {es : List Bytes} (h : RecipientListTail p t es) :
    t = [] ∨ ∃ w r, OWS w ∧ t = w ++ bComma :: r := by
  cases h with
  | nil => exact .inl rfl
  | @cons w1 w2 x rest e es hw1 _ _ _ =>
    exact .inr ⟨w1, w2 ++ x ++ rest, hw1, by simp [List.append_assoc]⟩

theorem tail_mem {p : Lang} {t : Bytes} {es : List Bytes} (h : RecipientListTail p t es) :
    ∀ e ∈ es, p e := by
  induction h with
  | nil => intro e he; cases he
  | @cons w1 w2 x rest e es _ _ hx _ ih =>
    intro e' he
    rcases List.mem_append.mp he with h1 | h2
    · rcases hx with ⟨_, rfl⟩ | ⟨_, hp, rfl⟩
      · cases h1
      · simp only [Option.toList_some, List.mem_singleton] at h1
        exact h1 ▸ hp
    · exact ih e' h2

/-- Every element of a recipient list is in the element's language. -/
theorem list_mem {p : Lang} {s : Bytes} {es : List Bytes} (h : RecipientList p s es) :
    ∀ e ∈ es, p e := by
  obtain ⟨x, rest, e, es', _, hx, ht, rfl⟩ := h
  intro e' he
  rcases List.mem_append.mp he with h1 | h2
  · rcases hx with ⟨_, rfl⟩ | ⟨_, hp, rfl⟩
    · cases h1
    · simp only [Option.toList_some, List.mem_singleton] at h1
      exact h1 ▸ hp
  · exact tail_mem ht e' h2

/-- protocol, as its name and optional version. -/
theorem protocol_iff (raw : Bytes) :
    protocol raw ↔ ∃ n, token n ∧ (raw = n ∨ ∃ v, token v ∧ raw = n ++ bSlash :: v) := by
  constructor
  · rintro ⟨n, y, rfl, hn, hy⟩
    rcases hy with hy | ⟨a, v, rfl, ha, hv⟩
    · have : y = [] := hy
      subst this
      exact ⟨n, hn, .inl (List.append_nil n)⟩
    · have : a = [bSlash] := ha
      subst this
      exact ⟨n, hn, .inr ⟨v, hv, rfl⟩⟩
  · rintro ⟨n, hn, h | ⟨v, hv, h⟩⟩
    · exact ⟨n, [], by rw [h, List.append_nil], hn, .inl rfl⟩
    · exact ⟨n, bSlash :: v, h, hn, .inr ⟨[bSlash], v, rfl, rfl, hv⟩⟩

end Fields

/-! ## Connection and Trailer (RFC 9110 7.6.1, 6.6.2) -/

/-- Connection = #connection-option (RFC 9110 7.6.1). -/
def parseConnection (v : Bytes) : Option (List Bytes) := recipientList scanTokenElem v

theorem parseConnection_iff (v : Bytes) (opts : List Bytes) :
    parseConnection v = some opts ↔ ConnectionValue v opts :=
  recipientList_self_iff scanTokenElem_ok v opts

/-- The message has this connection option (options compare case-insensitively). -/
def hasConnOptB (fs : List Field) (opt : Bytes) : Bool :=
  match combinedValue fs (str "Connection") with
  | none => false
  | some v =>
    match parseConnection v with
    | none => false
    | some opts => opts.any (fun o => ciEq o opt)

theorem hasConnOptB_iff (fs : List Field) (opt : Bytes) :
    hasConnOptB fs opt = true ↔ hasConnectionOption fs opt := by
  unfold hasConnOptB hasConnectionOption
  cases combinedValue fs (str "Connection") with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨v, opts, h, _⟩; cases h
  | some v =>
    dsimp only
    cases hp : parseConnection v with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨v', opts, h, hv, _⟩
        cases h
        rw [(parseConnection_iff v opts).mpr hv] at hp
        cases hp
    | some opts =>
      constructor
      · intro h
        obtain ⟨o, ho, hc⟩ := List.any_eq_true.mp h
        exact ⟨v, opts, rfl, (parseConnection_iff v opts).mp hp, o, ho, hc⟩
      · rintro ⟨v', opts', h, hv, o, ho, hc⟩
        cases h
        rw [(parseConnection_iff v opts').mpr hv] at hp
        cases hp
        exact List.any_eq_true.mpr ⟨o, ho, hc⟩

/-- `#token` as a sender generates it (Connection, Trailer). -/
def senderTokenListB (v : Bytes) : Bool := (senderList scanTokenElem v).isSome

theorem senderTokenListB_iff (v : Bytes) :
    senderTokenListB v = true ↔ ∃ es, SenderList token v es := by
  unfold senderTokenListB
  constructor
  · intro h
    cases hs : senderList scanTokenElem v with
    | none => rw [hs] at h; cases h
    | some es => exact ⟨es, (senderList_self_iff scanTokenElem_ok v es).mp hs⟩
  · rintro ⟨es, h⟩
    rw [(senderList_self_iff scanTokenElem_ok v es).mpr h]
    rfl

/-! ## Upgrade (RFC 9110 7.8) -/

/-- protocol = protocol-name ["/" protocol-version] at the front (RFC 9110 7.8).
The name is the longest run of tchar; a "/" after it must be followed by a
version. -/
def scanProtocol (s : Bytes) : Option (Bytes × Bytes) :=
  let name := s.takeWhile isTchar
  if name.isEmpty then none
  else
    match s.dropWhile isTchar with
    | [] => some (name, [])
    | x :: r =>
      if x == bSlash then
        let version := r.takeWhile isTchar
        if version.isEmpty then none else some (name ++ bSlash :: version, r.dropWhile isTchar)
      else some (name, x :: r)

theorem scanProtocol_ok : ElemScan (Self protocol) scanProtocol where
  sound := by
    intro s a rest h
    have hs : s.takeWhile isTchar ++ s.dropWhile isTchar = s := List.takeWhile_append_dropWhile
    simp only [scanProtocol] at h
    by_cases hn : (s.takeWhile isTchar).isEmpty = true
    · rw [ite_eq_left hn] at h; cases h
    · rw [ite_eq_right hn] at h
      have hne : s.takeWhile isTchar ≠ [] := by simpa using hn
      have htok : token (s.takeWhile isTchar) :=
        (Fields.token_iff _).mpr ⟨hne, Fields.run_all _ _⟩
      cases hd : s.dropWhile isTchar with
      | nil =>
        rw [hd] at h hs
        cases h
        exact ⟨_, hs.symm, ⟨(Fields.protocol_iff _).mpr ⟨_, htok, .inl rfl⟩, rfl⟩, hne⟩
      | cons x r =>
        rw [hd] at h hs
        simp only at h
        by_cases hx : (x == bSlash) = true
        · rw [ite_eq_left hx] at h
          have hx' : x = bSlash := eq_of_beq hx
          subst hx'
          by_cases hv : (r.takeWhile isTchar).isEmpty = true
          · rw [ite_eq_left hv] at h; cases h
          · rw [ite_eq_right hv] at h
            cases h
            have hvne : r.takeWhile isTchar ≠ [] := by simpa using hv
            have hr : r.takeWhile isTchar ++ r.dropWhile isTchar = r :=
              List.takeWhile_append_dropWhile
            refine ⟨_, ?_, ⟨(Fields.protocol_iff _).mpr ⟨_, htok, .inr ⟨_,
              (Fields.token_iff _).mpr ⟨hvne, Fields.run_all _ _⟩, rfl⟩⟩, rfl⟩, by simp⟩
            rw [List.append_assoc, List.cons_append, hr]
            exact hs.symm
        · rw [ite_eq_right hx] at h
          cases h
          exact ⟨_, hs.symm, ⟨(Fields.protocol_iff _).mpr ⟨_, htok, .inl rfl⟩, rfl⟩, hne⟩
  complete := by
    intro raw a rest ⟨hp, ha⟩ _ hrest
    rw [ha]
    have hstop := Fields.after_elem_not_tchar hrest
    obtain ⟨n, hn, hraw | ⟨v, hv, hraw⟩⟩ := (Fields.protocol_iff raw).mp hp
    · rw [hraw]
      obtain ⟨hne, hall⟩ := (Fields.token_iff _).mp hn
      obtain ⟨h1, h2⟩ := Fields.run_append isTchar n rest hall hstop
      simp only [scanProtocol]
      rw [h1, h2, ite_eq_right (by simpa using hne)]
      cases rest with
      | nil => rfl
      | cons x r =>
        have hx : (x == bSlash) = false := by
          rcases Fields.after_elem_head hrest x r rfl with rfl | hw
          · decide
          · cases hb : x == bSlash with
            | false => rfl
            | true =>
              rw [eq_of_beq hb] at hw
              exact absurd hw (by decide)
        simp only [hx]
        rfl
    · rw [hraw]
      obtain ⟨hne, hall⟩ := (Fields.token_iff _).mp hn
      obtain ⟨hvne, hvall⟩ := (Fields.token_iff _).mp hv

      have hshape : n ++ bSlash :: v ++ rest = n ++ bSlash :: (v ++ rest) := by simp
      obtain ⟨h1, h2⟩ := Fields.run_append isTchar n (bSlash :: (v ++ rest)) hall (by
        intro x r hx
        cases hx
        decide)
      obtain ⟨h3, h4⟩ := Fields.run_append isTchar v rest hvall hstop
      simp only [scanProtocol]
      rw [hshape, h1, h2, ite_eq_right (by simpa using hne)]
      simp only [beq_self_eq_true, ite_true]
      rw [h3, h4, ite_eq_right (by simpa using hvne)]
  head := by
    intro x r a ⟨hp, _⟩
    obtain ⟨n, hn, hraw⟩ := (Fields.protocol_iff _).mp hp
    obtain ⟨hne, hall⟩ := (Fields.token_iff _).mp hn
    cases n with
    | nil => exact absurd rfl hne
    | cons y n =>
      simp only [List.all_cons, Bool.and_eq_true] at hall
      have hxy : x = y := by
        rcases hraw with h | ⟨v, _, h⟩
        · exact (List.cons.inj h).1
        · exact (List.cons.inj h).1
      subst hxy
      exact ⟨(Fields.tchar_not_sep x hall.1).1, (Fields.tchar_not_sep x hall.1).2.1⟩
  nonempty := by
    intro a ⟨hp, _⟩
    obtain ⟨n, hn, hraw⟩ := (Fields.protocol_iff _).mp hp
    obtain ⟨hne, _⟩ := (Fields.token_iff _).mp hn
    cases n with
    | nil => exact hne rfl
    | cons y n =>
      rcases hraw with h | ⟨v, _, h⟩
      · cases h
      · cases h

/-- Upgrade = #protocol (RFC 9110 7.8). -/
def parseUpgrade (v : Bytes) : Option (List Bytes) := recipientList scanProtocol v

theorem parseUpgrade_iff (v : Bytes) (ps : List Bytes) :
    parseUpgrade v = some ps ↔ UpgradeValue v ps :=
  recipientList_self_iff scanProtocol_ok v ps

/-- Upgrade as a sender generates it. -/
def senderUpgradeB (v : Bytes) : Bool := (senderList scanProtocol v).isSome

theorem senderUpgradeB_iff (v : Bytes) :
    senderUpgradeB v = true ↔ ∃ es, SenderList protocol v es := by
  unfold senderUpgradeB
  constructor
  · intro h
    cases hs : senderList scanProtocol v with
    | none => rw [hs] at h; cases h
    | some es => exact ⟨es, (senderList_self_iff scanProtocol_ok v es).mp hs⟩
  · rintro ⟨es, h⟩
    rw [(senderList_self_iff scanProtocol_ok v es).mpr h]
    rfl

/-- The protocols of the message's Upgrade field. -/
def upgradeListOf (fs : List Field) : Option (List Bytes) :=
  match combinedValue fs (str "Upgrade") with
  | none => none
  | some v => parseUpgrade v

theorem upgradeListOf_iff (fs : List Field) (ps : List Bytes) :
    upgradeListOf fs = some ps ↔ upgradeList fs ps := by
  unfold upgradeListOf upgradeList
  cases combinedValue fs (str "Upgrade") with
  | none =>
    constructor
    · intro h; cases h
    · rintro ⟨v, h, _⟩; cases h
  | some v =>
    constructor
    · intro h
      exact ⟨v, rfl, (parseUpgrade_iff v ps).mp h⟩
    · rintro ⟨v', h, hv⟩
      cases h
      exact (parseUpgrade_iff v ps).mpr hv

/-- Two protocols match: the names are equal ignoring case and the versions,
if any, are the same octets (RFC 9110 7.8). -/
def protocolMatchesB (p q : Bytes) : Bool :=
  let pn := p.takeWhile isTchar
  let qn := q.takeWhile isTchar
  let suffix := p.dropWhile isTchar
  !pn.isEmpty && !qn.isEmpty && ciEq pn qn && suffix == q.dropWhile isTchar &&
    match suffix with
    | [] => true
    | x :: v => x == bSlash && tokenB v

theorem protocolMatchesB_iff (p q : Bytes) :
    protocolMatchesB p q = true ↔ ProtocolMatches p q := by
  constructor
  · intro h
    simp only [protocolMatchesB, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hp, hq⟩, hci⟩, hsuf⟩, hm⟩ := h
    refine ⟨p.takeWhile isTchar, q.takeWhile isTchar, p.dropWhile isTchar,
      (Fields.token_iff _).mpr ⟨hp, Fields.run_all _ _⟩,
      (Fields.token_iff _).mpr ⟨hq, Fields.run_all _ _⟩, hci, ?_,
      List.takeWhile_append_dropWhile.symm, ?_⟩
    · cases hd : p.dropWhile isTchar with
      | nil => exact .inl rfl
      | cons x v =>
        rw [hd] at hm
        simp only [Bool.and_eq_true, beq_iff_eq] at hm
        exact .inr ⟨v, (tokenB_iff v).mp hm.2, by rw [hm.1]⟩
    · rw [hsuf]
      exact List.takeWhile_append_dropWhile.symm
  · rintro ⟨pn, qn, suffix, hpn, hqn, hci, hsuf, rfl, rfl⟩
    obtain ⟨hpne, hpall⟩ := (Fields.token_iff _).mp hpn
    obtain ⟨hqne, hqall⟩ := (Fields.token_iff _).mp hqn
    have hstop : ∀ x r, suffix = x :: r → isTchar x = false := by
      intro x r hx
      rcases hsuf with rfl | ⟨v, _, rfl⟩
      · cases hx
      · cases hx
        decide
    obtain ⟨h1, h2⟩ := Fields.run_append isTchar pn suffix hpall hstop
    obtain ⟨h3, h4⟩ := Fields.run_append isTchar qn suffix hqall hstop
    simp only [protocolMatchesB, h1, h2, h3, h4, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_eq_false_iff, beq_iff_eq]
    refine ⟨⟨⟨⟨hpne, hqne⟩, hci⟩, trivial⟩, ?_⟩
    rcases hsuf with rfl | ⟨v, hv, rfl⟩
    · rfl
    · simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨trivial, (tokenB_iff v).mpr hv⟩

/-! ## Content-Length (RFC 9110 8.6, RFC 9112 6.3 item 5) -/

/-- Content-Length = 1*DIGIT (RFC 9110 8.6). -/
def contentLengthValueB (v : Bytes) : Bool := !v.isEmpty && v.all isDigit

theorem contentLengthValueB_iff (v : Bytes) :
    contentLengthValueB v = true ↔ contentLengthValue v := by
  rw [Fields.digits_iff]
  unfold contentLengthValueB
  cases v <;> simp

/-- The rest of a run of digits: its decimal value on top of `acc`, and what
follows the run. The value is unbounded (RFC 9110 8.6). -/
def scanDecGo : Nat → Bytes → Nat × Bytes
  | acc, [] => (acc, [])
  | acc, x :: r => if isDigit x then scanDecGo (acc * 10 + digitVal x) r else (acc, x :: r)

/-- 1*DIGIT at the front: its decimal value and what follows it. -/
def scanDecElem : Bytes → Option (Nat × Bytes)
  | [] => none
  | x :: r => if isDigit x then some (scanDecGo (digitVal x) r) else none

/-- The values of a list of `1*DIGIT`, given what `scanDecElem` returned for the
front of the value: the list parser goes on from where that scan stopped. -/
def clElems (first : Option (Nat × Bytes)) (v : Bytes) : Option (List Nat) :=
  match first with
  | some (n, rest) => (recipientList scanDecElem rest).map (n :: ·)
  | none => recipientList scanDecElem v

/-- A list of Content-Length values: usable when it has a member and every later
member has the value of the first. The recipient then accepts that value or
rejects the message (RFC 9112 6.3 item 5, RFC 9110 8.6). -/
def clRepeated (ch : Choices) : Option (List Nat) → ClResult
  | some (n :: more) =>
    if more.all (· == n) then
      match ch.repeatedCl with
      | .accept => .value n
      | .reject => .rejected
    else .invalid
  | _ => .invalid

/-- The Content-Length of a combined field value: one pass. A value that is
digits to its end is that number; otherwise it is read as a list. -/
def contentLengthOf (ch : Choices) (v : Bytes) : ClResult :=
  let first := scanDecElem v
  match first with
  | some (n, []) => .value n
  | _ => clRepeated ch (clElems first v)

/-- The Content-Length of a message without Transfer-Encoding (RFC 9112 6.3 item 5). -/
def contentLengthF (ch : Choices) (fs : List Field) : ClResult :=
  match combinedValue fs (str "Content-Length") with
  | none => .absent
  | some v => contentLengthOf ch v

namespace Fields

theorem scanDecGo_eq : ∀ (s : Bytes) (acc : Nat),
    scanDecGo acc s =
      ((s.takeWhile isDigit).foldl (fun a x => a * 10 + digitVal x) acc, s.dropWhile isDigit)
  | [], _ => rfl
  | x :: r, acc => by
    by_cases h : isDigit x = true
    · simp [scanDecGo, h, scanDecGo_eq r]
    · simp [scanDecGo, h]

theorem scanDecElem_eq (s : Bytes) :
    scanDecElem s =
      if (s.takeWhile isDigit).isEmpty then none
      else some (decValue (s.takeWhile isDigit), s.dropWhile isDigit) := by
  cases s with
  | nil => rfl
  | cons x r =>
    by_cases h : isDigit x = true
    · simp [scanDecElem, h, scanDecGo_eq, decValue]
    · simp [scanDecElem, h]

/-- An element of a Content-Length list with its decimal value. -/
def DecElem (raw : Bytes) (n : Nat) : Prop := contentLengthValue raw ∧ n = decValue raw

theorem scanDecElem_ok : ElemScan DecElem scanDecElem where
  sound := by
    intro s a rest h
    rw [scanDecElem_eq] at h
    by_cases he : (s.takeWhile isDigit).isEmpty = true
    · rw [ite_eq_left he] at h; cases h
    · rw [ite_eq_right he] at h
      cases h
      have hne : s.takeWhile isDigit ≠ [] := by simpa using he
      exact ⟨_, List.takeWhile_append_dropWhile.symm,
        ⟨(digits_iff _).mpr ⟨hne, run_all _ _⟩, rfl⟩, hne⟩
  complete := by
    intro raw a rest ⟨hc, ha⟩ _ hrest
    subst ha
    obtain ⟨hne, hall⟩ := (digits_iff _).mp hc
    obtain ⟨h1, h2⟩ := run_append isDigit raw rest hall (after_elem_not_digit hrest)
    rw [scanDecElem_eq, h1, h2, ite_eq_right (by simpa using hne)]
  head := by
    intro x r a ⟨hc, _⟩
    have hall := ((digits_iff _).mp hc).2
    simp only [List.all_cons, Bool.and_eq_true] at hall
    exact digit_not_sep x hall.1
  nonempty := by
    intro a ⟨hc, _⟩
    exact ((digits_iff _).mp hc).1 rfl

theorem decElem_lang : (fun r => ∃ a, DecElem r a) = contentLengthValue := by
  funext r
  exact propext ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨_, h, rfl⟩⟩

theorem each2_decElem : ∀ (raws : List Bytes) (ns : List Nat),
    Each2 DecElem raws ns ↔ (∀ e ∈ raws, contentLengthValue e) ∧ ns = raws.map decValue
  | [], ns => by
    constructor
    · intro h
      cases h
      exact ⟨fun e he => (by cases he), rfl⟩
    · rintro ⟨_, rfl⟩
      exact .nil
  | e :: raws, ns => by
    constructor
    · intro h
      cases h with
      | cons hab hrest =>
        obtain ⟨h1, h2⟩ := (each2_decElem raws _).mp hrest
        refine ⟨?_, ?_⟩
        · intro e' he'
          rcases List.mem_cons.mp he' with rfl | h
          · exact hab.1
          · exact h1 _ h
        · rw [hab.2, h2]
          rfl
    · rintro ⟨h, rfl⟩
      exact .cons ⟨h e (List.mem_cons_self ..), rfl⟩
        ((each2_decElem raws _).mpr ⟨fun e' he' => h e' (List.mem_cons_of_mem _ he'), rfl⟩)

/-- The list parser with the digit scanner returns the values of the members. -/
theorem clList_iff (s : Bytes) (ns : List Nat) :
    recipientList scanDecElem s = some ns ↔
      ∃ es, RecipientList contentLengthValue s es ∧ ns = es.map decValue := by
  rw [recipientList_iff scanDecElem_ok, decElem_lang]
  constructor
  · rintro ⟨raws, h, he⟩
    exact ⟨raws, h, ((each2_decElem _ _).mp he).2⟩
  · rintro ⟨es, h, rfl⟩
    exact ⟨es, h, (each2_decElem _ _).mpr ⟨list_mem h, rfl⟩⟩

/-- A list that starts with digits has those digits, to their end, as its first
member, and what follows is the rest of the list. -/
theorem clList_front {d rest : Bytes} (hd : contentLengthValue d)
    (hstop : ∀ x r, rest = x :: r → isDigit x = false) (es : List Bytes) :
    RecipientList contentLengthValue (d ++ rest) es ↔
      ∃ es', es = d :: es' ∧ RecipientList contentLengthValue rest es' := by
  obtain ⟨hdne, hdall⟩ := (digits_iff _).mp hd
  constructor
  · rintro ⟨x, rest0, e, es0, hs, hx, ht, rfl⟩
    have hstop0 := after_elem_not_digit (tail_head ht)
    rcases hx with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
    · exfalso
      cases d with
      | nil => exact hdne rfl
      | cons y d =>
        simp only [List.all_cons, Bool.and_eq_true] at hdall
        have := hstop0 y (d ++ rest) hs.symm
        rw [hdall.1] at this
        cases this
    · obtain ⟨_, hxall⟩ := (digits_iff _).mp hp
      obtain ⟨h1, h2⟩ := run_append isDigit d rest hdall hstop
      obtain ⟨h3, h4⟩ := run_append isDigit x rest0 hxall hstop0
      rw [hs, h3] at h1
      rw [hs, h4] at h2
      subst h1
      subst h2
      exact ⟨es0, rfl, [], rest0, none, es0, rfl, .inl ⟨rfl, rfl⟩, ht, rfl⟩
  · rintro ⟨es', rfl, x, rest0, e, es0, rfl, hx, ht, rfl⟩
    rcases hx with ⟨rfl, rfl⟩ | ⟨hne, hp, rfl⟩
    · exact ⟨d, rest0, some d, es0, rfl, .inr ⟨hdne, hd, rfl⟩, ht, rfl⟩
    · exfalso
      obtain ⟨_, hxall⟩ := (digits_iff _).mp hp
      cases x with
      | nil => exact hne rfl
      | cons y x =>
        simp only [List.all_cons, Bool.and_eq_true] at hxall
        have := hstop y (x ++ rest0) rfl
        rw [hxall.1] at this
        cases this

/-- `clElems` after the front scan returns the values of the list's members. -/
theorem clElems_iff (v : Bytes) (ns : List Nat) :
    clElems (scanDecElem v) v = some ns ↔
      ∃ es, RecipientList contentLengthValue v es ∧ ns = es.map decValue := by
  rw [scanDecElem_eq]
  by_cases he : (v.takeWhile isDigit).isEmpty = true
  · rw [ite_eq_left he]
    exact clList_iff v ns
  · rw [ite_eq_right he]
    have hne : v.takeWhile isDigit ≠ [] := by simpa using he
    have hd : contentLengthValue (v.takeWhile isDigit) := (digits_iff _).mpr ⟨hne, run_all _ _⟩
    have key := fun es => clList_front hd (run_stop isDigit v) es
    rw [List.takeWhile_append_dropWhile] at key
    show (recipientList scanDecElem (v.dropWhile isDigit)).map
      (decValue (v.takeWhile isDigit) :: ·) = some ns ↔ _
    cases hr : recipientList scanDecElem (v.dropWhile isDigit) with
    | none =>
      constructor
      · intro h; cases h
      · rintro ⟨es, h, _⟩
        obtain ⟨es', _, h'⟩ := (key es).mp h
        rw [(clList_iff _ _).mpr ⟨es', h', rfl⟩] at hr
        cases hr
    | some ns' =>
      obtain ⟨es', h', rfl⟩ := (clList_iff _ _).mp hr
      constructor
      · intro h
        cases h
        exact ⟨_, (key _).mpr ⟨es', rfl, h'⟩, rfl⟩
      · rintro ⟨es, h, rfl⟩
        obtain ⟨es'', rfl, h''⟩ := (key es).mp h
        rw [(clList_iff _ _).mpr ⟨es'', h'', rfl⟩] at hr
        have hinj := Option.some.inj hr
        simp only [Option.map_some, List.map_cons, hinj]

/-- The members of a Content-Length list all have the value `n`, as a fact about
what `clElems` returns. -/
theorem clSame_iff (v : Bytes) (n : Nat) :
    (∃ es, RecipientList contentLengthValue v es ∧ es ≠ [] ∧ ∀ e ∈ es, decValue e = n) ↔
      ∃ ns, clElems (scanDecElem v) v = some ns ∧ ns ≠ [] ∧ ∀ m ∈ ns, m = n := by
  constructor
  · rintro ⟨es, h, hne, hall⟩
    refine ⟨es.map decValue, (clElems_iff v _).mpr ⟨es, h, rfl⟩, ?_, ?_⟩
    · intro h0
      exact hne (List.map_eq_nil_iff.mp h0)
    · intro m hm
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
      exact hall e he
  · rintro ⟨ns, h, hne, hall⟩
    obtain ⟨es, hes, rfl⟩ := (clElems_iff v ns).mp h
    refine ⟨es, hes, ?_, ?_⟩
    · rintro rfl
      exact hne rfl
    · intro e he
      exact hall _ (List.mem_map.mpr ⟨e, he, rfl⟩)

theorem clRepeated_iff (ch : Choices) (o : Option (List Nat)) (r : ClResult) :
    ((∃ n, (∃ ns, o = some ns ∧ ns ≠ [] ∧ ∀ m ∈ ns, m = n) ∧
        (ch.repeatedCl = .accept ∧ r = .value n ∨ ch.repeatedCl = .reject ∧ r = .rejected)) ∨
      ((¬ ∃ n ns, o = some ns ∧ ns ≠ [] ∧ ∀ m ∈ ns, m = n) ∧ r = .invalid)) ↔
      r = clRepeated ch o := by
  match o with
  | none =>
    constructor
    · rintro (⟨n, ⟨ns, h, _⟩, _⟩ | ⟨_, rfl⟩)
      · cases h
      · rfl
    · intro h
      exact .inr ⟨(by rintro ⟨n, ns, h, _⟩; cases h), h⟩
  | some [] =>
    constructor
    · rintro (⟨n, ⟨ns, h, hne, _⟩, _⟩ | ⟨_, rfl⟩)
      · cases h
        exact absurd rfl hne
      · rfl
    · intro h
      exact .inr ⟨(by rintro ⟨n, ns, h, hne, _⟩; cases h; exact hne rfl), h⟩

  | some (n :: more) =>
    have hhead : ∀ n', (∀ m ∈ n :: more, m = n') → n' = n ∧ more.all (· == n) = true := by
      intro n' h
      have hn : n = n' := h n (List.mem_cons_self ..)
      subst hn
      refine ⟨rfl, List.all_eq_true.mpr ?_⟩
      intro m hm
      simpa using h m (List.mem_cons_of_mem _ hm)
    by_cases hall : more.all (· == n) = true
    · have hm : ∀ m ∈ n :: more, m = n := by
        intro m hm
        rcases List.mem_cons.mp hm with rfl | h
        · rfl
        · simpa using List.all_eq_true.mp hall m h
      constructor
      · rintro (⟨n', ⟨ns, h, _, hns⟩, hc⟩ | ⟨hno, _⟩)
        · cases h
          obtain ⟨rfl, _⟩ := hhead n' hns
          rcases hc with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ <;> simp [clRepeated, hall, hc]
        · exact absurd ⟨n, _, rfl, by simp, hm⟩ hno
      · intro h
        refine .inl ⟨n, ⟨_, rfl, by simp, hm⟩, ?_⟩
        cases hc : ch.repeatedCl <;> simp [clRepeated, hall, hc] at h <;> simp [h]
    · have hr : clRepeated ch (some (n :: more)) = .invalid := by simp [clRepeated, hall]
      rw [hr]
      constructor
      · rintro (⟨n', ⟨ns, h, _, hns⟩, _⟩ | ⟨_, rfl⟩)
        · cases h
          exact absurd (hhead n' hns).2 hall
        · rfl
      · intro h
        refine .inr ⟨?_, h⟩
        rintro ⟨n', ns, h, _, hns⟩
        cases h
        exact hall (hhead n' hns).2

/-- The front scan reads the whole value exactly when the value is 1*DIGIT. -/
theorem scanDecElem_whole (v : Bytes) (n : Nat) (rest : Bytes)
    (h : scanDecElem v = some (n, rest)) :
    (contentLengthValue v ↔ rest = []) ∧ (rest = [] → n = decValue v) := by
  rw [scanDecElem_eq] at h
  by_cases he : (v.takeWhile isDigit).isEmpty = true
  · rw [ite_eq_left he] at h; cases h
  · rw [ite_eq_right he] at h
    cases h
    have hne : v.takeWhile isDigit ≠ [] := by simpa using he
    have hv : v.takeWhile isDigit ++ v.dropWhile isDigit = v := List.takeWhile_append_dropWhile
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hc
      have := (run_append isDigit v [] ((digits_iff _).mp hc).2 (by intro x r hx; cases hx)).2
      rwa [List.append_nil] at this
    · intro hd
      rw [hd, List.append_nil] at hv
      rw [← hv]
      exact (digits_iff _).mpr ⟨hne, run_all _ _⟩
    · intro hd
      rw [hd, List.append_nil] at hv
      rw [hv]

theorem scanDecElem_none (v : Bytes) (h : scanDecElem v = none) : ¬ contentLengthValue v := by
  intro hc
  obtain ⟨hne, hall⟩ := (digits_iff _).mp hc
  have h1 := (run_append isDigit v [] hall (by intro x r hx; cases hx)).1
  rw [List.append_nil] at h1
  rw [scanDecElem_eq, h1, ite_eq_right (by simpa using hne)] at h
  cases h

theorem contentLengthOf_iff (ch : Choices) (v : Bytes) (r : ClResult) :
    ((contentLengthValue v ∧ r = .value (decValue v)) ∨
      (¬ contentLengthValue v ∧
        ((∃ es n, RecipientList contentLengthValue v es ∧ es ≠ [] ∧ (∀ e ∈ es, decValue e = n) ∧
            (ch.repeatedCl = .accept ∧ r = .value n ∨ ch.repeatedCl = .reject ∧ r = .rejected)) ∨
          ((¬ ∃ es n, RecipientList contentLengthValue v es ∧ es ≠ [] ∧
              (∀ e ∈ es, decValue e = n)) ∧ r = .invalid)))) ↔
      r = contentLengthOf ch v := by
  have inner :
      ((∃ es n, RecipientList contentLengthValue v es ∧ es ≠ [] ∧ (∀ e ∈ es, decValue e = n) ∧
            (ch.repeatedCl = .accept ∧ r = .value n ∨ ch.repeatedCl = .reject ∧ r = .rejected)) ∨
          ((¬ ∃ es n, RecipientList contentLengthValue v es ∧ es ≠ [] ∧
              (∀ e ∈ es, decValue e = n)) ∧ r = .invalid)) ↔
        r = clRepeated ch (clElems (scanDecElem v) v) := by
    rw [← clRepeated_iff]
    constructor
    · rintro (⟨es, n, h, hne, hall, hc⟩ | ⟨hno, hr⟩)
      · exact .inl ⟨n, (clSame_iff v n).mp ⟨es, h, hne, hall⟩, hc⟩
      · refine .inr ⟨?_, hr⟩
        rintro ⟨n, hns⟩
        obtain ⟨es, h⟩ := (clSame_iff v n).mpr hns
        exact hno ⟨es, n, h⟩
    · rintro (⟨n, hns, hc⟩ | ⟨hno, hr⟩)
      · obtain ⟨es, h, hne, hall⟩ := (clSame_iff v n).mpr hns
        exact .inl ⟨es, n, h, hne, hall, hc⟩
      · refine .inr ⟨?_, hr⟩
        rintro ⟨es, n, h⟩
        exact hno ⟨n, (clSame_iff v n).mp ⟨es, h⟩⟩
  rw [inner]
  cases hf : scanDecElem v with
  | none =>
    have hnc := scanDecElem_none v hf
    have e : contentLengthOf ch v = clRepeated ch (clElems none v) := by
      simp only [contentLengthOf, hf]
    rw [e]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact absurd h hnc
      · exact h
    · intro h
      exact .inr ⟨hnc, h⟩
  | some p =>
    obtain ⟨n, rest⟩ := p
    obtain ⟨hw, hval⟩ := scanDecElem_whole v n rest hf
    cases rest with
    | nil =>
      have hc : contentLengthValue v := hw.mpr rfl
      have hn : n = decValue v := hval rfl
      have e : contentLengthOf ch v = .value n := by simp only [contentLengthOf, hf]
      rw [e, hn]
      constructor
      · rintro (⟨_, h⟩ | ⟨h, _⟩)
        · exact h
        · exact absurd hc h
      · intro h
        exact .inl ⟨hc, h⟩
    | cons x rest =>
      have hnc : ¬ contentLengthValue v := fun hc => by cases hw.mp hc
      have e : contentLengthOf ch v = clRepeated ch (clElems (some (n, x :: rest)) v) := by
        simp only [contentLengthOf, hf]
      rw [e]
      constructor
      · rintro (⟨h, _⟩ | ⟨_, h⟩)
        · exact absurd h hnc
        · exact h
      · intro h
        exact .inr ⟨hnc, h⟩

end Fields

theorem contentLengthF_iff (ch : Choices) (fs : List Field) (r : ClResult) :
    ContentLength ch fs r ↔ r = contentLengthF ch fs := by
  unfold ContentLength contentLengthF
  cases combinedValue fs (str "Content-Length") with
  | none => exact Iff.rfl
  | some v => exact Fields.contentLengthOf_iff ch v r

/-! ## Checks -/

/-- RFC 9112 9.6: "Connection: close". -/
example : parseConnection (str "close") = some [str "close"] := by decide

/-- RFC 9110 7.6.1, 7.8: a Connection field with the options keep-alive and Upgrade;
options ignore case. -/
example : parseConnection (str "keep-alive, Upgrade") =
    some [str "keep-alive", str "Upgrade"] := by decide

example : hasConnOptB [⟨str "connection", str "keep-alive, Upgrade"⟩] (str "upgrade") = true := by
  decide

example : hasConnOptB [⟨str "Connection", str "keep-alive"⟩, ⟨str "Connection", str "Upgrade"⟩]
    (str "close") = false := by decide

/-- A recipient skips empty elements; a sender generates none (RFC 9110 5.6.1). -/
example : parseConnection (str "close,") = some [str "close"] := by decide

example : senderTokenListB (str "close,") = false := by decide

example : senderTokenListB (str "keep-alive, Upgrade") = true := by decide

/-- No whitespace before the first element. -/
example : parseConnection (str " close") = none := by decide

/-- RFC 9110 7.8: an Upgrade field listing four protocols, each with a version. -/
example : parseUpgrade (str "HTTP/2.0, SHTTP/1.3, IRC/6.9, RTA/x11") =
    some [str "HTTP/2.0", str "SHTTP/1.3", str "IRC/6.9", str "RTA/x11"] := by decide

example : senderUpgradeB (str "HTTP/2.0, SHTTP/1.3, IRC/6.9, RTA/x11") = true := by decide

example : upgradeListOf [⟨str "Upgrade", str "websocket"⟩] = some [str "websocket"] := by decide

/-- A "/" must be followed by a version. -/
example : parseUpgrade (str "HTTP/") = none := by decide

/-- Names ignore case; versions are compared as octets (RFC 9110 7.8). -/
example : protocolMatchesB (str "http/2.0") (str "HTTP/2.0") = true := by decide

example : protocolMatchesB (str "RTA/x11") (str "RTA/X11") = false := by decide

example : protocolMatchesB (str "websocket") (str "WebSocket") = true := by decide

/-- RFC 9110 8.6: "Content-Length: 3495". -/
example : contentLengthValueB (str "3495") = true := by decide

example (ch : Choices) : contentLengthF ch [⟨str "Content-Length", str "3495"⟩] = .value 3495 :=
  rfl

example (ch : Choices) : contentLengthF ch [] = .absent := rfl

/-- RFC 9112 6.3 item 5, RFC 9110 8.6: "Content-Length: 42, 42" is accepted as 42
or rejected, by the recipient's choice. -/
example (ch : Choices) (h : ch.repeatedCl = .accept) :
    contentLengthF ch [⟨str "Content-Length", str "42, 42"⟩] = .value 42 := by
  show clRepeated ch (some [42, 42]) = _
  simp [clRepeated, h]

example (ch : Choices) (h : ch.repeatedCl = .reject) :
    contentLengthF ch [⟨str "Content-Length", str "42, 42"⟩] = .rejected := by
  show clRepeated ch (some [42, 42]) = _
  simp [clRepeated, h]

/-- Two field lines are the same list (RFC 9110 5.3); `042` and `42` are the same
value. -/
example (ch : Choices) (h : ch.repeatedCl = .accept) :
    contentLengthF ch [⟨str "Content-Length", str "42"⟩, ⟨str "content-length", str "042"⟩] =
      .value 42 := by
  show clRepeated ch (some [42, 42]) = _
  simp [clRepeated, h]

example (ch : Choices) : contentLengthF ch [⟨str "Content-Length", str "42, 43"⟩] = .invalid := by
  show clRepeated ch (some [42, 43]) = _
  simp [clRepeated]

example (ch : Choices) : contentLengthF ch [⟨str "Content-Length", str "4 2"⟩] = .invalid := rfl

example (ch : Choices) : contentLengthF ch [⟨str "Content-Length", str ""⟩] = .invalid := rfl

end Http1Spec.Ref
