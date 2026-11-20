import Http1Reference.Token

/-!
# Field values and field lines (RFC 9110 5.5; RFC 9112 5, 5.1)

`field-value` as a one-pass check, and one field line as a recipient that rejects
NUL and other control characters parses it: the name is the token before the
first ":", the value is what follows without its leading and trailing whitespace.
-/

namespace Http1Spec.Ref

set_option autoImplicit false

/-- The rest of a field-value after its first octet: field-vchar, SP or HTAB, the
last one (`last` when nothing follows) a field-vchar. -/
def fieldValueRest (last : Byte) : Bytes → Bool
  | [] => isFieldVchar last
  | y :: r => (isFieldVchar y || isWsp y) && fieldValueRest y r

/-- field-value = *field-content (RFC 9110 5.5): empty, or octets that are field-vchar,
SP or HTAB with a field-vchar first and last. -/
def fieldValueB (v : Bytes) : Bool :=
  match v with
  | [] => true
  | x :: r => isFieldVchar x && fieldValueRest x r

/-- A field line as a recipient that rejects NUL and other control characters parses it
(RFC 9112 5, 5.1; RFC 9110 5.5): the name is the token before the first ":", the value is
what follows without its leading and trailing whitespace. -/
def parseFieldLine (line : Bytes) : Option Field :=
  let name := line.takeWhile isTchar
  match line.dropWhile isTchar with
  | x :: rest =>
    if x == bColon && !name.isEmpty then
      let value := dropWsRight (dropWsLeft rest)
      if fieldValueB value then some ⟨name, value⟩ else none
    else none
  | [] => none

/-! ## field-value -/

theorem fieldVchar_not_wsp : ∀ x : Byte, isFieldVchar x = true → isWsp x = false := by decide

/-- After the first octet, the rest is nothing, or octets of the value with a
field-vchar last. -/
theorem fieldValueRest_split : ∀ (r : Bytes) (last y : Byte), fieldValueRest last (y :: r) = true →
    ∃ mid z, y :: r = mid ++ [z] ∧ mid.all (fun x => isWsp x || isFieldVchar x) = true ∧
      isFieldVchar z = true
  | [], _, y, h => by
    simp only [fieldValueRest, Bool.and_eq_true] at h
    exact ⟨[], y, rfl, rfl, h.2⟩
  | y' :: r, _, y, h => by
    rw [fieldValueRest, Bool.and_eq_true] at h
    obtain ⟨mid, z, he, hm, hz⟩ := fieldValueRest_split r y y' h.2
    refine ⟨y :: mid, z, by rw [he]; rfl, ?_, hz⟩
    simp only [List.all_cons, hm, Bool.and_true]
    rw [Bool.or_comm]
    exact h.1

theorem fieldContent_single {x : Byte} (hx : isFieldVchar x = true) : fieldContent [x] :=
  ⟨[x], [], rfl, ⟨x, rfl, hx⟩, .inl rfl⟩

theorem rep_one {p : Lang} {s : Bytes} (h : p s) : rep 1 p s := ⟨s, [], by simp, h, rfl⟩

theorem fieldValue_of_B {v : Bytes} (h : fieldValueB v = true) : fieldValue v := by
  cases v with
  | nil => exact ⟨0, rfl⟩
  | cons x r =>
    simp only [fieldValueB, Bool.and_eq_true] at h
    obtain ⟨hx, hr⟩ := h
    cases r with
    | nil => exact ⟨1, rep_one (fieldContent_single hx)⟩
    | cons y r =>
      obtain ⟨mid, z, he, hm, hz⟩ := fieldValueRest_split r x y hr
      rw [he]
      cases mid with
      | nil => exact ⟨2, [x], [z], rfl, fieldContent_single hx, rep_one (fieldContent_single hz)⟩
      | cons m mid =>
        refine ⟨1, rep_one ⟨[x], m :: mid ++ [z], rfl, ⟨x, rfl, hx⟩, .inr ⟨m :: mid, [z], rfl, ?_,
          ⟨z, rfl, hz⟩⟩⟩⟩
        exact (repMin_oneOf_iff _ 1 (m :: mid)).mpr ⟨by simp, hm⟩

theorem fieldValueRest_snoc : ∀ (mid : Bytes) (z last : Byte),
    mid.all (fun x => isWsp x || isFieldVchar x) = true → isFieldVchar z = true →
      fieldValueRest last (mid ++ [z]) = true
  | [], z, _, _, hz => by simp [fieldValueRest, hz]
  | m :: mid, z, _, hm, hz => by
    simp only [List.all_cons, Bool.and_eq_true] at hm
    rw [List.cons_append, fieldValueRest, fieldValueRest_snoc mid z m hm.2 hz, Bool.and_true,
      Bool.or_comm]
    exact hm.1

theorem fieldValueB_content {c : Bytes} (h : fieldContent c) : fieldValueB c = true := by
  obtain ⟨a, b, rfl, ⟨x, rfl, hx⟩, hb⟩ := h
  rcases hb with rfl | ⟨mid, e, rfl, hmid, ⟨z, rfl, hz⟩⟩
  · simp [fieldValueB, fieldValueRest, hx]
  · have hm := ((repMin_oneOf_iff _ 1 mid).mp hmid).2
    simp [fieldValueB, hx, fieldValueRest_snoc mid z x hm hz]

theorem fieldValueRest_append : ∀ (a b : Bytes) (last : Byte), fieldValueRest last a = true →
    fieldValueB b = true → b ≠ [] → fieldValueRest last (a ++ b) = true
  | [], [], _, _, _, hne => absurd rfl hne
  | [], y :: r, _, _, hb, _ => by
    simp only [fieldValueB, Bool.and_eq_true] at hb
    simp [fieldValueRest, hb.1, hb.2]
  | y :: a, b, _, ha, hb, hne => by
    rw [fieldValueRest, Bool.and_eq_true] at ha
    rw [List.cons_append, fieldValueRest, ha.1, fieldValueRest_append a b y ha.2 hb hne]
    rfl

theorem fieldValueB_append {a b : Bytes} (ha : fieldValueB a = true) (hb : fieldValueB b = true) :
    fieldValueB (a ++ b) = true := by
  cases b with
  | nil => simpa using ha
  | cons y r =>
    cases a with
    | nil => exact hb
    | cons x a =>
      simp only [fieldValueB, Bool.and_eq_true] at ha
      simp [fieldValueB, ha.1, fieldValueRest_append a (y :: r) x ha.2 hb (by simp)]

theorem fieldValueB_iff (v : Bytes) : fieldValueB v = true ↔ fieldValue v := by
  constructor
  · exact fieldValue_of_B
  · rintro ⟨n, h⟩
    induction n generalizing v with
    | zero => cases h; rfl
    | succ n ih =>
      obtain ⟨a, b, rfl, ha, hb⟩ := h
      exact fieldValueB_append (fieldValueB_content ha) (ih b hb)

theorem fieldValueRest_all : ∀ (r : Bytes) (last : Byte), fieldValueRest last r = true →
    r.all (fun x => isFieldVchar x || isWsp x) = true
  | [], _, _ => rfl
  | y :: r, _, h => by
    rw [fieldValueRest, Bool.and_eq_true] at h
    simp [h.1, fieldValueRest_all r y h.2]

theorem fieldValueB_all {v : Bytes} (h : fieldValueB v = true) :
    v.all (fun x => isFieldVchar x || isWsp x) = true := by
  cases v with
  | nil => rfl
  | cons x r =>
    simp only [fieldValueB, Bool.and_eq_true] at h
    simp [h.1, fieldValueRest_all r x h.2]

/-- A field-value does not start with whitespace. -/
theorem fieldValueB_starts {v : Bytes} (h : fieldValueB v = true) : startsWs v = false := by
  cases v with
  | nil => rfl
  | cons x r =>
    simp only [fieldValueB, Bool.and_eq_true] at h
    exact fieldVchar_not_wsp x h.1

theorem fieldValueRest_last : ∀ (r : Bytes) (last : Byte), fieldValueRest last r = true →
    ∃ init z, last :: r = init ++ [z] ∧ isFieldVchar z = true
  | [], last, h => ⟨[], last, rfl, h⟩
  | y :: r, last, h => by
    rw [fieldValueRest, Bool.and_eq_true] at h
    obtain ⟨init, z, he, hz⟩ := fieldValueRest_last r y h.2
    exact ⟨last :: init, z, by rw [he]; rfl, hz⟩

/-- A field-value does not end with whitespace. -/
theorem fieldValueB_ends {v : Bytes} (h : fieldValueB v = true) : startsWs v.reverse = false := by
  cases v with
  | nil => rfl
  | cons x r =>
    simp only [fieldValueB, Bool.and_eq_true] at h
    obtain ⟨init, z, he, hz⟩ := fieldValueRest_last r x h.2
    rw [he]
    simpa [startsWs] using fieldVchar_not_wsp z hz

/-! ## Leading and trailing whitespace -/

theorem dropWhile_all_nil {α : Type} (p : α → Bool) (l : List α) (h : l.all p = true) :
    l.dropWhile p = [] := by
  simpa using dropWhile_append_all p [] l h

theorem startsWs_head {l : Bytes} (h : startsWs l = false) :
    ∀ x r, l = x :: r → isWsp x = false := by
  rintro x r rfl
  exact h

/-- What trimming removes is whitespace on both sides. -/
theorem trim_split (l : Bytes) : ∃ w1 w2, l = w1 ++ dropWsRight (dropWsLeft l) ++ w2 ∧
    w1.all isWsp = true ∧ w2.all isWsp = true := by
  refine ⟨l.takeWhile isWsp, ((dropWsLeft l).reverse.takeWhile isWsp).reverse, ?_,
    takeWhile_all isWsp l, ?_⟩
  · have h1 : dropWsLeft l = dropWsRight (dropWsLeft l) ++
        ((dropWsLeft l).reverse.takeWhile isWsp).reverse := by
      unfold dropWsRight
      rw [← List.reverse_append, List.takeWhile_append_dropWhile, List.reverse_reverse]
    rw [List.append_assoc, ← h1]
    exact (List.takeWhile_append_dropWhile (p := isWsp) (l := l)).symm
  · rw [List.all_reverse]
    exact takeWhile_all isWsp _

/-- Whitespace around octets that neither start nor end with whitespace is exactly
what trimming removes. -/
theorem trim_of (w1 raw w2 : Bytes) (h1 : w1.all isWsp = true) (h2 : w2.all isWsp = true)
    (hraw : raw = [] ∨ (startsWs raw = false ∧ startsWs raw.reverse = false)) :
    dropWsRight (dropWsLeft (w1 ++ raw ++ w2)) = raw := by
  cases raw with
  | nil =>
    have : dropWsLeft (w1 ++ [] ++ w2) = [] :=
      dropWhile_all_nil isWsp _ (by simp [h1, h2])
    rw [this]
    rfl
  | cons y r =>
    rcases hraw with h | ⟨hs, he⟩
    · cases h
    · have hl : dropWsLeft (w1 ++ y :: r ++ w2) = y :: r ++ w2 := by
        unfold dropWsLeft
        rw [List.append_assoc, dropWhile_append_all isWsp _ w1 h1]
        exact dropWhile_of_head isWsp _ (by
          intro x t ht
          simp only [List.cons_append, List.cons.injEq] at ht
          exact ht.1 ▸ hs)
      rw [hl]
      unfold dropWsRight
      rw [List.reverse_append,
        dropWhile_append_all isWsp _ w2.reverse (by rw [List.all_reverse]; exact h2),
        dropWhile_of_head isWsp _ (startsWs_head he), List.reverse_reverse]

/-! ## Field lines -/

theorem colon_not_tchar : isTchar bColon = false := by decide

theorem nul_not_value : (isFieldVchar bNUL || isWsp bNUL) = false := by decide

/-- A recipient that rejects NUL and other control characters takes the octets
between the whitespace as the value when they are a field-value without NUL. -/
theorem recvFieldValue_reject (ch : Choices) (hnul : ch.nul = .reject)
    (hctl : ch.otherCtl = .reject) (raw value : Bytes) :
    RecvFieldValue ch raw value ↔
      bNUL ∉ raw ∧ value = dropWsRight (dropWsLeft raw) ∧ fieldValue value := by
  unfold RecvFieldValue
  by_cases hm : bNUL ∈ raw <;> simp [hnul, hctl, hm]

theorem parseFieldLine_iff (ch : Choices) (hnul : ch.nul = .reject) (hctl : ch.otherCtl = .reject)
    (line : Bytes) (f : Field) : RecvFieldLine ch line f ↔ parseFieldLine line = some f := by
  constructor
  · rintro ⟨w1, raw, w2, rfl, hname, h1, h2, hraw, hval⟩
    obtain ⟨name, value⟩ := f
    dsimp only at hname hval ⊢
    obtain ⟨_, hv, hfv⟩ := (recvFieldValue_reject ch hnul hctl raw value).mp hval
    have h1 := (ows_iff w1).mp h1
    have h2 := (ows_iff w2).mp h2
    obtain ⟨hne, hall⟩ := (token_iff name).mp hname
    have hraw' : value = raw := by
      rw [hv]
      simpa using trim_of [] raw [] rfl rfl hraw
    subst hraw'
    obtain ⟨ht, hd⟩ := takeWhile_dropWhile_append isTchar (bColon :: (w1 ++ value ++ w2))
      (by intro x r h; cases h; exact colon_not_tchar) name hall
    have hline : name ++ [bColon] ++ w1 ++ value ++ w2 = name ++ bColon :: (w1 ++ value ++ w2) := by
      simp
    have hnm : name.isEmpty = false := by
      cases name with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    rw [hline]
    simp only [parseFieldLine, ht, hd, hnm, trim_of w1 value w2 h1 h2 hraw,
      (fieldValueB_iff value).mpr hfv]
    simp
  · intro h
    unfold parseFieldLine at h
    have hsplit := List.takeWhile_append_dropWhile (p := isTchar) (l := line)
    have hall := takeWhile_all isTchar line
    generalize line.takeWhile isTchar = name at h hsplit hall
    generalize line.dropWhile isTchar = tail at h hsplit
    cases tail with
    | nil => cases h
    | cons x rest =>
      dsimp only at h
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hc
        obtain ⟨rfl, hnm⟩ := hc
        split at h
        · rename_i hfv
          cases h
          obtain ⟨w1, w2, hrest, h1, h2⟩ := trim_split rest
          have hne : name ≠ [] := by
            rintro rfl
            cases hnm
          refine ⟨w1, dropWsRight (dropWsLeft rest), w2, ?_, (token_iff name).mpr ⟨hne, hall⟩,
            (ows_iff w1).mpr h1, (ows_iff w2).mpr h2,
            .inr ⟨fieldValueB_starts hfv, fieldValueB_ends hfv⟩, ?_⟩
          · rw [← hsplit]
            simp only [List.append_assoc, List.cons_append, List.nil_append]
            rw [← List.append_assoc w1, ← hrest]
          · refine (recvFieldValue_reject ch hnul hctl _ _).mpr ⟨?_, ?_, (fieldValueB_iff _).mp hfv⟩
            · intro hm
              have := List.all_eq_true.mp (fieldValueB_all hfv) _ hm
              rw [nul_not_value] at this
              cases this
            · have ht := trim_of [] (dropWsRight (dropWsLeft rest)) [] rfl rfl
                (.inr ⟨fieldValueB_starts hfv, fieldValueB_ends hfv⟩)
              simp only [List.nil_append, List.append_nil] at ht
              exact ht.symm
        · cases h
      · cases h

/-- Every field a sender can write some line for passes the same check. -/
theorem fieldLine_some {line : Bytes} {f : Field} (h : FieldLine line f) :
    token f.name ∧ fieldValue f.value := by
  obtain ⟨_, _, _, hn, _, hv, _⟩ := h
  exact ⟨hn, hv⟩

/-- What a sender writes for a field is a field line (RFC 9112 5). -/
theorem fieldLine_canonical (f : Field) :
    FieldLine (f.name ++ [bColon, bSP] ++ f.value) f ↔ token f.name ∧ fieldValue f.value :=
  ⟨fieldLine_some, fun ⟨hn, hv⟩ =>
    ⟨[bSP], [], by simp, hn, (ows_iff [bSP]).mpr (by decide), hv, (ows_iff []).mpr rfl⟩⟩

/-- A field line that parses holds no CR, LF or NUL in its value, and its value has only
field-vchar, SP and HTAB. -/
theorem parseFieldLine_value {line : Bytes} {f : Field} (h : parseFieldLine line = some f) :
    f.value.all (fun x => isFieldVchar x || isWsp x) = true := by
  unfold parseFieldLine at h
  split at h
  · dsimp only at h
    split at h
    · split at h
      · rename_i hfv
        cases h
        exact fieldValueB_all hfv
      · cases h
    · cases h
  · cases h

/-! ## Checks (RFC 9110 5.5; RFC 9112 5, 5.1) -/

example : fieldValueB [] = true := by decide
example : fieldValueB (str "a b") = true := by decide
example : fieldValueB (str "a ") = false := by decide
example : fieldValueB (str " a") = false := by decide
example : fieldValueB [bNUL] = false := by decide

example : parseFieldLine (str "Host: a") = some ⟨str "Host", str "a"⟩ := by decide
example : parseFieldLine (str "Host:a") = some ⟨str "Host", str "a"⟩ := by decide
example : parseFieldLine (str "Host:  a  ") = some ⟨str "Host", str "a"⟩ := by decide
/-- An empty value. -/
example : parseFieldLine (str "X:") = some ⟨str "X", []⟩ := by decide
example : parseFieldLine (str "X: a b") = some ⟨str "X", str "a b"⟩ := by decide

/-- Whitespace before the name. -/
example : parseFieldLine (str " Host: a") = none := by decide
/-- Whitespace between the name and ":" (RFC 9112 5.1). -/
example : parseFieldLine (str "Host : a") = none := by decide
example : parseFieldLine (str ": a") = none := by decide
/-- NUL in the value (RFC 9110 5.5). -/
example : parseFieldLine (str "X: a" ++ [bNUL] ++ str "b") = none := by decide
/-- Another control character in the value. -/
example : parseFieldLine (str "X: a" ++ [0x01] ++ str "b") = none := by decide

end Http1Spec.Ref
