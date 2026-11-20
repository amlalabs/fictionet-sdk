import Http1Reference.Framing
import Http1Reference.Chunked
import Http1Reference.ServerFacts

/-!
# The reference server decoder: one request (RFC 9112 2-7, 9.3; RFC 9110 5.4)

`requestOpen cfg p` is the report on the octets `p`, read from the first octet of
a request, with the connection still open. It is a function of `p` alone, and
it is right for exactly these octets: `Decoder.lean` makes the decoder stop at
the first octet at which this report stops.

Order of work (decisions 2 and 3 of the plan):

1. Skip the empty lines a server ignores, find the end of the head.
2. Head unfinished: wait, unless the header section is already over its limits.
   Then answer the limit, or an error with an exact status that the octets read
   already make certain (a request-target over its limit: 414; whitespace before
   a colon in a finished field line: 400).
3. Head complete: judge it as one slice (`judgeHead`), in the order the spec's
   precedence asks: errors with an exact status, the size limits, the other
   mandatory errors, then the errors a server may answer.
4. Read the body by its kind.
-/

namespace Http1Spec.Ref

open Interface

open HeadFacts ServerFacts

set_option autoImplicit false

/-! ## The request-line, also unfinished -/

/-- The method a rejected request reports: the request-line's method once that
line is in and reads as three words, else empty (`MethodRead` in the spec). -/
def methodRead (ch : Choices) (input : Bytes) : Bytes :=
  match readLine (dropEmptyLines ch (ch.emptyLinesBefore true) input) with
  | .line start _ =>
    match parseRequestWords start with
    | some (m, _, _) => m
    | none => []
  | _ => []

theorem methodRead_ok (ch : Choices) (hlf : ch.lfAlone = false) (hcr : ch.bareCR = .reject)
    (hl : ch.lenientStartLine = false) (input : Bytes) :
    MethodRead ch input (methodRead ch input) := by
  unfold MethodRead
  by_cases hex : ∃ m', StartLineWords ch input m'
  · left
    obtain ⟨m', empties, start, startT, more, t, v, rfl, hle, hall, hne, hst, hT, hw⟩ := hex
    cases lineEnd_strict hlf hT
    have hD := dropEmptyLines_concat ch (start ++ bCR :: bLF :: more) empties _ hall hle
      (Or.inr (stops_of_start _ hne hst))
    have e : concat empties ++ start ++ CRLF ++ more =
        concat empties ++ (start ++ bCR :: bLF :: more) := by simp [CRLF]
    have hm : methodRead ch (concat empties ++ start ++ CRLF ++ more) = m' := by
      unfold methodRead
      rw [e, hD, readLine_crlf _ hst]
      simp only
      rw [(recvRequestWords_iff ch hcr hl _ _ _ _).mp hw]
    rw [hm]
    exact ⟨empties, start, CRLF, more, t, v, rfl, hle, hall, hne, hst, hT, hw⟩
  · unfold methodRead
    cases hr : readLine (dropEmptyLines ch (ch.emptyLinesBefore true) input) with
    | line start rest =>
      simp only
      cases hp : parseRequestWords start with
      | none => exact Or.inr ⟨rfl, hex⟩
      | some r =>
        obtain ⟨m, t, v⟩ := r
        exfalso
        apply hex
        obtain ⟨hD, hst⟩ := readLine_eq_line hr
        obtain ⟨es, hin, hle, hall, _⟩ :=
          dropEmptyLines_split ch (ch.emptyLinesBefore true) input
        have hne : start ≠ [] := words_ne_nil ((parseRequestWords_iff _ _ _ _).mp hp)
        refine ⟨m, es, start, CRLF, rest, t, v, ?_, hle, hall, hne, hst, Or.inl rfl,
          (recvRequestWords_iff ch hcr hl _ _ _ _).mpr hp⟩
        rw [hD] at hin
        rw [hin]
        simp [CRLF]
    | unfinished p => exact Or.inr ⟨rfl, hex⟩
    | bareLF => exact Or.inr ⟨rfl, hex⟩

/-- The request-target of a finished request-line is over the limit (RFC 9112 3). -/
def targetLongB (max : Nat) (start : Bytes) : Bool :=
  match parseRequestWords start with
  | some (_, t, _) => decide (t.length > max)
  | none => false

/-- The method of a finished request-line is over the limit (RFC 9112 3). -/
def methodLongB (max : Nat) (start : Bytes) : Bool :=
  match parseRequestWords start with
  | some (m, _, _) => decide (m.length > max)
  | none => false

/-- The octets are the start of an HTTP-version: `HTTP/` DIGIT `.` DIGIT, cut
anywhere. -/
def versionPrefixB (p : Bytes) : Bool :=
  decide (p.length ≤ 8) &&
    (List.zipWith (fun (x : Byte) (i : Nat) =>
      match i with
      | 0 => x == 0x48
      | 1 => x == 0x54
      | 2 => x == 0x54
      | 3 => x == 0x50
      | 4 => x == 0x2F
      | 6 => x == 0x2E
      | _ => isDigit x) p (List.range 8)).all id

theorem versionPrefixB_pad (vp : Bytes) (h : versionPrefixB vp = true) :
    ∃ e a b, isDigit a = true ∧ isDigit b = true ∧
      vp ++ e = [0x48, 0x54, 0x54, 0x50, 0x2F, a, 0x2E, b] := by
  have d1 : isDigit 0x31 = true := by decide
  rcases vp with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, r⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [versionPrefixB, List.range, List.range.loop] at h
  · exact ⟨_, _, _, d1, d1, rfl⟩
  · exact ⟨[_, _, _, _, _, _, _], _, _, d1, d1, by rw [h]; rfl⟩
  · exact ⟨[_, _, _, _, _, _], _, _, d1, d1, by rw [h.1, h.2]; rfl⟩
  · exact ⟨[_, _, _, _, _], _, _, d1, d1, by rw [h.1, h.2.1, h.2.2]; rfl⟩
  · exact ⟨[_, _, _, _], _, _, d1, d1, by rw [h.1, h.2.1, h.2.2.1, h.2.2.2]; rfl⟩
  · exact ⟨[_, _, _], _, _, d1, d1, by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2]; rfl⟩
  · exact ⟨[_, _], _, _, h.2.2.2.2.2, d1,
      by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1]; rfl⟩
  · exact ⟨[_], _, _, h.2.2.2.2.2.1, d1,
      by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2]; rfl⟩
  · exact ⟨[], _, _, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2,
      by rw [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1]; rfl⟩

theorem versionPrefixB_of (vp e : Bytes) (a b : Byte) (ha : isDigit a = true)
    (hb : isDigit b = true) (h : vp ++ e = [0x48, 0x54, 0x54, 0x50, 0x2F, a, 0x2E, b]) :
    versionPrefixB vp = true := by
  rcases vp with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ | ⟨x7, _ | ⟨x8, r⟩⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp [versionPrefixB, List.range, List.range.loop] at h ⊢ <;> simp_all

/-- The octets are the start of an HTTP-version exactly when more octets make
them one. -/
theorem versionPrefixB_iff (vp : Bytes) :
    versionPrefixB vp = true ↔ ∃ e v, Version.Valid v ∧ vp ++ e = v.render := by
  constructor
  · intro h
    obtain ⟨e, a, b, ha, hb, he⟩ := versionPrefixB_pad vp h
    obtain ⟨v, hv, hr⟩ := version_of_shape ha hb
    exact ⟨e, v, hv, by rw [he, hr]⟩
  · rintro ⟨e, v, hv, he⟩
    obtain ⟨a, b, ha, hb, hr⟩ := version_shape hv
    exact versionPrefixB_of vp e a b ha hb (by rw [he, hr])

/-- An unfinished request-line already has a request-target over the limit, and
it can still become a request-line: a token, SP, more than `max` octets with no
SP, and then nothing, or SP and the start of an HTTP-version. A CR at the end
is the start of the line's CRLF, so the line is then judged as finished. -/
def targetLongPartialB (max : Nat) (tail : Bytes) : Bool :=
  if tail.getLast? == some bCR then targetLongB max tail.dropLast
  else
    match tail.dropWhile (· != bSP) with
    | [] => false
    | _ :: r1 =>
      tokenB (tail.takeWhile (· != bSP)) && !tail.contains bCR &&
        decide ((r1.takeWhile (· != bSP)).length > max) &&
        match r1.dropWhile (· != bSP) with
        | [] => true
        | _ :: vp => versionPrefixB vp

/-- RFC 9112 3: the request-target is over the server's limit, on a head that is
complete or not: every request-line the octets can still become has a longer
target. -/
def targetTooLongB (lim : Limits) (ch : Choices) (input : Bytes) : Bool :=
  match headOf ch true input with
  | .complete start _ _ => targetLongB lim.maxTarget start
  | .inFields start _ _ => targetLongB lim.maxTarget start
  | .inStart tail => targetLongPartialB lim.maxTarget tail
  | .bareLF => false

/-- An unfinished request-line whose first word is already over the method limit
(RFC 9112 3). Whatever follows, a request-line it becomes has a longer method.
With the limits on the target and on the version below, this bounds the octets
a server holds before the request-line ends: the header limits do not count
the request-line (RFC 9112 2.1). -/
def methodLongPartialB (max : Nat) (tail : Bytes) : Bool :=
  decide ((tail.takeWhile (· != bSP)).length > max)

/-- An unfinished request-line whose second word is over the target limit, when the
target is not too long (`targetTooLongB` was checked first): the first word is no token,
or the line holds a CR that does not end it, or what follows the second word is not the
start of a version. No request-line starts this way (RFC 9112 3). -/
def secondWordLongB (max : Nat) (tail : Bytes) : Bool :=
  match tail.dropWhile (· != bSP) with
  | [] => false
  | _ :: r1 => decide ((r1.takeWhile (· != bSP)).length > max)

/-- An unfinished request-line with more than an HTTP-version after its second
SP, not counting a last CR (which can still end the line): no request-line
starts this way (RFC 9112 3). -/
def startLineOverB (tail : Bytes) : Bool :=
  match tail.dropWhile (· != bSP) with
  | [] => false
  | _ :: r1 =>
    match r1.dropWhile (· != bSP) with
    | [] => false
    | _ :: vp => decide ((if vp.getLast? == some bCR then vp.length - 1 else vp.length) > 8)

/-- The profile of choices of a strict server (decision 4 of the plan). -/
structure StrictServer (ch : Choices) : Prop extends StrictLines ch where
  lenient : ch.lenientStartLine = false
  fold : ch.obsFold = .reject
  clte : ch.bothClTe = .reject
  repeated : ch.repeatedCl = .reject
  empties : ch.emptyLinesBeforeRequest = 1

/-! ## The request-lines an unfinished head can still become -/

theorem words_iff (s m t : Bytes) (v : Version) :
    parseRequestWords s = some (m, t, v) ↔ Words s m t v := parseRequestWords_iff s m t v

theorem recvWords_iff (ch : Choices) (h : StrictServer ch) (start m t : Bytes) (v : Version) :
    RecvRequestWords ch start m t v ↔ Words start m t v :=
  (recvRequestWords_iff ch h.cr h.lenient start m t v).trans (words_iff start m t v)

theorem words_unique {s m t m' t' : Bytes} {v v' : Version} (h : Words s m t v)
    (h' : Words s m' t' v') : m' = m ∧ t' = t := by
  have e := (words_iff _ _ _ _).mpr h
  have e' := (words_iff _ _ _ _).mpr h'
  rw [e] at e'
  cases e'
  exact ⟨rfl, rfl⟩

theorem targetLongB_iff (max : Nat) (start : Bytes) :
    targetLongB max start = true ↔ ∃ m t v, Words start m t v ∧ t.length > max := by
  unfold targetLongB
  cases hp : parseRequestWords start with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨m, t, v, hw, _⟩
    rw [(words_iff _ _ _ _).mpr hw] at hp
    cases hp
  | some r =>
    obtain ⟨m, t, v⟩ := r
    simp only [decide_eq_true_eq]
    constructor
    · intro hl
      exact ⟨m, t, v, (words_iff _ _ _ _).mp hp, hl⟩
    · rintro ⟨m', t', v', hw, hl⟩
      rw [(words_iff _ _ _ _).mpr hw] at hp
      cases hp
      exact hl

/-- Some head the octets grow into has a request-line of three words, and `P`
holds of the method and target of each such head: the shape of the
`targetTooLong` and `methodTooLong` cases of `RequestErrorAt`, on the scanner. -/
abbrev WordsAll (ch : Choices) (input : Bytes) (P : Bytes → Bytes → Prop) : Prop :=
  (∃ ext start fls rest m t v,
    headOf ch true (input ++ ext) = .complete start fls rest ∧ Words start m t v) ∧
  ∀ ext start fls rest m t v,
    headOf ch true (input ++ ext) = .complete start fls rest → Words start m t v → P m t

/-- `WordsAll` for octets the scanner reads from their first one. -/
abbrev WordsTail (tail : Bytes) (P : Bytes → Bytes → Prop) : Prop :=
  (∃ ext start fls rest m t v,
    scanHead (tail ++ ext) = .complete start fls rest ∧ Words start m t v) ∧
  ∀ ext start fls rest m t v,
    scanHead (tail ++ ext) = .complete start fls rest → Words start m t v → P m t

theorem wordsAll_iff (ch : Choices) (h : StrictServer ch) (input : Bytes)
    (P : Bytes → Bytes → Prop) :
    ((∃ ext start fls rest m t v, HeadSplit ch true (input ++ ext) start fls rest ∧
        RecvRequestWords ch start m t v) ∧
      ∀ ext start fls rest m t v, HeadSplit ch true (input ++ ext) start fls rest →
        RecvRequestWords ch start m t v → P m t) ↔ WordsAll ch input P := by
  constructor
  · rintro ⟨⟨ext, start, fls, rest, m, t, v, hsp, hw⟩, hall⟩
    refine ⟨⟨ext, start, fls, rest, m, t, v,
      (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsp.1, (recvWords_iff ch h _ _ _ _).mp hw⟩, ?_⟩
    intro ext start fls rest m t v hc hw
    exact hall ext start fls rest m t v
      (And.intro ((headOf_complete_iff ch h.lf true _ _ _ _).mp hc) (words_ne_nil hw))
      ((recvWords_iff ch h _ _ _ _).mpr hw)
  · rintro ⟨⟨ext, start, fls, rest, m, t, v, hc, hw⟩, hall⟩
    refine ⟨⟨ext, start, fls, rest, m, t, v,
      And.intro ((headOf_complete_iff ch h.lf true _ _ _ _).mp hc) (words_ne_nil hw),
      (recvWords_iff ch h _ _ _ _).mpr hw⟩, ?_⟩
    intro ext start fls rest m t v hsp hw
    exact hall ext start fls rest m t v ((headOf_complete_iff ch h.lf true _ _ _ _).mpr hsp.1)
      ((recvWords_iff ch h _ _ _ _).mp hw)

/-- Once the start-line is in, it is the request-line of every head. -/
theorem wordsAll_fixed (ch : Choices) (input start : Bytes) (P : Bytes → Bytes → Prop)
    (hex : ∃ ext fls rest, headOf ch true (input ++ ext) = .complete start fls rest)
    (hfix : ∀ ext start' fls rest,
      headOf ch true (input ++ ext) = .complete start' fls rest → start' = start) :
    WordsAll ch input P ↔ ∃ m t v, Words start m t v ∧ P m t := by
  constructor
  · rintro ⟨⟨ext, start', fls, rest, m, t, v, hc, hw⟩, hall⟩
    have e := hfix ext start' fls rest hc
    subst e
    exact ⟨m, t, v, hw, hall ext _ fls rest m t v hc hw⟩
  · rintro ⟨m, t, v, hw, hp⟩
    obtain ⟨ext, fls, rest, hc⟩ := hex
    refine ⟨⟨ext, start, fls, rest, m, t, v, hc, hw⟩, ?_⟩
    intro ext' start' fls' rest' m' t' v' hc' hw'
    have e := hfix ext' start' fls' rest' hc'
    subst e
    obtain ⟨rfl, rfl⟩ := words_unique hw hw'
    exact hp

theorem wordsAll_complete (ch : Choices) (input start : Bytes) (fls : List Bytes) (rest : Bytes)
    (P : Bytes → Bytes → Prop) (hh : headOf ch true input = .complete start fls rest) :
    WordsAll ch input P ↔ ∃ m t v, Words start m t v ∧ P m t :=
  wordsAll_fixed ch input start P ⟨[], fls, rest, by rw [List.append_nil]; exact hh⟩
    (fun ext start' fls' rest' hc =>
      (complete_ext ch true input start fls rest hh ext start' fls' rest' hc).1)

theorem wordsAll_inFields (ch : Choices) (input start : Bytes) (lines : List Bytes) (p : Bytes)
    (P : Bytes → Bytes → Prop) (hh : headOf ch true input = .inFields start lines p) :
    WordsAll ch input P ↔ ∃ m t v, Words start m t v ∧ P m t :=
  wordsAll_fixed ch input start P ⟨_, _, _, inFields_complete ch true input start lines p hh⟩
    (fun ext start' fls' rest' hc =>
      (inFields_ext ch true input start lines p hh ext start' fls' rest' hc).1)

theorem wordsAll_bareLF (ch : Choices) (h : StrictServer ch) (input : Bytes)
    (P : Bytes → Bytes → Prop) (hh : headOf ch true input = .bareLF) : ¬ WordsAll ch input P := by
  rintro ⟨⟨ext, start, fls, rest, _, _, _, hc, _⟩, _⟩
  exact (headOf_completable_iff ch h.lf true input).mp
    ⟨ext, start, fls, rest, (headOf_complete_iff ch h.lf true _ _ _ _).mp hc⟩ hh

theorem wordsAll_inStart (ch : Choices) (input tail : Bytes) (P : Bytes → Bytes → Prop)
    (hleft : ∀ ext, headOf ch true (input ++ ext) = scanHead (tail ++ ext)) :
    WordsAll ch input P ↔ WordsTail tail P := by
  simp only [WordsAll, WordsTail, hleft]

/-- When what follows is read from its start, `P` holds of the method `G` and
the target `/`. -/
theorem wordsAll_fresh (ch : Choices) (input pre : Bytes) (P : Bytes → Bytes → Prop)
    (hpre : ∀ ext, Stops ch ext → headOf ch true (input ++ (pre ++ ext)) = scanHead ext)
    (hall : WordsAll ch input P) : P [0x47] [bSlash] := by
  have hv := http11_valid
  obtain ⟨hw, hn⟩ := words_slash (m := [0x47]) ((tokenB_iff _).mp (by decide)) hv
  have hst := stops_of_start (ch := ch) [bCR, bLF] (words_ne_nil hw) hn
  exact hall.2 _ _ [] [] _ _ _ (by rw [hpre _ hst]; exact scanHead_bare [] hn) hw

theorem targetLongPartialB_nosp (max : Nat) {a : Bytes} (ha : a.all (· != bSP) = true)
    (hc : a.getLast? ≠ some bCR) : targetLongPartialB max a = false := by
  have hc' : (a.getLast? == some bCR) = false := by simpa using hc
  unfold targetLongPartialB
  simp only [hc', Bool.false_eq_true, ↓reduceIte, nosp_dropWhile ha]

theorem targetLongPartialB_cut (max : Nat) {a : Bytes} (r1 : Bytes)
    (ha : a.all (· != bSP) = true) (hc : (a ++ bSP :: r1).getLast? ≠ some bCR) :
    targetLongPartialB max (a ++ bSP :: r1) =
      (tokenB a && !(a ++ bSP :: r1).contains bCR &&
        decide ((r1.takeWhile (· != bSP)).length > max) &&
        match r1.dropWhile (· != bSP) with
        | [] => true
        | _ :: vp => versionPrefixB vp) := by
  have hc' : ((a ++ bSP :: r1).getLast? == some bCR) = false := by simpa using hc
  unfold targetLongPartialB
  simp only [hc', Bool.false_eq_true, ↓reduceIte, sp_dropWhile r1 ha, sp_takeWhile r1 ha]

/-- The check on an unfinished request-line is right: every request-line it
becomes has a target over the limit, and it becomes one. -/
theorem targetLongPartialB_sound (max : Nat) (tail : Bytes) (hlf : bLF ∉ tail)
    (h : targetLongPartialB max tail = true) : WordsTail tail (fun _ t => t.length > max) := by
  by_cases hc : tail.getLast? = some bCR
  · obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp hc
    have hs : bLF ∉ s := fun x => hlf (by simp [x])
    have hc' : ((s ++ [bCR]).getLast? == some bCR) = true := by simp
    unfold targetLongPartialB at h
    simp only [hc', ↓reduceIte, List.dropLast_concat] at h
    obtain ⟨m, t, v, hw, hl⟩ := (targetLongB_iff max s).mp h
    refine ⟨⟨[bLF, bCR, bLF], s, [], [], m, t, v, ?_, hw⟩, ?_⟩
    · have := scanHead_bare [] hs
      simpa using this
    · intro ext start fls rest m' t' v' hsc hw'
      rcases scanHead_ext hlf hsc with ⟨e, rfl⟩ | he
      · exact absurd (by simp) (words_noCR hw')
      · have e := List.append_cancel_right he
        subst e
        obtain ⟨_, rfl⟩ := words_unique hw hw'
        exact hl
  · have hcrT : ∀ start, tail ≠ start ++ [bCR] := fun start e => hc (by rw [e]; simp)
    rcases cut_cases tail with ha | ⟨a, r1, rfl, ha⟩
    · rw [targetLongPartialB_nosp max ha hc] at h
      cases h
    · rw [targetLongPartialB_cut max r1 ha hc] at h
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at h
      obtain ⟨⟨⟨htok, hcr⟩, hlen⟩, hv⟩ := h
      have htok' := (tokenB_iff a).mp htok
      have hcr' : bCR ∉ a ++ bSP :: r1 := by simpa using hcr
      rcases cut_cases r1 with hb | ⟨b, vp, rfl, hb⟩
      · rw [nosp_takeWhile hb] at hlen
        have hr1 : r1 ≠ [] := by
          intro e
          rw [e] at hlen
          simp at hlen
        have hcr1 : bCR ∉ r1 := fun x => hcr' (by simp [x])
        have hv11 := http11_valid
        have hn : bLF ∉ (a ++ bSP :: r1) ++ (bSP :: http11.render) := by
          have h1 : bLF ≠ bSP := by decide
          simp only [List.mem_append, List.mem_cons, not_or] at hlf ⊢
          exact ⟨hlf, h1, (version_no hv11).2.2⟩
        refine ⟨⟨_, _, [], [], a, r1, http11, scanHead_cand hn, htok', hr1, hv11, hb, hcr1,
          by simp⟩, ?_⟩
        intro ext start fls rest m t v hsc hw
        rcases scanHead_ext hlf hsc with ⟨e, rfl⟩ | he
        · obtain ⟨rfl, e3⟩ := words_method ha (r := r1 ++ e) (by simpa using hw)
          obtain ⟨e4, rfl, _⟩ := sp_prefix hb e3
          show (r1 ++ e4).length > max
          simp only [List.length_append]
          omega
        · exact absurd he (hcrT start)
      · rw [sp_takeWhile vp hb] at hlen
        rw [sp_dropWhile vp hb] at hv
        obtain ⟨e, v, hvv, hve⟩ := (versionPrefixB_iff vp).mp hv
        have hbne : b ≠ [] := by
          intro e
          rw [e] at hlen
          simp at hlen
        have hcrb : bCR ∉ b := fun x => hcr' (by simp [x])
        have hn : bLF ∉ (a ++ bSP :: (b ++ bSP :: vp)) ++ e := by
          have hvl := (version_no hvv).2.2
          rw [← hve] at hvl
          simp only [List.mem_append, not_or] at hvl
          intro hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact hlf h1
          · exact hvl.2 h1
        refine ⟨⟨_, _, [], [], a, b, v, scanHead_cand hn, htok', hbne, hvv, hb, hcrb,
          by rw [← hve]; simp⟩, ?_⟩
        intro ext start fls rest m t v' hsc hw
        rcases scanHead_ext hlf hsc with ⟨e', rfl⟩ | he
        · have := words_cut ha hb (c := vp ++ e') (by simpa using hw)
          show t.length > max
          rw [this.2.1]
          exact hlen
        · exact absurd he (hcrT start)

/-- With a limit above zero, the check on an unfinished request-line finds
every target that is over the limit in all the request-lines it can become. -/
theorem targetLongPartialB_complete (max : Nat) (hpos : 0 < max) (tail : Bytes)
    (hlf : bLF ∉ tail) (h : WordsTail tail (fun _ t => t.length > max)) :
    targetLongPartialB max tail = true := by
  obtain ⟨⟨ext0, start0, fls0, rest0, m0, t0, v0, hsc0, hw0⟩, hall⟩ := h
  have hl0 : t0.length > max := hall _ _ _ _ _ _ _ hsc0 hw0
  -- no head the octets become has the target `/`
  have hslash : ∀ (e m : Bytes) (v : Version), token m → v.Valid →
      tail ++ e = m ++ [bSP] ++ [bSlash] ++ [bSP] ++ v.render → False := by
    intro e m v hm hv he
    obtain ⟨hw, hn⟩ := words_slash hm hv
    rw [← he] at hw hn
    have h1 : ([bSlash] : Bytes).length > max := hall _ _ _ _ _ _ _ (scanHead_cand hn) hw
    simp only [List.length_singleton] at h1
    omega
  by_cases hc : tail.getLast? = some bCR
  · obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.mp hc
    have hc' : ((s ++ [bCR]).getLast? == some bCR) = true := by simp
    unfold targetLongPartialB
    simp only [hc', ↓reduceIte, List.dropLast_concat]

    rcases scanHead_ext hlf hsc0 with ⟨e, rfl⟩ | he
    · exact absurd (by simp) (words_noCR hw0)
    · have e := List.append_cancel_right he
      subst e
      exact (targetLongB_iff max _).mpr ⟨m0, t0, v0, hw0, hl0⟩
  · rcases scanHead_ext hlf hsc0 with ⟨e0, rfl⟩ | he
    · have hcrT : bCR ∉ tail := fun x => words_noCR hw0 (by simp [x])
      obtain ⟨hm0, ht0ne, hv0, ht0, hcr0, e⟩ := id hw0
      rcases cut_cases tail with ha | ⟨a, r1, rfl, ha⟩
      · exfalso
        obtain ⟨e1, rfl, _⟩ := sp_prefix ha (d := t0 ++ bSP :: v0.render) (by simpa using e)
        exact hslash (e1 ++ [bSP] ++ [bSlash] ++ [bSP] ++ v0.render) (tail ++ e1) v0 hm0 hv0
          (by simp)
      · rw [targetLongPartialB_cut max r1 ha hc]
        obtain ⟨hma, e3⟩ := words_method ha (r := r1 ++ e0) (by simpa using hw0)
        rw [hma] at hm0
        have hcr'
 : (a ++ bSP :: r1).contains bCR = false := by simpa using hcrT
        rw [(tokenB_iff a).mpr hm0, hcr']
        rcases cut_cases r1 with hb | ⟨b, vp, rfl, hb⟩
        · rw [nosp_takeWhile hb, nosp_dropWhile hb]
          have hlen : r1.length > max := by
            by_cases hr : r1 = []
            · subst hr
              exfalso
              exact hslash ([bSlash] ++ [bSP] ++ v0.render) a v0 hm0 hv0 (by simp)
            · have hn : bLF ∉ (a ++ bSP :: r1) ++ (bSP :: v0.render) := by
                have h1 : bLF ≠ bSP := by decide
                simp only [List.mem_append, List.mem_cons, not_or] at hlf ⊢
                exact ⟨hlf, h1, (version_no hv0).2.2⟩
              exact hall _ _ _ _ a r1 v0 (scanHead_cand hn)
                ⟨hm0, hr, hv0, hb, fun x => hcrT (by simp [x]), by simp⟩
          simp [hlen]
        · rw [sp_takeWhile vp hb, sp_dropWhile vp hb]
          obtain ⟨rfl, hve⟩ := sp_split hb ht0 (b := vp ++ e0) (by simpa using e3)

          have hvp : versionPrefixB vp = true := (versionPrefixB_iff vp).mpr ⟨e0, v0, hv0, hve⟩
          simp [hvp, hl0]
    · exact absurd (by rw [he]; simp) hc

theorem targetTooLong_spec (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) :
    RequestErrorAt lim ch u input conn .targetTooLong ↔
      WordsAll ch input (fun _ t => t.length > lim.maxTarget) := by
  simp only [RequestErrorAt]
  exact wordsAll_iff ch h input (fun _ t => t.length > lim.maxTarget)

/-- What `targetTooLongB` answers is right, for every limit. -/
theorem targetTooLongB_sound (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd)
    (hb : targetTooLongB lim ch input = true) :
    RequestErrorAt lim ch u input conn .targetTooLong := by
  rw [targetTooLong_spec lim ch h]
  unfold targetTooLongB at hb
  cases hh : headOf ch true input with
  | complete start fls rest =>
    rw [hh] at hb
    exact (wordsAll_complete ch input start fls rest _ hh).mpr ((targetLongB_iff _ _).mp hb)
  | inFields start lines p =>
    rw [hh] at hb
    exact (wordsAll_inFields ch input start lines p _ hh).mpr ((targetLongB_iff _ _).mp hb)
  | inStart tail =>
    rw [hh] at hb
    obtain ⟨hlf, hleft | ⟨ht, _⟩⟩ := inStart_ext ch true input tail hh
    · exact (wordsAll_inStart ch input tail _ hleft).mpr
        (targetLongPartialB_sound _ tail hlf hb)
    · rcases ht with rfl | rfl <;>
        simp [targetLongPartialB, targetLongB, parseRequestWords] at hb
  | bareLF =>
    rw [hh] at hb
    cases hb

/-- With a limit above zero, `targetTooLongB` answers every request-target that
is over the limit. -/
theorem targetTooLongB_complete (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) (hpos : 0 < lim.maxTarget)
    (he : RequestErrorAt lim ch u input conn .targetTooLong) :
    targetTooLongB lim ch input = true := by
  rw [targetTooLong_spec lim ch h] at he
  unfold targetTooLongB
  cases hh : headOf ch true input with
  | complete start fls rest =>
    exact (targetLongB_iff _ _).mpr ((wordsAll_complete ch input start fls rest _ hh).mp he)
  | inFields start lines p =>
    exact (targetLongB_iff _ _).mpr ((wordsAll_inFields ch input start lines p _ hh).mp he)
  | inStart tail =>
    obtain ⟨hlf, hleft | ⟨_, pre, hpre⟩⟩ := inStart_ext ch true input tail hh
    · exact targetLongPartialB_complete _ hpos tail hlf
        ((wordsAll_inStart ch input tail _ hleft).mp he)
    · have h1 : ([bSlash] : Bytes).length > lim.maxTarget :=
        wordsAll_fresh ch input pre _ hpre he
      simp only [List.length_singleton] at h1
      omega
  | bareLF => exact absurd he (wordsAll_bareLF ch h input _ hh)

/-- `targetTooLongB` and the spec's `targetTooLong`, for a limit above zero. -/
theorem targetTooLongB_iff_of_pos (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) (hpos : 0 < lim.maxTarget) :
    targetTooLongB lim ch input = true ↔ RequestErrorAt lim ch u input conn .targetTooLong :=
  ⟨targetTooLongB_sound lim ch h u input conn,
    targetTooLongB_complete lim ch h u input conn hpos⟩

/-- Why `targetTooLongB_iff_of_pos` asks for a limit above zero: with a limit of zero and no
octets read, the spec's `targetTooLong` holds (every request-line has a target
of at least one octet) and `targetTooLongB` is `false`. -/
theorem targetTooLong_zero (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (conn : ConnEnd) (hz : lim.maxTarget = 0) :
    RequestErrorAt lim ch u [] conn .targetTooLong ∧ targetTooLongB lim ch [] = false := by
  have hh : headOf ch true [] = .inStart [] := by
    simp [headOf, Choices.emptyLinesBefore, h.empties, dropEmptyLines, h.lf, scanHead, readLine,
      CRLF]
  refine ⟨?_, ?_⟩
  · rw [targetTooLong_spec lim ch h]
    obtain ⟨hw, hn⟩ := words_slash (m := [0x47]) ((tokenB_iff _).mp (by decide)) http11_valid
    have hst := stops_of_start (ch := ch) [bCR, bLF] (words_ne_nil hw) hn
    refine ⟨?_, ?_⟩
    · obtain ⟨_, hleft | ⟨_, pre, hpre⟩⟩ := inStart_ext ch true [] [] hh
      · exact ⟨_, _, [], [], _, _, _, by rw [hleft]; exact scanHead_bare [] hn, hw⟩
      · exact ⟨_, _, [], [], _, _, _, by rw [hpre _ hst]; exact scanHead_bare [] hn, hw⟩
    · intro ext start fls rest m t v _ hw'
      show t.length > lim.maxTarget
      rw [hz]
      cases t with
      | nil => exact absurd rfl hw'.2.1
      | cons x t => simp
  · unfold targetTooLongB
    rw [hh]
    simp [targetLongPartialB]

/-! ## What holds of every head the octets grow into -/

theorem headComplete_of (ch : Choices) (h : StrictServer ch) {s start : Bytes} {fls : List Bytes}
    {rest : Bytes} (hc : headOf ch true s = .complete start fls rest) : headComplete ch s := by
  unfold headComplete
  exact ⟨start, fls, rest, (headOf_complete_iff ch h.lf true _ _ _ _).mp hc⟩

/-- On a complete head, `Inevitably` is the property of that head. -/
theorem inevitably_complete (ch : Choices) (h : StrictServer ch) {input start : Bytes}
    {fls : List Bytes} {rest : Bytes} (hc : headOf ch true input = .complete start fls rest)
    (P : Bytes → Prop) (Q : Prop) (hP : ∀ ext, P (input ++ ext) ↔ Q) :
    Inevitably ch input P ↔ Q := by
  have hcomp : headComplete ch (input ++ []) :=
    headComplete_of ch h (start := start) (fls := fls) (rest := rest)
      (by rw [List.append_nil]; exact hc)
  unfold Inevitably
  exact ⟨fun ⟨_, hall⟩ => (hP []).mp (hall [] hcomp),
    fun hq => ⟨⟨[], hcomp⟩, fun ext _ => (hP ext).mpr hq⟩⟩

/-- One head the octets grow into without the property: it is not inevitable. -/
theorem not_inevitably (ch : Choices) (h : StrictServer ch) {input ext start : Bytes}
    {fls : List Bytes} {rest : Bytes}
    (hc : headOf ch true (input ++ ext) = .complete start fls rest) (P : Bytes → Prop)
    (hn : ¬ P (input ++ ext)) : ¬ Inevitably ch input P := by
  unfold Inevitably
  rintro ⟨_, hall⟩
  exact hn (hall ext (headComplete_of ch h hc))

/-- After an LF with no CR before it the octets grow into no head. -/
theorem not_inevitably_bareLF (ch : Choices) (h : StrictServer ch) (input : Bytes)
    (P : Bytes → Prop) (hh : headOf ch true input = .bareLF) : ¬ Inevitably ch input P := by
  unfold Inevitably headComplete
  rintro ⟨hex, _⟩
  exact (headOf_completable_iff ch h.lf true input).mp hex hh

/-- A first word over the method limit, on an unfinished request-line with no
longer target: the method is too long in every request-line the octets can
still become, and when no mandatory error applies there is such a request-line. -/
theorem methodLongPartialB_ok (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input tail : Bytes) (conn : ConnEnd)
    (hs : headOf ch true input = .inStart tail)
    (hm : methodLongPartialB lim.maxMethod tail = true)
    (hno : ¬ ∃ e, RequestErrorAt lim ch u input conn e ∧ ErrorOptional e = false) :
    RequestErrorAt lim ch u input conn .methodTooLong := by
  simp only [RequestErrorAt]
  refine (wordsAll_iff ch h input (fun m _ => m.length > lim.maxMethod)).mpr ⟨?_, ?_⟩
  · apply Classical.byContradiction
    intro hne
    apply hno
    refine ⟨.badRequestLine, ?_, rfl⟩
    simp only [RequestErrorAt]
    unfold Inevitably
    refine ⟨⟨_, headComplete_of ch h (inStart_complete ch true input tail hs)⟩, ?_⟩
    intro ext hcx
    unfold headComplete at hcx
    obtain ⟨start, fls, rest, hsp⟩ := hcx
    unfold badRequestLineIn
    refine ⟨start, fls, rest, hsp, ?_⟩
    rintro ⟨rl, hrl⟩
    exact hne ⟨ext, start, fls, rest, _, _, _,
      (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsp,
      (recvWords_iff ch h _ _ _ _).mp (recvRequestLine_words ch start rl hrl h.lenient)⟩
  · intro ext start fls rest m t v hc hw
    show m.length > lim.maxMethod
    unfold methodLongPartialB at hm
    simp only [decide_eq_true_eq] at hm
    have hmtok : token m := hw.1
    obtain ⟨hlf, hleft | ⟨ht, _⟩⟩ := inStart_ext ch true input tail hs
    · rw [hleft] at hc
      rcases scanHead_ext hlf hc with ⟨e', rfl⟩ | he
      · rcases cut_cases tail with ha | ⟨a, r, rfl, ha⟩
        · rw [nosp_takeWhile ha] at hm
          obtain ⟨e1, rfl, _⟩ := sp_prefix ha (d := t ++ bSP :: v.render)
            (by simpa using hw.2.2.2.2.2)
          simp only [List.length_append]
          omega
        · rw [sp_takeWhile r ha] at hm
          obtain ⟨rfl, _⟩ := words_method ha (r := r ++ e') (by simpa using hw)
          exact hm
      · have e := hw.2.2.2.2.2
        have e2 : tail = m ++ bSP :: (t ++ [bSP] ++ v.render ++ [bCR]) := by
          rw [he, e]
          simp
        rw [e2, sp_takeWhile _ (token_no tchar_not_sp hmtok)] at hm
        exact hm
    · have hle : ∀ l : Bytes, (l.takeWhile (· != bSP)).length ≤ l.length := by
        intro l
        induction l with
        | nil => simp
        | cons x l ih =>
          simp only [List.takeWhile_cons]
          split <;> simp <;> omega
      have h1 := hle tail
      have h2 : tail.length ≤ 1 := by rcases ht with rfl | rfl <;> simp
      have h3 : 0 < m.length := by
        cases m with
        | nil => exact absurd rfl (token_all hmtok).1
        | cons x m => simp
      omega

theorem startLineOverB_shape {tail : Bytes} (ho : startLineOverB tail = true) :
    ∃ a b vp, tail = a ++ bSP :: (b ++ bSP :: vp) ∧ a.all (· != bSP) = true ∧
      b.all (· != bSP) = true ∧
      8 < (if vp.getLast? == some bCR then vp.length - 1 else vp.length) := by
  unfold startLineOverB at ho
  rcases cut_cases tail with ha | ⟨a, r1, rfl, ha⟩
  · rw [nosp_dropWhile ha] at ho
    exact absurd ho (by simp)
  · rw [sp_dropWhile r1 ha] at ho
    simp only at ho
    rcases cut_cases r1 with hb | ⟨b, vp, rfl, hb⟩

    · rw [nosp_dropWhile hb] at ho
      exact absurd ho (by simp)
    · rw [sp_dropWhile vp hb] at ho
      exact ⟨a, b, vp, rfl, ha, hb, by simpa using ho⟩

/-- More than a version after the second SP: every head the octets can still
become has an invalid request-line. -/
theorem startLineOverB_ok (ch : Choices) (h : StrictServer ch) (input tail : Bytes)
    (hs : headOf ch true input = .inStart tail) (ho : startLineOverB tail = true) :
    Inevitably ch input (badRequestLineIn ch) := by
  obtain ⟨a, b, vp, rfl, ha, hb, hlen⟩ := startLineOverB_shape ho
  unfold Inevitably
  refine ⟨⟨_, headComplete_of ch h (inStart_complete ch true input _ hs)⟩, ?_⟩
  intro ext hcx
  unfold headComplete at hcx
  obtain ⟨start, fls, rest, hsp⟩ := hcx
  unfold badRequestLineIn
  refine ⟨start, fls, rest, hsp, ?_⟩
  rintro ⟨rl, hrl⟩
  have hw := (recvWords_iff ch h _ _ _ _).mp (recvRequestLine_words ch start rl hrl h.lenient)
  have hc := (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsp
  have h8 := version_length (v := rl.version)
  obtain ⟨hlf, hleft | ⟨ht, _⟩⟩ := inStart_ext ch true input _ hs
  · rw [hleft] at hc
    rcases scanHead_ext hlf hc with ⟨e, rfl⟩ | he
    · have hw' : Words (a ++ bSP :: (b ++ bSP :: (vp ++ e))) rl.method rl.target.render
          rl.version := by simpa using hw
      have h3 := (words_cut ha hb hw').2.2
      rw [h3] at h8
      simp only [List.length_append] at h8
      by_cases hcr : vp.getLast? = some bCR
      · obtain ⟨q, rfl⟩ := List.getLast?_eq_some_iff.mp hcr
        exact words_noCR hw' (by simp)
      · have hcr' : (vp.getLast? == some bCR) = false := by simpa using hcr
        rw [hcr'] at hlen
        simp only [Bool.false_eq_true, ↓reduceIte] at hlen
        omega
    · have e := hw.2.2.2.2.2
      have e2 : a ++ bSP :: (b ++ bSP :: vp) =
          rl.method ++ bSP :: (rl.target.render ++ bSP :: (rl.version.render ++ [bCR])) := by
        rw [he, e]
        simp
      obtain ⟨_, e3⟩ := sp_split ha (token_no tchar_not_sp hw.1) e2
      obtain ⟨_, e4⟩ := sp_split hb hw.2.2.2.1 e3
      have hcr : ((rl.version.render ++ [bCR]).getLast? == some bCR) = true := by simp
      rw [e4, hcr] at hlen
      simp only [↓reduceIte, List.length_append, List.length_singleton] at hlen
      omega
  · have hl : (a ++ bSP :: (b ++ bSP :: vp)).length ≤ 1 := by
      rcases ht with ht | ht <;> rw [ht] <;> simp
    simp only [List.length_append, List.length_cons] at hl
    omega

theorem secondWordLongB_shape {max : Nat} {tail : Bytes} (ho : secondWordLongB max tail = true) :
    ∃ a r1, tail = a ++ bSP :: r1 ∧ a.all (· != bSP) = true ∧
      max < (r1.takeWhile (· != bSP)).length := by
  unfold secondWordLongB at ho
  rcases cut_cases tail with ha | ⟨a, r1, rfl, ha⟩
  · rw [nosp_dropWhile ha] at ho
    exact absurd ho (by simp)
  · rw [sp_dropWhile r1 ha] at ho
    exact ⟨a, r1, rfl, ha, by simpa using ho⟩

/-- A second word over the target limit, on an unfinished request-line whose
target is not too long: every head the octets can still become has an invalid
request-line. -/
theorem secondWordLongB_ok (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (input tail : Bytes) (hs : headOf ch true input = .inStart tail)
    (ht : targetTooLongB lim ch input = false)
    (ho : secondWordLongB lim.maxTarget tail = true) :
    Inevitably ch input (badRequestLineIn ch) := by
  have ht' : targetLongPartialB lim.maxTarget tail = false := by
    unfold targetTooLongB at ht
    rw [hs] at ht
    exact ht
  obtain ⟨a, r1, rfl, ha, hlen⟩ := secondWordLongB_shape ho
  unfold Inevitably
  refine ⟨⟨_, headComplete_of ch h (inStart_complete ch true input _ hs)⟩, ?_⟩
  intro ext hcx
  unfold headComplete at hcx
  obtain ⟨start, fls, rest, hsp⟩ := hcx
  unfold badRequestLineIn
  refine ⟨start, fls, rest, hsp, ?_⟩
  rintro ⟨rl, hrl⟩
  have hw := (recvWords_iff ch h _ _ _ _).mp (recvRequestLine_words ch start rl hrl h.lenient)
  have hc := (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsp
  obtain ⟨hlf, hleft | ⟨ht2, _⟩⟩ := inStart_ext ch true input _ hs
  · rw [hleft] at hc
    rcases scanHead_ext hlf hc with ⟨e, rfl⟩ | he
    · -- the line goes on after these octets: they hold no CR, so the target check saw them
      have hw' : Words (a ++ bSP :: (r1 ++ e)) rl.method rl.target.render rl.version := by
        simpa using hw
      have hnocr : bCR ∉ a ++ bSP :: r1 := fun hm => words_noCR hw (by
        simp only [List.mem_append] at hm ⊢
        exact Or.inl hm)
      have hlast : (a ++ bSP :: r1).getLast? ≠ some bCR := fun hl => by
        obtain ⟨q, hq⟩ := List.getLast?_eq_some_iff.mp hl
        exact hnocr (by rw [hq]; simp)
      obtain ⟨hm, hr⟩ := words_method ha hw'
      have htok : tokenB a = true := (tokenB_iff a).mpr (hm ▸ hw.1)
      have hcont : (a ++ bSP :: r1).contains bCR = false := by simpa using hnocr
      have hd : decide ((r1.takeWhile (· != bSP)).length > lim.maxTarget) = true :=
        decide_eq_true hlen
      rw [targetLongPartialB_cut _ r1 ha hlast, htok, hcont, hd] at ht'
      rcases cut_cases r1 with hb | ⟨b, vp, rfl, hb⟩
      · simp [nosp_dropWhile hb] at ht'
      · have hr' : b ++ bSP :: (vp ++ e) = rl.target.render ++ bSP :: rl.version.render := by
          simpa using hr
        obtain ⟨_, hv⟩ := sp_split hb hw.2.2.2.1 hr'
        have hvp : versionPrefixB vp = true :=
          (versionPrefixB_iff vp).mpr ⟨e, rl.version, hw.2.2.1, hv⟩
        simp [sp_dropWhile vp hb, hvp] at ht'
    · -- the line ends at these octets' last CR: it is judged as finished
      have hl : ((start ++ [bCR]).getLast? == some bCR) = true := by simp
      rw [he] at ht'
      unfold targetLongPartialB at ht'
      rw [hl] at ht'
      simp only [↓reduceIte, List.dropLast_concat] at ht'
      have hshort : ¬ rl.target.render.length > lim.maxTarget := fun hgt => by
        rw [(targetLongB_iff _ _).mpr ⟨_, _, _, hw, hgt⟩] at ht'
        cases ht'
      have e2 : a ++ bSP :: r1 =
          rl.method ++ bSP :: (rl.target.render ++ bSP :: (rl.version.render ++ [bCR])) := by
        rw [he, hw.2.2.2.2.2]
        simp
      obtain ⟨_, e3⟩ := sp_split ha (token_no tchar_not_sp hw.1) e2
      rw [e3, sp_takeWhile _ hw.2.2.2.1] at hlen
      exact hshort hlen
  · have hsp' : bSP ∈ a ++ bSP :: r1 := by simp
    rcases ht2 with ht2 | ht2 <;> rw [ht2] at hsp' <;> exact absurd hsp' (by decide)

/-- RFC 9112 5.1: whitespace before a colon, certain on the octets read: the
start-line is in and not empty, and a finished field line has it. An unfinished
line settles nothing: a bare CR can still make it no field line at all. -/
def wsBeforeColonB (ch : Choices) (input : Bytes) : Bool :=
  match headOf ch true input with
  | .complete start lines _ => !start.isEmpty && lines.any wsColonLine
  | .inFields start lines _ => !start.isEmpty && lines.any wsColonLine
  | _ => false

theorem hasWs_iff (ch : Choices) (h : StrictServer ch) {s start : Bytes} {fls : List Bytes}
    {rest : Bytes} (hc : headOf ch true s = .complete start fls rest) :
    hasWsBeforeColon ch s ↔ (start ≠ [] ∧ ∃ raw ∈ fls, wsColonLine raw = true) := by
  unfold hasWsBeforeColon
  constructor
  · rintro ⟨start', fls', rest', ⟨hsa, hne⟩, raw, hraw, hx⟩
    have hc' := (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsa
    rw [hc] at hc'
    cases hc'
    exact ⟨hne, raw, hraw, (wsColonLine_iff ch h.cr raw).mpr hx⟩
  · rintro ⟨hne, raw, hraw, hx⟩
    exact ⟨start, fls, rest, And.intro ((headOf_complete_iff ch h.lf true _ _ _ _).mp hc) hne,
      raw, hraw, (wsColonLine_iff ch h.cr raw).mp hx⟩

theorem wsBool (start : Bytes) (lines : List Bytes) :
    (!start.isEmpty && lines.any wsColonLine) = true ↔
      (start ≠ [] ∧ ∃ raw ∈ lines, wsColonLine raw = true) := by
  simp

theorem wsBeforeColonB_iff (lim : Limits) (ch : Choices) (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) :
    wsBeforeColonB ch input = true ↔ RequestErrorAt lim ch u input conn .wsBeforeColon := by
  simp only [RequestErrorAt]
  unfold wsBeforeColonB
  cases hh : headOf ch true input with
  | complete start fls rest =>
    rw [inevitably_complete ch h hh (hasWsBeforeColon ch) _
      (fun ext => hasWs_iff ch h (headOf_complete_append ch true input ext start fls rest hh))]
    exact wsBool start fls
  | inFields start lines p =>
    have hcomp := inFields_complete ch true input start lines p hh
    show (!start.isEmpty && lines.any wsColonLine) = true ↔ _
    rw [wsBool]
    constructor
    · rintro ⟨hne, raw, hraw, hx⟩
      unfold Inevitably
      refine ⟨⟨_, headComplete_of ch h hcomp⟩, ?_⟩
      intro ext hcx
      unfold headComplete at hcx
      obtain ⟨start', fls', rest', hsa⟩ := hcx
      have hc' := (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsa
      obtain ⟨e1, more, e2⟩ := inFields_ext ch true input start lines p hh ext start' fls' rest' hc'
      subst e1 e2
      exact (hasWs_iff ch h hc').mpr ⟨hne, raw, List.mem_append_left _ hraw, hx⟩
    · intro hi
      apply Classical.byContradiction
      intro hn
      refine not_inevitably ch h hcomp _ ?_ hi
      rw [hasWs_iff ch h hcomp]
      rintro ⟨hne, raw, hraw, hx⟩
      rcases List.mem_append.mp hraw with hr | hr
      · exact hn ⟨hne, raw, hr, hx⟩
      · simp only [List.mem_singleton] at hr
        subst hr
        rw [wsColonLine_cr (by simp)] at hx
        cases hx
  | inStart tail =>
    have hcomp := inStart_complete ch true input tail hh
    show false = true ↔ _
    refine ⟨fun x => (by cases x), fun hi => ?_⟩
    exfalso
    refine not_inevitably ch h hcomp _ ?_ hi
    rw [hasWs_iff ch h hcomp]
    rintro ⟨_, raw, hraw, _⟩
    cases hraw
  | bareLF =>
    show false = true ↔ _
    exact ⟨fun x => (by cases x), fun hi => absurd hi (not_inevitably_bareLF ch h input _ hh)⟩

/-- RFC 9112 5.2: an obs-fold in the header section, certain on the octets read.
That takes the whole section: until its end a bare CR can still come, and then
the lines are not field lines with an obs-fold but octets that match no grammar. -/
def headObsFoldB (ch : Choices) (input : Bytes) : Bool :=
  match headOf ch true input with
  | .complete start lines _ => !start.isEmpty && hasFoldB lines
  | _ => false

theorem hasFold_iff (ch : Choices) (h : StrictServer ch) {s start : Bytes} {fls : List Bytes}
    {rest : Bytes} (hc : headOf ch true s = .complete start fls rest) :
    hasObsFold ch s ↔ (start ≠ [] ∧ hasFoldB fls = true) := by
  unfold hasObsFold
  rw [hasFoldB_iff ch h.cr]
  constructor
  · rintro ⟨start', fls', rest', norms, ⟨hsa, hne⟩, hn, hx⟩
    have hc' := (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsa
    rw [hc] at hc'
    cases hc'
    exact ⟨hne, norms, hn, hx⟩
  · rintro ⟨hne, norms, hn, hx⟩
    exact ⟨start, fls, rest, norms,
      And.intro ((headOf_complete_iff ch h.lf true _ _ _ _).mp hc) hne, hn, hx⟩

theorem headObsFoldB_iff (ch : Choices) (h : StrictServer ch) (input : Bytes) :
    headObsFoldB ch input = true ↔ Inevitably ch input (hasObsFold ch) := by
  unfold headObsFoldB
  cases hh : headOf ch true input with
  | complete start fls rest =>
    rw [inevitably_complete ch h hh (hasObsFold ch) _
      (fun ext => hasFold_iff ch h (headOf_complete_append ch true input ext start fls rest hh))]
    show (!start.isEmpty && hasFoldB fls) = true ↔ _
    simp
  | inFields start lines p =>
    have hcomp := inFields_complete ch true input start lines p hh
    show false = true ↔ _
    refine ⟨fun x => (by cases x), fun hi => ?_⟩
    exfalso
    refine not_inevitably ch h hcomp _ ?_ hi
    rw [hasFold_iff ch h hcomp]
    rintro ⟨_, hf⟩
    simp [hasFoldB] at hf
  | inStart tail =>
    have hcomp := inStart_complete ch true input tail hh
    show false = true ↔ _
    refine ⟨fun x => (by cases x), fun hi => ?_⟩
    exfalso
    refine not_inevitably ch h hcomp _ ?_ hi
    rw [hasFold_iff ch h hcomp]
    rintro ⟨_, hf⟩
    simp [hasFoldB, hasFoldGo] at hf
  | bareLF =>
    show false = true ↔ _
    exact ⟨fun x => (by cases x), fun hi => absurd hi (not_inevitably_bareLF ch h input _ hh)⟩

/-! ## The complete head, judged as one slice -/

/-- A head that decodes: the request-line and the fields. -/
def decodeHead (start : Bytes) (fls : List Bytes) : Option (RequestLine × List Field) :=
  match parseRequestLine start with
  | some rl => (parseFieldsStrict fls).map (fun fs => (rl, fs))
  | none => none

theorem decodeHead_some (start : Bytes) (fls : List Bytes) (rl : RequestLine) (fs : List Field) :
    decodeHead start fls = some (rl, fs) ↔
      parseRequestLine start = some rl ∧ parseFieldsStrict fls = some fs := by
  unfold decodeHead
  cases hp : parseRequestLine start with
  | none => simp
  | some rl' =>
    cases hq : parseFieldsStrict fls with
    | none => simp
    | some fs' => simp

/-- For a strict server, the spec's `headDecodes` is: the head is complete and
`decodeHead` reads it. -/
theorem headDecodes_iff (ch : Choices) (h : StrictServer ch) (input : Bytes) (rl : RequestLine)
    (fs : List Field) (ah : Bytes) :
    headDecodes ch input rl fs ah ↔
      ∃ start fls, headOf ch true input = .complete start fls ah ∧
        decodeHead start fls = some (rl, fs) := by
  have hf : ch.foldAllowed = false := by simp [Choices.foldAllowed, h.fold]
  unfold headDecodes RecvRequestHead
  rw [hf]
  constructor
  · rintro ⟨start, fls, ⟨hsa, _⟩, hrl, hfs⟩
    exact ⟨start, fls, (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsa,
      (decodeHead_some _ _ _ _).mpr ⟨(recvRequestLine_iff ch h.cr h.lenient start rl).mp hrl,
        (recvFieldSection_strict_iff ch h.toStrictLines true fls fs).mp hfs⟩⟩
  · rintro ⟨start, fls, hc, hd⟩
    obtain ⟨hp, hq⟩ := (decodeHead_some _ _ _ _).mp hd
    have hrl := (recvRequestLine_iff ch h.cr h.lenient start rl).mpr hp
    have hne := words_ne_nil
      ((recvWords_iff ch h _ _ _ _).mp (recvRequestLine_words ch start rl hrl h.lenient))
    exact ⟨start, fls, And.intro ((headOf_complete_iff ch h.lf true _ _ _ _).mp hc) hne, hrl,
      (recvFieldSection_strict_iff ch h.toStrictLines true fls fs).mpr hq⟩

/-- A head that decodes also frames, with the same request-line and fields, and
frames no other way (`headFrames` in the spec). -/
theorem headFrames_iff_of_decodes (ch : Choices) (h : StrictServer ch) (input : Bytes)
    (rl : RequestLine) (fs : List Field) (ah : Bytes) (hd : headDecodes ch input rl fs ah)
    (rl' : RequestLine) (fs' : List Field) (ah' : Bytes) :
    headFrames ch input rl' fs' ah' ↔ rl' = rl ∧ fs' = fs ∧ ah' = ah := by
  obtain ⟨start, fls, hc, hdec⟩ := (headDecodes_iff ch h input rl fs ah).mp hd
  obtain ⟨hpl, hpf⟩ := (decodeHead_some _ _ _ _).mp hdec
  obtain ⟨hplain, hpls⟩ := (parseFieldsStrict_lines fls fs).mp hpf
  have hE : Each2 (RecvFieldLine ch) fls fs :=
    (each2_recvFieldLine ch h.toStrictLines fls fs).mpr hpls
  have hrl := (recvRequestLine_iff ch h.cr h.lenient start rl).mpr hpl
  have hne := words_ne_nil
    ((recvWords_iff ch h _ _ _ _).mp (recvRequestLine_words ch start rl hrl h.lenient))
  unfold headFrames
  constructor
  · rintro ⟨start', fls', norms, kept, logical, ⟨hsa, _⟩, hrl', hn, hk, hu, hfr⟩
    have hc' := (headOf_complete_iff ch h.lf true _ _ _ _).mpr hsa
    rw [hc] at hc'
    cases hc'
    have e := (recvRequestLine_iff ch h.cr h.lenient start rl').mp hrl'
    rw [hpl] at e
    cases e
    obtain ⟨e1, _⟩ := (HeadFacts.each2_normCR_reject h.cr).mp hn
    subst e1
    obtain ⟨e2, _⟩ := (dropLeadingWs_reject h.ws _ _).mp hk
    subst e2
    have e3 := unfold_plain hu (fun l hl => (hplain l hl).2)
    subst e3
    exact ⟨rfl, each2_framing_unique ch h.nul h.ctl hE hfr, rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩
    exact ⟨start, fls, fls, fls, fls,
      And.intro ((headOf_complete_iff ch h.lf true _ _ _ _).mp hc) hne, hrl,
      (HeadFacts.each2_normCR_reject h.cr).mpr
        ⟨rfl, fun l hl => by simpa using (hplain l hl).1⟩,
      (dropLeadingWs_reject h.ws _ _).mpr
        ⟨rfl, fun r hr => (hplain r (List.mem_of_head? hr)).2⟩,
      unfold_mono ((unfold_false_iff fls fls).mpr ⟨rfl, fun l hl => (hplain l hl).2⟩),
      each2_imp (fun _ _ x => Or.inl x) hE⟩


/-- The framing errors with an exact status: 400 (RFC 9112 6.3 items 4 and 5). -/
def framingExact : FramingError → Bool
  | .teNotChunkedFinal | .invalidContentLength | .repeatedClRejected | .invalidTransferEncoding => true
  | _ => false

/-- http or https absolute-form with userinfo (RFC 9110 4.2.4). -/
def targetUserinfoB : Target → Bool
  | .absolute u =>
    u.isHttpOrHttps &&
      match u.authority with
      | some a => a.userinfo.isSome
      | none => false
  | _ => false

/-- The first error of a complete head, in the order of the table of choices,
or the decoded request-line, fields and body kind. `tooLarge`: the header
section is over the server's limits. -/
def judgeHead (cfg : DecoderConfig) (tooLarge : Bool) (start : Bytes) (fls : List Bytes) :
    Except RequestError (RequestLine × List Field × BodyKind) :=
  let ch := cfg.choices
  let lim := cfg.limits
  -- errors with an exact status
  if targetLongB lim.maxTarget start then .error .targetTooLong
  else if !start.isEmpty && fls.any wsColonLine then .error .wsBeforeColon
  else if !start.isEmpty && hasFoldB fls then .error .obsFold
  else
    match decodeHead start fls with
    | none =>
      if tooLarge then .error .headerTooLarge
      else if (parseRequestLine start).isNone then .error .badRequestLine
      else .error .malformed
    | some (rl, fs) =>
      let fr := framingF ch ⟨true, [], 0, fs⟩
      if !hostOkB rl.version fs then .error .host
      else if (match fr with | .error e => framingExact e | .ok _ => false) then
        (match fr with | .error e => .error (.framing e) | .ok _ => .error .malformed)
      -- the size limits
      else if tooLarge then .error .headerTooLarge
      else
        match fr with
        -- the other mandatory errors
        | .error e => .error (.framing e)
        | .ok kind =>
          if (match rl.target with | .authority _ p => !connectPortValidB p | _ => false) then
            .error .connectPort
          else if (match rl.target with | .absolute u => !httpHostOkB u | _ => false) then
            .error .httpEmptyHost
          -- errors a server may answer, and this one does (RFC 9110 15.6.6, 4.2.4,
          -- 15.5.14; RFC 9112 3, 6.1, 7.1, 7.2)
          else if rl.version.major != 1 then .error .versionNotSupported
          else if decide (rl.method.length > lim.maxMethod) then .error .methodTooLong
          else if targetUserinfoB rl.target then .error .userinfo
          else if chunkedHasParamsB fs then .error .chunkedParams
          else if compressionHasParamsB fs then .error .compressionParams
          else if (codingsOf kind).any (fun tc => !cfg.understood tc) then .error .unknownCoding
          else if (match kind with | .length n => decide (n > ch.maxContent) | _ => false) then
            .error .contentTooLarge
          else .ok (rl, fs, kind)

/-! ## Delivery -/

/-- The request head as delivered (`Delivers` in the spec; the simplest delivery
it allows): the fields as received, each line kept, in order. For an
absolute-form target the received Host lines are dropped: the host information
is the target's (RFC 9112 3.2.2), carried in `hostInfo`. -/
def deliverRequest (rl : RequestLine) (fs : List Field) (kind : BodyKind) : Request :=
  let headers :=
    match rl.target with
    | .absolute _ => fs.filter (fun f => !ciEq f.name (str "Host"))
    | _ => fs
  ⟨rl.method, rl.target, rl.version, headers, [], codingsOf kind, [], hostInfoOf rl.target fs⟩

/-- At most one content event: all the content in, if any. -/
def contentEvents (c : Bytes) : List Event := if c.isEmpty then [] else [.content c]

/-- The server's limits on a body. -/
def bodyLimits (cfg : DecoderConfig) : BodyLimits :=
  ⟨cfg.choices.maxContent, cfg.limits.maxTrailer, cfg.limits.maxFieldLine⟩

/-- The body of a request after its head event, by kind (RFC 9112 6.3). -/
def requestBody (cfg : DecoderConfig) (head : Event) (kind : BodyKind) (ah : Bytes) : Report :=
  match kind with
  | .length n =>
    if n == 0 then ⟨[head], some (.next ah)⟩
    else if n ≤ ah.length then
      ⟨[head, .content (ah.take n), .endBody []], some (.next (ah.drop n))⟩
    else ⟨head :: contentEvents ah, none⟩
  | .chunked _ =>
    match chunkedRun true (bodyLimits cfg) ah with
    | .done c ts rest => ⟨head :: contentEvents c ++ [.endBody ts], some (.next rest)⟩
    | .more c => ⟨head :: contentEvents c, none⟩
    | .broken c e => ⟨head :: contentEvents c ++ [.brokenBody e], some .close⟩
  | _ => ⟨[head], some (.next ah)⟩

/-! ## The report on octets read with the connection open -/

/-- The report on `p`, read from the first octet of a request, connection open. -/
def requestOpen (cfg : DecoderConfig) (p : Bytes) : Report :=
  let ch := cfg.choices
  let tooLarge := headerTooLargeB cfg.limits ch p
  let rejected (e : RequestError) : Report := ⟨[.rejectedHead e (methodRead ch p)], some .close⟩
  match headOf ch true p with
  | .complete start fls ah =>
    match judgeHead cfg tooLarge start fls with
    | .error e => rejected e
    | .ok (rl, fs, kind) =>
      requestBody cfg (.requestHead (deliverRequest rl fs kind) kind) kind ah
  | unfinished =>
    if targetTooLongB cfg.limits ch p then rejected .targetTooLong
    else if tooLarge then
      if wsBeforeColonB ch p then rejected .wsBeforeColon else rejected .headerTooLarge
    else
      match unfinished with
      | .inStart tail =>
        if methodLongPartialB cfg.limits.maxMethod tail then rejected .methodTooLong
        else if secondWordLongB cfg.limits.maxTarget tail then rejected .badRequestLine
        else if startLineOverB tail then rejected .badRequestLine
        else ⟨[], none⟩
      -- an LF with no CR before it: no further octets make this a head (RFC 9112 2.2)
      | .bareLF => rejected .malformed
      | _ => ⟨[], none⟩

/-- The report when the stream ends after `p` and `requestOpen` was still
waiting (RFC 9112 8): the request is incomplete. An error with an exact status
that the octets already make certain is still answered with it. -/
def requestEnd (cfg : DecoderConfig) (p : Bytes) : Report :=
  let ch := cfg.choices
  let open_ := requestOpen cfg p
  match open_.events with
  | [] =>
    if targetTooLongB cfg.limits ch p then ⟨[.rejectedHead .targetTooLong (methodRead ch p)], some .close⟩
    else if wsBeforeColonB ch p then ⟨[.rejectedHead .wsBeforeColon (methodRead ch p)], some .close⟩
    else ⟨[], some .close⟩
  | evs => ⟨evs, some .close⟩

/-- What follows a message that ended before `more`: the octets after it. -/
def afterAppend (more : Bytes) : After → After
  | .next r => .next (r ++ more)
  | .tunnel r => .tunnel (r ++ more)
  | .switched r => .switched (r ++ more)
  | .close => .close

end Http1Spec.Ref
