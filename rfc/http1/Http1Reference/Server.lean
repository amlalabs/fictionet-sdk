import Http1Reference.Framing
import Http1Reference.Chunked
import Http1Reference.ServerFacts
import Http1Reference.ChunkExt

/-!
# Deciding the request-line and head errors (RFC 9112 2-7; RFC 9110 5.4)

Functions that decide, on the octets of a request, the checks of
`RequestErrorAt`: a request-target or method over its limit (RFC 9112 3), a
request-line that cannot be one, whitespace before a colon (5.1), obs-fold
(5.2), each tied to the spec's predicate. `StrictServer` is the server's
choices taken the strict way RFC 9112 2.2, 3, 5.2 and RFC 9110 8.6 allow.
-/

namespace Http1Spec.Ref


open HeadFacts ServerFacts

set_option autoImplicit false

/-! ## The request-line, also unfinished -/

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

/-- The choices of a strict server. -/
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

theorem targetTooLong_spec (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) :
    RequestErrorAt lim ch u tctx input conn .targetTooLong ↔
      WordsAll ch input (fun _ t => t.length > lim.maxTarget) := by
  simp only [RequestErrorAt]
  exact wordsAll_iff ch h input (fun _ t => t.length > lim.maxTarget)

/-- What `targetTooLongB` answers is right, for every limit. -/
theorem targetTooLongB_sound (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd)
    (hb : targetTooLongB lim ch input = true) :
    RequestErrorAt lim ch u tctx input conn .targetTooLong := by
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
theorem targetTooLongB_complete (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) (hpos : 0 < lim.maxTarget)
    (he : RequestErrorAt lim ch u tctx input conn .targetTooLong) :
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
theorem targetTooLongB_iff_of_pos (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) (hpos : 0 < lim.maxTarget) :
    targetTooLongB lim ch input = true ↔ RequestErrorAt lim ch u tctx input conn .targetTooLong :=
  ⟨targetTooLongB_sound lim ch h u input conn,
    targetTooLongB_complete lim ch h u input conn hpos⟩

end Http1Spec.Ref
