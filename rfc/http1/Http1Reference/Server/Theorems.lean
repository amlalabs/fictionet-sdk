import Http1Reference.Server

namespace Http1Spec.Ref

open HeadFacts ServerFacts

set_option autoImplicit false

/-- Why `targetTooLongB_iff_of_pos` asks for a limit above zero: with a limit of zero and no
octets read, the spec's `targetTooLong` holds (every request-line has a target
of at least one octet) and `targetTooLongB` is `false`. -/
theorem targetTooLong_zero (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (conn : ConnEnd) (hz : lim.maxTarget = 0) :
    RequestErrorAt lim ch u tctx [] conn .targetTooLong ∧ targetTooLongB lim ch [] = false := by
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
theorem methodLongPartialB_ok (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (input tail : Bytes) (conn : ConnEnd)
    (hs : headOf ch true input = .inStart tail)
    (hm : methodLongPartialB lim.maxMethod tail = true)
    (hno : ¬ ∃ e, RequestErrorAt lim ch u tctx input conn e ∧ ErrorOptional e = false) :
    RequestErrorAt lim ch u tctx input conn .methodTooLong := by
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

theorem wsBeforeColonB_iff (lim : Limits) (ch : Choices) {tctx : TargetContext} (h : StrictServer ch)
    (u : TransferCoding → Bool) (input : Bytes) (conn : ConnEnd) :
    wsBeforeColonB ch input = true ↔ RequestErrorAt lim ch u tctx input conn .wsBeforeColon := by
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

/-- The target is not authority-form (a CONNECT target names a tunnel, not a
resource of this origin; RFC 9110 7.4, `MisdirectedAt`). -/
def notAuthorityB : Target → Bool
  | .authority _ _ => false
  | _ => true

/-- The connection is secured via a certificate valid for the request's origin
(RFC 9110 4.2.2, 7.4). -/
def certOkB (tctx : TargetContext) (rl : RequestLine) (fs : List Field) : Bool :=
  tctx.secured &&
    match hostInfoOf rl.target fs with
    | some a => tctx.certificateValidFor a
    | none => false

/-- RFC 9110 7.4: "Unless the connection is from a trusted gateway, an origin
server MUST reject a request if any scheme-specific requirements for the target
URI are not met. In particular, a request for an "https" resource MUST be
rejected unless it has been received over a connection that has been secured
via a certificate valid for that target URI's origin". -/
def misdirectedB (tctx : TargetContext) (rl : RequestLine) (fs : List Field) : Bool :=
  !tctx.trustedGateway && notAuthorityB rl.target &&
    ciEq (targetScheme tctx rl.target) (str "https") && !certOkB tctx rl fs

theorem notAuthorityB_iff (t : Target) : notAuthorityB t = true ↔ ∀ h p, t ≠ .authority h p := by
  cases t <;> simp [notAuthorityB]

theorem certOkB_iff (tctx : TargetContext) (rl : RequestLine) (fs : List Field) :
    certOkB tctx rl fs = true ↔
      (tctx.secured = true ∧ ∃ a, hostInfoOf rl.target fs = some a ∧
        tctx.certificateValidFor a = true) := by
  unfold certOkB
  cases hostInfoOf rl.target fs <;> simp

theorem misdirectedB_iff (tctx : TargetContext) (rl : RequestLine) (fs : List Field) :
    misdirectedB tctx rl fs = true ↔ MisdirectedAt tctx rl fs := by
  unfold misdirectedB MisdirectedAt
  rw [← notAuthorityB_iff, ← certOkB_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    exact ⟨h1, h2, h3, by rw [h4]; simp⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨⟨h1, h2⟩, h3⟩, by simpa using h4⟩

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

/-- What follows a message that ended before `more`: the octets after it. -/
def afterAppend (more : Bytes) : After → After
  | .next r => .next (r ++ more)
  | .tunnel r => .tunnel (r ++ more)
  | .switched r => .switched (r ++ more)
  | .close => .close

end Http1Spec.Ref
