import Http3EngineSpec.StepWorkWhole

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false

noncomputable section

/-!
Counted local sending inputs (RFC 9114 sections 4.1, 4.4, 4.6 and 7.2.5;
RFC 9204 sections 2.1.1, 2.1.2 and 4.5): `request`, `headers`, `data`,
`finishSending` and `promise`, and the complete response the
`finalInsteadOfContinue` alternative sends. Each counted form returns the
engine's own successor (erasure theorems `*_value`) and its work is bounded
in the input's own sizes (`*_work`): the field list's length, the section's
representations, and the local encoder state they are checked against. A
DATA payload is a byte string carrying its length, so `data` costs the same
for any payload.

The unit model is the one of `StepWork`. In addition:
* Re-decoding the local section against the local encoder table
  (`EncodesFields`, `afterSendSection`) is mirrored: one line resolution per
  representation (`decodeSectionW_value`).
* The encoder's blocked-stream limit is decided by one pass over the
  outstanding sections with a seen list (`encoding_blocked_decides`), which
  costs every comparison it makes: quadratic in the outstanding sections
  (`encodingBlockedW_work`, `distinctW_exact`, `distinctComparisons_le`).
* `EncodesFields` as a whole is decided by `encodesFieldsW`
  (`encodesFieldsW_decides`). Its `SectionFits` conjunct, the existence of an
  encoding of the section whose length is a variable-length integer, is
  charged one operation: the QPACK specification states the encoding as a
  relation and has no concrete writer to count. With a writer proven to
  produce a shortest encoding, the charge is that writer's output length.
* The shared HTTP sender (`MessageStream.send`, `sendCheck`) and the shared
  field grammar (`RequestFields`, `ResponseSendFields`, `Fields`,
  `TargetMatches`, `PushRequest`, `teSendValid`, `decimal`, `contentLength`)
  and the `HttpServices` policies count one operation per call, as for peer
  input in `StepWork`.
* `values` and `fieldSize` walk their field list once.
* Admission predicates that are hypotheses of the `request` and `promise`
  constructors (`CanRequest`, `CanPromise`) are charged their decision with
  the same rules (`requestAdmission`, `promiseAdmission`).
-/

namespace Http3Engine.Work

/-! ## Re-decoding a local section -/

/-- `List.mapM` of the counted line resolution. -/
def resolveAllW (staticTable : List FieldLine) (t : Table) (sec : Section) :
    List Rep → Option (List (FieldLine × Option Nat)) × Nat
  | [] => (some [], 1)
  | rep :: rest =>
    let found := resolveLine staticTable t sec rep
    match found.1 with
    | none => (none, found.2 + 1)
    | some line =>
      let tail := resolveAllW staticTable t sec rest
      (tail.1.map (line :: ·), found.2 + tail.2 + 1)

theorem resolveAllW_value (staticTable : List FieldLine) (t : Table) (sec : Section) (reps : List Rep) :
    (resolveAllW staticTable t sec reps).1 = reps.mapM (Http3Engine.resolveLine staticTable t sec) := by
  induction reps with
  | nil => rfl
  | cons rep rest ih =>
    simp only [resolveAllW, List.mapM_cons, ← resolveLine_value staticTable t sec rep]
    cases (resolveLine staticTable t sec rep).1 with
    | none => rfl
    | some line =>
      simp only [ih, Option.bind_some]
      cases List.mapM (Http3Engine.resolveLine staticTable t sec) rest <;> rfl

theorem resolveAllW_work (staticTable : List FieldLine) (t : Table) (sec : Section) (reps : List Rep) :
    (resolveAllW staticTable t sec reps).2 ≤ reps.length * (resolveWork staticTable t + 1) + 1 := by
  induction reps with
  | nil => simp [resolveAllW]
  | cons rep rest ih =>
    have head := resolveLine_work staticTable t sec rep
    simp only [resolveAllW, List.length_cons, Nat.add_mul, Nat.one_mul]
    split <;> simp only <;> omega

/-- The engine's `decodeSection`: resolution of every line, then one pass to
split fields from references. -/
def decodeSectionW (staticTable : List FieldLine) (t : Table) (sec : Section) :
    Option (List FieldLine × List Nat) × Nat :=
  let r := resolveAllW staticTable t sec sec.lines
  (r.1.map fun decoded => (decoded.map Prod.fst, decoded.filterMap Prod.snd), r.2 + 2 * sec.lines.length + 2)

theorem decodeSectionW_value (staticTable : List FieldLine) (t : Table) (sec : Section) :
    (decodeSectionW staticTable t sec).1 = Http3Engine.decodeSection staticTable t sec := by
  simp only [decodeSectionW, Http3Engine.decodeSection, resolveAllW_value]
  cases sec.lines.mapM (Http3Engine.resolveLine staticTable t sec) <;> rfl

/-- The work of re-decoding a section of `lines` representations against a
table: per line, one resolution (a static index or two walks of the
dynamic entries) and the split. -/
def localDecode (staticTable : List FieldLine) (t : Table) (lines : Nat) : Nat :=
  lines * (resolveWork staticTable t + 3) + 3

theorem decodeSectionW_work (staticTable : List FieldLine) (t : Table) (sec : Section) :
    (decodeSectionW staticTable t sec).2 ≤ localDecode staticTable t sec.lines.length := by
  have := resolveAllW_work staticTable t sec sec.lines
  rw [Nat.mul_add, Nat.mul_one] at this
  simp only [decodeSectionW, localDecode, Nat.mul_add]
  omega

/-- RFC 9204 sections 2.1.1 and 2.1.2: the counted `afterSendSection`. -/
def afterSendSectionW (c : Config) (s : Connection) (id : Nat) (sec : Section) : Connection × Nat :=
  let d := decodeSectionW c.staticTable s.qpack.encoding sec
  match d.1 with
  | none => (s, d.2 + 1)
  | some (_, refs) =>
    if sec.required = 0 then (s, d.2 + 2) else
      ({ s with qpack := { s.qpack with outstanding := s.qpack.outstanding ++
        [⟨id, sec.required, refs, false⟩] } }, d.2 + 3)

theorem afterSendSectionW_value (c : Config) (s : Connection) (id : Nat) (sec : Section) :
    (afterSendSectionW c s id sec).1 = afterSendSection c s id sec := by
  unfold afterSendSectionW afterSendSection
  simp only [decodeSectionW_value]
  cases Http3Engine.decodeSection c.staticTable s.qpack.encoding sec with
  | none => rfl
  | some pair => obtain ⟨_, refs⟩ := pair; simp only; split_ifs <;> rfl

/-- The work of `afterSendSectionW` depends only on the encoder table it
decodes against. -/
def afterSendWork (staticTable : List FieldLine) (t : Table) (sec : Section) : Nat :=
  (decodeSectionW staticTable t sec).2 +
    match (decodeSectionW staticTable t sec).1 with
    | none => 1
    | some _ => if sec.required = 0 then 2 else 3

theorem afterSendSectionW_work_eq (c : Config) (s : Connection) (id : Nat) (sec : Section) :
    (afterSendSectionW c s id sec).2 = afterSendWork c.staticTable s.qpack.encoding sec := by
  unfold afterSendSectionW afterSendWork
  generalize decodeSectionW c.staticTable s.qpack.encoding sec = d
  rcases d with ⟨result, work⟩
  cases result with
  | none => rfl
  | some pair => obtain ⟨_, refs⟩ := pair; simp only; split_ifs <;> rfl

theorem afterSendWork_le (staticTable : List FieldLine) (t : Table) (sec : Section) :
    afterSendWork staticTable t sec ≤ localDecode staticTable t sec.lines.length + 3 := by
  have := decodeSectionW_work staticTable t sec
  unfold afterSendWork
  split
  · omega
  · split_ifs <;> omega

theorem afterSendSectionW_work (c : Config) (s : Connection) (id : Nat) (sec : Section) :
    (afterSendSectionW c s id sec).2 ≤ localDecode c.staticTable s.qpack.encoding sec.lines.length + 3 := by
  rw [afterSendSectionW_work_eq]
  exact afterSendWork_le _ _ _

/-! ## The encoder's blocked-stream limit -/

/-- The distinct entries of a list, collected with a seen list: each entry
is looked up (`memW`, one comparison per element visited) in the distinct
entries kept so far, and kept if new. On distinct entries the `k`-th lookup
walks `k` elements, so the pass is quadratic (`distinctW_exact`). -/
def distinctW : List Nat → List Nat → List Nat × Nat
  | [], seen => (seen, 1)
  | x :: xs, seen =>
    let m := memW x seen
    let rest := distinctW xs (if m.1 then seen else x :: seen)
    (rest.1, m.2 + rest.2 + 1)

theorem distinctW_mem (xs seen : List Nat) (y : Nat) :
    y ∈ (distinctW xs seen).1 ↔ y ∈ xs ∨ y ∈ seen := by
  induction xs generalizing seen with
  | nil => simp [distinctW]
  | cons x xs ih =>
    simp only [distinctW, memW_value, decide_eq_true_eq]
    split_ifs with hit
    · rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr hit
        · exact Or.inl h
        · exact Or.inr h
    · rw [ih]
      simp only [List.mem_cons]
      constructor
      · rintro (h | rfl | h)
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr h
      · rintro ((rfl | h) | h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)

theorem distinctW_nodup (xs seen : List Nat) (distinct : seen.Nodup) : (distinctW xs seen).1.Nodup := by
  induction xs generalizing seen with
  | nil => simpa [distinctW] using distinct
  | cons x xs ih =>
    simp only [distinctW, memW_value, decide_eq_true_eq]
    split_ifs with hit
    · exact ih seen distinct
    · exact ih (x :: seen) (List.nodup_cons.mpr ⟨hit, distinct⟩)

theorem distinctW_work (xs seen : List Nat) :
    (distinctW xs seen).2 ≤ xs.length * (xs.length + seen.length + 1) + 1 := by
  induction xs generalizing seen with
  | nil => simp [distinctW]
  | cons x xs ih =>
    have lookup := memW_work x seen
    simp only [distinctW, List.length_cons]
    have kept : (if (memW x seen).1 = true then seen else x :: seen).length ≤ seen.length + 1 := by
      split <;> simp
    have tail := ih (if (memW x seen).1 = true then seen else x :: seen)
    have mono : xs.length * (xs.length + (if (memW x seen).1 = true then seen else x :: seen).length + 1) ≤
        xs.length * (xs.length + (seen.length + 1) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have grow : (xs.length + 1) * (xs.length + 1 + seen.length + 1) + 1 =
        xs.length * (xs.length + (seen.length + 1) + 1) + xs.length + seen.length + 3 := by
      ring
    omega

/-- The cost of the pass on distinct entries none of which is already
seen, exactly: twice the cost is `n * (n + 2 * seen.length + 3) + 2`. -/
theorem distinctW_exact (xs seen : List Nat) (distinct : xs.Nodup) (unseen : ∀ x ∈ xs, x ∉ seen) :
    2 * (distinctW xs seen).2 = xs.length * (xs.length + 2 * seen.length + 3) + 2 := by
  induction xs generalizing seen with
  | nil => simp [distinctW]
  | cons x xs ih =>
    rw [List.nodup_cons] at distinct
    have absent : x ∉ seen := unseen x (by simp)
    have tail := ih (x :: seen) distinct.2 (by
      intro y member same
      simp only [List.mem_cons] at same
      rcases same with rfl | old
      · exact distinct.1 member
      · exact unseen y (by simp [member]) old)
    simp only [List.length_cons] at tail
    simp only [distinctW, memW_value, decide_eq_true_eq, absent, ↓reduceIte, memW_absent x seen absent,
      List.length_cons]
    have expand : (xs.length + 1) * (xs.length + 1 + 2 * seen.length + 3) =
        xs.length * (xs.length + 2 * (seen.length + 1) + 3) + 2 * seen.length + 4 := by
      ring
    omega

/-- The comparisons the same pass performs with `List.elem`: the counted
pass charges every one of them. -/
def distinctComparisons : List Nat → List Nat → Nat
  | [], _ => 0
  | x :: xs, seen => elemComparisons x seen + distinctComparisons xs (if x ∈ seen then seen else x :: seen)

theorem distinctComparisons_le (xs seen : List Nat) : distinctComparisons xs seen ≤ (distinctW xs seen).2 := by
  induction xs generalizing seen with
  | nil => simp [distinctComparisons]
  | cons x xs ih =>
    have lookup := elemComparisons_le_memW x seen
    simp only [distinctComparisons, distinctW, memW_value, decide_eq_true_eq]
    have tail := ih (if x ∈ seen then seen else x :: seen)
    omega

/-- The streams with an uncancelled outstanding section that the peer has
not acknowledged, in order, and the counted pass that keeps them distinct. -/
def encodingBlockedW (q : QpackState) : List Nat × Nat :=
  distinctW ((q.outstanding.filter fun o => !o.cancelled && decide (q.knownReceived < o.required)).map
    Outstanding.stream) []

/-- The distinct streams with an uncancelled outstanding section that the
peer has not acknowledged (RFC 9204 section 2.1.2). -/
def encodingBlockedIds (q : QpackState) : List Nat := (encodingBlockedW q).1

theorem encodingBlocked_mem (q : QpackState) (id : Nat) :
    id ∈ encodingBlockedIds q ↔ EncodingBlocked q id := by
  unfold encodingBlockedIds encodingBlockedW EncodingBlocked
  rw [distinctW_mem]
  simp only [List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨o, ⟨member, cancelled, below⟩, rfl⟩
    exact ⟨o, member, rfl, cancelled, below⟩
  · rintro ⟨o, member, rfl, cancelled, below⟩
    exact ⟨o, ⟨member, cancelled, below⟩, rfl⟩

/-- One pass over the outstanding sections with a seen list decides the
blocked-stream limit. -/
theorem encoding_blocked_decides (maximum : Nat) (q : QpackState) :
    BlockedLimitExceeded maximum (EncodingBlocked q) ↔ maximum < (encodingBlockedIds q).length := by
  constructor
  · rintro ⟨ids, distinct, large, blocked⟩
    have subset : ∀ id ∈ ids, id ∈ encodingBlockedIds q :=
      fun id member => (encodingBlocked_mem q id).2 (blocked id member)
    have := distinct.length_le_of_subset subset
    omega
  · intro large
    exact ⟨encodingBlockedIds q, distinctW_nodup _ _ List.nodup_nil, large,
      fun id member => (encodingBlocked_mem q id).1 member⟩

/-- The pass costs at most quadratic work in the outstanding sections. -/
theorem encodingBlockedW_work (q : QpackState) :
    (encodingBlockedW q).2 ≤ q.outstanding.length * (q.outstanding.length + 1) + 1 := by
  have pass := distinctW_work ((q.outstanding.filter fun o => !o.cancelled &&
    decide (q.knownReceived < o.required)).map Outstanding.stream) []
  have short : ((q.outstanding.filter fun o => !o.cancelled &&
      decide (q.knownReceived < o.required)).map Outstanding.stream).length ≤ q.outstanding.length := by
    rw [List.length_map]
    exact List.length_filter_le _ _
  simp only [List.length_nil, Nat.add_zero] at pass
  have := Nat.mul_le_mul short (Nat.add_le_add_right short 1)
  unfold encodingBlockedW
  omega

/-! ## Deciding `EncodesFields` -/

/-- RFC 9204 sections 2.1.2 and 4.5: the counted decision of `EncodesFields`.
Prefix arithmetic, the section's encodability (one operation, see the
module comment), the re-decode, three walks of the field list (names and
values, lengths, never-index protection), the Required Insert Count over the
references, the blocked-stream pass, and the shared TE check. -/
def encodesFieldsW (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine) (sec : Section) :
    Bool × Nat := by
  classical
  let d := decodeSectionW c.staticTable s.qpack.encoding sec
  exact match d.1 with
  | none => (false, d.2 + 4)
  | some (actual, refs) =>
    let q : QpackState := { s.qpack with outstanding := s.qpack.outstanding ++
      if sec.required = 0 then [] else [⟨id, sec.required, refs, false⟩] }
    (decide (SendPrefixValid s.peerSettings.table sec) &&
      decide (SectionFits s.peerSettings.table sec 0) &&
      decide ((actual.map fun f => (f.«name», f.value)) = (fields.map fun f => (f.«name», f.value))) &&
      decide (actual.length = fields.length) &&
      decide (∀ pair ∈ actual.zip fields, pair.2.neverIndex = true → pair.1.neverIndex = true) &&
      decide (sec.required = Http3Engine.requiredCount refs) &&
      decide (¬ s.peerSettings.blocked < (encodingBlockedIds q).length) &&
      HttpSemantics.teSendValid (Http3Spec.Fields.projectFields fields),
     d.2 + 3 * fields.length + refs.length + q.outstanding.length + (encodingBlockedW q).2 + 12)

theorem encodesFieldsW_decides (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) : (encodesFieldsW c s id fields sec).1 = true ↔ EncodesFields c s id fields sec := by
  classical
  unfold encodesFieldsW EncodesFields
  simp only [decodeSectionW_value]
  cases decoded : Http3Engine.decodeSection c.staticTable s.qpack.encoding sec with
  | none => simp
  | some pair =>
    obtain ⟨actual, refs⟩ := pair
    simp only [Bool.and_eq_true, decide_eq_true_eq, ← encoding_blocked_decides]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨⟨prefix_, fits⟩, names⟩, lengths⟩, never⟩, required⟩, blocked⟩, te⟩
      exact ⟨prefix_, fits, actual, refs, rfl, names, lengths, never, required, blocked, te⟩
    · rintro ⟨prefix_, fits, actual', refs', same, names, lengths, never, required, blocked, te⟩
      simp only [Option.some.injEq, Prod.mk.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨⟨⟨⟨⟨⟨⟨prefix_, fits⟩, names⟩, lengths⟩, never⟩, required⟩, blocked⟩, te⟩

theorem mapM_option_length {α β : Type} (f : α → Option β) :
    ∀ (xs : List α) (ys : List β), xs.mapM f = some ys → ys.length = xs.length
  | [], ys, h => by simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at h; subst h; rfl
  | x :: xs, ys, h => by
    simp only [List.mapM_cons] at h
    cases hx : f x with
    | none => simp [hx] at h
    | some y =>
      cases hxs : xs.mapM f with
      | none => simp [hx, hxs] at h
      | some zs =>
        simp [hx, hxs] at h
        subst h
        simp [mapM_option_length f xs zs hxs]

/-- Decoding produces at most one reference per representation. -/
theorem decodeSection_refs_length {staticTable : List FieldLine} {t : Table} {sec : Section}
    {actual : List FieldLine} {refs : List Nat}
    (decoded : Http3Engine.decodeSection staticTable t sec = some (actual, refs)) :
    refs.length ≤ sec.lines.length := by
  unfold Http3Engine.decodeSection at decoded
  cases lines : sec.lines.mapM (Http3Engine.resolveLine staticTable t sec) with
  | none => simp [lines] at decoded
  | some resolved =>
    simp only [lines, Option.bind_some, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at decoded
    obtain ⟨_, rfl⟩ := decoded
    have same := mapM_option_length _ _ _ lines
    have := List.length_filterMap_le Prod.snd resolved
    omega

/-- The decision's work: the re-decode, three walks of the field list, a
reference walk, a filter over the outstanding sections with the new one,
and the distinct-stream pass over them, quadratic in their number
(`encodingBlockedW_work`). -/
def encodesBound (c : Config) (s : Connection) (fields : List FieldLine) (sec : Section) : Nat :=
  localDecode c.staticTable s.qpack.encoding sec.lines.length + 3 * fields.length +
    sec.lines.length + (s.qpack.outstanding.length + 1) * (s.qpack.outstanding.length + 3) + 13

theorem encodesFieldsW_work (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) : (encodesFieldsW c s id fields sec).2 ≤ encodesBound c s fields sec := by
  classical
  have decode := decodeSectionW_work c.staticTable s.qpack.encoding sec
  unfold encodesFieldsW encodesBound
  generalize hd : decodeSectionW c.staticTable s.qpack.encoding sec = d at decode
  rcases d with ⟨result, work⟩
  cases result with
  | none => simp only at decode ⊢; omega
  | some pair =>
    obtain ⟨actual, refs⟩ := pair
    have value := decodeSectionW_value c.staticTable s.qpack.encoding sec
    rw [hd] at value
    have := decodeSection_refs_length value.symm
    simp only at decode ⊢
    have llen : (s.qpack.outstanding ++ (
        if sec.required = 0 then [] else [⟨id, sec.required, refs, false⟩] : List Outstanding)).length ≤
        s.qpack.outstanding.length + 1 := by
      simp only [List.length_append]
      split <;> simp
    generalize hq : ({ s.qpack with outstanding := s.qpack.outstanding ++
      if sec.required = 0 then [] else [⟨id, sec.required, refs, false⟩] } : QpackState) = q
    have qlen : q.outstanding.length ≤ s.qpack.outstanding.length + 1 := by
      subst hq
      simp only [List.length_append]
      split <;> simp
    have blocked := encodingBlockedW_work q
    have square := Nat.mul_le_mul qlen (Nat.add_le_add_right qlen 1)
    have expand : (s.qpack.outstanding.length + 1) * (s.qpack.outstanding.length + 3) =
        (s.qpack.outstanding.length + 1) * (s.qpack.outstanding.length + 1 + 1) +
          (s.qpack.outstanding.length + 1) := by
      ring
    omega

/-! ## Request and promise -/

/-- RFC 9114 section 4.1: the counted `sendRequest`. The shared sender's
result is one call. -/
def sendRequestW (c : Config) (s : Connection) (id : Nat) (target : Target) (fields : List FieldLine)
    (sec : Section) : Connection × Nat :=
  let m : Message := { phase := .body }
  let put := putStreamW { s with availableBidi := none } id
    { kind := .request, isLocal := true, sending := m, sender := (requestSender c target fields).2,
      requestFields := fields, requestTarget := some target }
  let a := afterSendSectionW c put.1 id sec
  let e := emitW a.1 [.frame id (.headers sec)] []
  (e.1, put.2 + a.2 + e.2 + 2)

theorem sendRequestW_value (c : Config) (s : Connection) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) :
    (sendRequestW c s id target fields sec).1 = sendRequest c s id target fields sec := by
  simp only [sendRequestW, sendRequest, emitW, putStreamW, afterSendSectionW_value]

theorem sendRequestW_work (c : Config) (s : Connection) (id : Nat) (target : Target)
    (fields : List FieldLine) (sec : Section) :
    (sendRequestW c s id target fields sec).2 ≤ localDecode c.staticTable s.qpack.encoding sec.lines.length + 9 := by
  have := afterSendWork_le c.staticTable s.qpack.encoding sec
  simp only [sendRequestW, emitW, putStreamW, afterSendSectionW_work_eq, putStream, List.length_cons,
    List.length_nil]
  omega

/-- The decision of `CanRequest`: `EncodesFields` by `encodesFieldsW`;
`values fields "host"` and the peer field limit's `fieldSize` walk the field
list; `RequestFields`, `TargetMatches`, `authoritative`, `replaySafe` and the
shared sender are one call each; eight scalar conditions. -/
def requestAdmission (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine) (sec : Section) : Nat :=
  (encodesFieldsW c s id fields sec).2 + 2 * fields.length + 15

/-- RFC 9114 sections 4.6 and 7.2.5: the counted `sendPromise`. -/
def sendPromiseW (c : Config) (s : Connection) (parent push : Nat) (fields : List FieldLine)
    (sec : Section) : Connection × Nat :=
  let old := (s.pushes push).getD { firstSeen := s.now }
  let put := putPushW s push { old with fields := some fields, usable := true }
  let next := { put.1 with pushCount := s.pushCount + if s.pushes push = none then 1 else 0 }
  let a := afterSendSectionW c next parent sec
  let e := emitW a.1 [.frame parent (.pushPromise push sec)] []
  (e.1, put.2 + a.2 + e.2 + 3)

theorem sendPromiseW_value (c : Config) (s : Connection) (parent push : Nat) (fields : List FieldLine)
    (sec : Section) : (sendPromiseW c s parent push fields sec).1 = sendPromise c s parent push fields sec := by
  simp only [sendPromiseW, sendPromise, emitW, putPushW, afterSendSectionW_value]

theorem sendPromiseW_work (c : Config) (s : Connection) (parent push : Nat) (fields : List FieldLine)
    (sec : Section) :
    (sendPromiseW c s parent push fields sec).2 ≤ localDecode c.staticTable s.qpack.encoding sec.lines.length + 10 := by
  have := afterSendWork_le c.staticTable s.qpack.encoding sec
  simp only [sendPromiseW, emitW, putPushW, afterSendSectionW_work_eq, putPush, List.length_cons,
    List.length_nil]
  omega

/-- The decision of `CanPromise`: `EncodesFields` by `encodesFieldsW`; four
walks of the field list (`values` for `:authority` and `:method`, the
comparison with a reused promise's fields, `fieldSize`); `PushRequest`'s
shared grammar and policies (six calls), `SectionFits` with the Push ID
prefix (one, see the module comment) and the shared `sendCheck` (one); two
row lookups and seven scalar conditions. -/
def promiseAdmission (c : Config) (s : Connection) (parent : Nat) (fields : List FieldLine) (sec : Section) : Nat :=
  (encodesFieldsW c s parent fields sec).2 + 4 * fields.length + 20

/-! ## HEADERS, DATA and FIN on an open row -/

/-- The retained request fields of a row, which local response checks read
(`requestMethod`, `SuccessfulConnect`, `MaySendContent`). -/
def requestFieldsOf (s : Connection) (id : Nat) : Nat :=
  ((s.streams id).map fun r => r.requestFields.length).getD 0

/-- RFC 9114 sections 4.1 through 4.4: the counted `sendHeaders`. -/
def sendHeadersW (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (overrideLimit : Bool) : Option Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (none, 1)
  | some r =>
    let screen := (encodesFieldsW c s id fields sec).2 + fields.length + 6
    if s.localControl = none ∨ r.sendingOpen = false ∨ r.tunnel = true ∨
      ¬ EncodesFields c s id fields sec ∨ ¬ WithinPeerFieldLimit s fields overrideLimit then (none, screen)
    else
      match r.sending.phase with
      | .initial =>
        if ¬ SendingResponse c r ∨ r.requestFields.isEmpty then (none, screen + 3) else
        match (values fields ":status").head?.bind decimal with
        | none => (none, screen + fields.length + 5)
        | some status =>
          let checks := screen + fields.length + 3 * r.requestFields.length + 20
          if ¬ ResponseSendFields r fields status then (none, checks) else
          let final := 200 ≤ status
          let tunnel := decide (SuccessfulConnect r status)
          let shared := Http3Spec.MessageStream.send c.senderLimits
            (sendContext c r.requestFields r.requestTarget) (.response (requestMethod r) status)
            (c.http.representation r.requestFields fields) {} (.headers fields)
          if shared.1 ≠ .emitted (.headers fields) then (none, checks) else
          let m := if final then
            { r.sending with phase := .body, status := some status }
            else r.sending
          let put := putStreamW s id { r with sending := m, sender := if final then shared.2 else r.sender, tunnel := r.tunnel || tunnel }
          let a := afterSendSectionW c put.1 id sec
          let e := emitW a.1 [.frame id (.headers sec)] (if tunnel then [.tunnel id] else [])
          (some e.1, checks + put.2 + a.2 + e.2)
      | .body =>
        let checks := screen + r.requestFields.length + 8
        if ¬ Fields fields (decide (SendingResponse c r)) true then (none, checks)
        else
          let shared := advanceSender c r (.headers fields)
          if shared.1 ≠ .emitted (.headers fields) then (none, checks) else
          let put := putStreamW s id { r with sending := { r.sending with phase := .trailers }, sender := shared.2 }
          let a := afterSendSectionW c put.1 id sec
          let e := emitW a.1 [.frame id (.headers sec)] []
          (some e.1, checks + put.2 + a.2 + e.2)
      | _ => (none, screen + 1)

theorem sendHeadersW_value (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (overrideLimit : Bool) :
    (sendHeadersW c s id fields sec overrideLimit).1 = sendHeaders c s id fields sec overrideLimit := by
  classical
  unfold sendHeadersW sendHeaders
  cases found : s.streams id with
  | none => rfl
  | some r =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases screen : s.localControl = none ∨ r.sendingOpen = false ∨ r.tunnel = true ∨
        ¬ EncodesFields c s id fields sec ∨ ¬ WithinPeerFieldLimit s fields overrideLimit
    · simp only [eq_true screen, ↓reduceIte]
    · simp only [eq_false screen, ↓reduceIte]
      cases phase : r.sending.phase with
      | initial =>
        dsimp only
        by_cases response : ¬ SendingResponse c r ∨ r.requestFields.isEmpty = true
        · simp only [eq_true response, ↓reduceIte]
        · simp only [eq_false response, ↓reduceIte]
          cases parsed : (values fields ":status").head?.bind decimal with
          | none => rfl
          | some status =>
            simp only [Option.bind_some]
            split_ifs <;> simp [emitW, putStreamW, afterSendSectionW_value]
      | body =>
        dsimp only
        split_ifs <;> simp [emitW, putStreamW, afterSendSectionW_value]
      | trailers | finished | abandoned => rfl

/-- The local section's decode and its encoder-state check, against `s`. -/
def sectionBound (c : Config) (s : Connection) (fields : List FieldLine) (sec : Section) : Nat :=
  encodesBound c s fields sec + localDecode c.staticTable s.qpack.encoding sec.lines.length

theorem sendHeadersW_work (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (overrideLimit : Bool) :
    (sendHeadersW c s id fields sec overrideLimit).2 ≤
      sectionBound c s fields sec + 2 * fields.length + 3 * requestFieldsOf s id + 40 := by
  classical
  have encodes := encodesFieldsW_work c s id fields sec
  have after := afterSendWork_le c.staticTable s.qpack.encoding sec
  unfold sendHeadersW sectionBound
  cases found : s.streams id with
  | none => simp only; omega
  | some r =>
    have rows : requestFieldsOf s id = r.requestFields.length := by simp [requestFieldsOf, found]
    rw [rows]
    simp only [afterSendSectionW_work_eq, putStreamW, emitW, putStream]
    repeat' (first | split_ifs | split)
    all_goals (simp only [List.length_cons, List.length_nil, List.length_append] at *; omega)

/-- RFC 9114 sections 4.1, 4.1.2 and 7.1: the counted `sendData`. The
payload is one queued item; its length is carried. -/
def sendDataW (c : Config) (s : Connection) (id : Nat) (bytes : Bytes) : Option Connection × Nat := by
  classical
  exact if ¬ VarInt bytes.length then (none, 2) else
  match s.streams id with
  | none => (none, 3)
  | some r =>
    let checks := r.requestFields.length + 10
    if r.sendingOpen = false ∨ r.sending.phase ≠ .body ∨
      (bytes ≠ [] ∧ ¬ MaySendContent c r) ∨
      ¬ VarInt (r.sending.content + bytes.length) then (none, checks)
    else
      let m := { r.sending with content := r.sending.content + bytes.length }
      let shared := advanceSender c r (.data bytes)
      if r.tunnel = false ∧ shared.1 ≠ .emitted (.data bytes) then (none, checks + r.requestFields.length + 4) else
      let put := putStreamW s id { r with sending := m, sender := if r.tunnel then r.sender else shared.2 }
      let e := emitW put.1 [.frame id (.data bytes)] []
      (some e.1, checks + r.requestFields.length + 4 + put.2 + e.2)

theorem sendDataW_value (c : Config) (s : Connection) (id : Nat) (bytes : Bytes) :
    (sendDataW c s id bytes).1 = sendData c s id bytes := by
  classical
  unfold sendDataW sendData
  by_cases big : ¬ VarInt bytes.length
  · simp only [eq_true big, ↓reduceIte]
  · simp only [eq_false big, ↓reduceIte]
    cases found : s.streams id with
    | none => rfl
    | some r =>
      simp only [Option.bind_eq_bind, Option.bind_some]
      split_ifs <;> simp [emitW, putStreamW]

theorem sendDataW_work (c : Config) (s : Connection) (id : Nat) (bytes : Bytes) :
    (sendDataW c s id bytes).2 ≤ 2 * requestFieldsOf s id + 19 := by
  classical
  unfold sendDataW
  by_cases big : ¬ VarInt bytes.length
  · simp only [eq_true big, ↓reduceIte]; omega
  · simp only [eq_false big, ↓reduceIte]
    cases found : s.streams id with
    | none => simp only; omega
    | some r =>
      have rows : requestFieldsOf s id = r.requestFields.length := by simp [requestFieldsOf, found]
      rw [rows]
      simp only [putStreamW, emitW]
      repeat' (first | split_ifs | split)
      all_goals (simp only [List.length_cons, List.length_nil] at *; omega)

/-- RFC 9114 sections 4.1 and 4.4: the counted `finishSending`. The shared
complete-message check and the shared sender's FIN are one call each; each
reads the request method from the row's request fields. A push row's
delivery mark is one lookup and one update, mirrored on the same scrutinees. -/
def finishSendingW (c : Config) (s : Connection) (id : Nat) (tunnelDataExpected : Bool) :
    Option Connection × Nat := by
  classical
  exact match s.streams id with
  | none => (none, 1)
  | some r =>
    let checks := 2 * r.requestFields.length + 14
    if r.sendingOpen = false ∨ r.sending.phase = .initial ∨
      (r.tunnel = true ∧ tunnelDataExpected = true) ∨
      SenderComplete c r = false ∨
      (advanceSender c r .finish).1 ≠ .emitted .finish then (none, checks)
    else
      let put := putStreamW s id { r with sendingOpen := false, sender := (advanceSender c r .finish).2, sending := { r.sending with phase := .finished, complete := true } }
      let next := put.1
      let pushed := match r.kind with
        | .push push => match next.pushes push with
          | none => next
          | some p => putPush next push { p with delivered := true }
        | _ => next
      let pushedWork := match r.kind with
        | .push push => match next.pushes push with
          | none => 1
          | some _ => 3
        | _ => 0
      let e := emitW pushed [.finish id] []
      (some e.1, checks + put.2 + pushedWork + e.2)

theorem finishSendingW_value (c : Config) (s : Connection) (id : Nat) (expected : Bool) :
    (finishSendingW c s id expected).1 = finishSending c s id expected := by
  classical
  unfold finishSendingW finishSending
  cases found : s.streams id with
  | none => rfl
  | some r =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    by_cases refused : r.sendingOpen = false ∨ r.sending.phase = .initial ∨
        (r.tunnel = true ∧ expected = true) ∨ SenderComplete c r = false ∨
        (advanceSender c r .finish).1 ≠ .emitted .finish
    · simp only [eq_true refused, ↓reduceIte]
    · simp only [eq_false refused, ↓reduceIte, emitW, putStreamW]
      rfl

theorem finishSendingW_work (c : Config) (s : Connection) (id : Nat) (expected : Bool) :
    (finishSendingW c s id expected).2 ≤ 2 * requestFieldsOf s id + 22 := by
  classical
  unfold finishSendingW
  cases found : s.streams id with
  | none => simp only; omega
  | some r =>
    have rows : requestFieldsOf s id = r.requestFields.length := by simp [requestFieldsOf, found]
    rw [rows]
    simp only [putStreamW, emitW]
    repeat' (first | split_ifs | split)
    all_goals (simp only [List.length_cons, List.length_nil] at *; omega)

/-! ## The complete response of `finalInsteadOfContinue` -/

theorem afterSendSectionW_streams (c : Config) (t : Connection) (id : Nat) (sec : Section) :
    (afterSendSectionW c t id sec).1.streams = t.streams := by
  unfold afterSendSectionW
  generalize decodeSectionW c.staticTable t.qpack.encoding sec = d
  rcases d with ⟨result, work⟩
  cases result with
  | none => rfl
  | some pair => obtain ⟨_, refs⟩ := pair; simp only; split_ifs <;> rfl

theorem sendHeaders_requestFields {c : Config} {s next : Connection} {id : Nat} {fields : List FieldLine}
    {sec : Section} {overrideLimit : Bool} (sent : sendHeaders c s id fields sec overrideLimit = some next) :
    requestFieldsOf next id = requestFieldsOf s id := by
  classical
  rw [← sendHeadersW_value] at sent
  unfold sendHeadersW at sent
  cases found : s.streams id with
  | none => simp [found] at sent
  | some r =>
    simp only [found] at sent
    repeat' (first | split_ifs at sent | split at sent)
    all_goals first
      | (simp only [Option.some.injEq] at sent
         subst sent
         simp [requestFieldsOf, emitW, emit, afterSendSectionW_streams, putStreamW, putStream, found])
      | cases sent

theorem sendData_requestFields {c : Config} {s next : Connection} {id : Nat} {bytes : Bytes}
    (sent : sendData c s id bytes = some next) : requestFieldsOf next id = requestFieldsOf s id := by
  classical
  rw [← sendDataW_value] at sent
  unfold sendDataW at sent
  by_cases big : ¬ VarInt bytes.length
  · simp [eq_true big] at sent
  · simp only [eq_false big, ↓reduceIte] at sent
    cases found : s.streams id with
    | none => simp [found] at sent
    | some r =>
      simp only [found] at sent
      repeat' (first | split_ifs at sent | split at sent)
      all_goals
        simp only [Option.some.injEq] at sent
        subst sent
        simp [requestFieldsOf, emitW, emit, putStreamW, putStream, found]


/-- RFC 9114 sections 4.1 and 4.1.2: the counted `completeResponse`. -/
def completeResponseW (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (body : Bytes) : Option Connection × Nat :=
  let h := sendHeadersW c s id fields sec true
  match h.1 with
  | none => (none, h.2 + 1)
  | some headers =>
    match headers.streams id with
    | none => (none, h.2 + 2)
    | some r =>
      if r.sending.phase ≠ .body then (none, h.2 + 3) else
      let d : Option Connection × Nat := if body.isEmpty then (some headers, 1) else sendDataW c headers id body
      match d.1 with
      | none => (none, h.2 + d.2 + 3)
      | some sent => let f := finishSendingW c sent id false; (f.1, h.2 + d.2 + f.2 + 3)

theorem completeResponseW_value (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (body : Bytes) :
    (completeResponseW c s id fields sec body).1 = completeResponse c s id fields sec body := by
  unfold completeResponseW completeResponse
  dsimp only
  rw [sendHeadersW_value]
  cases sendHeaders c s id fields sec true with
  | none => rfl
  | some headers =>
    simp only [Option.bind_eq_bind, Option.bind_some]
    cases headers.streams id with
    | none => rfl
    | some r =>
      simp only [Option.bind_some]
      by_cases phase : r.sending.phase ≠ .body
      · simp only [eq_true phase, ↓reduceIte]
      · simp only [eq_false phase, ↓reduceIte]
        by_cases empty : body.isEmpty = true
        · simp only [eq_true empty, ↓reduceIte, Option.bind_some, finishSendingW_value]
        · simp only [eq_false empty, ↓reduceIte, sendDataW_value]
          cases sendData c headers id body with
          | none => rfl
          | some sent => simp only [Option.bind_some, finishSendingW_value]


theorem completeResponseW_work (c : Config) (s : Connection) (id : Nat) (fields : List FieldLine)
    (sec : Section) (body : Bytes) :
    (completeResponseW c s id fields sec body).2 ≤
      sectionBound c s fields sec + 2 * fields.length + 7 * requestFieldsOf s id + 85 := by
  have headers := sendHeadersW_work c s id fields sec true
  unfold completeResponseW
  generalize hh : sendHeadersW c s id fields sec true = h at headers
  rcases h with ⟨result, work⟩
  have value := sendHeadersW_value c s id fields sec true
  rw [hh] at value
  simp only at value headers ⊢
  cases result with
  | none => simp only; omega
  | some next =>
    have same := sendHeaders_requestFields value.symm
    simp only
    split
    · omega
    · split_ifs with phase empty
      · omega
      · have := finishSendingW_work c next id false
        simp only at this ⊢
        omega
      · have data := sendDataW_work c next id body
        have dataValue := sendDataW_value c next id body
        generalize hd : sendDataW c next id body = d at data dataValue
        rcases d with ⟨dresult, dwork⟩
        simp only at data dataValue ⊢
        cases dresult with
        | none => simp only; omega
        | some sent =>
          have sentSame := sendData_requestFields dataValue.symm
          have := finishSendingW_work c sent id false
          simp only at this ⊢
          omega

/-! ## Every core step, counted -/

/-- The counted transition of each local sending input. A `headers`,
`data` or `finishSending` input the engine refuses has no transition. -/
def sendingCounted (c : Config) (s : Connection) : Event → List (Connection × Nat)
  | .request id target fields sec _ =>
    let x := sendRequestW c s id target fields sec
    [(x.1, x.2 + requestAdmission c s id fields sec)]
  | .headers id fields sec overrideLimit =>
    let x := sendHeadersW c s id fields sec overrideLimit
    match x.1 with
    | some next => [(next, x.2)]
    | none => []
  | .data id bytes =>
    let x := sendDataW c s id bytes
    match x.1 with
    | some next => [(next, x.2)]
    | none => []
  | .finishSending id expected =>
    let x := finishSendingW c s id expected
    match x.1 with
    | some next => [(next, x.2)]
    | none => []
  | .promise parent push fields sec _ =>
    let x := sendPromiseW c s parent push fields sec
    [(x.1, x.2 + promiseAdmission c s parent fields sec)]
  | _ => []

/-- The work bound of each local sending input, in its own field list,
section and row, and the local encoder state. -/
def sendingBound (c : Config) (s : Connection) : Event → Nat
  | .request _ _ fields sec _ | .promise _ _ fields sec _ => sectionBound c s fields sec + 4 * fields.length + 30
  | .headers id fields sec _ => sectionBound c s fields sec + 2 * fields.length + 3 * requestFieldsOf s id + 40
  | .data id _ => 2 * requestFieldsOf s id + 19
  | .finishSending id _ => 2 * requestFieldsOf s id + 22
  | _ => 0

/-- Every input class, counted. -/
def coreCounted (c : Config) (s : Connection) (e : Event) : List (Connection × Nat) :=
  counted c s e ++ sendingCounted c s e

def coreBound (c : Config) (s : Connection) (e : Event) : Nat :=
  eventBound c s e + sendingBound c s e

/-- Every core step is one of the counted transitions its event selects. -/
theorem core_counted_all {c : Config} {s t : Connection} {e : Event} (step : CoreStep c s e t) :
    ∃ p ∈ coreCounted c s e, p.1 = t := by
  by_cases sending : SendingEvent e
  · cases step
    case request id target fields sec overrideLimit valid room =>
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sendRequestW_value _ _ _ _ _ _⟩
    case headers id fields sec overrideLimit valid =>
      have value := sendHeadersW_value c s id fields sec overrideLimit
      rw [valid] at value
      simp only [coreCounted, sendingCounted, value, List.mem_append, List.mem_singleton]
      exact ⟨_, Or.inr rfl, rfl⟩
    case data id bytes valid =>
      have value := sendDataW_value c s id bytes
      rw [valid] at value
      simp only [coreCounted, sendingCounted, value, List.mem_append, List.mem_singleton]
      exact ⟨_, Or.inr rfl, rfl⟩
    case finishSending id expected valid =>
      have value := finishSendingW_value c s id expected
      rw [valid] at value
      simp only [coreCounted, sendingCounted, value, List.mem_append, List.mem_singleton]
      exact ⟨_, Or.inr rfl, rfl⟩
    case promise parent push fields sec overrideLimit valid =>
      exact ⟨_, List.mem_append_right _ (List.mem_singleton_self _), sendPromiseW_value _ _ _ _ _ _⟩
    all_goals simp [SendingEvent] at sending
  · rcases core_counted step with inSending | ⟨p, member, value⟩
    · exact absurd inSending sending
    · exact ⟨p, List.mem_append_left _ member, value⟩

theorem sending_bound (c : Config) (s : Connection) (e : Event) (p : Connection × Nat)
    (member : p ∈ sendingCounted c s e) : p.2 ≤ sendingBound c s e := by
  cases e
  case request id target fields sec overrideLimit =>
    simp only [sendingCounted, List.mem_singleton] at member; subst member
    have := sendRequestW_work c s id target fields sec
    have := encodesFieldsW_work c s id fields sec
    simp only [requestAdmission, sendingBound, sectionBound]
    omega
  case promise parent push fields sec overrideLimit =>
    simp only [sendingCounted, List.mem_singleton] at member; subst member
    have := sendPromiseW_work c s parent push fields sec
    have := encodesFieldsW_work c s parent fields sec
    simp only [promiseAdmission, sendingBound, sectionBound]
    omega
  case headers id fields sec overrideLimit =>
    simp only [sendingCounted] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member
      exact sendHeadersW_work c s id fields sec overrideLimit
    · simp at member
  case data id bytes =>
    simp only [sendingCounted] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member
      exact sendDataW_work c s id bytes
    · simp at member
  case finishSending id expected =>
    simp only [sendingCounted] at member
    split at member
    · simp only [List.mem_singleton] at member; subst member
      exact finishSendingW_work c s id expected
    · simp at member
  all_goals simp [sendingCounted] at member

theorem core_bound {c : Config} {s : Connection} (reach : Reach c s) (e : Event) (p : Connection × Nat)
    (member : p ∈ coreCounted c s e) : p.2 ≤ coreBound c s e := by
  rcases List.mem_append.mp member with inCounted | inSending
  · exact Nat.le_trans (counted_bound reach e p inCounted) (Nat.le_add_right _ _)
  · exact Nat.le_trans (sending_bound c s e p inSending) (Nat.le_add_left _ _)

/-- Check 5 for every core step: every `CoreStep` from a state reachable by
`Run` from `initial`, local sending inputs included, is a counted transition
whose work is within its class bound. -/
theorem core_step_bound {c : Config} {n : Negotiated} {events : List Event} {s t : Connection} {e : Event}
    (valid : ConfigValid c) (run : Run c (initial c n) events s) (step : CoreStep c s e t) :
    ∃ p ∈ coreCounted c s e, p.1 = t ∧ p.2 ≤ coreBound c s e := by
  obtain ⟨p, member, value⟩ := core_counted_all step
  exact ⟨p, member, value, core_bound (reach_of_run valid run) e p member⟩

end Http3Engine.Work

end

#print axioms Http3Engine.Work.core_counted_all
#print axioms Http3Engine.Work.core_step_bound
#print axioms Http3Engine.Work.decodeSectionW_value
#print axioms Http3Engine.Work.encoding_blocked_decides
#print axioms Http3Engine.Work.encodesFieldsW_decides
#print axioms Http3Engine.Work.encodesFieldsW_work
#print axioms Http3Engine.Work.sendRequestW_value
#print axioms Http3Engine.Work.sendPromiseW_value
#print axioms Http3Engine.Work.sendHeadersW_value
#print axioms Http3Engine.Work.sendHeadersW_work
#print axioms Http3Engine.Work.sendDataW_value
#print axioms Http3Engine.Work.sendDataW_work
#print axioms Http3Engine.Work.finishSendingW_value
#print axioms Http3Engine.Work.finishSendingW_work
#print axioms Http3Engine.Work.completeResponseW_value
#print axioms Http3Engine.Work.completeResponseW_work
#print axioms Http3Engine.Work.distinctW_exact
#print axioms Http3Engine.Work.distinctComparisons_le
#print axioms Http3Engine.Work.encodingBlockedW_work
