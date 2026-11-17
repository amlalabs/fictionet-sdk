import Http1Reference.Server
import Http1ContentCuts

/-!
# Server reports: the shape of `requestOpen`, and how it grows

Step 1 of the proof of `ServerOk.lean`: the equations of `requestOpen` on a
complete and on an unfinished head, that the size verdict of a complete head
does not change when more octets follow, and the three structural theorems
(`requestOpen_next_append`, `requestOpen_grows`, `requestEnd_grows`).
-/

namespace Http1Spec.Ref

open Interface HeadFacts

set_option autoImplicit false

namespace ServerOkFacts

/-! ## The size verdict of a complete head is final -/

theorem takeWhile_append_stop (p : Byte → Bool) (a : Bytes) (x : Byte) (t : Bytes)
    (hx : p x = false) : (a ++ x :: t).takeWhile p = (a ++ [x]).takeWhile p := by
  induction a with
  | nil => simp [hx]
  | cons y a ih => simp only [List.cons_append, List.takeWhile_cons, ih]

/-- The field-line scan stops at the empty line: what follows it does not count. -/
theorem tooLongGo_head (max : Nat) : ∀ (fls : List Bytes), GoodLines fls →
    ∀ (f1 f2 : Nat) (seen : Bool) (X Y : Bytes),
      (joinLines fls ++ bCR :: bLF :: X).length < f1 →
      (joinLines fls ++ bCR :: bLF :: Y).length < f2 →
      fieldLineTooLongGo max f1 seen (joinLines fls ++ bCR :: bLF :: X) =
        fieldLineTooLongGo max f2 seen (joinLines fls ++ bCR :: bLF :: Y) := by
  intro fls
  induction fls with
  | nil =>
    intro _ f1 f2 seen X Y h1 h2
    obtain ⟨f1, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨f2, rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    have e : ∀ Z : Bytes, readLine (bCR :: bLF :: Z) = .line [] Z :=
      fun Z => readLine_crlf (l := []) Z (by simp)
    have t : ∀ Z : Bytes, (bCR :: bLF :: Z).takeWhile (fun x => x != bCR && x != bLF) = [] :=
      fun Z => by simp [List.takeWhile]
    simp only [joinLines_nil, List.nil_append, tooLongGo_succ, e, t]
    simp
  | cons l fls ih =>
    intro hg f1 f2 seen X Y h1 h2
    obtain ⟨⟨hne, hlf⟩, hg'⟩ := goodLines_cons.mp hg
    obtain ⟨f1, rfl⟩ : ∃ k, f1 = k + 1 := ⟨f1 - 1, by omega⟩
    obtain ⟨f2, rfl⟩ : ∃ k, f2 = k + 1 := ⟨f2 - 1, by omega⟩
    have a : ∀ Z : Bytes, joinLines (l :: fls) ++ bCR :: bLF :: Z =
        l ++ bCR :: bLF :: (joinLines fls ++ bCR :: bLF :: Z) := fun Z => by
      simp [joinLines_cons]
    rw [a] at h1 h2
    simp only [List.length_append, List.length_cons] at h1 h2
    have e : ∀ T : Bytes, readLine (l ++ bCR :: bLF :: T) = .line l T :=
      fun T => readLine_crlf T hlf
    have t : ∀ T : Bytes, (l ++ bCR :: bLF :: T).takeWhile (fun x => x != bCR && x != bLF) =
        (l ++ [bCR]).takeWhile (fun x => x != bCR && x != bLF) :=
      fun T => takeWhile_append_stop _ l bCR _ (by simp)
    have hemp : l.isEmpty = false := by cases l with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
    simp only [a, tooLongGo_succ, e, t, hemp]
    rw [ih hg' f1 f2 _ X Y (by simp only [List.length_append, List.length_cons]; omega)
      (by simp only [List.length_append, List.length_cons]; omega)]

/-- The size verdict on a complete head does not change when more octets follow. -/
theorem headerTooLargeB_complete_append (lim : Limits) (ch : Choices) (input more start : Bytes)
    (fls : List Bytes) (rest : Bytes) (h : headOf ch true input = .complete start fls rest) :
    headerTooLargeB lim ch (input ++ more) = headerTooLargeB lim ch input := by
  have h' := headOf_complete_append ch true input more start fls rest h
  have hs := h
  rw [headOf_server] at hs
  obtain ⟨hst, hg, hD⟩ := (scanHead_complete_iff _ _ _ _).mp hs
  have hs' := h'
  rw [headOf_server] at hs'
  obtain ⟨_, _, hD'⟩ := (scanHead_complete_iff _ _ _ _).mp hs'
  have hf : headFieldBytes ch input = joinLines fls ++ bCR :: bLF :: rest := by
    rw [headFieldBytes_eq, hD, afterLF_crlf _ hst]
  have hf' : headFieldBytes ch (input ++ more) = joinLines fls ++ bCR :: bLF :: (rest ++ more) := by
    rw [headFieldBytes_eq, hD', afterLF_crlf _ hst]
  rw [headerTooLargeB_eq, headerTooLargeB_eq, headSectionLen_complete h, headSectionLen_complete h',
    hf, hf']
  have hl : (joinLines fls ++ bCR :: bLF :: (rest ++ more)).length - (rest ++ more).length =
      (joinLines fls ++ bCR :: bLF :: rest).length - rest.length := by
    simp only [List.length_append, List.length_cons]; omega
  rw [hl]
  unfold fieldLineTooLongB
  rw [tooLongGo_head lim.maxFieldLine fls hg _ _ false (rest ++ more) rest (Nat.lt_succ_self _)
    (Nat.lt_succ_self _)]

/-! ## The equations of `requestOpen` -/

/-- The report that rejects a head. -/
def rejected (cfg : DecoderConfig) (p : Bytes) (e : RequestError) : Report :=
  ⟨[.rejectedHead e (methodRead cfg.choices p)], some .close⟩

/-- `requestOpen` on a complete head. -/
theorem requestOpen_complete (cfg : DecoderConfig) (p start : Bytes) (fls : List Bytes)
    (ah : Bytes) (h : headOf cfg.choices true p = .complete start fls ah) :
    requestOpen cfg p =
      match judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls with
      | .error e => rejected cfg p e
      | .ok (rl, fs, kind) =>
        requestBody cfg (.requestHead (deliverRequest rl fs kind) kind) kind ah := by
  simp only [requestOpen, h, rejected]
  rfl

/-- What `requestOpen` reports while the request-line is unfinished and no size
limit is passed. -/
def startReport (cfg : DecoderConfig) (p tail : Bytes) : Report :=
  if methodLongPartialB cfg.limits.maxMethod tail then rejected cfg p .methodTooLong
  else if secondWordLongB cfg.limits.maxTarget tail then rejected cfg p .badRequestLine
  else if startLineOverB tail then rejected cfg p .badRequestLine
  else ⟨[], none⟩

/-- `requestOpen` on an unfinished head. -/
theorem requestOpen_unfinished (cfg : DecoderConfig) (p : Bytes)
    (h : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah) :
    requestOpen cfg p =
      if targetTooLongB cfg.limits cfg.choices p then rejected cfg p .targetTooLong
      else if headerTooLargeB cfg.limits cfg.choices p then
        if wsBeforeColonB cfg.choices p then rejected cfg p .wsBeforeColon
        else rejected cfg p .headerTooLarge
      else
        match headOf cfg.choices true p with
        | .inStart tail => startReport cfg p tail
        | .bareLF => rejected cfg p .malformed
        | _ => ⟨[], none⟩ := by
  unfold requestOpen
  cases hs : headOf cfg.choices true p with
  | complete a b c => exact absurd hs (h a b c)
  | inFields _ _ _ => simp only [hs, rejected]
  | inStart _ => simp only [hs, rejected, startReport]
  | bareLF => simp only [hs, rejected]

/-- On an unfinished head the report waits with no events, or rejects the head. -/
theorem requestOpen_unfinished_cases (cfg : DecoderConfig) (p : Bytes)
    (h : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah) :
    requestOpen cfg p = ⟨[], none⟩ ∨ ∃ e, requestOpen cfg p = rejected cfg p e := by
  rw [requestOpen_unfinished cfg p h]
  by_cases h1 : targetTooLongB cfg.limits cfg.choices p = true
  · exact Or.inr ⟨.targetTooLong, by simp only [h1, ↓reduceIte]⟩
  by_cases h2 : headerTooLargeB cfg.limits cfg.choices p = true
  · by_cases h3 : wsBeforeColonB cfg.choices p = true
    · exact Or.inr ⟨if wsBeforeColonB cfg.choices p then .wsBeforeColon else .headerTooLarge, by
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]⟩
    · exact Or.inr ⟨if wsBeforeColonB cfg.choices p then .wsBeforeColon else .headerTooLarge, by
        simp only [h1, h2, h3, Bool.false_eq_true, ↓reduceIte]⟩
  simp only [h1, h2, Bool.false_eq_true, ↓reduceIte]
  cases headOf cfg.choices true p with
  | inStart tail =>
    simp only [startReport]
    by_cases h4 : methodLongPartialB cfg.limits.maxMethod tail = true
    · exact Or.inr ⟨.methodTooLong, by simp only [h4, ↓reduceIte]⟩
    by_cases h4b : secondWordLongB cfg.limits.maxTarget tail = true
    · exact Or.inr ⟨.badRequestLine, by simp only [h4, h4b, Bool.false_eq_true, ↓reduceIte]⟩
    by_cases h5 : startLineOverB tail = true
    · exact Or.inr ⟨.badRequestLine, by simp only [h4, h4b, h5, Bool.false_eq_true, ↓reduceIte]⟩
    exact Or.inl (by simp only [h4, h4b, h5, Bool.false_eq_true, ↓reduceIte])
  | complete _ _ _ => exact Or.inl rfl
  | inFields _ _ _ => exact Or.inl rfl
  | bareLF => exact Or.inr ⟨.malformed, rfl⟩

/-- A waiting report on an unfinished head has no events. -/
theorem requestOpen_unfinished_wait (cfg : DecoderConfig) (p : Bytes)
    (h : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah)
    (hw : (requestOpen cfg p).stop = none) : requestOpen cfg p = ⟨[], none⟩ := by
  rcases requestOpen_unfinished_cases cfg p h with h1 | ⟨e, h1⟩
  · exact h1
  · rw [h1] at hw; simp [rejected] at hw

/-! ## Events that grow -/

theorem eventsGrow_nil (new : List Event) : EventsGrow [] new := ⟨new, rfl⟩

theorem joinContent_contentEvents_append (a b : Bytes) :
    joinContent (contentEvents a ++ contentEvents b) = joinContent (contentEvents (a ++ b)) := by
  unfold contentEvents
  cases a with
  | nil => simp
  | cons x a =>
    cases b with
    | nil => simp
    | cons y b =>
      simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.cons_append,
        List.nil_append]
      exact (joinContent_split [] (x :: a) (y :: b) []).symm

/-- After the head: content so far, then more content and whatever follows. -/
theorem eventsGrow_content (h : Event) (a b : Bytes)
    (tail : List Event) :
    EventsGrow (h :: contentEvents a) (h :: contentEvents (a ++ b) ++ tail) := by
  refine ⟨contentEvents b ++ tail, ?_⟩
  have e1 : (h :: contentEvents a) ++ (contentEvents b ++ tail) =
      [h] ++ ((contentEvents a ++ contentEvents b) ++ tail) := by simp
  have e2 : h :: contentEvents (a ++ b) ++ tail = [h] ++ (contentEvents (a ++ b) ++ tail) := by
    simp
  rw [e1, e2]
  exact joinContent_append_congr rfl
    (joinContent_append_congr (joinContent_contentEvents_append a b) rfl)

end ServerOkFacts

open ServerOkFacts

/-! ## The structural theorems -/

/-- A request that ended stays the same request when more octets follow: they
are what comes after it. -/
theorem requestOpen_next_append' (cfg : DecoderConfig) (p more rest : Bytes)
    (h : (requestOpen cfg p).stop = some (.next rest)) :
    requestOpen cfg (p ++ more) = ⟨(requestOpen cfg p).events, some (.next (rest ++ more))⟩ := by
  by_cases hc : ∃ start fls ah, headOf cfg.choices true p = .complete start fls ah
  · obtain ⟨start, fls, ah, hc⟩ := hc
    have hc' := headOf_complete_append cfg.choices true p more start fls ah hc
    rw [requestOpen_complete cfg p start fls ah hc] at h ⊢
    rw [requestOpen_complete cfg (p ++ more) start fls _ hc',
      headerTooLargeB_complete_append cfg.limits cfg.choices p more start fls ah hc]
    cases hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls with
    | error e => rw [hj] at h; simp [rejected] at h
    | ok v =>
      obtain ⟨rl, fs, kind⟩ := v
      rw [hj] at h
      simp only at h ⊢
      cases kind with
      | length n =>
        simp only [requestBody] at h ⊢
        by_cases h0 : (n == 0) = true
        · simp only [h0, ↓reduceIte] at h ⊢
          cases h; rfl
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          by_cases hn : n ≤ ah.length
          · have hn' : n ≤ (ah ++ more).length := by simp only [List.length_append]; omega
            simp only [hn, hn', ↓reduceIte] at h ⊢
            cases h
            rw [List.take_append_of_le_length hn, List.drop_append_of_le_length hn]
          · simp [hn] at h
      | chunked others =>
        simp only [requestBody] at h ⊢
        cases hr : chunkedRun true (bodyLimits cfg) ah with
        | done c ts r =>
          rw [hr] at h
          have hr2 : r = rest := by simpa using h
          subst hr2
          rw [chunkedRun_done_append _ _ ah c r more ts hr]
        | more c => rw [hr] at h; simp at h
        | broken c e => rw [hr] at h; simp at h
      | none => simp only [requestBody] at h ⊢; cases h; rfl
      | untilClose _ => simp only [requestBody] at h ⊢; cases h; rfl
      | untilCloseOpaque => simp only [requestBody] at h ⊢; cases h; rfl
      | tunnel => simp only [requestBody] at h ⊢; cases h; rfl
      | switched => simp only [requestBody] at h ⊢; cases h; rfl
  · exfalso
    have hu : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah :=
      fun a b c hh => hc ⟨a, b, c, hh⟩
    rcases requestOpen_unfinished_cases cfg p hu with h1 | ⟨e, h1⟩ <;>
      · rw [h1] at h; simp [rejected] at h

/-- Reading more octets of an unfinished request only adds events; content may
be cut differently. -/
theorem requestOpen_grows' (cfg : DecoderConfig) (p more : Bytes)
    (h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestOpen cfg (p ++ more)).events := by
  by_cases hc : ∃ start fls ah, headOf cfg.choices true p = .complete start fls ah
  · obtain ⟨start, fls, ah, hc⟩ := hc
    have hc' := headOf_complete_append cfg.choices true p more start fls ah hc
    rw [requestOpen_complete cfg p start fls ah hc] at h ⊢
    rw [requestOpen_complete cfg (p ++ more) start fls _ hc',
      headerTooLargeB_complete_append cfg.limits cfg.choices p more start fls ah hc]
    cases hj : judgeHead cfg (headerTooLargeB cfg.limits cfg.choices p) start fls with
    | error e => rw [hj] at h; simp [rejected] at h
    | ok v =>
      obtain ⟨rl, fs, kind⟩ := v
      rw [hj] at h
      simp only at h ⊢
      cases kind with
      | length n =>
        simp only [requestBody] at h ⊢
        by_cases h0 : (n == 0) = true
        · simp [h0] at h
        · simp only [h0, Bool.false_eq_true, ↓reduceIte] at h ⊢
          have hn0 : n ≠ 0 := fun e => h0 (by simp [e])
          by_cases hn : n ≤ ah.length
          · simp [hn] at h
          · simp only [hn, ↓reduceIte]
            by_cases hn' : n ≤ (ah ++ more).length
            · simp only [hn', ↓reduceIte]
              have ht : (ah ++ more).take n = ah ++ more.take (n - ah.length) := by
                rw [List.take_append]
                rw [List.take_of_length_le (by omega)]
              have hne : (ah ++ more.take (n - ah.length)).isEmpty = false := by
                have : (ah ++ more.take (n - ah.length)).length = n := by
                  rw [← ht, List.length_take]; omega
                cases hx : ah ++ more.take (n - ah.length) with
                | nil => rw [hx] at this; simp at this; omega
                | cons _ _ => rfl
              have := eventsGrow_content (.requestHead (deliverRequest rl fs (.length n)) (.length n))
                ah (more.take (n - ah.length)) [.endBody []]
              rw [ht]
              simpa [contentEvents, hne] using this
            · simp only [hn', ↓reduceIte]
              simpa using eventsGrow_content
                (.requestHead (deliverRequest rl fs (.length n)) (.length n)) ah more []
      | chunked others =>
        simp only [requestBody] at h ⊢
        cases hr : chunkedRun true (bodyLimits cfg) ah with
        | done c ts r => rw [hr] at h; simp at h
        | broken c e => rw [hr] at h; simp at h
        | more c =>
          obtain ⟨b, hb⟩ := chunkedRun_more_append _ _ ah c more hr
          simp only
          cases hr' : chunkedRun true (bodyLimits cfg) (ah ++ more) with
          | done c' ts r =>
            rw [hr'] at hb; simp only [ChunkRun.content] at hb
            subst hb
            simpa using eventsGrow_content
              (.requestHead (deliverRequest rl fs (.chunked others)) (.chunked others)) c b
              [.endBody ts]
          | more c' =>
            rw [hr'] at hb; simp only [ChunkRun.content] at hb
            subst hb
            simpa using eventsGrow_content
              (.requestHead (deliverRequest rl fs (.chunked others)) (.chunked others)) c b []
          | broken c' e =>
            rw [hr'] at hb; simp only [ChunkRun.content] at hb
            subst hb
            simpa using eventsGrow_content
              (.requestHead (deliverRequest rl fs (.chunked others)) (.chunked others)) c b
              [.brokenBody e]
      | none => simp [requestBody] at h
      | untilClose _ => simp [requestBody] at h
      | untilCloseOpaque => simp [requestBody] at h
      | tunnel => simp [requestBody] at h
      | switched => simp [requestBody] at h
  · have hu : ∀ start fls ah, headOf cfg.choices true p ≠ .complete start fls ah :=
      fun a b c hh => hc ⟨a, b, c, hh⟩
    rw [requestOpen_unfinished_wait cfg p hu h]
    exact eventsGrow_nil _

theorem requestEnd_grows' (cfg : DecoderConfig) (p : Bytes)
    (_h : (requestOpen cfg p).stop = none) :
    EventsGrow (requestOpen cfg p).events (requestEnd cfg p).events := by
  cases he : (requestOpen cfg p).events with
  | nil => exact eventsGrow_nil _
  | cons x evs =>
    have : (requestEnd cfg p).events = x :: evs := by simp only [requestEnd, he]
    rw [this]
    exact EventsGrow.refl _

end Http1Spec.Ref
