import QpackProperties.Satisfiable

set_option autoImplicit false

/-!
# QPACK: never stuck, and the progress RFC 9204 promises

The machines are the decoder (`DecoderState`, `DecoderStep`) and the encoder
(`EncoderState`, `EncoderStep`).

Never stuck.
* Decoder (`decoder_never_stuck`): in every state, either it is finished (it
  owes nothing and holds no section), or it can send an instruction it owes,
  or it can resume a held stream, or it is waiting for encoder stream data:
  some held section needs an insert that has not arrived (Section 2.2.1).
  Nothing else can hold it up.
* Encoder (`encoder_never_stuck`): in every state an encoder history reaches,
  it can send any field section on any stream (Section 2.1). This holds under
  the rule of RFC 9114 Section 7.2.4.2 that a server's SETTINGS does not
  reduce a limit the client used for 0-RTT, here SETTINGS_QPACK_BLOCKED_STREAMS;
  without 0-RTT the encoder starts from the default zero (RFC 9204 Section 5),
  which no SETTINGS reduces. `reduced_blocked_limit_stuck` shows the rule is
  needed: with the limit reduced below the streams already blocked, the QPACK
  rules alone allow no further section.

Liveness.
* Feedback (`decoder_settles`): from any state holding no section, the
  decoder reaches a state that owes nothing by sending what it owes, one
  instruction per obligation (Sections 2.2.2.1, 2.2.2.2).
* Blocked streams (`resume_when_inserts_arrive`): once the insert count
  reaches the Required Insert Count of every section held on a stream, that
  stream resumes with its earliest held section (Section 2.2.1). The inserts
  do arrive: an encoder never sends a section whose Required Insert Count is
  above the insertions it has sent (`encoded_ric_le_inserts`), and each insert
  the decoder applies adds one to its insert count (`instruction_insertCount`).
-/

namespace Qpack.Properties.Progress

open Qpack

/-! ## The decoder -/

theorem owes_maySend {st : DecoderState} {i : DecoderInstr} (h : st.owes i) : DecoderMaySend st i := by
  cases i with
  | sectionAck sid => exact h
  | streamCancel sid => exact h.1
  | insertCountIncrement k => exact h.elim

/-- Every instruction the decoder owes can be sent, as its shortest encoding. -/
theorem owed_step (lim : Limits) (pol : DecoderPolicy) {st : DecoderState} {i : DecoderInstr}
    (h : st.owes i) : DecoderStep lim pol st (.feedback i i.encode) (st.afterSend i) :=
  DecoderStep.feedback (owes_maySend h) (decoderInstrOctets_encode i)

theorem streamUnblocked_of_all {st : DecoderState} {sid : Nat}
    (h : ∀ b ∈ st.blocked, b.streamId = sid → b.ric ≤ st.table.insertCount) :
    st.streamUnblocked sid = true := by
  unfold DecoderState.streamUnblocked
  rw [List.all_eq_true]
  intro b hb
  by_cases e : b.streamId = sid
  · simp [h b hb e]
  · simp [e]

/-- Section 2.2.1: "A stream becomes unblocked when the Insert Count becomes
greater than or equal to the Required Insert Count for all encoded field
sections the decoder has started reading from the stream." Then it resumes
with its earliest held section. -/
theorem resume_when_inserts_arrive (lim : Limits) (pol : DecoderPolicy) {st : DecoderState}
    {b : BlockedSection} (hb : b ∈ st.blocked)
    (arrived : ∀ b' ∈ st.blocked, b'.streamId = b.streamId → b'.ric ≤ st.table.insertCount) :
    ∃ first, st.blocked.find? (·.streamId == b.streamId) = some first ∧
      resumeSection lim pol st b.streamId =
        some (decodeBody lim pol st.table first.ric first.base first.rest
          (isRequestStream b.streamId)) := by
  have found : (st.blocked.find? (·.streamId == b.streamId)).isSome := by
    rw [List.find?_isSome]
    exact ⟨b, hb, by simp⟩
  obtain ⟨first, hf⟩ := Option.isSome_iff_exists.mp found
  refine ⟨first, hf, ?_⟩
  unfold resumeSection
  rw [streamUnblocked_of_all arrived, hf]
  rfl

/-- Section 2.2.1 and the decoder's choices: in every state the decoder is
finished, or can send an owed instruction, or can resume a stream, or is
waiting for an insert on the encoder stream. -/
theorem decoder_never_stuck (lim : Limits) (pol : DecoderPolicy) (st : DecoderState) :
    (st.settled ∧ st.blocked = []) ∨
    (∃ i, st.owes i ∧ DecoderStep lim pol st (.feedback i i.encode) (st.afterSend i)) ∨
    (∃ sid r, resumeSection lim pol st sid = some r) ∨
    (∃ b ∈ st.blocked, st.table.insertCount < b.ric) := by
  by_cases ack : st.toAck = []
  · by_cases cancel : st.maxTableCapacity = 0 ∨ st.abandoned = []
    · by_cases held : st.blocked = []
      · exact Or.inl ⟨⟨ack, cancel⟩, held⟩
      · by_cases waiting : ∃ b ∈ st.blocked, st.table.insertCount < b.ric
        · exact Or.inr (Or.inr (Or.inr waiting))
        · obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ held
          have arrived : ∀ b' ∈ st.blocked, b'.streamId = b.streamId → b'.ric ≤ st.table.insertCount :=
            fun b' hb' _ => Nat.le_of_not_lt fun lt => waiting ⟨b', hb', lt⟩
          obtain ⟨_, _, hr⟩ := resume_when_inserts_arrive lim pol hb arrived
          exact Or.inr (Or.inr (Or.inl ⟨_, _, hr⟩))
    · have hc : st.maxTableCapacity ≠ 0 ∧ st.abandoned ≠ [] := by
        constructor <;> intro h <;> exact cancel (by simp [h])
      obtain ⟨sid, hs⟩ := List.exists_mem_of_ne_nil _ hc.2
      have owes : st.owes (.streamCancel sid) := ⟨hs, hc.1⟩
      exact Or.inr (Or.inl ⟨_, owes, owed_step lim pol owes⟩)
  · obtain ⟨⟨sid, ric⟩, hp⟩ := List.exists_mem_of_ne_nil _ ack
    have owes : st.owes (.sectionAck sid) := ⟨ric, hp⟩
    exact Or.inr (Or.inl ⟨_, owes, owed_step lim pol owes⟩)

/-! ### Feedback liveness -/

theorem afterSend_ack_length (st : DecoderState) (sid ric : Nat) (h : (sid, ric) ∈ st.toAck) :
    (st.afterSend (.sectionAck sid)).toAck.length + 1 = st.toAck.length ∧
      (st.afterSend (.sectionAck sid)).abandoned = st.abandoned ∧
      (st.afterSend (.sectionAck sid)).blocked = st.blocked ∧
      (st.afterSend (.sectionAck sid)).maxTableCapacity = st.maxTableCapacity := by
  simp only [DecoderState.afterSend]
  have found : (st.toAck.find? (fun p => p.1 == sid)).isSome := by
    rw [List.find?_isSome]; exact ⟨_, h, by simp⟩
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp found
  rw [hp]
  have mem := List.mem_of_find?_eq_some hp
  simp only [List.length_erase_of_mem mem, and_true]
  have := List.length_pos_of_mem mem
  omega

theorem afterSend_cancel_length (st : DecoderState) (sid : Nat) (h : sid ∈ st.abandoned) :
    (st.afterSend (.streamCancel sid)).abandoned.length + 1 = st.abandoned.length ∧
      (st.afterSend (.streamCancel sid)).toAck = st.toAck ∧
      (st.afterSend (.streamCancel sid)).blocked = st.blocked ∧
      (st.afterSend (.streamCancel sid)).maxTableCapacity = st.maxTableCapacity := by
  simp only [DecoderState.afterSend, List.length_erase_of_mem h, and_true]
  have := List.length_pos_of_mem h
  omega

/-- Sections 2.2.2.1 and 2.2.2.2, under the fairness the RFC assumes (the
decoder keeps getting to write its decoder stream): from any state holding no
section, sending the owed instructions, one per obligation, reaches a state
that owes nothing. Each instruction sent is one the decoder owed. -/
theorem decoder_settles (lim : Limits) (pol : DecoderPolicy) :
    ∀ (n : Nat) (st : DecoderState), st.toAck.length + st.abandoned.length = n → st.blocked = [] →
      ∃ events fin, DecoderRun lim pol st events fin ∧ fin.settled ∧ fin.blocked = [] ∧
        events.length = n ∧
        ∀ e ∈ events, ∃ i, e = .feedback i i.encode
  | 0, st, hn, hb =>
    ⟨[], st, .nil, ⟨by cases h : st.toAck <;> simp_all, Or.inr (by cases h : st.abandoned <;> simp_all)⟩,
      hb, by simp, by simp⟩
  | n + 1, st, hn, hb => by
    by_cases ack : st.toAck = []
    · have hab : st.abandoned ≠ [] := by intro h; simp [ack, h] at hn
      obtain ⟨sid, hs⟩ := List.exists_mem_of_ne_nil _ hab
      obtain ⟨l1, l2, l3, l4⟩ := afterSend_cancel_length st sid hs
      obtain ⟨events, fin, run, settled, empty, len, shape⟩ :=
        decoder_settles lim pol n (st.afterSend (.streamCancel sid)) (by rw [l2]; omega) (by rw [l3, hb])
      exact ⟨_ :: events, fin, .cons (DecoderStep.feedback (i := .streamCancel sid) hs (decoderInstrOctets_encode _)) run,
        settled, empty, by simp [len], by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨_, rfl⟩
          · exact shape e he⟩
    · obtain ⟨⟨sid, ric⟩, hp⟩ := List.exists_mem_of_ne_nil _ ack
      obtain ⟨l1, l2, l3, l4⟩ := afterSend_ack_length st sid ric hp
      obtain ⟨events, fin, run, settled, empty, len, shape⟩ :=
        decoder_settles lim pol n (st.afterSend (.sectionAck sid)) (by rw [l2]; omega) (by rw [l3, hb])
      exact ⟨_ :: events, fin, .cons (DecoderStep.feedback (i := .sectionAck sid) ⟨ric, hp⟩ (decoderInstrOctets_encode _)) run,
        settled, empty, by simp [len], by
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨_, rfl⟩
          · exact shape e he⟩

/-- The premise of `decoder_settles` holds with obligations outstanding: in
the Appendix B exchange, after stream 8 is reset the decoder owes both an
acknowledgment and a cancellation and holds no section. -/
example : Exchange.d12.blocked = [] ∧ Exchange.d12.toAck ≠ [] ∧ Exchange.d12.abandoned ≠ [] := by
  decide +kernel

/-! ### The inserts a held section waits for -/

theorem insert_insertCount (t : DynTable) (e : Entry) : (t.insert e).insertCount = t.insertCount + 1 := by
  rfl

theorem setCapacity_insertCount (t : DynTable) (c : Nat) : (t.setCapacity c).insertCount = t.insertCount := by
  rfl

/-- Each insert or duplicate the decoder applies adds one to its insert count;
a capacity change adds none (Sections 3.2 and 4.3). -/
theorem instruction_insertCount {maxCapacity : Nat} {t t' : DynTable} {i : EncoderInstr}
    (h : applyEncoderInstr maxCapacity t i = some t') :
    t'.insertCount = t.insertCount + (match i with | .setCapacity _ => 0 | _ => 1) := by
  unfold applyEncoderInstr at h
  cases i with
  | setCapacity c =>
    simp only at h
    split at h
    · cases h; simp [setCapacity_insertCount]
    · cases h
  | _ =>
    simp only at h
    split at h
    · cases h
    · split at h
      · cases h; simp [insert_insertCount]
      · cases h

theorem getAbs_lt {t : DynTable} {a : Nat} {e : Entry} (h : t.getAbs a = some e) : a < t.insertCount := by
  rw [DynTable.getAbs_eq_entry] at h
  split at h
  · assumption
  · cases h

theorem lookup_lt {t : DynTable} {base : Nat} {r : FieldRef} {e : Entry} {a : Nat}
    (h : lookupFieldRef t base r = some (e, some a)) : a < t.insertCount := by
  cases r with
  | static i => simp [lookupFieldRef] at h
  | relative i =>
    simp only [lookupFieldRef] at h
    split at h
    · obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq, Option.some.injEq] at heq
      rw [← heq.2]; exact getAbs_lt he'
    · cases h
  | postBase i =>
    simp only [lookupFieldRef] at h
    obtain ⟨e', he', heq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq, Option.some.injEq] at heq
    rw [← heq.2]; exact getAbs_lt he'

theorem repRef_lt {t : DynTable} {base : Nat} {rep : Rep} {a : Nat} (h : repRef t base rep = some a) :
    a < t.insertCount := by
  cases rep with
  | indexed r =>
    simp only [repRef, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e, a'⟩, hl, ha⟩ := h
    simp only at ha; subst ha
    exact lookup_lt hl
  | literalRef n r v =>
    simp only [repRef, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e, a'⟩, hl, ha⟩ := h
    simp only at ha; subst ha
    exact lookup_lt hl
  | literal n name v => simp [repRef] at h

theorem foldl_max_le (ic : Nat) : ∀ (refs : List Nat) (m : Nat), m ≤ ic → (∀ a ∈ refs, a < ic) →
    refs.foldl (fun m a => max m (a + 1)) m ≤ ic
  | [], _, hm, _ => hm
  | a :: refs, _, hm, h => foldl_max_le ic refs _
      (Nat.max_le.mpr ⟨hm, h a List.mem_cons_self⟩) (fun b hb => h b (List.mem_cons_of_mem _ hb))

/-- Sections 2.1.2 and 4.5.1.1: an encoder never sends a section whose
Required Insert Count is above the insertions it has sent; so a decoder
that has received the encoder stream sent before the section is never
blocked by it. -/
theorem encoded_ric_le_inserts {st : EncoderState} {sid : Nat} {lines : List FieldLine} {bytes : Bytes}
    {refs : List Nat} (h : EncodedSection st sid lines bytes refs) :
    requiredInsertCount refs ≤ st.table.insertCount := by
  obtain ⟨base, reps, chunks, prefixBytes, -, -, -, -, hrefs, -⟩ := h
  subst hrefs
  apply foldl_max_le _ _ _ (Nat.zero_le _)
  intro a ha
  obtain ⟨rep, -, hr⟩ := List.mem_filterMap.mp ha
  exact repRef_lt hr

/-! ## The encoder -/

/-! ### Counting distinct streams -/

theorem eraseDups_length_of_mem : ∀ (n : Nat) (l : List Nat) (a : Nat), l.length ≤ n → a ∈ l →
    l.eraseDups.length = (l.filter fun b => !b == a).eraseDups.length + 1
  | 0, [], _, _, h => by cases h
  | n + 1, [], _, _, h => by cases h
  | 0, _ :: _, _, hl, _ => by simp at hl
  | n + 1, b :: bs, a, hl, h => by
    rw [List.eraseDups_cons]
    by_cases e : b = a
    · subst e
      simp
    · have ha : a ∈ bs.filter (fun c => !c == b) := by
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm e
        · simp [h, Ne.symm e]
      have ih := eraseDups_length_of_mem n (bs.filter fun c => !c == b) a
        (Nat.le_trans (List.length_filter_le _ _) (by simpa using hl)) ha
      have comm : (bs.filter fun c => !c == b).filter (fun c => !c == a) =
          (bs.filter fun c => !c == a).filter (fun c => !c == b) := by
        simp only [List.filter_filter, Bool.and_comm]
      have be : (b == a) = false := by simp [e]
      simp only [List.length_cons, List.filter_cons, be, Bool.not_false, ↓reduceIte,
        List.eraseDups_cons]
      rw [ih, comm]

theorem eraseDups_length_le : ∀ (n : Nat) (l₁ l₂ : List Nat), l₁.length ≤ n → (∀ x ∈ l₁, x ∈ l₂) →
    l₁.eraseDups.length ≤ l₂.eraseDups.length
  | _, [], _, _, _ => by simp
  | 0, _ :: _, _, hl, _ => by simp at hl
  | n + 1, a :: as, l₂, hl, h => by
    rw [List.eraseDups_cons, eraseDups_length_of_mem (l₂.length) l₂ a (Nat.le_refl _)
      (h a List.mem_cons_self), List.length_cons]
    have := eraseDups_length_le n (as.filter fun b => !b == a) (l₂.filter fun b => !b == a)
      (Nat.le_trans (List.length_filter_le _ _) (by simpa using hl)) (by
        intro x hx
        rw [List.mem_filter] at hx ⊢
        exact ⟨h x (List.mem_cons_of_mem _ hx.1), hx.2⟩)
    omega

/-- The streams an encoder state counts as possibly blocked (Section 2.1.2),
as `EncoderState.blockingOk` counts them. -/
def blockedIds (st : EncoderState) : List Nat :=
  ((st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map (·.stream)).eraseDups

/-- Section 2.1.2: "the encoder MUST limit the number of streams that could
become blocked to the value of SETTINGS_QPACK_BLOCKED_STREAMS at all times". -/
def WithinBlockedLimit (st : EncoderState) : Prop := (blockedIds st).length ≤ st.blockedStreams

theorem blockingOk_zero {st : EncoderState} {sid : Nat} (h : WithinBlockedLimit st) :
    st.blockingOk sid 0 := by
  unfold EncoderState.blockingOk
  simpa [WithinBlockedLimit, blockedIds] using h

theorem mem_zip_self {α : Type} : ∀ (l : List α) (p : α × α), p ∈ l.zip l → p.1 = p.2
  | [], _, h => by simp at h
  | a :: l, p, h => by
    simp only [List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · rfl
    · exact mem_zip_self l p h

/-- Section 2.1: in every state within the blocked-stream limit, an encoder
can send any field lines on any stream: as literals with literal names, the
N bit kept where a line carries it, with Base 0 and no dynamic reference. -/
theorem section_possible {st : EncoderState} (h : WithinBlockedLimit st) (sid : Nat)
    (lines : List FieldLine) : ∃ bytes, EncodedSection st sid lines bytes [] := by
  let reps := lines.map fun l => Rep.literal l.neverIndex l.name l.value
  have refs : reps.filterMap (repRef st.table 0) = [] := by
    simp [reps, List.filterMap_map, repRef]
  have each : ∀ p ∈ reps.zip lines, RepFor st.table 0 p.1 p.2 := by
    intro p hp
    simp only [reps, List.zip_map_left, List.mem_map] at hp
    obtain ⟨⟨l, l'⟩, mem, rfl⟩ := hp
    have e : l = l' := mem_zip_self lines _ mem
    subst e
    exact ⟨fun h => h, rfl, rfl⟩
  have := Exchange.encoded (st := st) (sid := sid) (lines := lines) (base := 0) (reps := reps)
    (by simp [reps]) each (by rw [refs]; exact blockingOk_zero h)
  rw [refs] at this
  exact ⟨_, this⟩

/-! ### The blocked-stream limit holds along every history -/

def counted (st : EncoderState) : List Nat :=
  (st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map (·.stream)

theorem afterSend_counted (st : EncoderState) (i : EncoderInstr) :
    counted (st.afterSend i) = counted st ∧ (st.afterSend i).blockedStreams = st.blockedStreams := by
  unfold EncoderState.afterSend
  split <;> exact ⟨rfl, rfl⟩

theorem afterSection_within {st : EncoderState} {sid : Nat} {refs : List Nat} (h : WithinBlockedLimit st)
    (ok : st.blockingOk sid (requiredInsertCount refs)) : WithinBlockedLimit (st.afterSection sid refs) := by
  unfold EncoderState.afterSection
  simp only
  split
  · exact h
  rename_i nz
  unfold EncoderState.blockingOk at ok
  simp only at ok
  unfold WithinBlockedLimit blockedIds
  simp only [List.filter_append, List.map_append]
  by_cases gt : requiredInsertCount refs > st.knownReceived
  · have keep : (List.filter (fun o => !o.cancelled && decide (o.required > st.knownReceived))
        [{ stream := sid, required := requiredInsertCount refs, references := refs : Outstanding }]).map
        (·.stream) = [sid] := by simp [gt]
    rw [keep, List.eraseDups_append]
    by_cases mem : sid ∈ (st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map (·.stream)
    · have : [sid].removeAll ((st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map (·.stream)) = [] := by
        simp [List.removeAll, mem]
      rw [this, List.eraseDups_nil, List.append_nil]
      have mem' := List.mem_eraseDups.mpr mem
      simp only [gt, true_and, mem', not_true_eq_false, ↓reduceIte] at ok
      exact ok
    · have : [sid].removeAll ((st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map (·.stream)) = [sid] := by
        simp [List.removeAll, mem]
      rw [this]
      have mem' : sid ∉ ((st.outstanding.filter (fun o => !o.cancelled && o.required > st.knownReceived)).map (·.stream)).eraseDups :=
        fun h => mem (List.mem_eraseDups.mp h)
      simp only [gt, true_and, mem', not_false_eq_true, ↓reduceIte, List.length_cons] at ok
      simp only [List.length_append]
      have : [sid].eraseDups = [sid] := rfl
      rw [this]
      simpa using ok
  · have drop : (List.filter (fun o => !o.cancelled && decide (o.required > st.knownReceived))
        [{ stream := sid, required := requiredInsertCount refs, references := refs : Outstanding }]).map
        (·.stream) = [] := by simp [gt]
    rw [drop, List.append_nil]
    simp only [gt, false_and, ↓reduceIte] at ok
    exact ok

theorem feedback_counted {st next : EncoderState} {i : DecoderInstr} (h : applyDecoderInstr st i = some next) :
    (∀ x ∈ counted next, x ∈ counted st) ∧ next.blockedStreams = st.blockedStreams := by
  cases i with
  | sectionAck sid =>
    simp only [applyDecoderInstr] at h
    split at h
    · cases h
    · rename_i o found
      cases h
      refine ⟨?_, rfl⟩
      intro x hx
      simp only [counted, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hx ⊢
      obtain ⟨o', ⟨mem, c, gt⟩, rfl⟩ := hx
      exact ⟨o', ⟨List.mem_of_mem_erase mem, c, by omega⟩, rfl⟩
  | streamCancel sid =>
    simp only [applyDecoderInstr, Option.some.injEq] at h
    subst h
    refine ⟨?_, rfl⟩
    intro x hx
    simp only [counted, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_true_eq] at hx ⊢
    obtain ⟨o', ⟨⟨o, mo, ho⟩, c, gt⟩, rfl⟩ := hx
    subst ho
    split at c
    · simp [Outstanding.cancel] at c
    · rename_i ne
      simp only [ne] at gt
      exact ⟨o, ⟨mo, c, by simpa using gt⟩, by simp [ne]⟩
  | insertCountIncrement k =>
    simp only [applyDecoderInstr] at h
    split at h
    · cases h
    · cases h
      refine ⟨?_, rfl⟩
      intro x hx
      simp only [counted, List.mem_map, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
        decide_eq_true_eq] at hx ⊢
      obtain ⟨o', ⟨mem, c, gt⟩, rfl⟩ := hx
      exact ⟨o', ⟨mem, c, by omega⟩, rfl⟩

theorem step_within {lim : Limits} {st st' : EncoderState} {e : EncoderEvent}
    (step : EncoderStep lim st e st') (h : WithinBlockedLimit st)
    (noReduce : ∀ c b, e = .settings c b → st.blockedStreams ≤ b) :
    WithinBlockedLimit st' ∧ (e.isSettings = false → st'.blockedStreams = st.blockedStreams) := by
  cases step with
  | settings ok =>
    rename_i c b
    exact ⟨Nat.le_trans h (noReduce c b rfl), by simp [EncoderEvent.isSettings]⟩
  | instruction may octets =>
    rename_i i _
    obtain ⟨c, b⟩ := afterSend_counted st i
    exact ⟨by unfold WithinBlockedLimit blockedIds; rw [← counted, c, b]; exact h, fun _ => b⟩
  | insertField may octets =>
    rename_i _ i _
    obtain ⟨c, b⟩ := afterSend_counted st i
    exact ⟨by unfold WithinBlockedLimit blockedIds; rw [← counted, c, b]; exact h, fun _ => b⟩
  | «section» enc =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ok, _⟩ := enc
    refine ⟨afterSection_within h ok, fun _ => ?_⟩
    unfold EncoderState.afterSection; simp only; split <;> rfl
  | feedback parse apply =>
    obtain ⟨sub, b⟩ := feedback_counted apply
    refine ⟨?_, fun _ => b⟩
    unfold WithinBlockedLimit blockedIds
    rw [b]
    exact Nat.le_trans (eraseDups_length_le _ _ _ (Nat.le_refl _) sub) h

theorem run_within {lim : Limits} :
    ∀ {st fin : EncoderState} {events : List EncoderEvent}, EncoderRun lim st events fin →
      WithinBlockedLimit st → (∀ c b, EncoderEvent.settings c b ∈ events → st.blockedStreams ≤ b) →
      (events.filter EncoderEvent.isSettings).length ≤ 1 → WithinBlockedLimit fin
  | _, _, _, .nil, h, _, _ => h
  | _, _, e :: es, .cons step rest, h, noReduce, once => by
    obtain ⟨within, keep⟩ := step_within step h (fun c b he => noReduce c b (by rw [he]; exact List.mem_cons_self))
    refine run_within rest within ?_ ?_
    · intro c b hb
      cases hs : e.isSettings
      · rw [keep hs]; exact noReduce c b (List.mem_cons_of_mem _ hb)
      · have : (es.filter EncoderEvent.isSettings).length ≥ 1 :=
          List.length_pos_of_mem (a := EncoderEvent.settings c b)
            (List.mem_filter.mpr ⟨hb, rfl⟩)
        rw [List.filter_cons_of_pos hs, List.length_cons] at once
        omega
    · refine Nat.le_trans ?_ once
      rw [List.filter_cons]
      split <;> simp

/-- Section 2.1 and RFC 9114 Section 7.2.4.2: along every encoder history
whose SETTINGS does not reduce the blocked-stream limit the encoder started
from, the encoder can always send any field lines on any stream. Without
0-RTT the starting limit is the default zero (RFC 9204 Section 5). -/
theorem encoder_never_stuck {lim : Limits} {remembered : Option RememberedSettings}
    {events : List EncoderEvent} {st : EncoderState}
    (trace : EncoderTrace lim remembered events st)
    (noReduce : ∀ c b, EncoderEvent.settings c b ∈ events → initialBlockedStreams remembered ≤ b)
    (sid : Nat) (lines : List FieldLine) :
    ∃ bytes, EncoderStep lim st (.section sid lines bytes) st := by
  have within := run_within trace.2 (by simp [WithinBlockedLimit, blockedIds, EncoderState.initial])
    (by simpa [EncoderState.initial] using noReduce) trace.1
  obtain ⟨bytes, enc⟩ := section_possible within sid lines
  refine ⟨bytes, ?_⟩
  have := EncoderStep.section (lim := lim) enc
  simpa [EncoderState.afterSection, requiredInsertCount] using this

/-- Without 0-RTT the encoder starts from the default limit zero, so no
SETTINGS reduces it, and the encoder is never stuck. -/
theorem encoder_never_stuck_default {lim : Limits} {events : List EncoderEvent} {st : EncoderState}
    (trace : EncoderTrace lim none events st) (sid : Nat) (lines : List FieldLine) :
    ∃ bytes, EncoderStep lim st (.section sid lines bytes) st :=
  encoder_never_stuck trace (fun _ _ _ => Nat.zero_le _) sid lines

/-- The rule of RFC 9114 Section 7.2.4.2 is needed: if a SETTINGS frame
reduced the blocked-stream limit below the streams already counted as
possibly blocked, the QPACK rules alone would allow no further section. -/
theorem ite_length_pos {c : Prop} [Decidable c] (x : Nat) (L : List Nat) (h : 0 < L.length) :
    0 < (if c then x :: L else L).length := by
  split <;> simp_all

def overLimit : EncoderState where
  maxTableCapacity := 220
  blockedStreams := 0
  table := b2Table
  outstanding := [⟨4, 2, [0, 1], false⟩]

theorem reduced_blocked_limit_stuck (sid : Nat) (lines : List FieldLine) (bytes : Bytes)
    (st' : EncoderState) : ¬ EncoderStep floorLimits overLimit (.section sid lines bytes) st' := by
  intro step
  cases step with
  | «section» enc =>
    obtain ⟨_, _, _, _, _, _, _, _, _, ok, _⟩ := enc
    unfold EncoderState.blockingOk at ok
    simp only [overLimit] at ok
    exact absurd ok (Nat.not_le.mpr (ite_length_pos _ _ (List.length_pos_of_mem (a := 4)
      (List.mem_eraseDups.mpr (by decide)))))

/-! ## The premises can hold -/

/-- `resume_when_inserts_arrive`: in the Appendix B exchange the section on
stream 4 is held, and both its inserts have arrived. -/
example : Exchange.held4 ∈ Exchange.d5.blocked ∧
    ∀ b' ∈ Exchange.d5.blocked, b'.streamId = Exchange.held4.streamId →
      b'.ric ≤ Exchange.d5.table.insertCount := by
  refine ⟨by decide, ?_⟩
  intro b' hb' _
  simp only [Exchange.d5, Exchange.d3, Exchange.d2, Exchange.d0, List.mem_singleton] at hb'
  subst hb'
  decide +kernel

/-- `encoder_never_stuck_default`: the Appendix B encoder history is one
without 0-RTT, and after it the encoder can send any section. -/
example : ∃ bytes, EncoderStep floorLimits Exchange.e13 (.section 12 [Exchange.custom] bytes) Exchange.e13 :=
  encoder_never_stuck_default ⟨by decide, Exchange.encoder_run⟩ 12 [Exchange.custom]

end Qpack.Properties.Progress
