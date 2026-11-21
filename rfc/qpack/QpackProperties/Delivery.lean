import QpackProperties.Progress

set_option autoImplicit false

/-!
# QPACK: a field section the encoder sends is decoded to its field lines

RFC 9204's promise to its user: a field section an encoder sends is decoded
by the decoder to the same field lines, in order (Sections 2.1 and 2.2), once
the decoder has the dynamic table state the section refers to (Section
2.2.1). `section_delivered` proves it for every section the encoder rules
allow (`RepFor`, Base, Required Insert Count as Section 2.1.2 defines it),
written with the encoder's shortest encodings, received by a decoder whose
table is the encoder's table at the time of sending, whose limits admit the
section's integers and strings (Section 7.4), and which holds no section of
that stream. The decoded lines have the input lines' names and values, in
order, and every line that must stay never-indexed is marked so (Sections
4.5.4 and 7.1.3). The Required Insert Count is reconstructed from its
modular encoding (Section 4.5.1.1) because the encoder's table never holds
more entries than its capacity allows (`size_le_capacity`).
-/

namespace Qpack.Properties.Delivery

open Qpack

/-! ## Resolving what the encoder looked up -/

theorem resolveFieldRef_of_lookup {t : DynTable} {ric base : Nat} {r : FieldRef} {e : Entry}
    {a : Option Nat} (h : lookupFieldRef t base r = some (e, a)) (below : ∀ x, a = some x → x < ric) :
    resolveFieldRef t ric base r = .ok (e, a) := by
  cases r with
  | static i =>
    simp only [lookupFieldRef, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨e', he, rfl, rfl⟩ := h
    simp [resolveFieldRef, he]
  | relative i =>
    simp only [lookupFieldRef] at h
    split at h
    · rename_i lt
      obtain ⟨e', he, heq⟩ := Option.map_eq_some_iff.mp h
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      have := below _ rfl
      simp [resolveFieldRef, resolveFieldRef.resolveAbs, lt, he, Nat.not_le.mpr this]
    · cases h
  | postBase i =>
    simp only [lookupFieldRef] at h
    obtain ⟨e', he, heq⟩ := Option.map_eq_some_iff.mp h
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, rfl⟩ := heq
    have := below _ rfl
    simp [resolveFieldRef, resolveFieldRef.resolveAbs, he, Nat.not_le.mpr this]

/-- The line a decoder gets for a representation agrees with the line the
encoder chose it for: same name and value, and the N bit kept. -/
def Agrees (sent got : FieldLine) : Prop :=
  got.name = sent.name ∧ got.value = sent.value ∧ (sent.neverIndex = true → got.neverIndex = true)

theorem resolveRep_of_repFor {t : DynTable} {ric base : Nat} {rep : Rep} {l : FieldLine}
    (h : RepFor t base rep l) (below : ∀ x, repRef t base rep = some x → x < ric) :
    ∃ got, resolveRep t ric base rep = .ok (got, repRef t base rep) ∧ Agrees l got := by
  cases rep with
  | indexed r =>
    obtain ⟨nf, e, a, hl, hn, hv⟩ := h
    have hr : repRef t base (.indexed r) = a := by simp [repRef, hl]
    rw [hr] at below ⊢
    refine ⟨⟨e.name, e.value, false⟩, ?_, hn, hv, fun h => absurd h (by simp [nf])⟩
    simp [resolveRep, resolveFieldRef_of_lookup hl below]
  | literalRef n r v =>
    obtain ⟨nb, hv, e, a, hl, hn⟩ := h
    have hr : repRef t base (.literalRef n r v) = a := by simp [repRef, hl]
    rw [hr] at below ⊢
    refine ⟨⟨e.name, v, n⟩, ?_, hn, hv, nb⟩
    simp [resolveRep, resolveFieldRef_of_lookup hl below]
  | literal n name v =>
    obtain ⟨nb, hname, hv⟩ := h
    exact ⟨⟨name, v, n⟩, by simp [resolveRep, repRef], hname, hv, nb⟩

/-! ## Reading the representations -/

theorem encode_ne_nil (rep : Rep) : rep.encode false false ≠ [] := by
  cases rep with
  | indexed r => cases r <;> simp [Rep.encode, intEncode_eq]
  | literalRef n r v => cases r <;> simp [Rep.encode, intEncode_eq]
  | literal n name v => simp [Rep.encode, strEncode_eq]

def needOf (need : Nat) (refs : List Nat) : Nat := refs.foldl (fun m a => max m (a + 1)) need

theorem go_encoded (lim : Limits) (t : DynTable) (ric base : Nat) (req : Bool) :
    ∀ (reps : List Rep) (lines : List FieldLine) (fuel : Nat) (acc : List FieldLine) (need : Nat),
      reps.length = lines.length → reps.length < fuel →
      (∀ p ∈ reps.zip lines, RepFor t base p.1 p.2) →
      (∀ r ∈ reps, RepFits lim false false r) →
      (∀ x ∈ reps.filterMap (repRef t base), x < ric) →
      ∃ got, decodeLines.go lim t ric base req fuel acc need
          (reps.map fun r => r.encode false false).flatten =
          .ok (acc.reverse ++ got, needOf need (reps.filterMap (repRef t base))) ∧
        got.length = lines.length ∧ ∀ p ∈ lines.zip got, Agrees p.1 p.2
  | [], [], fuel, acc, need, _, hf, _, _, _ => by
    cases fuel with
    | zero => cases hf
    | succ f => exact ⟨[], by simp [decodeLines.go, needOf], rfl, by simp⟩
  | [], _ :: _, _, _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _, _, _, _ => by simp at hl
  | rep :: reps, l :: lines, fuel, acc, need, hl, hf, each, fits, below => by
    cases fuel with
    | zero => cases hf
    | succ f =>
      have hrep : RepFor t base rep l := each (rep, l) (by simp)
      have hbelow : ∀ x, repRef t base rep = some x → x < ric := by
        intro x hx; apply below; simp [hx]
      obtain ⟨got, hres, agree⟩ := resolveRep_of_repFor hrep hbelow
      have parse := Properties.parseRep_encode lim rep false false
        ((reps.map fun r => r.encode false false).flatten) (fits rep (by simp))
      obtain ⟨rest, ih1, ih2, ih3⟩ := go_encoded lim t ric base req reps lines f (got :: acc)
        (match repRef t base rep with | some a => max need (a + 1) | none => need)
        (by simpa using hl) (by simp at hf; omega)
        (fun p hp => each p (by simp [hp]))
        (fun r hr => fits r (by simp [hr]))
        (fun x hx => below x (by
          rw [List.filterMap_cons]; split <;> simp [hx]))
      refine ⟨got :: rest, ?_, by simp [ih2], ?_⟩
      · have ne := encode_ne_nil rep
        simp only [List.map_cons, List.flatten_cons]
        unfold decodeLines.go
        rw [ite_eq_right (by simp [ne])]
        simp only [parse, hres]
        refine ih1.trans ?_
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
        congr 2
        simp only [needOf, List.filterMap_cons]
        split <;> rename_i h <;> simp [h]
      · intro p hp
        simp only [List.zip_cons_cons, List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact agree
        · exact ih3 p hp

/-! ## The encoder's table respects its capacity -/

theorem insert_eq (t : DynTable) (e : Entry) :
    t.insert e = { t with
      insertCount := t.insertCount + 1
      entries := e :: evictUntil (t.capacity - e.size) t.entries } := rfl

theorem setCapacity_eq (t : DynTable) (c : Nat) :
    t.setCapacity c = { t with capacity := c, entries := evictUntil c t.entries } := rfl

/-- Section 3.2.1 and 3.2.2: the table's size is within its capacity. -/
def Fits (t : DynTable) : Prop := (t.entries.map Entry.size).sum ≤ t.capacity

theorem evictOldest_fits (limit : Nat) : ∀ es : List Entry, ((evictOldest limit es).map Entry.size).sum ≤ limit
  | [] => by simp [evictOldest]
  | oldest :: newer => by
    unfold evictOldest
    split
    · assumption
    · exact evictOldest_fits limit newer

theorem evictUntil_fits (limit : Nat) (es : List Entry) :
    ((evictUntil limit es).map Entry.size).sum ≤ limit := by
  unfold evictUntil
  rw [List.map_reverse, List.sum_reverse]
  exact evictOldest_fits limit _

theorem insert_fits {t : DynTable} {e : Entry} (fits : e.size ≤ t.capacity) : Fits (t.insert e) := by
  rw [insert_eq t e]
  unfold Fits
  simp only [List.map_cons, List.sum_cons]
  have := evictUntil_fits (t.capacity - e.size) t.entries
  omega

theorem setCapacity_fits (t : DynTable) (c : Nat) : Fits (t.setCapacity c) := by
  rw [setCapacity_eq]
  exact evictUntil_fits c t.entries

/-- The encoder's table fits its capacity, and its capacity is within the
decoder's maximum (Section 3.2.3). -/
def TableOk (st : EncoderState) : Prop := Fits st.table ∧ st.table.capacity ≤ st.maxTableCapacity

theorem afterSend_ok {st : EncoderState} (h : TableOk st) (i : EncoderInstr) : TableOk (st.afterSend i) := by
  unfold EncoderState.afterSend
  split
  · rename_i t ht
    unfold applyEncoderInstr at ht
    cases i with
    | setCapacity c =>
      simp only at ht
      split at ht
      · rename_i hc
        cases ht
        refine ⟨setCapacity_fits _ _, ?_⟩
        rw [setCapacity_eq]; exact hc
      · cases ht
    | _ =>
      simp only at ht
      split at ht
      · cases ht
      · split at ht
        · rename_i e _ fits
          cases ht
          refine ⟨insert_fits fits, ?_⟩
          rw [insert_eq _ _]; exact h.2
        · cases ht
  · exact h

theorem applyDecoderInstr_keeps {st next : EncoderState} {i : DecoderInstr}
    (apply : applyDecoderInstr st i = some next) :
    next.table = st.table ∧ next.maxTableCapacity = st.maxTableCapacity := by
  cases i with
  | sectionAck sid =>
    simp only [applyDecoderInstr] at apply
    split at apply
    · cases apply
    · cases apply; exact ⟨rfl, rfl⟩
  | streamCancel sid => simp only [applyDecoderInstr, Option.some.injEq] at apply; subst apply; exact ⟨rfl, rfl⟩
  | insertCountIncrement k =>
    simp only [applyDecoderInstr] at apply
    split at apply
    · cases apply
    · cases apply; exact ⟨rfl, rfl⟩

theorem step_ok {lim : Limits} {st st' : EncoderState} {e : EncoderEvent} (step : EncoderStep lim st e st')
    (h : TableOk st) : TableOk st' := by
  cases step with
  | settings ok =>
    rename_i c b
    refine ⟨h.1, ?_⟩
    rcases ok with z | same
    · have := h.2; simp only at this ⊢; omega
    · simp only [same, Option.getD_some]; exact h.2
  | instruction => exact afterSend_ok h _
  | insertField => exact afterSend_ok h _
  | «section» =>
    unfold EncoderState.afterSection; simp only; split
    · exact h
    · exact h
  | feedback parse apply =>
    obtain ⟨k1, k2⟩ := applyDecoderInstr_keeps apply
    unfold TableOk; rw [k1, k2]; exact h

theorem run_ok {lim : Limits} : ∀ {st fin : EncoderState} {events : List EncoderEvent},
    EncoderRun lim st events fin → TableOk st → TableOk fin
  | _, _, _, .nil, h => h
  | _, _, _, .cons step rest, h => run_ok rest (step_ok step h)

/-- Every encoder state a history reaches has its table within its capacity. -/
theorem size_le_capacity {lim : Limits} {rem : Option RememberedSettings} {events : List EncoderEvent}
    {st : EncoderState} (trace : EncoderTrace lim rem events st) : TableOk st :=
  run_ok trace.2 ⟨by simp [Fits, EncoderState.initial], by simp [EncoderState.initial]⟩

/-! ## The Required Insert Count window -/

theorem entries_le (t : DynTable) (cap : Nat) (fits : Fits t) (hc : t.capacity ≤ cap) :
    t.entries.length ≤ maxEntries cap := by
  unfold maxEntries
  rw [Nat.le_div_iff_mul_le (by decide)]
  have each : ∀ es : List Entry, es.length * 32 ≤ (es.map Entry.size).sum := by
    intro es
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Entry.size]
      omega
  have := each t.entries
  unfold Fits at fits
  omega

theorem foldl_max_cases : ∀ (refs : List Nat) (m : Nat),
    refs.foldl (fun m a => max m (a + 1)) m = m ∨
      ∃ a ∈ refs, refs.foldl (fun m a => max m (a + 1)) m = a + 1
  | [], m => Or.inl rfl
  | a :: refs, m => by
    simp only [List.foldl_cons]
    rcases foldl_max_cases refs (max m (a + 1)) with h | ⟨b, hb, h⟩
    · rw [h]
      by_cases e : m ≤ a + 1
      · exact Or.inr ⟨a, List.mem_cons_self, by omega⟩
      · exact Or.inl (by omega)
    · exact Or.inr ⟨b, List.mem_cons_of_mem _ hb, h⟩

theorem repRef_getAbs {t : DynTable} {base a : Nat} {rep : Rep} (h : repRef t base rep = some a) :
    ∃ e, t.getAbs a = some e := by
  cases rep with
  | literal => simp [repRef] at h
  | indexed r | literalRef _ r _ =>
    simp only [repRef, Option.bind_eq_some_iff] at h
    obtain ⟨⟨e, a'⟩, hl, ha⟩ := h
    simp only at ha; subst ha
    cases r with
    | static i => simp [lookupFieldRef] at hl
    | relative i =>
      simp only [lookupFieldRef] at hl
      split at hl
      · obtain ⟨e', he, heq⟩ := Option.map_eq_some_iff.mp hl
        simp only [Prod.mk.injEq, Option.some.injEq] at heq
        rw [← heq.2]; exact ⟨e', he⟩
      · cases hl
    | postBase i =>
      simp only [lookupFieldRef] at hl
      obtain ⟨e', he, heq⟩ := Option.map_eq_some_iff.mp hl
      simp only [Prod.mk.injEq, Option.some.injEq] at heq
      rw [← heq.2]; exact ⟨e', he⟩

theorem getAbs_recent {t : DynTable} {a : Nat} {e : Entry} (h : t.getAbs a = some e) :
    t.insertCount < a + 1 + t.entries.length := by
  rw [DynTable.getAbs_eq_entry] at h
  split at h
  · rename_i lt
    have := (List.getElem?_eq_some_iff.mp h).1
    omega
  · cases h

theorem le_foldl_max : ∀ (refs : List Nat) (m a : Nat), a ∈ refs →
    a + 1 ≤ refs.foldl (fun m a => max m (a + 1)) m
  | [], _, _, h => by cases h
  | b :: refs, m, a, h => by
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · have : ∀ (l : List Nat) (k : Nat), k ≤ l.foldl (fun m a => max m (a + 1)) k := by
        intro l; induction l with
        | nil => intro k; exact Nat.le_refl _
        | cons c l ih => intro k; exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
      exact Nat.le_trans (Nat.le_max_right _ _) (this refs _)
    · exact le_foldl_max refs _ a h

theorem flatten_length_ge : ∀ (reps : List Rep),
    reps.length ≤ (reps.map fun r => r.encode false false).flatten.length
  | [] => by simp
  | r :: reps => by
    have := encode_ne_nil r
    have := List.length_pos_iff.mpr this
    have := flatten_length_ge reps
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons]
    omega

/-- RFC 9204 Sections 2.1, 2.2, 2.2.1, 4.5: a field section the encoder rules
allow, written with the shortest encodings, is decoded by a decoder that
shares the encoder's dynamic table and holds no section of that stream: to
the Required Insert Count the encoder used, and to the input lines' names and
values in order, with every never-indexed line still marked. -/
theorem section_delivered (lim : Limits) (pol : DecoderPolicy) {st : EncoderState} (ok : TableOk st)
    {dst : DecoderState} {sid : Nat} {lines : List FieldLine} {base : Nat} {reps : List Rep}
    (len : reps.length = lines.length) (each : ∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2)
    (fits : ∀ r ∈ reps, Properties.RepFits lim false false r)
    (small : st.table.insertCount + 1 < 2 ^ 62) (smallBase : base < 2 ^ 62)
    (same : dst.table = st.table) (cap : dst.maxTableCapacity = st.maxTableCapacity)
    (notHeld : sid ∉ streamIds dst.blocked) :
    ∃ got, decodeSection lim pol dst sid
        (Exchange.sectionBytes st.maxTableCapacity
          (requiredInsertCount (reps.filterMap (repRef st.table base))) base reps) =
        .decoded (requiredInsertCount (reps.filterMap (repRef st.table base))) got ∧
      got.length = lines.length ∧ ∀ p ∈ lines.zip got, Agrees p.1 p.2 := by
  generalize hrefs : reps.filterMap (repRef st.table base) = refs
  generalize hric : requiredInsertCount refs = ric
  have refsLt : ∀ a ∈ refs, a < st.table.insertCount := by
    intro a ha; rw [← hrefs] at ha
    obtain ⟨rep, -, hr⟩ := List.mem_filterMap.mp ha
    exact Progress.repRef_lt hr
  have ricLe : ric ≤ st.table.insertCount := by
    rw [← hric]; exact Progress.foldl_max_le _ refs 0 (Nat.zero_le _) refsLt
  have below : ∀ x ∈ refs, x < ric := by
    intro x hx; rw [← hric]; have := le_foldl_max refs 0 x hx; unfold requiredInsertCount; omega
  -- The representations.
  let body := (reps.map fun r => r.encode false false).flatten
  obtain ⟨got, hgo, hlen, hagree⟩ := go_encoded lim st.table ric base (isRequestStream sid) reps lines
    (body.length + 1) [] 0 len (Nat.lt_succ_of_le (flatten_length_ge reps)) each fits
    (by rw [hrefs]; exact below)
  refine ⟨got, ?_, hlen, hagree⟩
  have lines_ok : decodeLines lim st.table ric base body (isRequestStream sid) = .ok (got, ric) := by
    unfold decodeLines
    rw [hgo, hrefs]
    simp only [List.reverse_nil, List.nil_append, needOf]
    rw [← hric]; rfl
  have body_ok : decodeBody lim pol st.table ric base body (isRequestStream sid) = .decoded ric got := by
    unfold decodeBody
    rw [lines_ok]
    simp
  -- The prefix.
  let enc := encodeRequiredInsertCount st.maxTableCapacity ric
  have encSmall : enc < 2 ^ 62 := by
    simp only [enc, encodeRequiredInsertCount]
    split
    · decide
    · have := Nat.mod_le ric (2 * maxEntries st.maxTableCapacity); omega
  have ricDecoded : decodeRequiredInsertCount dst.maxTableCapacity dst.table.insertCount enc = some ric := by
    rw [cap, same]
    by_cases z : ric = 0
    · subst z; exact Properties.decodeRequiredInsertCount_zero _ _
    · have hpos : 0 < ric := Nat.pos_of_ne_zero z
      rcases foldl_max_cases refs 0 with h0 | ⟨a, ha, ha1⟩
      · exact absurd (by rw [← hric]; exact h0) z
      · rw [← hrefs] at ha
        obtain ⟨rep, -, hr⟩ := List.mem_filterMap.mp ha
        obtain ⟨e, he⟩ := repRef_getAbs hr
        have recent := getAbs_recent he
        have count := entries_le st.table st.maxTableCapacity ok.1 ok.2
        have ricEq : ric = a + 1 := by rw [← hric]; exact ha1
        exact Properties.decodeRequiredInsertCount_encode _ _ _ (by
          have : 0 < st.table.entries.length := by omega
          omega) hpos (by omega) (by omega)
  have encFits := Properties.intFits_floor lim .requiredInsertCount 8 encSmall
  by_cases sign : ric ≤ base
  · have δSmall : base - ric < 2 ^ 62 := by omega
    have δFits := Properties.intFits_floor lim .deltaBase 7 δSmall
    have bytesEq : Exchange.sectionBytes st.maxTableCapacity ric base reps =
        Properties.intHead 8 0 enc :: (Properties.intTail 8 enc ++
          (Properties.intHead 7 0 (base - ric) :: (Properties.intTail 7 (base - ric) ++ body))) := by
      simp [Exchange.sectionBytes, encodePrefix, Properties.intEncode_eq, sign, enc, body]
    have hd := Properties.intHead_toNat (n := 7) (hi := 0) (v := base - ric) (by decide) (by decide) (by decide)
    rw [bytesEq]
    unfold decodeSection
    simp only
    rw [Properties.readInt_intEncode lim .requiredInsertCount (n := 8) (hi := 0) _ (by decide) (by decide)
      (by decide) encFits.1 encFits.2]
    simp only
    rw [ricDecoded]
    simp only
    rw [Properties.readInt_intEncode lim .deltaBase (n := 7) (hi := 0) _ (by decide) (by decide)
      (by decide) δFits.1 δFits.2]
    simp only
    have sb : ¬ (Properties.intHead 7 0 (base - ric)).toNat ≥ 0x80 := by rw [hd]; omega
    simp only [decodeBase, sb, decide_false, Bool.false_eq_true, ↓reduceIte]
    rw [show ric + (base - ric) = base by omega, same]
    rw [ite_eq_right (fun h => h.elim (fun h => absurd h (by omega)) notHeld)]
    exact body_ok
  · have δSmall : ric - base - 1 < 2 ^ 62 := by omega
    have δFits := Properties.intFits_floor lim .deltaBase 7 δSmall
    have bytesEq : Exchange.sectionBytes st.maxTableCapacity ric base reps =
        Properties.intHead 8 0 enc :: (Properties.intTail 8 enc ++
          (Properties.intHead 7 0x80 (ric - base - 1) :: (Properties.intTail 7 (ric - base - 1) ++ body))) := by
      simp [Exchange.sectionBytes, encodePrefix, Properties.intEncode_eq, sign, enc, body]
    have hd := Properties.intHead_toNat (n := 7) (hi := 0x80) (v := ric - base - 1) (by decide) (by decide)
      (by decide)
    rw [bytesEq]
    unfold decodeSection
    simp only
    rw [Properties.readInt_intEncode lim .requiredInsertCount (n := 8) (hi := 0) _ (by decide) (by decide)
      (by decide) encFits.1 encFits.2]
    simp only
    rw [ricDecoded]
    simp only
    rw [Properties.readInt_intEncode lim .deltaBase (n := 7) (hi := 0x80) _ (by decide) (by decide)
      (by decide) δFits.1 δFits.2]
    simp only
    have sb : (Properties.intHead 7 0x80 (ric - base - 1)).toNat ≥ 0x80 := by rw [hd]; omega
    have nle : ¬ ric ≤ ric - base - 1 := by omega
    simp only [decodeBase, sb, decide_true, nle, ↓reduceIte]
    rw [show ric - (ric - base - 1) - 1 = base by omega, same]
    rw [ite_eq_right (fun h => h.elim (fun h => absurd h (by omega)) notHeld)]
    exact body_ok

/-- The same for every encoder state an encoder history reaches. -/
theorem delivered_after_trace (lim : Limits) (pol : DecoderPolicy) {rem : Option RememberedSettings}
    {events : List EncoderEvent} {st : EncoderState} (trace : EncoderTrace lim rem events st)
    {dst : DecoderState} {sid : Nat} {lines : List FieldLine} {base : Nat} {reps : List Rep}
    (len : reps.length = lines.length) (each : ∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2)
    (fits : ∀ r ∈ reps, Properties.RepFits lim false false r)
    (small : st.table.insertCount + 1 < 2 ^ 62) (smallBase : base < 2 ^ 62)
    (same : dst.table = st.table) (cap : dst.maxTableCapacity = st.maxTableCapacity)
    (notHeld : sid ∉ streamIds dst.blocked) :
    ∃ got, decodeSection lim pol dst sid
        (Exchange.sectionBytes st.maxTableCapacity
          (requiredInsertCount (reps.filterMap (repRef st.table base))) base reps) =
        .decoded (requiredInsertCount (reps.filterMap (repRef st.table base))) got ∧
      got.length = lines.length ∧ ∀ p ∈ lines.zip got, Agrees p.1 p.2 :=
  section_delivered lim pol (size_le_capacity trace) len each fits small smallBase same cap notHeld

/-- The premises hold with dynamic references: Appendix B.4's section on
stream 8 (relative references to absolute 3 and 2, and a static one), sent
by the encoder after the duplicate and decoded by the decoder holding the same
table. -/
example : ∃ got, decodeSection floorLimits strictPolicy Exchange.d10 8 Exchange.s8 = .decoded 4 got ∧
    got.length = 3 := by
  have h := section_delivered floorLimits strictPolicy (st := Exchange.e9) (dst := Exchange.d10) (sid := 8)
    (lines := [Exchange.authority, Exchange.pathRoot, Exchange.custom]) (base := 4) (reps := Exchange.reps8)
    ⟨by unfold Fits; decide +kernel, by decide +kernel⟩ rfl ?_ ?_ (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · obtain ⟨got, hd, hl, -⟩ := h
    have r : requiredInsertCount (List.filterMap (repRef Exchange.e9.table 4) Exchange.reps8) = 4 := by
      decide +kernel
    have b : Exchange.sectionBytes Exchange.e9.maxTableCapacity 4 4 Exchange.reps8 = Exchange.s8 := rfl
    rw [r, b] at hd
    exact ⟨got, hd, hl⟩
  · intro p hp
    simp only [Exchange.reps8, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨rfl, ⟨ascii ":authority", ascii "www.example.com"⟩, some 3, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii ":path", ascii "/"⟩, none, by decide +kernel, rfl, rfl⟩
    · exact ⟨rfl, ⟨ascii "custom-key", ascii "custom-value"⟩, some 2, by decide +kernel, rfl, rfl⟩
  · intro r hr
    simp only [Exchange.reps8, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl <;> exact Properties.intFits_floor _ _ _ (by decide)

/-! ## What delivery assumes of the decoder's limits

`section_delivered` assumes that every representation fits the decoder's
limits (`RepFits`). Integers need nothing more: every value below 2^62 fits
every decoder (Section 4.1.1, `Limits.value_floor`). String literals need the
decoder's string limit to reach them. Section 7.4 puts no floor on that limit,
only the SHOULD that it be "large enough to process the largest individual
field the HTTP implementation can be configured to accept"
(`Limits.CoversField`). Below: delivery holds for every decoder that meets
that SHOULD for the section's longest literal (`section_delivered_covers`),
and a decoder whose limit is shorter than a literal rejects the section, so
the assumption cannot be dropped. -/

/-- The index a field reference carries. -/
def refIndex : FieldRef → Nat
  | .static i | .relative i | .postBase i => i

/-- A representation whose indices are below 2^62 and whose string literals,
written with Huffman choices `h1` and `h2`, take at most `L` octets. -/
def RepWithin (L : Nat) (h1 h2 : Bool) : Rep → Prop
  | .indexed ref => refIndex ref < 2 ^ 62
  | .literalRef _ ref v => refIndex ref < 2 ^ 62 ∧ (Properties.strData h1 v).length ≤ L
  | .literal _ name v => (Properties.strData h1 name).length ≤ L ∧ (Properties.strData h2 v).length ≤ L

theorem strFits_of_covers {lim : Limits} {L : Nat} (cov : lim.CoversField L) (hL : L < 2 ^ 62) (N : Nat)
    (huff : Bool) (s : Bytes) (h : (Properties.strData huff s).length ≤ L) : Properties.StrFits lim N huff s :=
  ⟨Nat.le_trans h cov, Properties.intFits_floor lim .stringLength (N - 1) (by omega)⟩

/-- Section 7.4: a decoder whose limits meet the SHOULD for literals of `L`
octets accepts every representation within `L`. -/
theorem repFits_of_covers {lim : Limits} {L : Nat} (cov : lim.CoversField L) (hL : L < 2 ^ 62)
    {h1 h2 : Bool} (rep : Rep) (h : RepWithin L h1 h2 rep) : Properties.RepFits lim h1 h2 rep := by
  cases rep with
  | indexed ref => cases ref <;> exact Properties.intFits_floor _ _ _ h
  | literalRef n ref v =>
    cases ref <;> exact ⟨Properties.intFits_floor _ _ _ h.1, strFits_of_covers cov hL _ _ _ h.2⟩
  | literal n name v => exact ⟨strFits_of_covers cov hL _ _ _ h.1, strFits_of_covers cov hL _ _ _ h.2⟩

/-- `section_delivered` for every decoder whose limits meet the Section 7.4
SHOULD for the section's longest string literal, whatever else they are. -/
theorem section_delivered_covers (lim : Limits) (pol : DecoderPolicy) {L : Nat} (cov : lim.CoversField L)
    (hL : L < 2 ^ 62) {st : EncoderState} (ok : TableOk st)
    {dst : DecoderState} {sid : Nat} {lines : List FieldLine} {base : Nat} {reps : List Rep}
    (len : reps.length = lines.length) (each : ∀ p ∈ reps.zip lines, RepFor st.table base p.1 p.2)
    (within : ∀ r ∈ reps, RepWithin L false false r)
    (small : st.table.insertCount + 1 < 2 ^ 62) (smallBase : base < 2 ^ 62)
    (same : dst.table = st.table) (cap : dst.maxTableCapacity = st.maxTableCapacity)
    (notHeld : sid ∉ streamIds dst.blocked) :
    ∃ got, decodeSection lim pol dst sid
        (Exchange.sectionBytes st.maxTableCapacity
          (requiredInsertCount (reps.filterMap (repRef st.table base))) base reps) =
        .decoded (requiredInsertCount (reps.filterMap (repRef st.table base))) got ∧
      got.length = lines.length ∧ ∀ p ∈ lines.zip got, Agrees p.1 p.2 :=
  section_delivered lim pol ok len each (fun r hr => repFits_of_covers cov hL r (within r hr)) small
    smallBase same cap notHeld

/-- Appendix B.1's section (a literal of 11 octets) is delivered by every
decoder whose limits cover 11-octet literals, with any policy. -/
example (lim : Limits) (pol : DecoderPolicy) (cov : lim.CoversField 11) :
    ∃ got, decodeSection lim pol (DecoderState.initial 220 1) 0 Exchange.s0 = .decoded 0 got ∧
      got.length = 1 := by
  have h := section_delivered_covers lim pol cov (by decide) (st := Exchange.e1)
    (dst := DecoderState.initial 220 1) (sid := 0) (lines := [Exchange.pathIndex]) (base := 0)
    (reps := Exchange.reps0) ⟨by unfold Fits; decide, by decide⟩ rfl ?_ ?_ (by decide) (by decide) rfl rfl
    (by decide)
  · obtain ⟨got, hd, hl, -⟩ := h
    have r : requiredInsertCount (List.filterMap (repRef Exchange.e1.table 0) Exchange.reps0) = 0 := by
      decide +kernel
    have b : Exchange.sectionBytes Exchange.e1.maxTableCapacity 0 0 Exchange.reps0 = Exchange.s0 := rfl
    rw [r, b] at hd
    exact ⟨got, hd, hl⟩
  · intro p hp
    simp only [Exchange.reps0, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at hp
    subst hp
    exact ⟨fun h => absurd h (by decide), rfl, ⟨ascii ":path", ascii "/"⟩, none, by decide +kernel, rfl⟩
  · intro r hr
    simp only [Exchange.reps0, List.mem_singleton] at hr
    subst hr
    exact ⟨by decide, by decide +kernel⟩

/-- The assumption is needed: a decoder whose string limit is 10 octets
rejects that section, as Section 7.4 requires ("If an implementation
encounters a value larger than it is able to decode, this MUST be treated as a
stream error of type QPACK_DECOMPRESSION_FAILED if on a request stream"). -/
example : decodeSection { floorLimits with maxStringLength := 10 } strictPolicy (DecoderState.initial 220 1) 0
    Exchange.s0 = .error ⟨.decompressionFailed, .stream⟩ := by decide +kernel

end Qpack.Properties.Delivery
