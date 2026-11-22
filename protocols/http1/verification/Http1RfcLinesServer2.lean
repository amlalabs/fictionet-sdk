import Http1RfcLinesServer

/-! # The lines of a request head, in the words of the RFC spec: the verdicts

What `ref (srvLB lim)` reports when it settles a request head at its end,
past a size limit, or at an LF with no CR before it, and when it settles
nothing, each in the RFC spec's own terms (`HeadSplitAny`, `headComplete`,
`headerTooLargeAt`). -/

namespace Http1Rfc.Lines

open Http1Spec Http1Spec.Ref Http1Spec.Ref.HeadFacts Http1BridgeLinesFacts

set_option autoImplicit false

/-! ## The reference at its settled prefix -/

theorem ref_some {B : LB} {w : Bytes} {k : Nat} {v : Out} (h : first B w = some (k, v)) :
    ref B w = ⟨v, (linesAt B (w.take k) v).1, (linesAt B (w.take k) v).2⟩ := by
  unfold ref
  rw [h]

theorem ref_none {B : LB} {w : Bytes} (h : first B w = none) :
    ref B w = ⟨endVerdict B w, (linesAt B w (endVerdict B w)).1, (linesAt B w (endVerdict B w)).2⟩ := by
  unfold ref
  rw [h]

theorem endVerdict_cases (B : LB) (s : Bytes) :
    endVerdict B s = .tooLarge ∨ endVerdict B s = .more := by
  unfold endVerdict
  split
  · split
    · exact Or.inl rfl
    · exact Or.inr rfl
  · exact Or.inr rfl

theorem settledAt_some {B : LB} {w : Bytes} {k : Nat} {v : Out} (h : first B w = some (k, v)) :
    settledAt B w = k := by
  unfold settledAt; rw [h]

theorem settledAt_none {B : LB} {w : Bytes} (h : first B w = none) : settledAt B w = w.length := by
  unfold settledAt; rw [h]

/-- The settled prefix: an unsettled prefix and one octet more. -/
theorem settled (lim : Limits) (w : Bytes) (k : Nat) (v : Out)
    (h : first (srvLB lim) w = some (k, v)) :
    ∃ q x, w.take k = q ++ [x] ∧ q.length + 1 = k ∧ k ≤ w.length ∧ St lim q ∧
      (q ≠ [] → verdictAt (srvLB lim) q = none) ∧ verdictAt (srvLB lim) (q ++ [x]) = some v := by
  obtain ⟨h1, h2, h3, h4⟩ := (first_some_iff _ w k v).mp h
  have hk : k - 1 + 1 = k := by omega
  have ht := take_succ_eq w (k - 1) (by omega)
  rw [hk] at ht
  refine ⟨w.take (k - 1), _, ht, by simp; omega, h2,
    st_take lim w (k - 1) (by omega) (fun i hi1 hi2 => h4 i hi1 (by omega)), ?_, by rw [← ht]; exact h3⟩
  intro hne
  have : 1 ≤ k - 1 := by
    cases hq : k - 1 with
    | zero => rw [hq] at hne; simp at hne
    | succ _ => omega
  have := h4 (k - 1) this (by omega)
  exact this

/-- Unsettled octets: the reference read them all. -/
theorem unsettled (lim : Limits) (w : Bytes) (h : first (srvLB lim) w = none) : St lim w := by
  have hd := (first_none_iff _ w).mp h
  have := st_take lim w w.length (Nat.le_refl _) hd
  rwa [List.take_length] at this

/-! ## The size checks of the RFC reference on the reference's lines -/

theorem large_iff (lim : Limits) (ch : Choices) (hS : StrictServer ch) (s : Bytes) :
    headerTooLargeAt lim ch s ↔ headerTooLargeB lim ch s = true :=
  (headerTooLargeB_iff lim ch hS.lf hS.cr hS.ws hS.fold hS.nul hS.ctl s).symm

theorem not_complete_of (ch : Choices) {s : Bytes}
    (h : ∀ st fls rest, headOf ch true s ≠ .complete st fls rest) :
    headSectionLen ch s = (headFieldBytes ch s).length :=
  headSectionLen_incomplete h

/-- An unfinished head the reference has not settled: the RFC reference reads
it as unfinished, and its sizes are the reference's. -/
theorem open_large (lim : Limits) (ch : Choices) (hS : StrictServer ch) {q : Bytes}
    {ls : List Bytes} {t : Bytes} (hsp : split q = some (ls, t))
    (hfl : ∀ l ∈ fieldLines (srvLB lim) ls, l ≠ []) :
    (∀ st fls rest, headOf ch true q ≠ .complete st fls rest) ∧ headOf ch true q ≠ .bareLF ∧
    (headerTooLargeB lim ch q = true ↔
      started (srvLB lim) ls = true ∧
        (size (srvLB lim) ls t > lim.maxHeader ∨
          overLines lim.maxFieldLine false (fieldLines (srvLB lim) ls) = true ∨
          lineOver (srvLB lim) ls t = true)) := by
  have hl := (split_shape q ls t hsp).2.2
  have ht := (split_shape q ls t hsp).2.1
  obtain ⟨hns, hys⟩ := bridge_open lim ch hS hsp hfl
  cases hs : started (srvLB lim) ls with
  | false =>
    obtain ⟨hh, hb⟩ := hns hs
    refine ⟨fun _ _ _ e => (by rw [hh] at e; cases e), (by rw [hh]; simp), ?_⟩
    rw [headerTooLargeB_eq, not_complete_of ch (fun _ _ _ e => by rw [hh] at e; cases e), hb,
      fieldLineTooLongB_nil]
    simp
  | true =>
    obtain ⟨hh, hb⟩ := hys hs
    refine ⟨fun _ _ _ e => (by rw [hh] at e; cases e), (by rw [hh]; simp), ?_⟩
    rw [headerTooLargeB_eq, not_complete_of ch (fun _ _ _ e => by rw [hh] at e; cases e), hb]
    have hg := good_fieldLines lim ls hl hfl
    rw [fieldLineTooLongB_lines _ _ _ hg]
    obtain ⟨f, hf⟩ := fuel_pos (fieldLines (srvLB lim) ls) t hg
    rw [hf, go_open _ _ _ _ ht, ← lineOver_eq, size_srv lim ls t hs]
    simp [Bool.or_eq_true, List.length_append]

theorem headComplete_iff_of (ch : Choices) (hS : StrictServer ch) {s : Bytes}
    (h : ∀ st fls rest, headOf ch true s ≠ .complete st fls rest) : ¬ headComplete ch s := by
  rintro ⟨st, fls, rest, hsa⟩
  exact h st fls rest ((headOf_complete_iff ch hS.lf true _ _ _ _).mpr hsa)

theorem completable_of (ch : Choices) (hS : StrictServer ch) {s : Bytes}
    (h : headOf ch true s ≠ .bareLF) : ∃ ext, headComplete ch (s ++ ext) := by
  obtain ⟨ext, st, fls, rest, hsa⟩ := (headOf_completable_iff ch hS.lf true s).mpr h
  exact ⟨ext, st, fls, rest, hsa⟩

theorem not_completable_of (ch : Choices) (hS : StrictServer ch) {s : Bytes}
    (h : headOf ch true s = .bareLF) : ¬ ∃ ext, headComplete ch (s ++ ext) := by
  rintro ⟨ext, st, fls, rest, hsa⟩
  exact (headOf_completable_iff ch hS.lf true s).mp ⟨ext, st, fls, rest, hsa⟩ h

/-! ## The lines kept -/

theorem map_snd_zipIdx (g : Nat → Nat) : ∀ (l : List Bytes) (i : Nat),
    ((l.zipIdx i).map (fun (x : Bytes × Nat) => (g x.2, x.1))).map Prod.snd = l
  | [], _ => rfl
  | a :: l, i => by
    rw [List.zipIdx_cons, List.map_cons, List.map_cons, map_snd_zipIdx g l (i + 1)]

theorem placed_fields (B : LB) (ls : List Bytes) :
    (placed B ls).2.map Prod.snd = fieldLines B ls := by
  dsimp only [placed]
  exact map_snd_zipIdx (fun i => off ls (i + if B.startLine = true then skipped B ls + 1 else 0)) _ 0

theorem placed_start (lim : Limits) (ls : List Bytes) (hs : started (srvLB lim) ls = true) :
    (placed (srvLB lim) ls).1 =
      some (off ls (skipped (srvLB lim) ls), ls.getD (skipped (srvLB lim) ls) []) := by
  unfold placed
  simp [hs]

theorem linesAt_done (B : LB) {p : Bytes} {ls : List Bytes} {v : Out}
    (hsp : split p = some (ls ++ [[]], [])) (hs : started B ls = true)
    (hv : (∃ n, v = .done n) ∨ (∃ n, v = .doneOver n)) : linesAt B p v = placed B ls := by
  unfold linesAt
  rw [hsp]
  rcases hv with ⟨n, rfl⟩ | ⟨n, rfl⟩ <;> simp [hs]

/-! ## The end of the head (item 3) -/

/-- The reference ends the head after `n` octets: those are the octets the
reference read, they hold a complete head whose start-line and field lines are
the lines the reference kept, followed by the rest of `w`, and the head is past
the limits exactly when the reference says so. -/
theorem srv_done (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes) (n : Nat)
    (h : (ref (srvLB lim) w).out = .done n ∨ (ref (srvLB lim) w).out = .doneOver n) :
    n ≤ w.length ∧ settledAt (srvLB lim) w = n ∧
      ∃ o st, (ref (srvLB lim) w).start = some (o, st) ∧
        HeadSplitAny ch true w st ((ref (srvLB lim) w).fields.map Prod.snd) (w.drop n) ∧
        ((ref (srvLB lim) w).out = .doneOver n ↔ headerTooLargeAt lim ch (w.take n)) := by
  cases hf : first (srvLB lim) w with
  | none =>
    rw [ref_none hf] at h
    rcases endVerdict_cases (srvLB lim) w with e | e <;> rw [e] at h <;> simp at h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h ⊢
    simp only at h ⊢
    rw [settledAt_some hf]
    obtain ⟨q, x, hp, hk, hkw, ⟨ls, t, hsp, hfl, hst⟩, hqn, hv⟩ := settled lim w k v hf
    rcases step lim hsp hqn hv with
      ⟨_, _, rfl, _⟩ | ⟨_, _, f, rfl, _⟩ | ⟨rfl, rfl, hs, hd⟩ | ⟨_, _, _, _, rfl, _⟩ |
        ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, hv2⟩
    · simp at h
    · simp at h
    · have hsp2 : split (q ++ [bLF]) = some (ls ++ [[]], []) := by
        rw [split_snoc, hsp, splitStep_crlf _ _ (by simp)]
        rfl
      have hn : v = .done k ∨ v = .doneOver k := by
        rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · rw [hk]; exact Or.inl rfl
        · rw [hk]; exact Or.inr rfl
      have hnk : n = k := by
        rcases h with rfl | rfl <;> rcases hn with e | e <;> cases e <;> rfl
      subst hnk
      obtain ⟨hh, hb⟩ := bridge_done lim ch hS hsp hs hfl
      rw [hp, linesAt_done _ hsp2 hs (hn.imp (fun e => ⟨_, e⟩) (fun e => ⟨_, e⟩)),
        placed_start lim ls hs, placed_fields]
      refine ⟨hkw, rfl, _, _, rfl, ?_, ?_⟩
      · have hw : w = (q ++ [bLF]) ++ w.drop n := by
          rw [← hp, List.take_append_drop]
        have := headOf_complete_append ch true (q ++ [bLF]) (w.drop n) _ _ _ hh
        rw [← hw, List.nil_append] at this
        exact (headOf_complete_iff ch hS.lf true _ _ _ _).mp this
      · rw [large_iff lim ch hS, headerTooLargeB_eq, headSectionLen_complete hh, hb]
        have hl := (split_shape q ls [bCR] hsp).2.2
        have hg := good_fieldLines lim ls hl hfl
        rw [fieldLineTooLongB_lines _ _ _ hg]
        obtain ⟨f, hf⟩ := fuel_pos (fieldLines (srvLB lim) ls) [bCR, bLF] hg
        rw [hf, go_end, (hst hs).2]
        rcases hd with ⟨rfl, hz⟩ | ⟨rfl, hz⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.sub_zero,
            Bool.or_false, decide_eq_true_eq]
          simp only [reduceCtorEq, false_iff]
          omega
        · simp only [List.length_append, List.length_cons, List.length_nil, Nat.sub_zero,
            Bool.or_false, decide_eq_true_eq]
          constructor
          · intro _; omega
          · intro _; rw [hk]
    · simp at h
    · simp at h
    · rcases hv2 with rfl | rfl <;> simp at h

/-! ## Past a size limit, an LF with no CR, nothing settled (items 5, 6, 1, 11) -/

theorem endVerdict_eq (lim : Limits) {w : Bytes} {ls : List Bytes} {t : Bytes}
    (hsp : split w = some (ls, t)) :
    endVerdict (srvLB lim) w =
      if (started (srvLB lim) ls && lineOver (srvLB lim) ls t) = true then .tooLarge else .more := by
  unfold endVerdict
  rw [hsp]

/-- The reference reads every octet of `w` when nothing settles the head. -/
theorem srv_settledAt_le (B : LB) (w : Bytes) : settledAt B w ≤ w.length := by
  unfold settledAt
  cases hf : first B w with
  | none => exact Nat.le_refl _
  | some kv =>
    obtain ⟨k, v⟩ := kv
    exact ((first_some_iff B w k v).mp hf).2.1

/-- Past a size limit: the octets read are past the RFC's limits, the head is
not complete in them, and more octets can still complete it. -/
theorem srv_tooLarge (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .tooLarge) :
    headerTooLargeAt lim ch (w.take (settledAt (srvLB lim) w)) ∧
      ¬ headComplete ch (w.take (settledAt (srvLB lim) w)) ∧
      ∃ ext, headComplete ch (w.take (settledAt (srvLB lim) w) ++ ext) := by
  rw [large_iff lim ch hS]
  cases hf : first (srvLB lim) w with
  | none =>
    rw [ref_none hf] at h
    simp only at h
    rw [settledAt_none hf, List.take_length]
    obtain ⟨ls, t, hsp, hfl, _⟩ := unsettled lim w hf
    rw [endVerdict_eq lim hsp] at h
    have hc : (started (srvLB lim) ls && lineOver (srvLB lim) ls t) = true := by
      cases hc : (started (srvLB lim) ls && lineOver (srvLB lim) ls t)
      · rw [hc] at h; cases h
      · rfl
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hnc, hnb, hl⟩ := open_large lim ch hS hsp hfl
    exact ⟨hl.mpr ⟨hc.1, Or.inr (Or.inr hc.2)⟩, headComplete_iff_of ch hS hnc,
      completable_of ch hS hnb⟩
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h
    simp only at h
    subst h
    rw [settledAt_some hf]
    obtain ⟨q, x, hp, _, _, ⟨ls, t, hsp, hfl, hst⟩, hqn, hv⟩ := settled lim w k _ hf
    rw [hp]
    rcases step lim hsp hqn hv with
      ⟨hx, hs, _, hz⟩ | ⟨_, _, f, e, _⟩ | ⟨_, _, _, hd⟩ | ⟨rfl, hc, hne, hs, _, hz⟩ |
        ⟨_, _, _, e⟩ | ⟨_, _, _, _, hv2⟩
    · have hsp' : split (q ++ [x]) = some (ls, t ++ [x]) := by
        rw [split_snoc, hsp, splitStep_other _ _ _ hx]
      obtain ⟨hnc, hnb, hl⟩ := open_large lim ch hS hsp' hfl
      exact ⟨hl.mpr ⟨hs, Or.inl hz⟩, headComplete_iff_of ch hS hnc, completable_of ch hS hnb⟩
    · cases e
    · rcases hd with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · have hsp' : split (q ++ [bLF]) = some (ls ++ [t.dropLast], []) := by
        rw [split_snoc, hsp, splitStep_crlf _ _ hc]
      have hfs := fieldLines_snoc _ ls t.dropLast hs
      have hfl' : ∀ l ∈ fieldLines (srvLB lim) (ls ++ [t.dropLast]), l ≠ [] := by
        rw [hfs]
        intro l hl
        rcases List.mem_append.mp hl with hl | hl
        · exact hfl l hl
        · simp only [List.mem_singleton] at hl; subst hl; exact hne
      obtain ⟨hnc, hnb, hl⟩ := open_large lim ch hS hsp' hfl'
      refine ⟨hl.mpr ⟨started_snoc _ ls _ hs, ?_⟩, headComplete_iff_of ch hS hnc,
        completable_of ch hS hnb⟩
      rcases hz with hz | hz
      · right; left
        rw [hfs, overLines_snoc, (hst hs).2]
        simp only [Bool.false_or]
        rw [← lineOver_eq]
        exact hz
      · left; exact hz
    · cases e
    · rcases hv2 with e | e <;> cases e

/-- An LF with no CR before it: no octets after it complete the head, and the
reference says the head is past the limits exactly when the RFC does. -/
theorem srv_bareLF (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .bareLF ∨ (ref (srvLB lim) w).out = .bareLFOver) :
    (¬ ∃ ext, headComplete ch (w.take (settledAt (srvLB lim) w) ++ ext)) ∧
      ((ref (srvLB lim) w).out = .bareLFOver ↔
        headerTooLargeAt lim ch (w.take (settledAt (srvLB lim) w))) := by
  rw [large_iff lim ch hS]
  cases hf : first (srvLB lim) w with
  | none =>
    rw [ref_none hf] at h
    rcases endVerdict_cases (srvLB lim) w with e | e <;> rw [e] at h <;> simp at h
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h ⊢
    simp only at h ⊢
    rw [settledAt_some hf]
    obtain ⟨q, x, hp, _, _, ⟨ls, t, hsp, hfl, hst⟩, hqn, hv⟩ := settled lim w k _ hf
    rw [hp]
    rcases step lim hsp hqn hv with
      ⟨_, _, rfl, _⟩ | ⟨_, _, f, rfl, _⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, _, rfl, _⟩ |
        ⟨rfl, hc, hs, rfl⟩ | ⟨rfl, hc, hs, hv2, _⟩
    · simp at h
    · simp at h
    · rcases hd with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp at h
    · simp at h
    · obtain ⟨hh, hb, _⟩ := bridge_bare lim ch hS hsp hc hfl
      refine ⟨not_completable_of ch hS hh, ?_⟩
      rw [headerTooLargeB_eq, not_complete_of ch (fun _ _ _ e => by rw [hh] at e; cases e),
        hb hs, fieldLineTooLongB_nil]
      simp
    · obtain ⟨hh, _, hb⟩ := bridge_bare lim ch hS hsp hc hfl
      refine ⟨not_completable_of ch hS hh, ?_⟩
      rw [hv2, headerTooLargeB_eq, not_complete_of ch (fun _ _ _ e => by rw [hh] at e; cases e),
        hb hs]
      have hl := (split_shape q ls t hsp).2.2
      have ht := (split_shape q ls t hsp).2.1
      have hg := good_fieldLines lim ls hl hfl
      rw [fieldLineTooLongB_lines _ _ _ hg]
      obtain ⟨f, hf⟩ := fuel_pos (fieldLines (srvLB lim) ls) (t ++ [bLF]) hg
      rw [hf, go_bare _ _ _ _ ht hc, ← lineOver_eq, (hst hs).2]
      simp [Bool.or_eq_true, List.length_append, Nat.add_assoc]

/-- Nothing settled: the head is not complete, not past the RFC's limits, and
more octets can still complete it. -/
theorem srv_more (lim : Limits) (ch : Choices) (hS : StrictServer ch) (w : Bytes)
    (h : (ref (srvLB lim) w).out = .more) :
    ¬ headComplete ch w ∧ ¬ headerTooLargeAt lim ch w ∧ ∃ ext, headComplete ch (w ++ ext) := by
  rw [large_iff lim ch hS]
  cases hf : first (srvLB lim) w with
  | none =>
    rw [ref_none hf] at h
    simp only at h
    obtain ⟨ls, t, hsp, hfl, hst⟩ := unsettled lim w hf
    rw [endVerdict_eq lim hsp] at h
    have hc : (started (srvLB lim) ls && lineOver (srvLB lim) ls t) = false := by
      cases hc : (started (srvLB lim) ls && lineOver (srvLB lim) ls t)
      · rfl
      · rw [hc] at h; cases h
    obtain ⟨hnc, hnb, hl⟩ := open_large lim ch hS hsp hfl
    refine ⟨headComplete_iff_of ch hS hnc, ?_, completable_of ch hS hnb⟩
    rw [hl]
    rintro ⟨hs, hz⟩
    obtain ⟨h1, h2⟩ := hst hs
    rw [hs, Bool.true_and] at hc
    rcases hz with hz | hz | hz
    · omega
    · rw [h2] at hz; cases hz
    · rw [hc] at hz; cases hz
  | some kv =>
    obtain ⟨k, v⟩ := kv
    rw [ref_some hf] at h
    simp only at h
    subst h
    obtain ⟨q, x, _, _, _, ⟨ls, t, hsp, _, _⟩, hqn, hv⟩ := settled lim w k _ hf
    rcases step lim hsp hqn hv with
      ⟨_, _, e, _⟩ | ⟨_, _, f, e, _⟩ | ⟨_, _, _, hd⟩ | ⟨_, _, _, _, e, _⟩ |
        ⟨_, _, _, e⟩ | ⟨_, _, _, _, hv2⟩
    · cases e
    · cases e
    · rcases hd with ⟨e, _⟩ | ⟨e, _⟩ <;> cases e
    · cases e
    · cases e
    · rcases hv2 with e | e <;> cases e

end Http1Rfc.Lines

#print axioms Http1Rfc.Lines.srv_more
#print axioms Http1Rfc.Lines.srv_done
#print axioms Http1Rfc.Lines.srv_tooLarge
#print axioms Http1Rfc.Lines.srv_bareLF
#print axioms Http1Rfc.Lines.srv_settledAt_le
