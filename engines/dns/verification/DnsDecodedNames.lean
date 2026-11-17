import DnsEngineSpec

namespace DnsEngine.Interface

def TableNamesValid (tbl : Dns.Table) : Prop := ∀ entry ∈ tbl, entry.2.Valid

theorem slice_length_of_fits {msg : Dns.Bytes} {pos size : Nat}
    (h : pos + size ≤ msg.length) : (Dns.slice msg pos size).length = size := by
  simp [Dns.slice, List.length_take, List.length_drop, Nat.min_eq_left (by omega : size ≤ msg.length - pos)]

theorem readLabels_validLabels {msg : Dns.Bytes} {tbl : Dns.Table}
    {limit pos : Nat} {ls : List (Nat × Dns.Label)} {tpos : Nat} {tail : Dns.Name} {endPos : Nat}
    (hl : limit ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.readLabels msg tbl limit pos = .ok (ls, tpos, tail, endPos)) :
    ∀ l ∈ ls.map Prod.snd ++ tail, Dns.Label.Valid l := by
  fun_induction Dns.readLabels msg tbl limit pos generalizing ls tpos tail endPos
  all_goals first | (cases h; done) | skip
  · cases h
    simp
  · rename_i p _ b _ _ hb rest restPos suffix finalPos hrest ih
    cases h
    simp only [List.map_cons, List.cons_append, List.mem_cons]
    intro l hm
    rcases hm with rfl | hm
    · rw [Dns.Label.Valid, slice_length_of_fits (by omega)]
      exact ⟨by omega, by omega⟩
    · exact ih hrest l hm
  · rename_i p _ _ _ _ _ _ suffix hlookup
    cases h
    simp only [List.map_nil, List.nil_append]
    obtain ⟨entry, hentry, heq⟩ := List.mem_map.mp (lookup_mem_snd hlookup)
    exact heq ▸ (ht entry hentry).1

/-- Decoder success establishes the protocol's complete name validity,
provided earlier pointer targets came from already validated name fields. -/
theorem decodeName_valid {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {limit pos : Nat}
    {n : Dns.Name} {endPos : Nat} (hl : limit ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.decodeName msg tbl limit pos = .ok (n, endPos, tbl')) :
    n.Valid ∧ TableNamesValid tbl' := by
  have hb := decodeName_bound hl h
  simp only [Dns.decodeName, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hlabels
    obtain ⟨ls, tpos, tail, finalPos⟩ := result
    simp only at h
    split at h
    · cases h
    · rename_i hlen
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hn : Dns.Name.Valid (ls.map Prod.snd ++ tail) :=
        ⟨readLabels_validLabels hl ht hlabels, by omega⟩
      refine ⟨hn, ?_⟩
      intro entry he
      rcases hb with ⟨_, _, _, _, _, hb⟩
      rcases hb entry he with hold | hsuffix
      · exact ht entry hold
      · refine ⟨?_, ?_⟩
        · exact fun l hm => hn.1 l (hsuffix.subset hm)
        · obtain ⟨before, hp⟩ := hsuffix
          have hsum : Dns.Name.wireLength (before ++ entry.2) =
              before.foldr (fun l acc => l.length + 1 + acc) (Dns.Name.wireLength entry.2) := by
            simp [Dns.Name.wireLength, List.foldr_append]
          have lower : ∀ labels : Dns.Name, Dns.Name.wireLength entry.2 ≤
              labels.foldr (fun l acc => l.length + 1 + acc) entry.2.wireLength := by
            intro labels
            induction labels with
            | nil => exact Nat.le_refl _
            | cons l rest ih =>
              change entry.2.wireLength ≤ l.length + 1 + rest.foldr _ entry.2.wireLength
              omega
          have hle := lower before
          rw [← hsum, hp] at hle
          omega

#print axioms readLabels_validLabels
#print axioms decodeName_valid

theorem decodeQuestion_valid {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {pos endPos : Nat}
    {q : Dns.Question} (ht : TableNamesValid tbl)
    (h : Dns.decodeQuestion msg tbl pos = .ok (q, endPos, tbl')) :
    q.qname.Valid ∧ TableNamesValid tbl' := by
  simp only [Dns.decodeQuestion, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hname
    obtain ⟨n, p, entries⟩ := result
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact decodeName_valid (Nat.le_refl _) ht hname

theorem decodeQuestions_valid {msg : Dns.Bytes} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos endPos : Nat} {qs : List Dns.Question},
    TableNamesValid tbl → Dns.decodeQuestions msg count tbl pos = .ok (qs, endPos, tbl') →
      (∀ q ∈ qs, q.qname.Valid) ∧ TableNamesValid tbl'
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, ht⟩
  | count + 1, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeQuestions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first hfirst
      obtain ⟨q, p, entries⟩ := first
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hq, hentries⟩ := decodeQuestion_valid ht hfirst
        obtain ⟨hqs, hfinal⟩ := decodeQuestions_valid count hentries hrest
        refine ⟨?_, hfinal⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hq
        · exact hqs x hx

theorem messageBelow_questions_valid {m : Dns.Message} {size : Nat}
    (h : MessageBelow m size) : ∀ q ∈ m.question, q.qname.Valid := by
  obtain ⟨msg, _, _, hd⟩ := h
  obtain ⟨_, _, _, hq⟩ := decodeWith_questions hd
  exact (decodeQuestions_valid _ (by intro x hx; cases hx) hq).1

#print axioms decodeQuestion_valid
#print axioms decodeQuestions_valid
#print axioms messageBelow_questions_valid

end DnsEngine.Interface
