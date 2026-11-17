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

theorem TableNamesValid.append {left right : Dns.Table}
    (hl : TableNamesValid left) (hr : TableNamesValid right) : TableNamesValid (left ++ right) := by
  intro entry he
  rcases List.mem_append.mp he with he | he
  · exact hl entry he
  · exact hr entry he

theorem decodeRDataNames_valid {msg : Dns.Bytes} {compressed : Bool} {limit : Nat}
    (hl : limit ≤ msg.length) : ∀ (count : Nat) {pos endPos : Nat} {tbl tbl' : Dns.Table}
    {names : List Dns.Name}, TableNamesValid tbl →
    Dns.decodeRDataNames msg compressed limit count pos tbl = .ok (names, endPos, tbl') →
      (∀ n ∈ names, n.Valid) ∧ TableNamesValid tbl'
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by simp, ht⟩
  | count + 1, _, _, tbl, _, _, ht, h => by
    simp only [Dns.decodeRDataNames, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first hfirst
      obtain ⟨n, p, entries⟩ := first
      have hprior : TableNamesValid (if compressed then tbl else []) := by
        split
        · exact ht
        · intro entry he; cases he
      obtain ⟨hn, he⟩ := decodeName_valid hl hprior hfirst
      have hnext : TableNamesValid (if compressed then entries else entries ++ tbl) := by
        split
        · exact he
        · exact he.append ht
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hns, hfinal⟩ := decodeRDataNames_valid hl count hnext hrest
        refine ⟨?_, hfinal⟩
        intro name hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hn
        · exact hns name hm

def RDataNamesValid : Dns.RData → Prop
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n | .mx _ n => n.Valid
  | .soa m r _ _ _ _ _ | .minfo m r => m.Valid ∧ r.Valid
  | .fields _ names _ => ∀ n ∈ names, n.Valid
  | _ => True

theorem decodeExtension_names_valid {msg : Dns.Bytes} {legacy : Bool} {fmt : Dns.RDataFormat}
    {tbl tbl' : Dns.Table} {pos limit : Nat} {rd : Dns.RData}
    (hl : limit ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.decodeExtension msg legacy tbl fmt pos limit = .ok (rd, tbl')) :
    RDataNamesValid rd ∧ TableNamesValid tbl' := by
  simp only [Dns.decodeExtension, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i layout hlayout
    obtain ⟨fixed, count⟩ := layout
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i result hnames
        obtain ⟨names, p, entries⟩ := result
        have hv := decodeRDataNames_valid hl _ ht hnames
        cases fmt <;> simp only [Dns.expectEnd, pure, Except.pure] at h
        all_goals repeat' split at h
        all_goals first | (cases h; exact hv) | (cases h)

#print axioms decodeRDataNames_valid
#print axioms decodeExtension_names_valid

theorem decodeName_result_valid {msg : Dns.Bytes} {tbl : Dns.Table} {limit pos : Nat}
    {result : Dns.Name × Nat × Dns.Table} (hl : limit ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.decodeName msg tbl limit pos = .ok result) :
    result.1.Valid ∧ TableNamesValid result.2.2 :=
  decodeName_valid hl ht h

theorem decodeRData_names_valid {msg : Dns.Bytes} {opq : Bool} {fmt : Dns.RDataFormat}
    {tbl tbl' : Dns.Table} {pos limit : Nat} {rd : Dns.RData}
    (hl : limit ≤ msg.length) (ht : TableNamesValid tbl)
    (h : Dns.decodeRData msg opq tbl fmt pos limit = .ok (rd, tbl')) :
    RDataNamesValid rd ∧ TableNamesValid tbl' := by
  cases fmt <;> simp only [Dns.decodeRData, bind, Except.bind, Dns.expectEnd, pure, Except.pure] at h
  all_goals first | exact decodeExtension_names_valid hl ht h | skip
  all_goals repeat' split at h
  all_goals first | (cases h; exact ⟨True.intro, ht⟩) | skip
  all_goals cases h
  all_goals simp only [RDataNamesValid]
  all_goals grind only [decodeName_result_valid]

theorem rdataOnLoad_names_valid {r : Dns.RR} (h : RDataOnLoad r) : RDataNamesValid r.rdata := by
  unfold RDataOnLoad at h
  cases hd : Dns.decodeRData (flatRData r.rdata) false []
      (Dns.rdataFormat r.type.val r.rclass.val) 0 (flatRData r.rdata).length with
  | error e => simp [hd] at h
  | ok result =>
    obtain ⟨rd, tbl⟩ := result
    have heq : rd = r.rdata := by simpa [hd] using h.2
    have hr := decodeRData_names_valid (msg := flatRData r.rdata) (tbl := [])
      (Nat.le_refl _) (by intro entry he; cases he) hd
    exact heq ▸ hr.1

#print axioms decodeRData_names_valid
#print axioms rdataOnLoad_names_valid

theorem malformedBelow_questions_valid {f : DecodeFailure} (h : MalformedBelow f) :
    ∀ q ∈ f.question, q.qname.Valid := by
  obtain ⟨msg, _, _, hr⟩ := h
  rw [hr.2.1]
  cases hd : Dns.decodeQuestions msg (Dns.be16 msg 4) [] 12 with
  | error e => simp [Dns.receivedQuestions, hd]
  | ok result =>
    obtain ⟨qs, p, entries⟩ := result
    have hv := (decodeQuestions_valid _ (tbl := []) (by intro entry he; cases he) hd).1
    simpa only [Dns.receivedQuestions, hd, Option.getD_some] using hv

#print axioms malformedBelow_questions_valid

end DnsEngine.Interface
