import DnsEngineSpec

/-!
# Decoded names, read by following the octets

The decoder (`Dns.readLabels`) resolves a compression pointer through its
table of earlier name occurrences (RFC 1035 section 4.1.4). An engine that
holds only the octets follows the pointer through the octets instead.
`Reads msg p n k` says that following the octets from `p` reads the name
`n` in `k` steps: a zero octet ends the name, a length octet below 64
reads one label, and a length octet of 192 or more is a pointer.

`TableReads msg tbl b`: every table entry reads its name from its offset in
at most `b` steps. The decoder visits name fields in increasing position,
and a pointer targets an entry written by an earlier field, so the table
before a field at `pos` reads within `pos` steps, and the name decoded
there reads within the offset after the field (`decodeName_reads`). The
invariant holds through the whole decoder (`decodeWith_reads`), so every
decoded question and record owner name is what the octets read at its
position, in at most the message length in steps. Imports no translation.
-/

namespace DnsEngine.NameReads

/-- Following the octets from a position reads a name in some number of
steps (RFC 1035 sections 3.1 and 4.1.4). -/
inductive Reads (msg : Dns.Bytes) : Nat → Dns.Name → Nat → Prop
  | root {p : Nat} : Dns.octet msg p = 0 → Reads msg p [] 1
  | label {p : Nat} {n : Dns.Name} {k : Nat} : 0 < Dns.octet msg p → Dns.octet msg p < 64 →
      p + 1 + Dns.octet msg p ≤ msg.length →
      Reads msg (p + 1 + Dns.octet msg p) n k →
      Reads msg p (Dns.slice msg (p + 1) (Dns.octet msg p) :: n) (k + 1)
  | pointer {p : Nat} {n : Dns.Name} {k : Nat} : 192 ≤ Dns.octet msg p →
      Reads msg ((Dns.octet msg p - 192) * 256 + Dns.octet msg (p + 1)) n k →
      Reads msg p n (k + 1)

/-- Every entry of the table reads its name within `b` steps. -/
def TableReads (msg : Dns.Bytes) (tbl : Dns.Table) (b : Nat) : Prop :=
  ∀ e ∈ tbl, ∃ k, Reads msg e.1 e.2 k ∧ k ≤ b

theorem TableReads.mono {msg : Dns.Bytes} {tbl : Dns.Table} {b b' : Nat}
    (h : TableReads msg tbl b) (hb : b ≤ b') : TableReads msg tbl b' := by
  intro e he
  obtain ⟨k, hk, hkb⟩ := h e he
  exact ⟨k, hk, by omega⟩

theorem TableReads.append {msg : Dns.Bytes} {a c : Dns.Table} {b : Nat}
    (ha : TableReads msg a b) (hc : TableReads msg c b) : TableReads msg (a ++ c) b := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact ha e h
  · exact hc e h

theorem TableReads.nil (msg : Dns.Bytes) (b : Nat) : TableReads msg [] b := by
  intro e he
  cases he

theorem mem_of_lookup {a : Nat} {t : Dns.Name} : ∀ {tbl : Dns.Table},
    tbl.lookup a = some t → (a, t) ∈ tbl
  | [], h => by simp [List.lookup] at h
  | (k, v) :: rest, h => by
    by_cases hk : a = k
    · subst hk
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self
    · have hk' : (a == k) = false := by simp [hk]
      have : List.lookup a rest = some t := by
        simpa [List.lookup, hk'] using h
      exact List.mem_cons_of_mem _ (mem_of_lookup this)

/-- One name field: the name read in line from `pos` reads from `pos`, and
every entry the field adds reads within the offset after it. `s` is the
table's bound, at most `pos`. -/
theorem readLabels_reads {msg : Dns.Bytes} {tbl : Dns.Table} {limit s : Nat}
    (hl : limit ≤ msg.length) (ht : TableReads msg tbl s) (pos : Nat) :
    ∀ ls tpos tail e, s ≤ pos → Dns.readLabels msg tbl limit pos = .ok (ls, tpos, tail, e) →
      pos < e ∧ e ≤ limit ∧
      (∃ k, Reads msg pos (ls.map Prod.snd ++ tail) k ∧ k + pos ≤ e + s) ∧
      TableReads msg (Dns.suffixEntries ls tail ++ [(tpos, tail)]) e := by
  intro ls tpos tail e hs h
  rw [Dns.readLabels] at h
  split at h
  case isFalse => cases h
  case isTrue hp =>
  dsimp only at h
  split at h
  case isTrue h0 =>
    cases h
    refine ⟨by omega, by omega, ⟨1, Reads.root h0, by omega⟩, ?_⟩
    intro x hx
    simp only [Dns.suffixEntries, List.nil_append, List.mem_singleton] at hx
    subst hx
    exact ⟨1, Reads.root h0, by omega⟩
  case isFalse h0 =>
  split at h
  case isTrue h64 =>
    split at h
    case isFalse => cases h
    case isTrue hfit =>
    split at h
    case h_2 => cases h
    case h_1 ls' tpos' tail' e' hrec =>
    cases h
    obtain ⟨hlt, hle, ⟨k, hk, hkb⟩, htab⟩ :=
      readLabels_reads hl ht (pos + 1 + Dns.octet msg pos) ls' tpos tail e (by omega) hrec
    have hr : Reads msg pos (Dns.slice msg (pos + 1) (Dns.octet msg pos) ::
        (ls'.map Prod.snd ++ tail)) (k + 1) :=
      Reads.label (by omega) h64 (by omega) hk
    refine ⟨by omega, hle, ⟨k + 1, by simpa using hr, by omega⟩, ?_⟩
    intro x hx
    simp only [Dns.suffixEntries, List.cons_append, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact ⟨k + 1, hr, by omega⟩
    · exact htab x hx
  case isFalse h64 =>
  split at h
  case isTrue h192 =>
    split at h
    case isFalse => cases h
    case isTrue hfit =>
    split at h
    case h_2 => cases h
    case h_1 tl hlook =>
    cases h
    obtain ⟨k, hk, hkb⟩ := ht _ (mem_of_lookup hlook)
    have hr : Reads msg pos tail (k + 1) := Reads.pointer h192 hk
    refine ⟨by omega, hfit, ⟨k + 1, by simpa using hr, by omega⟩, ?_⟩
    intro x hx
    simp only [Dns.suffixEntries, List.nil_append, List.mem_singleton] at hx
    subst hx
    exact ⟨k + 1, hr, by omega⟩
  case isFalse h192 =>
  split at h <;> cases h
termination_by limit - pos
decreasing_by omega

/-- A decoded name reads from its position within the offset after its
field, and the extended table reads within that offset. -/
theorem decodeName_reads {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {limit pos e : Nat}
    {n : Dns.Name} (hl : limit ≤ msg.length) (ht : TableReads msg tbl pos)
    (h : Dns.decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    pos < e ∧ e ≤ limit ∧ (∃ k, Reads msg pos n k ∧ k ≤ e) ∧ TableReads msg tbl' e := by
  unfold Dns.decodeName at h
  cases hr : Dns.readLabels msg tbl limit pos with
  | error err => simp [hr, bind, Except.bind] at h
  | ok v =>
    obtain ⟨ls, tpos, tail, e'⟩ := v
    simp only [hr, bind, Except.bind] at h
    split at h
    · cases h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hlt, hle, ⟨k, hk, hkb⟩, htab⟩ := readLabels_reads hl ht pos ls tpos tail e'
        (Nat.le_refl _) hr
      refine ⟨hlt, hle, ⟨k, hk, by omega⟩, ?_⟩
      have hsplit : Dns.suffixEntries ls tail ++ (tpos, tail) :: tbl =
          (Dns.suffixEntries ls tail ++ [(tpos, tail)]) ++ tbl := by simp
      rw [hsplit]
      exact htab.append (ht.mono (by omega))

theorem decodeQuestion_reads {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {pos e : Nat}
    {q : Dns.Question} (ht : TableReads msg tbl pos)
    (h : Dns.decodeQuestion msg tbl pos = .ok (q, e, tbl')) :
    pos < e ∧ e ≤ msg.length ∧ (∃ k, Reads msg pos q.qname k ∧ k ≤ msg.length) ∧
      TableReads msg tbl' e := by
  simp only [Dns.decodeQuestion, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hname
    obtain ⟨n, p, entries⟩ := result
    split at h
    · cases h
    · rename_i hfit
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hlt, hle, ⟨k, hk, hkb⟩, htab⟩ := decodeName_reads (Nat.le_refl _) ht hname
      simp only at hfit
      exact ⟨by omega, by omega, ⟨k, hk, by omega⟩, htab.mono (by omega)⟩

/-- Every decoded question's name reads at some position, the first one at
the position the questions start, and the table after them reads within
their end. -/
theorem decodeQuestions_reads {msg : Dns.Bytes} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos e : Nat} {qs : List Dns.Question},
    TableReads msg tbl pos → Dns.decodeQuestions msg count tbl pos = .ok (qs, e, tbl') →
      pos ≤ e ∧ (∀ q ∈ qs.head?, ∃ k, Reads msg pos q.qname k ∧ k ≤ msg.length) ∧
      TableReads msg tbl' e
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, by simp, ht⟩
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
        obtain ⟨hlt, -, hq, hentries⟩ := decodeQuestion_reads ht hfirst
        obtain ⟨hle, -, hfinal⟩ := decodeQuestions_reads count hentries hrest
        refine ⟨by omega, ?_, hfinal⟩
        intro x hx
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
        subst hx
        exact hq

theorem decodeRDataNames_reads {msg : Dns.Bytes} {compressed : Bool} {limit : Nat}
    (hl : limit ≤ msg.length) : ∀ (count : Nat) {pos e : Nat} {tbl tbl' : Dns.Table}
    {names : List Dns.Name}, pos ≤ limit → TableReads msg tbl pos →
    Dns.decodeRDataNames msg compressed limit count pos tbl = .ok (names, e, tbl') →
      pos ≤ e ∧ e ≤ limit ∧ TableReads msg tbl' e
  | 0, _, _, _, _, _, hp, ht, h => by
    simp only [Dns.decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, hp, ht⟩
  | count + 1, pos, _, tbl, _, _, _, ht, h => by
    simp only [Dns.decodeRDataNames, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first hfirst
      obtain ⟨n, p, entries⟩ := first
      have hprior : TableReads msg (if compressed then tbl else []) pos := by
        split
        · exact ht
        · exact TableReads.nil msg pos
      obtain ⟨hlt, hpl, -, he⟩ := decodeName_reads hl hprior hfirst
      have hnext : TableReads msg (if compressed then entries else entries ++ tbl) p := by
        split
        · exact he
        · exact he.append (ht.mono (by omega))
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hle, hel, hfinal⟩ := decodeRDataNames_reads hl count hpl hnext hrest
        exact ⟨by omega, hel, hfinal⟩

/-- The names of the RDATA formats that hold one name at the start of the
RDATA (RFC 1035 section 3.3), and MX's after its preference (3.3.9). -/
def RDataReads (msg : Dns.Bytes) (s : Nat) : Dns.RData → Prop
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n =>
    ∃ k, Reads msg s n k ∧ k ≤ msg.length
  | .mx _ n => ∃ k, Reads msg (s + 2) n k ∧ k ≤ msg.length
  | _ => True

theorem decodeExtension_reads {msg : Dns.Bytes} {legacy : Bool} {fmt : Dns.RDataFormat}
    {tbl tbl' : Dns.Table} {s e : Nat} {rd : Dns.RData}
    (hl : e ≤ msg.length) (ht : TableReads msg tbl s)
    (h : Dns.decodeExtension msg legacy tbl fmt s e = .ok (rd, tbl')) :
    RDataReads msg s rd ∧ TableReads msg tbl' e := by
  simp only [Dns.decodeExtension, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i layout hlayout
    obtain ⟨fixed, count⟩ := layout
    split at h
    · cases h
    · rename_i hfix
      split at h
      · cases h
      · rename_i result hnames
        obtain ⟨names, p, entries⟩ := result
        obtain ⟨-, hpe, hv⟩ := decodeRDataNames_reads hl _ (by omega) (ht.mono (by omega)) hnames
        have hv' := hv.mono hpe
        cases fmt <;> simp only [Dns.expectEnd, pure, Except.pure] at h
        all_goals repeat' split at h
        all_goals first | (cases h; exact ⟨trivial, hv'⟩) | (cases h)

theorem decodeRData_reads {msg : Dns.Bytes} {opq : Bool} {fmt : Dns.RDataFormat}
    {tbl tbl' : Dns.Table} {s e : Nat} {rd : Dns.RData}
    (hl : e ≤ msg.length) (hse : s ≤ e) (ht : TableReads msg tbl s)
    (h : Dns.decodeRData msg opq tbl fmt s e = .ok (rd, tbl')) :
    RDataReads msg s rd ∧ TableReads msg tbl' e := by
  have step : ∀ {t : Dns.Table} {q : Nat} {v : Dns.Name × Nat × Dns.Table},
      TableReads msg t q → Dns.decodeName msg t e q = .ok v →
      (∃ k, Reads msg q v.1 k ∧ k ≤ msg.length) ∧ v.2.1 ≤ e ∧ TableReads msg v.2.2 v.2.1 := by
    intro t q v hq hd
    obtain ⟨_, hpe, ⟨k, hk, hkb⟩, ht'⟩ := decodeName_reads hl hq hd
    exact ⟨⟨k, hk, by omega⟩, hpe, ht'⟩
  cases fmt <;> simp only [Dns.decodeRData, bind, Except.bind, Dns.expectEnd, pure,
    Except.pure] at h
  all_goals first | exact decodeExtension_reads hl ht h | skip
  all_goals repeat' split at h
  all_goals first | (cases h; exact ⟨trivial, ht.mono hse⟩) | skip
  all_goals cases h
  all_goals simp only [RDataReads]
  all_goals first
    | (obtain ⟨hr, hpe, ht'⟩ := step ht (by assumption); exact ⟨hr, ht'.mono hpe⟩)
    | (obtain ⟨hr, hpe, ht'⟩ := step (ht.mono (Nat.le_add_right s 2)) (by assumption)
       exact ⟨hr, ht'.mono hpe⟩)
    | (obtain ⟨-, -, ht1⟩ := step ht (by assumption)
       obtain ⟨-, hpe, ht2⟩ := step ht1 (by assumption)
       exact ⟨trivial, ht2.mono hpe⟩)

/-- A record whose owner name reads at `p` and whose RDATA starts at `s`
(RFC 1035 section 4.1.3). OPT has no name to compare (RFC 6891 6.1.2). -/
def RecordAt (msg : Dns.Bytes) (p s : Nat) : Dns.AdditionalRecord → Prop
  | .rr r => (∃ k, Reads msg p r.name k ∧ k ≤ msg.length) ∧ RDataReads msg s r.rdata
  | .opt _ => True

/-- Row `i` gives the positions of record `i`. -/
def RowsAt (msg : Dns.Bytes) : List (Nat × Nat) → List Dns.AdditionalRecord → Prop
  | [], [] => True
  | ps :: rows, r :: rs => RecordAt msg ps.1 ps.2 r ∧ RowsAt msg rows rs
  | _, _ => False

theorem decodeRecord_reads {msg : Dns.Bytes} {opq : Bool} {tbl tbl' : Dns.Table} {pos e : Nat}
    {r : Dns.AdditionalRecord} (ht : TableReads msg tbl pos)
    (h : Dns.decodeRecord msg opq tbl pos = .ok (r, e, tbl')) :
    pos < e ∧ TableReads msg tbl' e ∧ ∃ s, pos < s ∧ s ≤ e ∧ RecordAt msg pos s r := by
  simp only [Dns.decodeRecord, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hname
    obtain ⟨n, p, entries⟩ := result
    obtain ⟨hlt, hle, ⟨k, hk, hkb⟩, htab⟩ := decodeName_reads (Nat.le_refl _) ht hname
    simp only at h
    split at h
    · cases h
    · rename_i hfit
      split at h
      · cases h
      · rename_i hrend
        split at h
        · split at h
          · cases h
          · split at h
            · cases h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              exact ⟨by omega, htab.mono (by omega), p + 10, by omega, by omega, trivial⟩
        · split at h
          · cases h
          · rename_i rd hrd
            obtain ⟨rdata, entries'⟩ := rd
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [gt_iff_lt, Nat.not_lt] at hfit hrend
            obtain ⟨hrr, htab'⟩ := decodeRData_reads hrend (by omega) (htab.mono (by omega)) hrd
            exact ⟨by omega, htab', p + 10, by omega, by omega, ⟨k, hk, by omega⟩, hrr⟩

/-- Every decoded record has positions where its owner name reads and its
RDATA starts, in order. -/
theorem decodeRecords_reads {msg : Dns.Bytes} {opq : Bool} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos e : Nat} {rs : List Dns.AdditionalRecord},
    TableReads msg tbl pos → Dns.decodeRecords msg opq count tbl pos = .ok (rs, e, tbl') →
      pos ≤ e ∧ TableReads msg tbl' e ∧ ∃ rows : List (Nat × Nat), RowsAt msg rows rs
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, ht, [], trivial⟩
  | count + 1, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeRecords, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i first hfirst
      obtain ⟨r, p, entries⟩ := first
      simp only at h
      split at h
      · cases h
      · rename_i rest hrest
        obtain ⟨tail, p', entries'⟩ := rest
        simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨hlt, hentries, s, -, -, hat⟩ := decodeRecord_reads ht hfirst
        obtain ⟨hle, hfinal, rows, hrows⟩ := decodeRecords_reads count hentries hrest
        exact ⟨by omega, hfinal, (_, s) :: rows, hat, hrows⟩

/-- The answer and authority sections are the decoded records, each an
ordinary RR. -/
theorem plainRRs_map : ∀ {rs : List Dns.AdditionalRecord} {an : List Dns.RR},
    Dns.plainRRs rs = .ok an → an.map .rr = rs
  | [], an, h => by
    simp only [Dns.plainRRs, pure, Except.pure, Except.ok.injEq] at h
    subst h
    rfl
  | .rr r :: rest, an, h => by
    simp only [Dns.plainRRs, bind, Except.bind, pure, Except.pure] at h
    split at h
    · cases h
    · rename_i tail htail
      simp only [Except.ok.injEq] at h
      subst h
      simp [plainRRs_map htail]
  | .opt o :: rest, an, h => by
    cases h

/-- A decoded message: the first question's name reads at offset 12, just
after the header (RFC 1035 section 4.1.1), and each section's records have
positions where their owner names read and their RDATA starts. -/
theorem decodeWith_reads {opq : Bool} {msg : Dns.Bytes} {m : Dns.Message}
    (h : Dns.decodeWith opq msg = .ok m) :
    (∀ q ∈ m.question.head?, ∃ k, Reads msg 12 q.qname k ∧ k ≤ msg.length) ∧
    (∃ rows : List (Nat × Nat), RowsAt msg rows (m.answer.map .rr)) ∧
    (∃ rows : List (Nat × Nat), RowsAt msg rows (m.authority.map .rr)) ∧
    (∃ rows : List (Nat × Nat), RowsAt msg rows m.additional) := by
  simp only [Dns.decodeWith, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i qres hq
      obtain ⟨qs, p1, t1⟩ := qres
      obtain ⟨-, hqs, ht1⟩ := decodeQuestions_reads _ (TableReads.nil msg 12) hq
      simp only at h
      split at h
      · cases h
      · rename_i ares ha
        obtain ⟨anRaw, p2, t2⟩ := ares
        obtain ⟨-, ht2, arows, harows⟩ := decodeRecords_reads _ ht1 ha
        simp only at h
        split at h
        · cases h
        · rename_i an han
          split at h
          · cases h
          · rename_i nres hn
            obtain ⟨nsRaw, p3, t3⟩ := nres
            obtain ⟨-, ht3, nrows, hnrows⟩ := decodeRecords_reads _ ht2 hn
            simp only at h
            split at h
            · cases h
            · rename_i ns hns
              split at h
              · cases h
              · rename_i rres hr
                obtain ⟨ar, p4, t4⟩ := rres
                obtain ⟨-, -, rrows, hrrows⟩ := decodeRecords_reads _ ht3 hr
                simp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · simp only [pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    exact ⟨hqs, ⟨arows, by rw [plainRRs_map han]; exact harows⟩,
                      ⟨nrows, by rw [plainRRs_map hns]; exact hnrows⟩, ⟨rrows, hrrows⟩⟩

end DnsEngine.NameReads

#print axioms DnsEngine.NameReads.readLabels_reads
#print axioms DnsEngine.NameReads.decodeName_reads
#print axioms DnsEngine.NameReads.decodeRData_reads
#print axioms DnsEngine.NameReads.decodeWith_reads
