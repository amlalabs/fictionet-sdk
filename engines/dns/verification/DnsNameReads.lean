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
position, in at most the message length in steps.

The positions themselves are the octets' too. `Ends msg p f` says the name
field at `p` ends just before `f`. The questions start at offset 12, each
record starts where the one before it ends, a record's RDATA starts ten
octets after its owner name field and is RDLENGTH octets long, and the last
additional record ends at the end of the message (`QuestionsAt`, `RowsAt`,
`RecordAt`). The names inside RDATA read where the format puts them
(`RDataReads`). Imports no translation.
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

/-- The name field at `p` ends just before `f` (RFC 1035 sections 3.1 and
4.1.4): its in-line labels, then a zero octet or a two-octet pointer, all
inside the message. A field has one end (`Ends.unique`). -/
inductive Ends (msg : Dns.Bytes) : Nat → Nat → Prop
  | root {p : Nat} : p < msg.length → Dns.octet msg p = 0 → Ends msg p (p + 1)
  | label {p f : Nat} : 0 < Dns.octet msg p → Dns.octet msg p < 64 →
      p + 1 + Dns.octet msg p ≤ msg.length → Ends msg (p + 1 + Dns.octet msg p) f → Ends msg p f
  | pointer {p : Nat} : 192 ≤ Dns.octet msg p → p + 2 ≤ msg.length → Ends msg p (p + 2)

theorem Ends.unique {msg : Dns.Bytes} {p f : Nat} (h : Ends msg p f) :
    ∀ {g : Nat}, Ends msg p g → f = g := by
  induction h with
  | root _ h0 =>
    intro g hg
    cases hg with
    | root => rfl
    | label hpos => omega
    | pointer h192 => omega
  | label hpos h64 _ _ ih =>
    intro g hg
    cases hg with
    | root _ h0 => omega
    | label _ _ _ hr' => exact ih hr'
    | pointer h192 => omega
  | pointer h192 _ =>
    intro g hg
    cases hg with
    | root _ h0 => omega
    | label hpos h64 => omega
    | pointer => rfl

theorem Ends.bounds {msg : Dns.Bytes} {p f : Nat} (h : Ends msg p f) : p < f ∧ f ≤ msg.length := by
  induction h with
  | root hp _ => omega
  | label _ _ _ _ ih => omega
  | pointer _ hfit => omega

/-- The decoder's walk of a name field ends where the octets say it ends. -/
theorem readLabels_ends {msg : Dns.Bytes} {tbl : Dns.Table} {limit : Nat}
    (hl : limit ≤ msg.length) (pos : Nat) :
    ∀ ls tpos tail e, Dns.readLabels msg tbl limit pos = .ok (ls, tpos, tail, e) →
      Ends msg pos e := by
  intro ls tpos tail e h
  rw [Dns.readLabels] at h
  split at h
  case isFalse => cases h
  case isTrue hp =>
  dsimp only at h
  split at h
  case isTrue h0 =>
    cases h
    exact Ends.root (by omega) h0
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
    exact Ends.label (by omega) h64 (by omega) (readLabels_ends hl _ ls' tpos tail e hrec)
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
    exact Ends.pointer h192 (by omega)
  case isFalse h192 =>
  split at h <;> cases h
termination_by limit - pos
decreasing_by omega

/-- The name field at `p` reads `n`, within the message length in steps,
and ends just before `f`. -/
def NameAt (msg : Dns.Bytes) (p : Nat) (n : Dns.Name) (f : Nat) : Prop :=
  (∃ k, Reads msg p n k ∧ k ≤ msg.length) ∧ Ends msg p f

/-- A decoded name reads from its position within the offset after its
field, its field ends at that offset, and the extended table reads within
that offset. -/
theorem decodeName_reads {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {limit pos e : Nat}
    {n : Dns.Name} (hl : limit ≤ msg.length) (ht : TableReads msg tbl pos)
    (h : Dns.decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    pos < e ∧ e ≤ limit ∧ (∃ k, Reads msg pos n k ∧ k ≤ e) ∧ Ends msg pos e ∧
      TableReads msg tbl' e := by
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
      refine ⟨hlt, hle, ⟨k, hk, by omega⟩, readLabels_ends hl pos ls tpos tail e' hr, ?_⟩
      have hsplit : Dns.suffixEntries ls tail ++ (tpos, tail) :: tbl =
          (Dns.suffixEntries ls tail ++ [(tpos, tail)]) ++ tbl := by simp
      rw [hsplit]
      exact htab.append (ht.mono (by omega))

/-- `decodeName_reads` as `NameAt`. -/
theorem decodeName_at {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {limit pos e : Nat}
    {n : Dns.Name} (hl : limit ≤ msg.length) (ht : TableReads msg tbl pos)
    (h : Dns.decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    NameAt msg pos n e ∧ e ≤ limit ∧ TableReads msg tbl' e := by
  obtain ⟨-, hle, ⟨k, hk, hkb⟩, hend, htab⟩ := decodeName_reads hl ht h
  exact ⟨⟨⟨k, hk, by omega⟩, hend⟩, hle, htab⟩

/-- The questions from `p` on, each a name field then QTYPE and QCLASS
(RFC 1035 section 4.1.2), the last one ending just before `e`. -/
def QuestionsAt (msg : Dns.Bytes) : Nat → List Dns.Question → Nat → Prop
  | p, [], e => p = e
  | p, q :: qs, e => ∃ f, NameAt msg p q.qname f ∧ f + 4 ≤ msg.length ∧
      q.qtype = Dns.bits 16 (Dns.be16 msg f) ∧ q.qclass = Dns.bits 16 (Dns.be16 msg (f + 2)) ∧
      QuestionsAt msg (f + 4) qs e

theorem decodeQuestion_reads {msg : Dns.Bytes} {tbl tbl' : Dns.Table} {pos e : Nat}
    {q : Dns.Question} (ht : TableReads msg tbl pos)
    (h : Dns.decodeQuestion msg tbl pos = .ok (q, e, tbl')) :
    (∃ f, NameAt msg pos q.qname f ∧ e = f + 4 ∧ e ≤ msg.length ∧
      q.qtype = Dns.bits 16 (Dns.be16 msg f) ∧ q.qclass = Dns.bits 16 (Dns.be16 msg (f + 2))) ∧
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
      obtain ⟨hat, -, htab⟩ := decodeName_at (Nat.le_refl _) ht hname
      simp only at hfit
      exact ⟨⟨p, hat, rfl, by omega, rfl, rfl⟩, htab.mono (by omega)⟩

/-- The decoded questions are the ones the octets hold from `pos` on, in
order, and the table after them reads within their end. -/
theorem decodeQuestions_reads {msg : Dns.Bytes} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos e : Nat} {qs : List Dns.Question},
    TableReads msg tbl pos → Dns.decodeQuestions msg count tbl pos = .ok (qs, e, tbl') →
      QuestionsAt msg pos qs e ∧ TableReads msg tbl' e
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeQuestions, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, ht⟩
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
        obtain ⟨⟨f, hat, rfl, hle, hty, hcl⟩, hentries⟩ := decodeQuestion_reads ht hfirst
        obtain ⟨hqs, hfinal⟩ := decodeQuestions_reads count hentries hrest
        exact ⟨⟨f, hat, hle, hty, hcl, hqs⟩, hfinal⟩

/-- Adjacent name fields from `p` on, the last one ending just before `e`. -/
def NamesAt (msg : Dns.Bytes) : Nat → List Dns.Name → Nat → Prop
  | p, [], e => p = e
  | p, n :: ns, e => ∃ f, NameAt msg p n f ∧ NamesAt msg f ns e

theorem decodeRDataNames_reads {msg : Dns.Bytes} {compressed : Bool} {limit : Nat}
    (hl : limit ≤ msg.length) : ∀ (count : Nat) {pos e : Nat} {tbl tbl' : Dns.Table}
    {names : List Dns.Name}, pos ≤ limit → TableReads msg tbl pos →
    Dns.decodeRDataNames msg compressed limit count pos tbl = .ok (names, e, tbl') →
      pos ≤ e ∧ e ≤ limit ∧ NamesAt msg pos names e ∧ TableReads msg tbl' e
  | 0, _, _, _, _, _, hp, ht, h => by
    simp only [Dns.decodeRDataNames, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨Nat.le_refl _, hp, rfl, ht⟩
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
      obtain ⟨hlt, hpl, ⟨k, hk, hkb⟩, hend, he⟩ := decodeName_reads hl hprior hfirst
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
        obtain ⟨hle, hel, hns, hfinal⟩ := decodeRDataNames_reads hl count hpl hnext hrest
        exact ⟨by omega, hel, ⟨p, ⟨⟨k, hk, by omega⟩, hend⟩, hns⟩, hfinal⟩

/-- Where the names in RDATA occupying `[s, e)` read (RFC 1035 section 3.3,
RFC 3597 section 4): one name filling the RDATA; MX's name after its
preference (3.3.9); SOA's two names before its five 32-bit fields (3.3.13);
MINFO's two names filling it (3.3.7); an extension format's names right
after its fixed octets and before its binary tail. The formats with no name
field have nothing to read. -/
def RDataReads (msg : Dns.Bytes) (s e : Nat) : Dns.RData → Prop
  | .ns n | .md n | .mf n | .cname n | .mb n | .mg n | .mr n | .ptr n => NameAt msg s n e
  | .mx _ n => NameAt msg (s + 2) n e
  | .soa n1 n2 _ _ _ _ _ => ∃ f1 f2, NameAt msg s n1 f1 ∧ NameAt msg f1 n2 f2 ∧ f2 + 20 = e
  | .minfo n1 n2 => ∃ f1, NameAt msg s n1 f1 ∧ NameAt msg f1 n2 e
  | .fields fixed names suffix => NamesAt msg (s + fixed.length) names (e - suffix.length)
  | .a _ | .null _ | .wks _ _ _ | .hinfo _ _ | .txt _ | .aaaa _ | .unknown _ => True

theorem slice_length {msg : Dns.Bytes} {i n : Nat} (h : i + n ≤ msg.length) :
    (Dns.slice msg i n).length = n := by
  simp only [Dns.slice, List.length_take, List.length_drop]
  omega

theorem fields_reads {msg : Dns.Bytes} {s e prefixLen p : Nat} {names : List Dns.Name}
    (hfix : s + prefixLen ≤ e) (hpe : p ≤ e) (hl : e ≤ msg.length)
    (hn : NamesAt msg (s + prefixLen) names p) :
    RDataReads msg s e (.fields (Dns.slice msg s prefixLen) names (Dns.slice msg p (e - p))) := by
  simp only [RDataReads]
  rw [slice_length (by omega), slice_length (by omega), show e - (e - p) = p by omega]
  exact hn

theorem decodeExtension_reads {msg : Dns.Bytes} {legacy : Bool} {fmt : Dns.RDataFormat}
    {tbl tbl' : Dns.Table} {s e : Nat} {rd : Dns.RData}
    (hl : e ≤ msg.length) (ht : TableReads msg tbl s)
    (h : Dns.decodeExtension msg legacy tbl fmt s e = .ok (rd, tbl')) :
    RDataReads msg s e rd ∧ TableReads msg tbl' e := by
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
        obtain ⟨-, hpe, hns, hv⟩ :=
          decodeRDataNames_reads hl _ (by omega) (ht.mono (by omega)) hnames
        have hv' := hv.mono hpe
        have hrd := fields_reads (by omega) hpe hl hns
        cases fmt <;> simp only [Dns.expectEnd, pure, Except.pure] at h
        all_goals repeat' split at h
        all_goals first | (cases h; exact ⟨hrd, hv'⟩) | (cases h)

theorem expectEnd_ok_iff {p e : Nat} {u : Unit} : Dns.expectEnd p e = .ok u ↔ p = e := by
  unfold Dns.expectEnd
  split <;> simp_all [pure, Except.pure, throw, throwThe, MonadExceptOf.throw]

theorem decodeRData_reads {msg : Dns.Bytes} {opq : Bool} {fmt : Dns.RDataFormat}
    {tbl tbl' : Dns.Table} {s e : Nat} {rd : Dns.RData}
    (hl : e ≤ msg.length) (hse : s ≤ e) (ht : TableReads msg tbl s)
    (h : Dns.decodeRData msg opq tbl fmt s e = .ok (rd, tbl')) :
    RDataReads msg s e rd ∧ TableReads msg tbl' e := by
  have step : ∀ {t : Dns.Table} {q : Nat} {v : Dns.Name × Nat × Dns.Table},
      TableReads msg t q → Dns.decodeName msg t e q = .ok v →
      NameAt msg q v.1 v.2.1 ∧ v.2.1 ≤ e ∧ TableReads msg v.2.2 v.2.1 :=
    fun hq hd => decodeName_at hl hq hd
  cases fmt <;> simp only [Dns.decodeRData, bind, Except.bind, pure, Except.pure] at h
  all_goals first | exact decodeExtension_reads hl ht h | skip
  all_goals repeat' split at h
  all_goals first | (cases h; exact ⟨trivial, ht.mono hse⟩) | skip
  all_goals cases h
  all_goals try simp only [expectEnd_ok_iff] at *
  all_goals subst_vars
  all_goals simp only [RDataReads]
  all_goals first
    | (obtain ⟨hr, hpe, ht'⟩ := step ht (by assumption); exact ⟨hr, ht'.mono hpe⟩)
    | (obtain ⟨hr, hpe, ht'⟩ := step (ht.mono (Nat.le_add_right s 2)) (by assumption)
       exact ⟨hr, ht'.mono hpe⟩)
    | (obtain ⟨hr1, -, ht1⟩ := step ht (by assumption)
       obtain ⟨hr2, hpe, ht2⟩ := step ht1 (by assumption)
       first
         | exact ⟨⟨_, _, hr1, hr2, rfl⟩, ht2.mono (by omega)⟩
         | exact ⟨⟨_, hr1, hr2⟩, ht2.mono hpe⟩)

/-- A record at `p` whose RDATA occupies `[s, e)` (RFC 1035 section 4.1.3):
the owner name field ends at `f`, TYPE, CLASS, TTL and RDLENGTH follow it,
the RDATA starts right after them and is RDLENGTH octets long, inside the
message. An ordinary RR's TYPE is not OPT, and its fields and the names in
its RDATA are the octets'. OPT's owner name is the root, its CLASS is the
UDP payload size, its TTL's high octet is the extended RCODE and the next
octet the version (RFC 6891 sections 6.1.2 and 6.1.3). -/
def RecordAt (msg : Dns.Bytes) (p s e : Nat) : Dns.AdditionalRecord → Prop
  | .rr r => ∃ f, NameAt msg p r.name f ∧ s = f + 10 ∧ e = s + Dns.be16 msg (f + 8) ∧
      e ≤ msg.length ∧ Dns.be16 msg f ≠ Dns.RRType.opt ∧
      r.type = Dns.bits 16 (Dns.be16 msg f) ∧ r.rclass = Dns.bits 16 (Dns.be16 msg (f + 2)) ∧
      r.ttlRaw = Dns.bits 32 (Dns.be32 msg (f + 4)) ∧ RDataReads msg s e r.rdata
  | .opt o => Dns.octet msg p = 0 ∧ ∃ f, Ends msg p f ∧ s = f + 10 ∧
      e = s + Dns.be16 msg (f + 8) ∧ e ≤ msg.length ∧ Dns.be16 msg f = Dns.RRType.opt ∧
      o.udpPayloadSize = Dns.bits 16 (Dns.be16 msg (f + 2)) ∧
      o.extendedRcode = Dns.bits 8 (Dns.be32 msg (f + 4) / 2 ^ 24) ∧
      o.version = Dns.bits 8 (Dns.be32 msg (f + 4) / 2 ^ 16)

/-- A record row: the owner name's position, the RDATA's start, and the
record's end. -/
abbrev Row := Nat × Nat × Nat

/-- The rows of the records from `p` on, each record starting where the one
before it ends, the last one ending at `e`. -/
def RowsAt (msg : Dns.Bytes) : Nat → List Row → List Dns.AdditionalRecord → Nat → Prop
  | p, [], [], e => p = e
  | p, row :: rows, r :: rs, e =>
    row.1 = p ∧ RecordAt msg row.1 row.2.1 row.2.2 r ∧ RowsAt msg row.2.2 rows rs e
  | _, _, _, _ => False

theorem decodeRecord_reads {msg : Dns.Bytes} {opq : Bool} {tbl tbl' : Dns.Table} {pos e : Nat}
    {r : Dns.AdditionalRecord} (ht : TableReads msg tbl pos)
    (h : Dns.decodeRecord msg opq tbl pos = .ok (r, e, tbl')) :
    pos < e ∧ TableReads msg tbl' e ∧ ∃ s, RecordAt msg pos s e r := by
  simp only [Dns.decodeRecord, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i result hname
    obtain ⟨n, p, entries⟩ := result
    obtain ⟨hlt, hle, ⟨k, hk, hkb⟩, hend, htab⟩ := decodeName_reads (Nat.le_refl _) ht hname
    simp only at h
    split at h
    · cases h
    · rename_i hfit
      split at h
      · cases h
      · rename_i hrend
        split at h
        · rename_i hopt
          split at h
          · cases h
          · rename_i hroot
            split at h
            · cases h
            · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl, rfl⟩ := h
              simp only [gt_iff_lt, Nat.not_lt] at hfit hrend
              exact ⟨by omega, htab.mono (by omega), p + 10, by simpa using hroot,
                p, hend, rfl, rfl, hrend, hopt, rfl, rfl, rfl⟩
        · rename_i hopt
          split at h
          · cases h
          · rename_i rd hrd
            obtain ⟨rdata, entries'⟩ := rd
            simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl, rfl⟩ := h
            simp only [gt_iff_lt, Nat.not_lt] at hfit hrend
            obtain ⟨hrr, htab'⟩ := decodeRData_reads hrend (by omega) (htab.mono (by omega)) hrd
            exact ⟨by omega, htab', p + 10, p, ⟨⟨k, hk, by omega⟩, hend⟩, rfl, rfl, hrend, hopt,
              rfl, rfl, rfl, hrr⟩

/-- The decoded records are the ones the octets hold from `pos` on, in
order, each starting where the one before it ends. -/
theorem decodeRecords_reads {msg : Dns.Bytes} {opq : Bool} : ∀ (count : Nat)
    {tbl tbl' : Dns.Table} {pos e : Nat} {rs : List Dns.AdditionalRecord},
    TableReads msg tbl pos → Dns.decodeRecords msg opq count tbl pos = .ok (rs, e, tbl') →
      TableReads msg tbl' e ∧ ∃ rows : List Row, RowsAt msg pos rows rs e
  | 0, _, _, _, _, _, ht, h => by
    simp only [Dns.decodeRecords, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨ht, [], rfl⟩
  | count + 1, _, _, pos, _, _, ht, h => by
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
        obtain ⟨-, hentries, s, hat⟩ := decodeRecord_reads ht hfirst
        obtain ⟨hfinal, rows, hrows⟩ := decodeRecords_reads count hentries hrest
        exact ⟨hfinal, (pos, s, p) :: rows, rfl, hat, hrows⟩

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

/-- A decoded message is laid out in its octets as RFC 1035 section 4.1
says: the questions from offset 12, just after the header (4.1.1), then
the answer records from where the questions end, the authority records from
where the answers end, and the additional records from there to the end of
the message. Every name, TYPE, CLASS, TTL and RDATA bound is the octets'. -/
theorem decodeWith_reads {opq : Bool} {msg : Dns.Bytes} {m : Dns.Message}
    (h : Dns.decodeWith opq msg = .ok m) :
    ∃ p1 p2 p3, QuestionsAt msg 12 m.question p1 ∧
      (∃ rows : List Row, RowsAt msg p1 rows (m.answer.map .rr) p2) ∧
      (∃ rows : List Row, RowsAt msg p2 rows (m.authority.map .rr) p3) ∧
      (∃ rows : List Row, RowsAt msg p3 rows m.additional msg.length) := by
  simp only [Dns.decodeWith, bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i qres hq
      obtain ⟨qs, p1, t1⟩ := qres
      obtain ⟨hqs, ht1⟩ := decodeQuestions_reads _ (TableReads.nil msg 12) hq
      simp only at h
      split at h
      · cases h
      · rename_i ares ha
        obtain ⟨anRaw, p2, t2⟩ := ares
        obtain ⟨ht2, arows, harows⟩ := decodeRecords_reads _ ht1 ha
        simp only at h
        split at h
        · cases h
        · rename_i an han
          split at h
          · cases h
          · rename_i nres hn
            obtain ⟨nsRaw, p3, t3⟩ := nres
            obtain ⟨ht3, nrows, hnrows⟩ := decodeRecords_reads _ ht2 hn
            simp only at h
            split at h
            · cases h
            · rename_i ns hns
              split at h
              · cases h
              · rename_i rres hr
                obtain ⟨ar, p4, t4⟩ := rres
                obtain ⟨-, rrows, hrrows⟩ := decodeRecords_reads _ ht3 hr
                simp only at h
                split at h
                · cases h
                · split at h
                  · cases h
                  · rename_i hend
                    simp only [pure, Except.pure, Except.ok.injEq] at h
                    subst h
                    have hp4 : p4 = msg.length := by simpa using hend
                    subst hp4
                    exact ⟨p1, p2, p3, hqs, ⟨arows, by rw [plainRRs_map han]; exact harows⟩,
                      ⟨nrows, by rw [plainRRs_map hns]; exact hnrows⟩, ⟨rrows, hrrows⟩⟩

/-- The first question's name reads at offset 12. -/
theorem decodeWith_question {opq : Bool} {msg : Dns.Bytes} {m : Dns.Message}
    (h : Dns.decodeWith opq msg = .ok m) {q : Dns.Question} (hq : m.question.head? = some q) :
    ∃ f, NameAt msg 12 q.qname f := by
  obtain ⟨p1, -, -, hqs, -⟩ := decodeWith_reads h
  cases hm : m.question with
  | nil => simp [hm] at hq
  | cons x xs =>
    rw [hm] at hqs hq
    simp only [List.head?_cons, Option.some.injEq] at hq
    subst hq
    obtain ⟨f, hat, -⟩ := hqs
    exact ⟨f, hat⟩

end DnsEngine.NameReads

#print axioms DnsEngine.NameReads.readLabels_reads
#print axioms DnsEngine.NameReads.readLabels_ends
#print axioms DnsEngine.NameReads.Ends.unique
#print axioms DnsEngine.NameReads.decodeName_reads
#print axioms DnsEngine.NameReads.decodeRData_reads
#print axioms DnsEngine.NameReads.decodeRecords_reads
#print axioms DnsEngine.NameReads.decodeWith_reads
#print axioms DnsEngine.NameReads.decodeWith_question
