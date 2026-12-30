import Dns.Facts.ProtoSpec

/-! # Where a message spells a name

A name in a message is labels in line, then the root octet or a pointer to a prior
occurrence that spells the rest (RFC 1035 4.1.4). The decoder of `rfc/dns` finds the name
that a pointer leads to in a table of the names before it. The octets spell each name of
that table at its place (`Placed`), so a program that has the octets alone reads the
names that the decoder read. -/

set_option autoImplicit false

namespace DnsMessage

open Dns

/-- The octets `o` spell the name `n` at place `p`. `k` counts the labels and the pointers
on the way to its root octet. -/
inductive Spells (o : Bytes) : Nat → Nat → Name → Prop
  | root {p : Nat} (inside : p < o.length) (zero : octet o p = 0) : Spells o 0 p []
  | label {k p : Nat} {n : Name} (some_ : 0 < octet o p) (short : octet o p < 64)
      (inside : p + 1 + octet o p ≤ o.length)
      (rest : Spells o k (p + 1 + octet o p) n) :
      Spells o (k + 1) p (slice o (p + 1) (octet o p) :: n)
  | pointer {k p target : Nat} {n : Name} (tag : 192 ≤ octet o p)
      (inside : p + 2 ≤ o.length)
      (leads : target = (octet o p - 192) * 256 + octet o (p + 1))
      (prior : target < p) (rest : Spells o k target n) : Spells o (k + 1) p n

theorem Spells.starts {o : Bytes} {k p : Nat} {n : Name} (spells : Spells o k p n) : p < o.length := by
  cases spells <;> omega

/-- The octets `o` spell each name of `tbl` at its place, which is before `stop`. -/
def Placed (o : Bytes) (tbl : Table) (stop : Nat) : Prop :=
  ∀ entry ∈ tbl, entry.1 < stop ∧ ∃ k, Spells o k entry.1 entry.2

variable {o : Bytes}

theorem placed_nil (stop : Nat) : Placed o [] stop := fun _ h => absurd h List.not_mem_nil

theorem Placed.mono {tbl : Table} {stop later : Nat} (placed : Placed o tbl stop)
    (le : stop ≤ later) : Placed o tbl later := fun entry h =>
  ⟨Nat.lt_of_lt_of_le (placed entry h).1 le, (placed entry h).2⟩

theorem Placed.append {a b : Table} {stop : Nat} (left : Placed o a stop)
    (right : Placed o b stop) : Placed o (a ++ b) stop := fun entry h =>
  (List.mem_append.mp h).elim (left entry) (right entry)

private theorem Placed.one {place stop : Nat} {name : Name} (before : place < stop)
    (spells : ∃ k, Spells o k place name) : Placed o [(place, name)] stop := fun _ h =>
  List.mem_singleton.mp h ▸ ⟨before, spells⟩

private theorem readLabels_placed {tbl : Table} {limit pos : Nat} (placed : Placed o tbl pos)
    (within : limit ≤ o.length) {ls : List (Nat × Label)} {place : Nat} {tail : Name} {e : Nat}
    (h : readLabels o tbl limit pos = .ok (ls, place, tail, e)) :
    pos < e ∧ e ≤ limit ∧ (∃ k, Spells o k pos (ls.map Prod.snd ++ tail)) ∧
      Placed o (suffixEntries ls tail ++ [(place, tail)]) e := by
  fun_induction readLabels o tbl limit pos generalizing ls place tail e
  all_goals first | (cases h; done) | skip
  · rename_i pos inside _ zero
    cases h
    have spells : ∃ k, Spells o k pos [] := ⟨0, .root (by omega) zero⟩
    exact ⟨by omega, by omega, spells, .one (by omega) spells⟩
  · rename_i pos inside _ nonzero short fits ls' place' tail' e' rest ih
    cases h
    obtain ⟨before, le, ⟨k, spells⟩, own⟩ := ih (placed.mono (by omega)) rest
    have spells : ∃ k, Spells o k pos _ :=
      ⟨k + 1, .label (Nat.pos_of_ne_zero nonzero) short (by omega) spells⟩
    exact ⟨by omega, le, spells, (Placed.one (by omega) spells).append own⟩
  · rename_i pos inside _ _ _ pointer fits name found
    cases h
    obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.mp found
    obtain ⟨prior, k, spells⟩ := placed (_, name) (List.mem_append_right _ List.mem_cons_self)
    have spells : ∃ k, Spells o k pos name := ⟨k + 1, .pointer pointer (by omega) rfl prior spells⟩
    exact ⟨by omega, by omega, spells, .one (by omega) spells⟩

/-- The octets spell a name that the decoder read, and each name of the table after it. -/
theorem decodeName_placed {tbl tbl' : Table} {limit pos e : Nat} {name : Name}
    (placed : Placed o tbl pos) (within : limit ≤ o.length)
    (h : decodeName o tbl limit pos = .ok (name, e, tbl')) :
    pos < e ∧ e ≤ limit ∧ (∃ k, Spells o k pos name) ∧ Placed o tbl' e := by
  unfold decodeName at h
  cases read : readLabels o tbl limit pos with
  | error _ => simp [read, bind, Except.bind] at h
  | ok v =>
    simp only [read, bind, Except.bind] at h
    split at h
    · cases h
    cases h
    obtain ⟨before, le, spells, own⟩ := readLabels_placed placed within read
    refine ⟨before, le, spells, ?_⟩
    simpa using own.append (placed.mono (Nat.le_of_lt before))

private theorem decodeRDataNames_placed (compressed : Bool) {e : Nat} (within : e ≤ o.length) :
    ∀ (count pos : Nat) {tbl tbl' : Table} {names : List Name} {after : Nat}, pos ≤ e →
      Placed o tbl pos →
      decodeRDataNames o compressed e count pos tbl = .ok (names, after, tbl') →
      Placed o tbl' e
  | 0, pos, tbl, tbl', names, after, le, placed, h => by
    cases h
    exact placed.mono le
  | count + 1, pos, tbl, tbl', names, after, le, placed, h => by
    simp only [decodeRDataNames, bind, Except.bind] at h
    split at h
    · cases h
    rename_i one
    obtain ⟨before, le, -, own⟩ := decodeName_placed
      (by cases compressed; exact placed_nil _; exact placed) within one
    split at h
    · cases h
    rename_i rest
    cases h
    exact decodeRDataNames_placed compressed within count _ le
      (by cases compressed; exact own.append (placed.mono (Nat.le_of_lt before)); exact own) rest

private theorem decodeExtension_placed {legacy : Bool} {tbl tbl' : Table} {format : RDataFormat}
    {s e : Nat} {data : RData} (within : e ≤ o.length) (placed : Placed o tbl s)
    (h : decodeExtension o legacy tbl format s e = .ok (data, tbl')) : Placed o tbl' e := by
  simp only [decodeExtension, bind, Except.bind] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i names
  have own := decodeRDataNames_placed _ within _ _ (by omega) (placed.mono (by omega)) names
  cases format <;> dsimp only [pure, Except.pure] at h <;> (repeat' split at h) <;> cases h <;>
    exact own

theorem decodeRData_placed {unknown : Bool} {tbl tbl' : Table} {format : RDataFormat} {s e : Nat}
    {data : RData} (within : e ≤ o.length) (le : s ≤ e) (placed : Placed o tbl s)
    (h : decodeRData o unknown tbl format s e = .ok (data, tbl')) : Placed o tbl' e := by
  cases format
  all_goals first
    | exact decodeExtension_placed within placed h
    | simp only [decodeRData, bind, Except.bind, pure, Except.pure, throw, throwThe,
        MonadExceptOf.throw] at h
  case ns | md | mf | cname | mb | mg | mr | ptr =>
    (repeat' split at h) <;> cases h
    rename_i one _ _ _
    obtain ⟨_, le, -, own⟩ := decodeName_placed placed within one
    exact own.mono le
  case mx =>
    (repeat' split at h) <;> cases h
    rename_i one _ _ _
    obtain ⟨_, le, -, own⟩ := decodeName_placed (placed.mono (by omega)) within one
    exact own.mono le
  case soa | minfo =>
    (repeat' split at h) <;> cases h
    rename_i one _ _ two _ _ _
    obtain ⟨-, -, -, own⟩ := decodeName_placed placed within one
    obtain ⟨-, le, -, own⟩ := decodeName_placed own within two
    exact own.mono le
  all_goals (repeat' split at h) <;> cases h <;> exact placed.mono le

/-- The octets spell each name of the table after a record. -/
theorem decodeRecord_placed {unknown : Bool} {tbl tbl' : Table} {pos e : Nat}
    {record : AdditionalRecord} (placed : Placed o tbl pos)
    (h : decodeRecord o unknown tbl pos = .ok (record, e, tbl')) : Placed o tbl' e := by
  simp only [decodeRecord, bind, Except.bind, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  rename_i one
  obtain ⟨-, -, -, own⟩ := decodeName_placed placed (Nat.le_refl _) one
  (repeat' split at h) <;> cases h
  · exact own.mono (by omega)
  · rename_i data
    exact decodeRData_placed (by omega) (by omega) (own.mono (by omega)) data

/-- The octets spell each name of the table after a question. -/
theorem decodeQuestion_placed {tbl tbl' : Table} {pos e : Nat} {question : Question}
    (placed : Placed o tbl pos)
    (h : decodeQuestion o tbl pos = .ok (question, e, tbl')) : Placed o tbl' e := by
  simp only [decodeQuestion, bind, Except.bind] at h
  split at h
  · cases h
  rename_i one
  obtain ⟨-, -, -, own⟩ := decodeName_placed placed (Nat.le_refl _) one
  split at h <;> cases h
  exact own.mono (by omega)

end DnsMessage
