import Dns.Facts.Wire

/-! # A message is at least as long as each question in it

A name in a message may be shorter there than it is in full, as it can end in a pointer to an earlier name (RFC 1035, section 4.1.4). That earlier
name takes octets too, so a question in full still has no more octets than the message has up to its end (`decodeQuestions_length`). A record
after the questions has 11 octets at least (`decodeRecords_length`). -/

open Dns.Wire

set_option autoImplicit false

namespace Dns

theorem ok_of_bind {α β : Type} {x : Except DecodeError α} {f : α → Except DecodeError β} {y : β} (is : x >>= f = .ok y) :
    ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error => cases is
  | ok a => exact ⟨a, rfl, is⟩

/-- Each name that a pointer can stand for is as long in full as the octets of the message between its header and `pos`, or shorter. -/
def Behind (tbl : Table) (pos : Nat) : Prop := ∀ entry ∈ tbl, Name.wireLength entry.2 + 12 ≤ pos

variable {msg : Bytes} {tbl tbl' : Table} {limit pos e : Nat}

theorem Behind.mono {pos' : Nat} (behind : Behind tbl pos) (later : pos ≤ pos') : Behind tbl pos' :=
  fun entry mem => Nat.le_trans (behind entry mem) later

theorem readLabels_further {ls : List (Nat × Label)} {at_ : Nat} {tail : Name} (read : readLabels msg tbl limit pos = .ok (ls, at_, tail, e)) :
    pos < e := by
  fun_induction readLabels msg tbl limit pos generalizing ls at_ tail e
  all_goals cases read
  · omega
  · rename_i ih
    have := ih ‹_›
    omega
  · omega

theorem readLabels_length {base : Nat} (behind : Behind tbl base) (after : 12 ≤ base) {ls : List (Nat × Label)} {at_ : Nat} {tail : Name}
    (read : readLabels msg tbl limit pos = .ok (ls, at_, tail, e)) : Name.wireLength (ls.map Prod.snd ++ tail) + 12 + pos ≤ e + base := by
  fun_induction readLabels msg tbl limit pos generalizing ls at_ tail e
  all_goals cases read
  · simp only [List.map_nil, List.append_nil, Name.wireLength, List.foldr_nil]
    omega
  · rename_i ih
    have := ih ‹_›
    simp only [List.map_cons, List.cons_append, Name.wireLength, List.foldr_cons, slice, List.length_take] at this ⊢
    omega
  · rename_i tail found
    have : Name.wireLength tail + 12 ≤ base := behind _ (lookup_mem found)
    show Name.wireLength tail + 12 + _ ≤ _
    omega

/-- Each part of a name is no longer than the name. -/
theorem suffixEntries_length {ls : List (Nat × Label)} {tail : Name} {at_ : Nat} (whole : Name.wireLength (ls.map Prod.snd ++ tail) + 12 ≤ pos)
    (behind : Behind tbl pos) : Behind (suffixEntries ls tail ++ (at_, tail) :: tbl) pos := by
  induction ls with
  | nil => exact List.forall_mem_cons.mpr ⟨whole, behind⟩
  | cons l ls ih =>
    refine List.forall_mem_cons.mpr ⟨whole, ih ?_⟩
    simp only [List.map_cons, List.cons_append, Name.wireLength, List.foldr_cons] at whole ⊢
    omega

/-- What `decodeName` read: the labels in the message, and the rest of the name. -/
theorem decodeName_parts {n : Name} (read : decodeName msg tbl limit pos = .ok (n, e, tbl')) : ∃ ls at_ tail,
    readLabels msg tbl limit pos = .ok (ls, at_, tail, e) ∧ n = ls.map Prod.snd ++ tail ∧ tbl' = suffixEntries ls tail ++ (at_, tail) :: tbl := by
  obtain ⟨⟨ls, at_, tail, _⟩, labels, read⟩ := ok_of_bind read
  dsimp only at read
  split at read
  · cases read
  cases read
  exact ⟨ls, at_, tail, labels, rfl, rfl⟩

theorem decodeName_length (behind : Behind tbl pos) (after : 12 ≤ pos) {n : Name} (read : decodeName msg tbl limit pos = .ok (n, e, tbl')) :
    n.wireLength + 12 ≤ e ∧ Behind tbl' e := by
  obtain ⟨_, _, _, labels, rfl, rfl⟩ := decodeName_parts read
  have := readLabels_length behind after labels
  exact ⟨by omega, suffixEntries_length (by omega) (behind.mono (Nat.le_of_lt (readLabels_further labels)))⟩

theorem decodeQuestions_length {count : Nat} (behind : Behind tbl pos) (after : 12 ≤ pos) {qs : List Question}
    (read : decodeQuestions msg count tbl pos = .ok (qs, e, tbl')) : pos ≤ e ∧ ∀ q ∈ qs, q.qname.wireLength + 16 ≤ e := by
  induction count generalizing tbl pos qs with
  | zero => cases read; exact ⟨Nat.le_refl _, nofun⟩
  | succ count ih =>
    obtain ⟨⟨q, _, _⟩, one, read⟩ := ok_of_bind read
    obtain ⟨⟨qs, _, _⟩, rest, read⟩ := ok_of_bind read
    cases read
    obtain ⟨⟨n, _, _⟩, named, one⟩ := ok_of_bind one
    dsimp only at one
    split at one
    · cases one
    cases one
    obtain ⟨_, _, _, labels, -⟩ := decodeName_parts named
    have := readLabels_further labels
    obtain ⟨whole, behind⟩ := decodeName_length behind after named
    obtain ⟨later, all⟩ := ih (behind.mono (Nat.le_add_right _ 4)) (by omega) rest
    exact ⟨by omega, List.forall_mem_cons.mpr ⟨by dsimp only; omega, all⟩⟩

theorem decodeRecords_length {opq : Bool} {count : Nat} {rs : List AdditionalRecord}
    (read : decodeRecords msg opq count tbl pos = .ok (rs, e, tbl')) : pos + 11 * rs.length ≤ e := by
  induction count generalizing tbl pos rs with
  | zero => cases read; exact Nat.le_refl _
  | succ count ih =>
    obtain ⟨⟨r, next, _⟩, one, read⟩ := ok_of_bind read
    obtain ⟨⟨rs, _, _⟩, rest, read⟩ := ok_of_bind read
    cases read
    obtain ⟨⟨_, named, _⟩, isName, one⟩ := ok_of_bind one
    obtain ⟨_, _, _, labels, -⟩ := decodeName_parts isName
    have := readLabels_further labels
    have : named + 10 ≤ next := by
      dsimp only at one
      split at one
      · cases one
      split at one
      · cases one
      split at one
      · split at one
        · cases one
        obtain ⟨_, -, one⟩ := ok_of_bind one
        cases one
        omega
      · obtain ⟨_, -, one⟩ := ok_of_bind one
        cases one
        omega
    have := ih rest
    simp only [List.length_cons]
    omega

/-- The header and any question of a message, in full, with 11 octets for each additional record, are no longer than the message. -/
theorem decodeWith_length {opq : Bool} {m : Message} (read : decodeWith opq msg = .ok m) :
    12 + 11 * m.additional.length ≤ msg.length ∧ ∀ q ∈ m.question, q.qname.wireLength + 16 + 11 * m.additional.length ≤ msg.length := by
  unfold decodeWith at read
  split at read
  · cases read
  obtain ⟨⟨_, _, _⟩, questions, read⟩ := ok_of_bind read
  obtain ⟨⟨_, _, _⟩, answer, read⟩ := ok_of_bind read
  obtain ⟨_, -, read⟩ := ok_of_bind read
  obtain ⟨⟨_, _, _⟩, authority, read⟩ := ok_of_bind read
  obtain ⟨_, -, read⟩ := ok_of_bind read
  obtain ⟨⟨_, _, _⟩, additional, read⟩ := ok_of_bind read
  dsimp only at read
  split at read
  · cases read
  split at read
  · cases read
  cases read
  obtain ⟨from_, each⟩ := decodeQuestions_length (tbl := []) nofun (Nat.le_refl _) questions
  have := decodeRecords_length answer
  have := decodeRecords_length authority
  have := decodeRecords_length additional
  exact ⟨by dsimp only; omega, fun q mem => by have := each q mem; dsimp only; omega⟩

end Dns
