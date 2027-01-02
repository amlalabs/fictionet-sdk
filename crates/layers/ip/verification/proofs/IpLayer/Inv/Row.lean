import IpLayer.Inv.OwedMessage
import FictionetLayerIp.Groups.icmp_Message

/-! # The messages owed lie one behind the other in the queue's octets

`Row ms bs start count first front held`: from its `first`-th on, the places of a ring of `count` places that starts at
`start` hold the messages `held`, the octets of the first from `front` on and those of each other right behind the ones of
the message before it. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip IpLayerWire
open FictionetSpec.Ip

set_option autoImplicit false

namespace IpLayerQueue

/-- The message that the entry `m` describes in the octets `bs`, with how it leaves. -/
def messageAt (m : icmp.Message) (bs : Slice U8) : OwedMessage :=
  { nextHop := addrOf m.hop, bytes := wire ((bs.val.drop m.offset.val).take m.len.val), tos := 0,
    piece := m.piece.val, gone := m.gone.val, identification := m.identification.val }

/-- How many octets the messages `held` have. -/
def octets (held : List OwedMessage) : Nat := (held.map (·.bytes.length)).sum

@[simp] theorem octets_nil : octets [] = 0 := rfl

@[simp] theorem octets_cons (m : OwedMessage) (held : List OwedMessage) : octets (m :: held) = m.bytes.length + octets held := rfl

@[simp] theorem octets_append (xs ys : List OwedMessage) : octets (xs ++ ys) = octets xs + octets ys := by
  simp [octets]

def Row (ms : Slice icmp.Message) (bs : Slice U8) (start count : Nat) : Nat → Nat → List OwedMessage → Prop
  | _, _, [] => True
  | first, front, m :: held => ∃ r : icmp.Message, ms.val[(start + first) % count]? = some r ∧ r.offset.val = front ∧
      front + r.len.val ≤ bs.length ∧ m = messageAt r bs ∧ Row ms bs start count (first + 1) (front + r.len.val) held

theorem messageAt_length {r : icmp.Message} {bs : Slice U8} (fits : r.offset.val + r.len.val ≤ bs.length) :
    (messageAt r bs).bytes.length = r.len.val := by
  simp only [messageAt, wire, List.length_map, List.length_take, List.length_drop, Slice.length] at fits ⊢
  omega

/-- An entry describes the same message in octets that are the same where it lies. -/
theorem messageAt_same {r : icmp.Message} {bs bs' : Slice U8} (offset : Usize)
    (same : ∀ j < r.len.val, bs'.val[offset.val + j]? = bs.val[r.offset.val + j]?) :
    messageAt { r with offset } bs' = messageAt r bs := by
  simp only [messageAt, OwedMessage.mk.injEq, StackBoundary.Frame.mk.injEq, and_true, true_and]
  congr 1
  refine List.ext_getElem? fun j => ?_
  simp only [List.getElem?_take, List.getElem?_drop]
  split
  · exact same j ‹_›
  · rfl

section
variable {ms ms' : Slice icmp.Message} {bs bs' : Slice U8} {start count : Nat}

/-- Two rows, the second behind the first, are one. -/
theorem row_append : ∀ {first front : Nat} (xs ys : List OwedMessage), Row ms bs start count first front (xs ++ ys) ↔
    Row ms bs start count first front xs ∧ Row ms bs start count (first + xs.length) (front + octets xs) ys
  | _, _, [], _ => by simp [Row]
  | first, front, x :: xs, ys => by
    simp only [List.cons_append, Row, row_append xs ys, List.length_cons, octets_cons]
    constructor
    · rintro ⟨r, read, at_, fits, rfl, row, rest⟩
      rw [← at_] at fits
      rw [messageAt_length fits, ← Nat.add_assoc front, Nat.add_comm xs.length, ← Nat.add_assoc first]
      exact ⟨⟨r, read, at_, at_ ▸ fits, rfl, row⟩, rest⟩
    · rintro ⟨⟨r, read, at_, fits, rfl, row⟩, rest⟩
      rw [← at_] at fits
      rw [messageAt_length fits, ← Nat.add_assoc front, Nat.add_comm xs.length, ← Nat.add_assoc first] at rest
      exact ⟨r, read, at_, at_ ▸ fits, rfl, row, rest⟩

/-- A row ends inside the octets. -/
theorem Row.inside : ∀ {first front : Nat} {held : List OwedMessage}, Row ms bs start count first front held →
    front ≤ bs.length → front + octets held ≤ bs.length
  | _, _, [], _, front => front
  | _, _, _ :: _, ⟨r, _, at_, fits, eq, row⟩, _ => by
    subst eq
    rw [octets_cons, messageAt_length (at_ ▸ fits), ← Nat.add_assoc]
    exact row.inside fits

/-- A row stays where neither its places nor its octets are written, also when more octets follow. -/
theorem Row.kept : ∀ {first front : Nat} {held : List OwedMessage}, Row ms bs start count first front held →
    (∀ i < held.length, ms'.val[(start + (first + i)) % count]? = ms.val[(start + (first + i)) % count]?) →
    (∀ p, front ≤ p → p < front + octets held → bs'.val[p]? = bs.val[p]?) → bs.length ≤ bs'.length →
    Row ms' bs' start count first front held
  | _, _, [], _, _, _, _ => trivial
  | first, front, _ :: held, ⟨r, read, at_, fits, eq, row⟩, places, same, length => by
    subst eq
    rw [octets_cons, messageAt_length (at_ ▸ fits)] at same
    refine ⟨r, (places 0 (by simp)).trans read, at_, fits.trans length,
      (messageAt_same r.offset fun j inside => same _ (by omega) (by omega)).symm, row.kept (fun i inside => ?_)
        (fun p from_ to_ => same p (by omega) (by omega)) length⟩
    have := places (i + 1) (by simpa using inside)
    rwa [Nat.add_comm i 1, ← Nat.add_assoc first] at this

/-- The same row, counted from the place after `start`. -/
theorem Row.shift {next : Nat} (is : next = (start + 1) % count) : ∀ {first front : Nat} {held : List OwedMessage},
    Row ms bs start count (first + 1) front held → Row ms bs next count first front held
  | _, _, [], _ => trivial
  | first, _, _ :: _, ⟨r, read, at_, fits, message, row⟩ =>
    ⟨r, by rw [is, Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1]; exact read, at_, fits, message, row.shift is⟩

/-- The entries say which messages a row holds. -/
theorem Row.unique : ∀ {first front front' : Nat} {held held' : List OwedMessage}, Row ms bs start count first front held →
    Row ms bs start count first front' held' → held.length = held'.length → held = held'
  | _, _, _, [], [], _, _, _ => rfl
  | _, _, _, _ :: _, _ :: _, ⟨_, read, _, _, is, row⟩, ⟨_, read', _, _, is', row'⟩, length => by
    cases read.symm.trans read'
    rw [is, is', row.unique row' (Nat.succ.inj length)]

/-- The entry of a message in a row. -/
theorem Row.entry {first front : Nat} {xs ys : List OwedMessage} {m : OwedMessage}
    (row : Row ms bs start count first front (xs ++ m :: ys)) : ∃ r : icmp.Message,
      ms.val[(start + (first + xs.length)) % count]? = some r ∧ r.offset.val = front + octets xs ∧
        r.offset.val + r.len.val ≤ bs.length ∧ m = messageAt r bs := by
  obtain ⟨_, r, read, at_, fits, message, _⟩ := (row_append _ _).1 row
  exact ⟨r, read, at_, at_ ▸ fits, message⟩

/-- An entry is written over with one for the same octets, the others are kept. -/
theorem Row.set {first front : Nat} {xs ys : List OwedMessage} {m : OwedMessage}
    (row : Row ms bs start count first front (xs ++ m :: ys))
    (other : ∀ i < (xs ++ m :: ys).length, i ≠ xs.length →
      ms'.val[(start + (first + i)) % count]? = ms.val[(start + (first + i)) % count]?) {r r' : icmp.Message}
    (old : ms.val[(start + (first + xs.length)) % count]? = some r)
    (new : ms'.val[(start + (first + xs.length)) % count]? = some r') (offset : r'.offset = r.offset) (len : r'.len = r.len) :
    Row ms' bs start count first front (xs ++ messageAt r' bs :: ys) := by
  obtain ⟨before, s, read, at_, fits, _, after⟩ := (row_append _ _).1 row
  cases read.symm.trans old
  simp only [List.length_append, List.length_cons] at other
  refine (row_append _ _).2 ⟨before.kept (fun i inside => other i (by omega) (by omega)) (fun _ _ _ => rfl) le_rfl,
    r', new, offset ▸ at_, len ▸ fits, rfl, len ▸ after.kept (fun i inside => ?_) (fun _ _ _ => rfl) le_rfl⟩
  have := other (xs.length + 1 + i) (by omega) (by omega)
  simpa only [Nat.add_assoc] using this

end

end IpLayerQueue
