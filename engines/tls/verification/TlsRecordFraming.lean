import TlsRecordCodec

/-!
A bounded record accumulator. A ready record refuses another byte until
its consumer takes it, so record boundaries do not depend on stream ranges.
Bytes accumulate in reverse order and are reversed once per record.
This is an executable specification, not a translated Rust implementation.
-/

namespace TlsEngine.RecordFraming

abbrev Bytes := Tls.Bytes

structure Header where
  kind : UInt8
  versionHi : UInt8
  versionLo : UInt8
  lengthHi : UInt8
  lengthLo : UInt8
deriving DecidableEq, Repr

def Header.bytes (h : Header) : Bytes :=
  [h.kind, h.versionHi, h.versionLo, h.lengthHi, h.lengthLo]

def Header.length (h : Header) : UInt16 :=
  UInt16.ofNat (h.lengthHi.toNat * 256 + h.lengthLo.toNat)

theorem Header.length_exact (h : Header) :
    h.length.toNat = h.lengthHi.toNat * 256 + h.lengthLo.toNat := by
  exact UInt16.toNat_ofNat_of_lt' (word_bound _ _)

inductive Prefix where
  | empty
  | kind (kind : UInt8)
  | versionHi (kind hi : UInt8)
  | versionLo (kind hi lo : UInt8)
  | lengthHi (kind hi lo lengthHi : UInt8)
deriving DecidableEq, Repr

def Prefix.bytes : Prefix → Bytes
  | .empty => []
  | .kind k => [k]
  | .versionHi k hi => [k, hi]
  | .versionLo k hi lo => [k, hi, lo]
  | .lengthHi k hi lo len => [k, hi, lo, len]

inductive Framer where
  | head (part : Prefix)
  | body (header : Header) (remaining : UInt16) (reversed : Bytes)
  | ready (wire : Bytes)
deriving DecidableEq, Repr

def initial : Framer := .head .empty

def pending : Framer → Bytes
  | .head p => p.bytes
  | .body h _ rev => h.bytes ++ rev.reverse
  | .ready bytes => bytes

def room : Framer → Bool
  | .ready _ => false
  | _ => true

/-- Above the global record ceiling, only the five header octets are
retained. The receiver then produces record_overflow from those bytes. -/
def start (h : Header) : Framer :=
  if h.length.toNat > 16640 ∨ h.length = 0 then .ready h.bytes
  else .body h h.length []

def push : Framer → UInt8 → Option Framer
  | .head .empty, b => some (.head (.kind b))
  | .head (.kind k), b => some (.head (.versionHi k b))
  | .head (.versionHi k hi), b => some (.head (.versionLo k hi b))
  | .head (.versionLo k hi lo), b => some (.head (.lengthHi k hi lo b))
  | .head (.lengthHi k hi lo lh), b => some (start ⟨k, hi, lo, lh, b⟩)
  | .body h remaining rev, b =>
    if remaining ≤ 1 then some (.ready (h.bytes ++ (b :: rev).reverse))
    else some (.body h (remaining - 1) (b :: rev))
  | .ready _, _ => none

def pop : Framer → Option (Bytes × Framer)
  | .ready bytes => some (bytes, initial)
  | _ => none

/-- The machine counter and retained bytes account for precisely the
header's declared length. No lifetime history belongs to this invariant. -/
def Valid : Framer → Prop
  | .head _ => True
  | .body h remaining rev =>
    0 < remaining.toNat ∧ rev.length + remaining.toNat = h.length.toNat ∧
      h.length.toNat ≤ 16640
  | .ready bytes =>
    bytes.length ≤ 16645 ∧
      ((∃ r, decodeRecord bytes = .ok r) ∨ decodeRecord bytes = .error 22)

theorem room_accepts (f : Framer) (b : UInt8) (available : room f = true) :
    ∃ next, push f b = some next := by
  cases f with
  | head p => cases p <;> simp [push]
  | body h remaining rev => simp [push]; split <;> simp
  | ready bytes => simp [room] at available

theorem push_pending {f next : Framer} {b : UInt8} (taken : push f b = some next) :
    pending next = pending f ++ [b] := by
  cases f with
  | head p =>
    cases p <;> simp only [push, Option.some.injEq] at taken <;> subst next
    all_goals try rfl
    simp only [start]
    split <;> simp [pending, Prefix.bytes, Header.bytes]
  | body h remaining rev =>
    simp only [push] at taken
    split at taken <;> cases taken <;>
      simp [pending, List.reverse_cons, List.append_assoc]
  | ready bytes => simp [push] at taken

theorem pop_pending {f next : Framer} {bytes : Bytes}
    (taken : pop f = some (bytes, next)) : pending f = bytes ∧ next = initial := by
  cases f <;> simp [pop] at taken
  rcases taken with ⟨rfl, rfl⟩
  exact ⟨rfl, rfl⟩

theorem start_valid (h : Header) : Valid (start h) := by
  unfold start
  split
  · rename_i done
    simp only [Valid, Header.bytes, List.length_cons, List.length_nil]
    refine ⟨by decide, ?_⟩
    rcases done with large | zero
    · exact Or.inr (decodeRecord_overflow _ _ _ _ _ [] (h.length_exact ▸ large))
    · left
      refine ⟨⟨h.kind, UInt16.ofNat (h.versionHi.toNat * 256 + h.versionLo.toNat), []⟩, ?_⟩
      have len : h.lengthHi.toNat * 256 + h.lengthLo.toNat = 0 := by
        rw [← h.length_exact, zero]; rfl
      simp [decodeRecord, len]
  · rename_i more
    simp only [Valid, List.length_nil, Nat.zero_add]
    have positive : 0 < h.length.toNat := by
      have nonzero : h.length ≠ 0 := fun zero => more (Or.inr zero)
      have : h.length.toNat ≠ 0 := by
        intro zero
        apply nonzero
        exact UInt16.toNat_inj.mp zero
      omega
    exact ⟨positive, trivial, by omega⟩

theorem push_valid {f next : Framer} {b : UInt8} (valid : Valid f)
    (taken : push f b = some next) : Valid next := by
  cases f with
  | head p =>
    cases p <;> simp only [push, Option.some.injEq] at taken <;> subst next
    all_goals try trivial
    exact start_valid _
  | ready bytes => simp [push] at taken
  | body h remaining rev =>
    rcases valid with ⟨positive, total, bound⟩
    simp only [push] at taken
    split at taken
    · rename_i last
      cases taken
      have one : remaining.toNat = 1 := by
        have : remaining.toNat ≤ 1 := UInt16.le_iff_toNat_le.mp last
        omega
      have length : (b :: rev).reverse.length = h.length.toNat := by simp; omega
      constructor
      · simp [Header.bytes]; omega
      · left
        refine ⟨⟨h.kind, UInt16.ofNat (h.versionHi.toNat * 256 + h.versionLo.toNat),
          (b :: rev).reverse⟩, ?_⟩
        have limit : ¬ 16640 < h.lengthHi.toNat * 256 + h.lengthLo.toNat := by
          rw [← h.length_exact]; omega
        simp only [Header.bytes, List.cons_append, List.nil_append, decodeRecord,
          length, h.length_exact, ite_eq_right limit, ite_true]
    · rename_i more
      cases taken
      have gt : 1 < remaining.toNat := by
        have : ¬ remaining.toNat ≤ 1 := fun le => more (UInt16.le_iff_toNat_le.mpr le)
        omega
      have le : (1 : UInt16) ≤ remaining := by
        apply UInt16.le_iff_toNat_le.mpr
        change 1 ≤ remaining.toNat
        omega
      have pred : (remaining - 1).toNat = remaining.toNat - 1 :=
        UInt16.toNat_sub_of_le remaining 1 le
      simp only [Valid, List.length_cons, pred]
      exact ⟨by omega, by omega, bound⟩

/-- Stored payload and header bytes at an event boundary. Reversal needs
at most one further record-sized temporary allocation during a step. -/
theorem memory {f : Framer} (valid : Valid f) : (pending f).length ≤ 16645 := by
  cases f with
  | head p => cases p <;> simp [pending, Prefix.bytes]
  | body h remaining rev =>
    rcases valid with ⟨_, total, bound⟩
    simp [pending, Header.bytes]
    omega
  | ready bytes => exact valid.1

inductive Feeds : Framer → Bytes → Framer → Prop
  | nil (f) : Feeds f [] f
  | cons {f g h b rest} : push f b = some g → Feeds g rest h → Feeds f (b :: rest) h

theorem Feeds.conserves {f next : Framer} {bytes : Bytes} (fed : Feeds f bytes next) :
    pending next = pending f ++ bytes := by
  induction fed with
  | nil => simp
  | cons taken _ ih => rw [ih, push_pending taken]; simp [List.append_assoc]

theorem Feeds.valid {f next : Framer} {bytes : Bytes} (fed : Feeds f bytes next)
    (valid : Valid f) : Valid next := by
  induction fed with
  | nil => exact valid
  | cons taken _ ih => exact ih (push_valid valid taken)

/-- Cutting a stream range at any position does not affect framing. -/
theorem Feeds.append {f middle next : Framer} {xs ys : Bytes}
    (left : Feeds f xs middle) (right : Feeds middle ys next) :
    Feeds f (xs ++ ys) next := by
  induction left with
  | nil => exact right
  | cons taken _ ih => exact .cons taken (ih right)

/-- List-node work: ordinary pushes prepend one byte; completion reverses
the accumulated body and prepends the five header bytes. The potential
pays for the one reversal, independently of incoming segmentation. -/
def potential : Framer → Nat
  | .body _ _ rev => rev.length
  | _ => 0

def pushWork : Framer → Nat
  | .body _ remaining rev => if remaining ≤ 1 then rev.length + 7 else 1
  | _ => 1

theorem push_work {f next : Framer} {b : UInt8} (taken : push f b = some next) :
    pushWork f + potential next ≤ 7 + potential f := by
  cases f with
  | head p =>
    cases p <;> simp only [push, Option.some.injEq] at taken <;> subst next
    all_goals try exact (by decide : (1 : Nat) ≤ 7)
    unfold start
    split <;> simp [pushWork, potential]
  | body h remaining rev =>
    simp only [push] at taken
    split at taken <;> cases taken <;> simp [pushWork, potential, *] <;> omega
  | ready bytes => simp [push] at taken

theorem blocked_has_record {f : Framer} (blocked : room f = false) :
    ∃ bytes, pop f = some (bytes, initial) := by
  cases f <;> simp_all [room, pop]

theorem full_has_record {f : Framer} (valid : Valid f)
    (full : (pending f).length = 16645) :
    ∃ bytes, pop f = some (bytes, initial) := by
  cases f with
  | head p => cases p <;> simp [pending, Prefix.bytes] at full
  | body h remaining rev =>
    rcases valid with ⟨positive, total, bound⟩
    simp [pending, Header.bytes] at full
    omega
  | ready bytes => exact ⟨bytes, rfl⟩

theorem overflow_ready (k vh vl lh ll : UInt8)
    (large : 16640 < lh.toNat * 256 + ll.toNat) :
    push (.head (.lengthHi k vh vl lh)) ll =
      some (.ready [k, vh, vl, lh, ll]) ∧
    decodeRecord [k, vh, vl, lh, ll] = .error 22 := by
  constructor
  · simp [push, start, Header.length_exact, large, Header.bytes]
  · exact decodeRecord_overflow _ _ _ _ _ [] large

#print axioms push_valid
#print axioms Feeds.conserves
#print axioms memory
#print axioms push_work

end TlsEngine.RecordFraming

