import FictionetLayerIp

/-! # Parts of the translated reassembly table and its slots

`Part` names each field of `fictionet_layer_ip.reasm.Reassembly`, and
`SlotPart` each field of `fictionet_layer_ip.reasm.Slot`. `Part.Same p r r'`
says `r'` keeps part `p` of `r`; `SlotPart.Same` says the same of a slot.

The reassembly invariants' frames name only the parts a step changes; every
other part is carried from the old state. `touched` says whether a field that
reads `reads` reads a changed part. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip

set_option autoImplicit false

namespace ReasmRecord

/-- One field of `fictionet_layer_ip.reasm.Reassembly`. -/
inductive Part where
  | memory | slots | count | dataMax | holding | earliest
  deriving DecidableEq, Repr

/-- One field of `fictionet_layer_ip.reasm.Slot`. -/
inductive SlotPart where
  | phase | key | deadline | first | timeoutMs | head | zero | total | reach | ecn | cast | next
  | field | zeroQuote
  deriving DecidableEq, Repr

section Same

variable {M A4 A6 R4 R6 Sl Re Ms Mb : Type}

/-- `r'` keeps part `p` of `r`. -/
def Part.Same : Part → reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb →
    reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb → Prop
  | .memory, r, r' => r'.memory = r.memory
  | .slots, r, r' => r'.slots = r.slots
  | .count, r, r' => r'.count = r.count
  | .dataMax, r, r' => r'.data_max = r.data_max
  | .holding, r, r' => r'.holding = r.holding
  | .earliest, r, r' => r'.earliest = r.earliest

/-- `sl'` keeps part `p` of `sl`. -/
def SlotPart.Same : SlotPart → reasm.Slot → reasm.Slot → Prop
  | .phase, s, s' => s'.phase = s.phase
  | .key, s, s' => s'.key = s.key
  | .deadline, s, s' => s'.deadline = s.deadline
  | .first, s, s' => s'.first = s.first
  | .timeoutMs, s, s' => s'.timeout_ms = s.timeout_ms
  | .head, s, s' => s'.head = s.head
  | .zero, s, s' => s'.zero = s.zero
  | .total, s, s' => s'.total = s.total
  | .reach, s, s' => s'.reach = s.reach
  | .ecn, s, s' => s'.ecn = s.ecn
  | .cast, s, s' => s'.cast = s.cast
  | .next, s, s' => s'.next = s.next
  | .field, s, s' => s'.field = s.field
  | .zeroQuote, s, s' => s'.zero_quote = s.zero_quote

theorem Part.Same.refl (p : Part) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb) :
    p.Same r r := by
  cases p <;> rfl

theorem Part.Same.trans {p : Part} {r r₁ r₂ : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb}
    (h1 : p.Same r r₁) (h2 : p.Same r₁ r₂) : p.Same r r₂ := by
  cases p <;> exact Eq.trans h2 h1

theorem SlotPart.Same.refl (p : SlotPart) (s : reasm.Slot) : p.Same s s := by
  cases p <;> rfl

theorem SlotPart.Same.trans {p : SlotPart} {s s₁ s₂ : reasm.Slot}
    (h1 : p.Same s s₁) (h2 : p.Same s₁ s₂) : p.Same s s₂ := by
  cases p <;> exact Eq.trans h2 h1

end Same

/-- Whether a field reading `reads` reads a part in `changed`. -/
def touched {α : Type} [DecidableEq α] (reads changed : List α) : Bool :=
  reads.any (fun p => decide (p ∈ changed))

theorem untouched {α : Type} [DecidableEq α] {reads changed : List α}
    (h : touched reads changed = false) : ∀ p ∈ reads, p ∉ changed := by
  intro p hp hc
  simp only [touched, List.any_eq_false, decide_eq_true_eq] at h
  exact h p hp hc

theorem touched_nil {α : Type} [DecidableEq α] (reads : List α) : touched reads [] = false := by
  simp [touched]

end ReasmRecord
