import PartFrame
import IpLayer.Inv.Reasm
import IpLayer.Record.Reassembly

/-! # Frame lemma for `SlotWf` and `SlotWfNT`

`SlotWf dataMax bs i sl` reads the fields of slot `sl` and the slot's block
marks in the octet slice `bs`. `SlotRead` names what a field reads: a field
of the slot (`SlotPart`), whether the slot is free, or the block marks. The
fields read the slot's phase only as "free or not", so a step that moves a
slot between in-use phases (gathering, held, abandoned) keeps them.

`NtFld` names the fields of `SlotWfNT`, and `Fld` those of `SlotWf` (the
`SlotWfNT` fields and `totalBound`). Each has `holds` (the field's statement,
word for word), `reads`, and `_iff` checked in both directions. `frame`: a
step names what it changes and proves only the fields that read it. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open ReasmRecord

set_option autoImplicit false
open PartFrame

namespace IpLayerReassemble

namespace SlotWfFrame

/-- What a `SlotWf` field reads: a field of the slot, whether the slot is free, or the
slot's block marks. -/
inductive SlotRead where
  | slot (p : SlotPart)
  | free
  | blocks
  deriving DecidableEq, Repr

/-- The octet slice `bs'` and slot `sl'` keep what `p` reads of `bs` and `sl`. -/
def SlotRead.Same (dataMax i : Nat) :
    SlotRead → Slice U8 → reasm.Slot → Slice U8 → reasm.Slot → Prop
  | .slot p, _, sl, _, sl' => p.Same sl sl'
  | .free, _, sl, _, sl' => (sl'.phase = .Free ↔ sl.phase = .Free)
  | .blocks, bs, _, bs', _ => ∀ b < dataMax / 8,
      bs'.val[slotBlocksOff dataMax i + b]? = bs.val[slotBlocksOff dataMax i + b]?

/-- One field of `SlotWfNT`. -/
inductive NtFld where
  | blocks01 | freeClean | reachBound | headBound | zeroBound | tailClean | keyCanon
  deriving DecidableEq, Repr

/-- Each field's exact statement in `SlotWfNT`. -/
def NtFld.holds : NtFld → Nat → Slice U8 → Nat → reasm.Slot → Prop
  | .blocks01, dataMax, bs, i, _ => ∀ b < dataMax / 8,
      bs.val[slotBlocksOff dataMax i + b]? = some 0#u8 ∨
      bs.val[slotBlocksOff dataMax i + b]? = some 1#u8
  | .freeClean, dataMax, bs, i, sl => sl.phase = .Free → ∀ b < dataMax / 8,
      bs.val[slotBlocksOff dataMax i + b]? = some 0#u8
  | .reachBound, dataMax, _, _, sl => sl.reach.val ≤ dataMax
  | .headBound, _, _, _, sl => sl.phase ≠ .Free → sl.head.val ≤ 128
  | .zeroBound, _, _, _, sl => sl.phase ≠ .Free → sl.zero.val ≤ sl.reach.val
  | .tailClean, dataMax, bs, i, sl => sl.phase ≠ .Free → ∀ b, ceilDiv8 sl.reach.val ≤ b →
      b < dataMax / 8 → bs.val[slotBlocksOff dataMax i + b]? = some 0#u8
  | .keyCanon, _, _, _, sl => sl.phase ≠ .Free → KeyCanonical sl.key

/-- What each `SlotWfNT` field reads. -/
def NtFld.reads : NtFld → List SlotRead
  | .blocks01 => [.blocks]
  | .freeClean => [.free, .blocks]
  | .reachBound => [.slot .reach]
  | .headBound => [.free, .slot .head]
  | .zeroBound => [.free, .slot .zero, .slot .reach]
  | .tailClean => [.free, .slot .reach, .blocks]
  | .keyCanon => [.free, .slot .key]

/-- Whether `f` reads something in `changed`. -/
def NtFld.Touched (f : NtFld) (changed : List SlotRead) : Bool := touches f.reads changed

/-- One field of `SlotWf`: a field of `SlotWfNT`, or `totalBound`. -/
inductive Fld where
  | nt (f : NtFld)
  | totalBound
  deriving DecidableEq, Repr

/-- Each field's exact statement in `SlotWf`. -/
def Fld.holds : Fld → Nat → Slice U8 → Nat → reasm.Slot → Prop
  | .nt f, dataMax, bs, i, sl => f.holds dataMax bs i sl
  | .totalBound, dataMax, _, _, sl => SlotTotalOk dataMax sl

/-- What each `SlotWf` field reads. -/
def Fld.reads : Fld → List SlotRead
  | .nt f => f.reads
  | .totalBound => [.free, .slot .total, .slot .reach]

/-- Whether `f` reads something in `changed`. -/
def Fld.Touched (f : Fld) (changed : List SlotRead) : Bool := touches f.reads changed



theorem nt_iff (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) :
    SlotWfNT dataMax bs i sl ↔ ∀ f : NtFld, f.holds dataMax bs i sl := by
  constructor
  · intro h f
    cases f
    · exact h.blocks01
    · exact h.freeClean
    · exact h.reachBound
    · exact h.headBound
    · exact h.zeroBound
    · exact h.tailClean
    · exact h.keyCanon
  · intro h
    exact
      { blocks01 := h .blocks01
        freeClean := h .freeClean
        reachBound := h .reachBound
        headBound := h .headBound
        zeroBound := h .zeroBound
        tailClean := h .tailClean
        keyCanon := h .keyCanon }

theorem wf_iff (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) :
    SlotWf dataMax bs i sl ↔ ∀ f : Fld, f.holds dataMax bs i sl := by
  constructor
  · intro h f
    cases f with
    | nt f => exact (nt_iff dataMax bs i sl).1 h.toSlotWfNT f
    | totalBound => exact h.totalBound
  · intro h
    exact
      { toSlotWfNT := (nt_iff dataMax bs i sl).2 fun f => h (.nt f)
        totalBound := h .totalBound }

/-- A `SlotWfNT` field holds after a step that keeps everything it reads. -/
theorem NtFld.frame (f : NtFld) {dataMax : Nat} {bs bs' : Slice U8} {i : Nat}
    {sl sl' : reasm.Slot} (ha : ∀ p ∈ f.reads, p.Same dataMax i bs sl bs' sl')
    (h : f.holds dataMax bs i sl) : f.holds dataMax bs' i sl' := by
  cases f with
  | blocks01 =>
    have hbl : ∀ b < dataMax / 8,
        bs'.val[slotBlocksOff dataMax i + b]? = bs.val[slotBlocksOff dataMax i + b]? :=
      ha .blocks (by simp [NtFld.reads])
    intro b hb; rw [hbl b hb]; exact h b hb
  | freeClean =>
    have hfr : sl'.phase = .Free ↔ sl.phase = .Free := ha .free (by simp [NtFld.reads])
    have hbl : ∀ b < dataMax / 8,
        bs'.val[slotBlocksOff dataMax i + b]? = bs.val[slotBlocksOff dataMax i + b]? :=
      ha .blocks (by simp [NtFld.reads])
    intro hf b hb; rw [hbl b hb]; exact h (hfr.mp hf) b hb
  | reachBound =>
    have hrc : sl'.reach = sl.reach := ha (.slot .reach) (by simp [NtFld.reads])
    show sl'.reach.val ≤ dataMax; rw [hrc]; exact h
  | headBound =>
    have hfr : sl'.phase = .Free ↔ sl.phase = .Free := ha .free (by simp [NtFld.reads])
    have hhd : sl'.head = sl.head := ha (.slot .head) (by simp [NtFld.reads])
    intro hne; rw [hhd]; exact h (fun hf => hne (hfr.mpr hf))
  | zeroBound =>
    have hfr : sl'.phase = .Free ↔ sl.phase = .Free := ha .free (by simp [NtFld.reads])
    have hz : sl'.zero = sl.zero := ha (.slot .zero) (by simp [NtFld.reads])
    have hrc : sl'.reach = sl.reach := ha (.slot .reach) (by simp [NtFld.reads])
    intro hne; show sl'.zero.val ≤ sl'.reach.val; rw [hz, hrc]; exact h (fun hf => hne (hfr.mpr hf))
  | tailClean =>
    have hfr : sl'.phase = .Free ↔ sl.phase = .Free := ha .free (by simp [NtFld.reads])
    have hrc : sl'.reach = sl.reach := ha (.slot .reach) (by simp [NtFld.reads])
    have hbl : ∀ b < dataMax / 8,
        bs'.val[slotBlocksOff dataMax i + b]? = bs.val[slotBlocksOff dataMax i + b]? :=
      ha .blocks (by simp [NtFld.reads])
    intro hne b hge hb
    rw [hbl b hb]
    exact h (fun hf => hne (hfr.mpr hf)) b (by rw [← hrc]; exact hge) hb
  | keyCanon =>
    have hfr : sl'.phase = .Free ↔ sl.phase = .Free := ha .free (by simp [NtFld.reads])
    have hk : sl'.key = sl.key := ha (.slot .key) (by simp [NtFld.reads])
    intro hne; show KeyCanonical sl'.key; rw [hk]; exact h (fun hf => hne (hfr.mpr hf))

/-- A `SlotWf` field holds after a step that keeps everything it reads. -/
theorem Fld.frame (f : Fld) {dataMax : Nat} {bs bs' : Slice U8} {i : Nat}
    {sl sl' : reasm.Slot} (ha : ∀ p ∈ f.reads, p.Same dataMax i bs sl bs' sl')
    (h : f.holds dataMax bs i sl) : f.holds dataMax bs' i sl' := by
  cases f with
  | nt f => exact NtFld.frame f ha h
  | totalBound =>
    have hfr : sl'.phase = .Free ↔ sl.phase = .Free := ha .free (by simp [Fld.reads])
    have ht : sl'.total = sl.total := ha (.slot .total) (by simp [Fld.reads])
    have hrc : sl'.reach = sl.reach := ha (.slot .reach) (by simp [Fld.reads])
    intro hne
    show sl'.total = reasm.UNKNOWN ∨ (sl'.reach.val ≤ sl'.total.val ∧ sl'.total.val ≤ dataMax)
    rw [ht, hrc]; exact h (fun hf => hne (hfr.mpr hf))

end SlotWfFrame

open SlotWfFrame

/-- Frame theorem for `SlotWfNT`: a step that changes only what is in `changed`
keeps every field that reads none of it. -/
theorem SlotWfNT.frame {dataMax : Nat} {bs bs' : Slice U8} {i : Nat} {sl sl' : reasm.Slot}
    (h : SlotWfNT dataMax bs i sl) (changed : List SlotRead)
    (same : ∀ p, p ∉ changed → p.Same dataMax i bs sl bs' sl')
    (rest : ∀ f : NtFld, f.Touched changed = true → f.holds dataMax bs' i sl') :
    SlotWfNT dataMax bs' i sl' := by
  refine (nt_iff dataMax bs' i sl').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp)) ((nt_iff dataMax bs i sl).1 h f)

/-- Frame theorem for `SlotWf`: a step that changes only what is in `changed`
keeps every field that reads none of it. -/
theorem SlotWf.frame {dataMax : Nat} {bs bs' : Slice U8} {i : Nat} {sl sl' : reasm.Slot}
    (h : SlotWf dataMax bs i sl) (changed : List SlotRead)
    (same : ∀ p, p ∉ changed → p.Same dataMax i bs sl bs' sl')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds dataMax bs' i sl') :
    SlotWf dataMax bs' i sl' := by
  refine (wf_iff dataMax bs' i sl').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp)) ((wf_iff dataMax bs i sl).1 h f)

/-- A slot stays well-formed when its bytes in the octet slice are unchanged. -/
theorem slotWf_of_mem_eq {dataMax : Nat} {bs bs' : Slice U8} {i : Nat} {sl : reasm.Slot}
    (halign : dataMax % 8 = 0)
    (heq : ∀ p, slotBase dataMax i ≤ p → p < slotBase dataMax (i + 1) → bs'.val[p]? = bs.val[p]?)
    (hwf : SlotWf dataMax bs i sl) :
    SlotWf dataMax bs' i sl :=
  hwf.frame [] (fun p _ => by
    cases p with
    | slot p => exact SlotPart.Same.refl p sl
    | free => exact Iff.rfl
    | blocks =>
      intro b hb
      apply heq
      · unfold slotBlocksOff; omega
      · unfold slotBlocksOff slotBase slotBytesNat ceilDiv8
        rw [Nat.add_mul, Nat.one_mul]; omega)
    (fun f hf => by simp [Fld.Touched, touches_nil] at hf)

end IpLayerReassemble
