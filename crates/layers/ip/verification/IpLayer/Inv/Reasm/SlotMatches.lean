import PartFrame
import IpLayer.Inv.Reasm
import IpLayer.Inv.Reasm.SlotGathering
import IpLayer.Record.Reassembly
import IpLayer.Record.Spec

/-! # Frame lemma for `SlotMatches`

`SlotMatches cfg dataMax bs i sl k q` reads the slot `sl`, the RFC entry's key
`k`, the RFC reassembly entry `q`, and (in `gathering`) the octet slice `bs`.
`MatchRead` names what a field reads: a field of the slot (`SlotPart`), a
field of the entry (`EntryPart`), the key, or the octet slice.

`Fld` names the nine fields, with `holds` (the field's statement, word for
word), `reads`, and `matches_iff` checked in both directions. `frame`: a step
names what it changes and proves only the fields that read it. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open ReasmRecord IpRecord
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false
open PartFrame

namespace IpLayerReassemble

namespace SlotMatchesFrame

/-- What a `SlotMatches` field reads: a field of the slot, a field of the RFC entry,
the entry's key, or the octet slice. -/
inductive MatchRead where
  | slot (p : SlotPart)
  | entry (p : EntryPart)
  | key
  | bytes
  deriving DecidableEq, Repr

/-- `sl'`, `k'`, `q'` and `bs'` keep what `p` reads of `sl`, `k`, `q` and `bs`. -/
def MatchRead.Same : MatchRead →
    reasm.Slot → Key → FictionetSpec.Ip.Host.Reassembly → Slice U8 →
    reasm.Slot → Key → FictionetSpec.Ip.Host.Reassembly → Slice U8 → Prop
  | .slot p, sl, _, _, _, sl', _, _, _ => p.Same sl sl'
  | .entry p, _, _, q, _, _, _, q', _ => p.Same q q'
  | .key, _, k, _, _, _, k', _, _ => k' = k
  | .bytes, _, _, _, bs, _, _, _, bs' => bs' = bs

/-- One field of `SlotMatches`. -/
inductive Fld where
  | keyEq | keyCanon | phaseMatch | deadlineEq | firstEq | timeoutEq | timeoutHalf | lastWitness | gathering
  deriving DecidableEq, Repr

/-- Each field's exact statement in `SlotMatches cfg dataMax bs i sl k q`. -/
def Fld.holds (cfg : HostConfig) (dataMax i : Nat) :
    Fld → reasm.Slot → Key → FictionetSpec.Ip.Host.Reassembly → Slice U8 → Prop
  | .keyEq, sl, k, _, _ => k = keyOf sl.key
  | .keyCanon, sl, _, _, _ => KeyCanonical sl.key
  | .phaseMatch, sl, _, q, _ => (sl.phase = .Gathering ∧ q.abandoned = false) ∨
      (sl.phase = .Abandoned ∧ q.abandoned = true)
  | .deadlineEq, sl, _, q, _ => sl.deadline.val = min U64.max q.deadline
  | .firstEq, sl, _, q, _ => sl.first.val = q.first
  | .timeoutEq, sl, _, q, _ => q.deadline = q.first + sl.timeout_ms.val
  | .timeoutHalf, sl, _, _, _ => sl.timeout_ms.val ≤ U64.max / 2
  | .lastWitness, sl, _, q, _ => sl.phase = .Gathering → ∀ n, q.last = some n →
      ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n
  | .gathering, sl, _, q, bs => sl.phase = .Gathering →
      SlotGathering (destined4 cfg) dataMax bs i sl q

/-- What each field reads. -/
def Fld.reads : Fld → List MatchRead
  | .keyEq => [.key, .slot .key]
  | .keyCanon => [.slot .key]
  | .phaseMatch => [.slot .phase, .entry .abandoned]
  | .deadlineEq => [.slot .deadline, .entry .deadline]
  | .firstEq => [.slot .first, .entry .first]
  | .timeoutEq => [.slot .timeoutMs, .entry .deadline, .entry .first]
  | .timeoutHalf => [.slot .timeoutMs]
  | .lastWitness => [.slot .phase, .entry .last, .entry .fragments]
  | .gathering => [.slot .phase, .slot .key, .slot .head, .slot .zero, .slot .total,
      .slot .reach, .slot .ecn, .slot .cast, .slot .next, .slot .field, .slot .zeroQuote,
      .entry .fragments, .entry .last, .entry .zero, .bytes]

/-- Whether `f` reads something in `changed`. -/
def Fld.Touched (f : Fld) (changed : List MatchRead) : Bool := touches f.reads changed


theorem matches_iff (cfg : HostConfig) (dataMax : Nat) (bs : Slice U8) (i : Nat)
    (sl : reasm.Slot) (k : Key) (q : FictionetSpec.Ip.Host.Reassembly) :
    SlotMatches cfg dataMax bs i sl k q ↔ ∀ f : Fld, f.holds cfg dataMax i sl k q bs := by
  constructor
  · intro h f
    cases f
    · exact h.keyEq
    · exact h.keyCanon
    · exact h.phaseMatch
    · exact h.deadlineEq
    · exact h.firstEq
    · exact h.timeoutEq
    · exact h.timeoutHalf
    · exact h.lastWitness
    · exact h.gathering
  · intro h
    exact
      { keyEq := h .keyEq
        keyCanon := h .keyCanon
        phaseMatch := h .phaseMatch
        deadlineEq := h .deadlineEq
        firstEq := h .firstEq
        timeoutEq := h .timeoutEq
        timeoutHalf := h .timeoutHalf
        lastWitness := h .lastWitness
        gathering := h .gathering }

section FieldFrame

variable {cfg : HostConfig} {dataMax i : Nat} {sl sl' : reasm.Slot} {k k' : Key}
    {q q' : FictionetSpec.Ip.Host.Reassembly} {bs bs' : Slice U8}

/-- A `SlotMatches` field holds after a step that keeps everything it reads. -/
theorem Fld.frame (f : Fld) (ha : ∀ p ∈ f.reads, p.Same sl k q bs sl' k' q' bs')
    (h : f.holds cfg dataMax i sl k q bs) : f.holds cfg dataMax i sl' k' q' bs' := by
  cases f with
  | keyEq =>
    have hk : k' = k := ha .key (by simp [Fld.reads])
    have hkey : sl'.key = sl.key := ha (.slot .key) (by simp [Fld.reads])
    show k' = keyOf sl'.key; rw [hk, hkey]; exact h
  | keyCanon =>
    have hkey : sl'.key = sl.key := ha (.slot .key) (by simp [Fld.reads])
    show KeyCanonical sl'.key; rw [hkey]; exact h
  | phaseMatch =>
    have hph : sl'.phase = sl.phase := ha (.slot .phase) (by simp [Fld.reads])
    have hab : q'.abandoned = q.abandoned := ha (.entry .abandoned) (by simp [Fld.reads])
    show (sl'.phase = .Gathering ∧ q'.abandoned = false) ∨
      (sl'.phase = .Abandoned ∧ q'.abandoned = true)
    rw [hph, hab]; exact h
  | deadlineEq =>
    have hdl : sl'.deadline = sl.deadline := ha (.slot .deadline) (by simp [Fld.reads])
    have hqd : q'.deadline = q.deadline := ha (.entry .deadline) (by simp [Fld.reads])
    show sl'.deadline.val = min U64.max q'.deadline; rw [hdl, hqd]; exact h
  | firstEq =>
    have hsf : sl'.first = sl.first := ha (.slot .first) (by simp [Fld.reads])
    have hfi : q'.first = q.first := ha (.entry .first) (by simp [Fld.reads])
    show sl'.first.val = q'.first; rw [hsf, hfi]; exact h
  | timeoutEq =>
    have hto : sl'.timeout_ms = sl.timeout_ms := ha (.slot .timeoutMs) (by simp [Fld.reads])
    have hqd : q'.deadline = q.deadline := ha (.entry .deadline) (by simp [Fld.reads])
    have hfi : q'.first = q.first := ha (.entry .first) (by simp [Fld.reads])
    show q'.deadline = q'.first + sl'.timeout_ms.val; rw [hto, hqd, hfi]; exact h
  | timeoutHalf =>
    have hto : sl'.timeout_ms = sl.timeout_ms := ha (.slot .timeoutMs) (by simp [Fld.reads])
    show sl'.timeout_ms.val ≤ U64.max / 2; rw [hto]; exact h
  | lastWitness =>
    have hph : sl'.phase = sl.phase := ha (.slot .phase) (by simp [Fld.reads])
    have hlast : q'.last = q.last := ha (.entry .last) (by simp [Fld.reads])
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    show sl'.phase = .Gathering → ∀ n, q'.last = some n →
      ∃ f ∈ q'.fragments, f.more = false ∧ f.finish = n
    rw [hph, hlast, hfr]; exact h
  | gathering =>
    have hph : sl'.phase = sl.phase := ha (.slot .phase) (by simp [Fld.reads])
    intro hg
    refine SlotGathering.frame (h (by rw [← hph]; exact hg))
      [.slot .phase, .slot .deadline, .slot .first, .slot .timeoutMs, .entry .first,
        .entry .deadline, .entry .abandoned] (fun p hp => ?_) (fun f hf => by cases f <;> (exfalso; revert hf; decide))
    cases p with
    | slot p =>
      cases p <;> first
        | (exfalso; revert hp; decide)
        | exact ha (.slot _) (by simp [Fld.reads])
    | entry p =>
      cases p <;> first
        | (exfalso; revert hp; decide)
        | exact ha (.entry _) (by simp [Fld.reads])
    | bytes => exact ha .bytes (by simp [Fld.reads])

end FieldFrame

end SlotMatchesFrame

open SlotMatchesFrame

/-- Frame theorem for `SlotMatches`: a step that changes only what is in `changed`
keeps every field that reads none of it. -/
theorem SlotMatches.frame {cfg : HostConfig} {dataMax i : Nat} {sl sl' : reasm.Slot}
    {k k' : Key} {q q' : FictionetSpec.Ip.Host.Reassembly} {bs bs' : Slice U8}
    (h : SlotMatches cfg dataMax bs i sl k q) (changed : List MatchRead)
    (same : ∀ p, p ∉ changed → p.Same sl k q bs sl' k' q' bs')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds cfg dataMax i sl' k' q' bs') :
    SlotMatches cfg dataMax bs' i sl' k' q' := by
  refine (matches_iff cfg dataMax bs' i sl' k' q').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp))
      ((matches_iff cfg dataMax bs i sl k q).1 h f)

end IpLayerReassemble
