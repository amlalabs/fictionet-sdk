import PartFrame
import IpLayer.Inv.Reasm
import IpLayer.Record.Reassembly
import IpLayer.Record.Spec

/-! # Frame lemma for `SlotMatches`

`SlotMatches cfg dataMax bs i sl k q` reads the slot `sl`, the RFC entry's key
`k`, the RFC reassembly entry `q`, and (in `gathering`) the octet slice `bs`.
`MatchRead` names what a field reads: a field of the slot (`SlotPart`), a
field of the entry (`EntryPart`), the key, or the octet slice.

`Fld` names the eight fields, with `holds` (the field's statement, word for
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
  | keyEq | keyCanon | phaseMatch | deadlineEq | firstEq | timeoutEq | lastWitness | gathering
  deriving DecidableEq, Repr

/-- Each field's exact statement in `SlotMatches cfg dataMax bs i sl k q`. -/
def Fld.holds (cfg : HostConfig) (dataMax i : Nat) :
    Fld → reasm.Slot → Key → FictionetSpec.Ip.Host.Reassembly → Slice U8 → Prop
  | .keyEq, sl, k, _, _ => k = keyOf sl.key
  | .keyCanon, sl, _, _, _ => KeyCanonical sl.key
  | .phaseMatch, sl, _, q, _ => (sl.phase = .Gathering ∧ q.abandoned = false) ∨
      (sl.phase = .Abandoned ∧ q.abandoned = true)
  | .deadlineEq, sl, k, q, _ => sl.deadline.val = min U64.max (q.first + timeout cfg k)
  | .firstEq, sl, _, q, _ => sl.first.val = q.first
  | .timeoutEq, sl, k, _, _ => sl.timeout_ms.val = timeout cfg k
  | .lastWitness, sl, _, q, _ => sl.phase = .Gathering → ∀ n, q.last = some n →
      ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n
  | .gathering, sl, _, q, bs => sl.phase = .Gathering →
      SlotGathering (destined4 cfg) dataMax bs i sl q

/-- What each field reads. -/
def Fld.reads : Fld → List MatchRead
  | .keyEq => [.key, .slot .key]
  | .keyCanon => [.slot .key]
  | .phaseMatch => [.slot .phase, .entry .abandoned]
  | .deadlineEq => [.slot .deadline, .entry .first, .key]
  | .firstEq => [.slot .first, .entry .first]
  | .timeoutEq => [.slot .timeoutMs, .key]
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
        lastWitness := h .lastWitness
        gathering := h .gathering }

section FieldFrame

variable {cfg : HostConfig} {dataMax i : Nat} {sl sl' : reasm.Slot} {k k' : Key}
    {q q' : FictionetSpec.Ip.Host.Reassembly} {bs bs' : Slice U8}

/-- `SlotGathering` reads none of the slot's deadline, first arrival, timeout and phase,
nor the entry's first arrival and abandoned flag. -/
private theorem gathering_frame
    (hkey : sl'.key = sl.key) (hhead : sl'.head = sl.head) (hzero : sl'.zero = sl.zero)
    (htotal : sl'.total = sl.total) (hreach : sl'.reach = sl.reach) (hecn : sl'.ecn = sl.ecn)
    (hcast : sl'.cast = sl.cast) (hnext : sl'.next = sl.next) (hfield : sl'.field = sl.field)
    (hzq : sl'.zero_quote = sl.zero_quote)
    (hfr : q'.fragments = q.fragments) (hlast : q'.last = q.last) (hz : q'.zero = q.zero)
    (h : SlotGathering (destined4 cfg) dataMax bs i sl q) :
    SlotGathering (destined4 cfg) dataMax bs i sl' q' := by
  have hsl : sl' = { sl with phase := sl'.phase, deadline := sl'.deadline,
                             «first» := sl'.«first», timeout_ms := sl'.timeout_ms } := by
    cases sl; cases sl'
    dsimp only at hkey hhead hzero htotal hreach hecn hcast hnext hfield hzq ⊢
    subst hkey hhead hzero htotal hreach hecn hcast hnext hfield hzq
    rfl
  have hq : q' = { q with «first» := q'.«first», abandoned := q'.abandoned } := by
    cases q; cases q'
    dsimp only at hfr hlast hz ⊢
    subst hfr hlast hz
    rfl
  rw [hsl, hq]
  exact { h with }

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
    have hfi : q'.first = q.first := ha (.entry .first) (by simp [Fld.reads])
    have hk : k' = k := ha .key (by simp [Fld.reads])
    show sl'.deadline.val = min U64.max (q'.first + timeout cfg k'); rw [hdl, hfi, hk]; exact h
  | firstEq =>
    have hsf : sl'.first = sl.first := ha (.slot .first) (by simp [Fld.reads])
    have hfi : q'.first = q.first := ha (.entry .first) (by simp [Fld.reads])
    show sl'.first.val = q'.first; rw [hsf, hfi]; exact h
  | timeoutEq =>
    have hto : sl'.timeout_ms = sl.timeout_ms := ha (.slot .timeoutMs) (by simp [Fld.reads])
    have hk : k' = k := ha .key (by simp [Fld.reads])
    show sl'.timeout_ms.val = timeout cfg k'; rw [hto, hk]; exact h
  | lastWitness =>
    have hph : sl'.phase = sl.phase := ha (.slot .phase) (by simp [Fld.reads])
    have hlast : q'.last = q.last := ha (.entry .last) (by simp [Fld.reads])
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    show sl'.phase = .Gathering → ∀ n, q'.last = some n →
      ∃ f ∈ q'.fragments, f.more = false ∧ f.finish = n
    rw [hph, hlast, hfr]; exact h
  | gathering =>
    have hph : sl'.phase = sl.phase := ha (.slot .phase) (by simp [Fld.reads])
    have hbs : bs' = bs := ha .bytes (by simp [Fld.reads])
    subst hbs
    intro hg
    exact gathering_frame (ha (.slot .key) (by simp [Fld.reads]))
      (ha (.slot .head) (by simp [Fld.reads])) (ha (.slot .zero) (by simp [Fld.reads]))
      (ha (.slot .total) (by simp [Fld.reads])) (ha (.slot .reach) (by simp [Fld.reads]))
      (ha (.slot .ecn) (by simp [Fld.reads])) (ha (.slot .cast) (by simp [Fld.reads]))
      (ha (.slot .next) (by simp [Fld.reads])) (ha (.slot .field) (by simp [Fld.reads]))
      (ha (.slot .zeroQuote) (by simp [Fld.reads]))
      (ha (.entry .fragments) (by simp [Fld.reads])) (ha (.entry .last) (by simp [Fld.reads]))
      (ha (.entry .zero) (by simp [Fld.reads])) (h (by rw [← hph]; exact hg))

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
