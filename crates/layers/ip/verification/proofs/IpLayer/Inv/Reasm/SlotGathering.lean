import PartFrame
import IpLayer.Inv.Reasm
import IpLayer.Record.Reassembly
import IpLayer.Record.Spec

/-! # Frame lemma for `SlotGathering`

`SlotGathering destined dataMax bs i sl q` reads the slot `sl`, the RFC
reassembly entry `q`, and the octet slice `bs`. `GatherRead` names what a
field reads: a field of the slot (`SlotPart`), a field of the entry
(`EntryPart`), or the octet slice.

`Fld` names the fields, with `holds` (the field's statement, word for
word), `reads`, and `gathering_iff` checked in both directions. `frame`: a
step names what it changes and proves only the fields that read it. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open ReasmRecord IpRecord
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false
open PartFrame

namespace IpLayerReassemble

namespace SlotGatheringFrame

/-- What a `SlotGathering` field reads: a field of the slot, a field of the RFC entry,
or the octet slice. -/
inductive GatherRead where
  | slot (p : SlotPart)
  | entry (p : EntryPart)
  | bytes
  deriving DecidableEq, Repr

/-- `sl'`, `q'` and `bs'` keep what `p` reads of `sl`, `q` and `bs`. -/
def GatherRead.Same : GatherRead →
    reasm.Slot → FictionetSpec.Ip.Host.Reassembly → Slice U8 →
    reasm.Slot → FictionetSpec.Ip.Host.Reassembly → Slice U8 → Prop
  | .slot p, sl, _, _, sl', _, _ => p.Same sl sl'
  | .entry p, _, q, _, _, q', _ => p.Same q q'
  | .bytes, _, _, bs, _, _, bs' => bs' = bs

/-- One field of `SlotGathering`. -/
inductive Fld where
  | totalLast | reachEq | fragmentsOk | blocksMarked | dataHeld | ecnEq | ecnNoMix
  | headZeroIff | headless | zeroSourceRoute | zeroKept
  deriving DecidableEq, Repr

/-- Each field's exact statement in `SlotGathering destined dataMax bs i sl q`. -/
def Fld.holds (destined : List UInt8 → Bool) (dataMax i : Nat) :
    Fld → reasm.Slot → FictionetSpec.Ip.Host.Reassembly → Slice U8 → Prop
  | .totalLast, sl, q, _ => (sl.total = reasm.UNKNOWN ∧ q.last = none) ∨
     (sl.total ≠ reasm.UNKNOWN ∧ q.last = some sl.total.val)
  | .reachEq, sl, q, _ => sl.reach.val = q.reach
  | .fragmentsOk, _, q, _ => ∀ f ∈ q.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧
      f.ecn < 4 ∧ (f.more = false → q.last = some f.finish)
  | .blocksMarked, _, q, bs => ∀ b < dataMax / 8,
      bs.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
        ∃ f ∈ q.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish
  | .dataHeld, _, q, bs => HoldsFirst bs (slotBase dataMax i + 128) q.fragments
  | .ecnEq, sl, q, _ => sl.ecn.val = (q.fragments.map Fragment.ecn).foldl (fun acc c => acc ||| 2 ^ c) 0
  | .ecnNoMix, sl, _, _ => (sl.ecn.val &&& 9) ≠ 9
  | .headZeroIff, sl, q, _ => sl.head.val = 0 ↔ q.zero = none
  | .headless, _, q, _ => q.zero = none → ∀ f ∈ q.fragments, f.start ≠ 0
  | .zeroSourceRoute, sl, q, _ => sl.key.version = .V4 → ∀ z, q.zero = some z →
      v4HeaderLen z.header = z.header.length ∧
      Whole.SourceRouteAllowed4 RfcFormIpReading.ipHostChoices z.header
  | .zeroKept, sl, q, bs => ∀ z, q.zero = some z →
      0 < sl.head.val ∧ sl.head.val ≤ 128 ∧
      z.linkGroup = (linkOf sl.cast != .unicast) ∧
      (match sl.key.version with
       | .V4 =>
         wire (slotHeadBytes bs dataMax i sl.head.val) = z.header ∧
         20 ≤ sl.head.val ∧ sl.head.val ≤ 60 ∧
         z.invoking.length = sl.head.val + sl.zero.val ∧
         z.invoking.take sl.head.val = z.header ∧
         ReassemblesFirst q.fragments sl.zero.val (z.invoking.drop sl.head.val) ∧
         FictionetSpec.Ip.V4HeaderTrusted z.invoking ∧
         FictionetSpec.Ip.v4FragmentOffset z.invoking = 0 ∧
         FictionetSpec.Ip.v4MF z.invoking = true ∧
         FictionetSpec.Ip.v4HeaderLen z.invoking = sl.head.val ∧
         FictionetSpec.Ip.v4TotalLength z.invoking = z.invoking.length ∧
         source4 z.invoking = natBytes 4 (sl.key.source.val % 2 ^ 32) ∧
         destination4 z.invoking = natBytes 4 (sl.key.destination.val % 2 ^ 32) ∧
         destined (destination4 z.invoking) = true ∧
         FictionetSpec.Ip.v4Protocol z.invoking = sl.key.protocol.val ∧
         byteAt z.header 1 % 4 ∈ q.fragments.map Fragment.ecn
       | .V6 =>
         sl.zero.val ≤ dataMax ∧
         sl.next.val = z.nextHeader ∧
         sl.field.val = z.nextHeaderField ∧
         (wire (slotHeadBytes bs dataMax i sl.head.val)).set sl.field.val
           (UInt8.ofNat sl.next.val) = z.header ∧
         z.invoking = wire (slotHeadBytes bs dataMax i sl.head.val) ++
           wire sl.zero_quote.val ++
           wire (slotDataBytes bs dataMax i sl.zero.val) ∧
         byteAt z.header 1 / 16 % 4 ∈ q.fragments.map Fragment.ecn ∧
         (∃ f0 ∈ q.fragments, f0.start = 0 ∧ f0.finish = sl.zero.val ∧ f0.more = true))

/-- What each field reads. -/
def Fld.reads : Fld → List GatherRead
  | .totalLast => [.slot .total, .entry .last]
  | .reachEq => [.slot .reach, .entry .fragments]
  | .fragmentsOk => [.entry .fragments, .entry .last]
  | .blocksMarked => [.entry .fragments, .bytes]
  | .dataHeld => [.entry .fragments, .bytes]
  | .ecnEq => [.slot .ecn, .entry .fragments]
  | .ecnNoMix => [.slot .ecn]
  | .headZeroIff => [.slot .head, .entry .zero]
  | .headless => [.entry .zero, .entry .fragments]
  | .zeroSourceRoute => [.slot .key, .entry .zero]
  | .zeroKept => [.slot .head, .slot .cast, .slot .key, .slot .zero, .slot .zeroQuote,
      .slot .next, .slot .field, .entry .zero, .entry .fragments, .bytes]

/-- Whether `f` reads something in `changed`. -/
def Fld.Touched (f : Fld) (changed : List GatherRead) : Bool := touches f.reads changed

theorem gathering_iff (destined : List UInt8 → Bool) (dataMax : Nat) (bs : Slice U8) (i : Nat)
    (sl : reasm.Slot) (q : FictionetSpec.Ip.Host.Reassembly) :
    SlotGathering destined dataMax bs i sl q ↔ ∀ f : Fld, f.holds destined dataMax i sl q bs := by
  constructor
  · intro h f
    cases f
    · exact h.total_last
    · exact h.reach_eq
    · exact h.fragments_ok
    · exact h.blocks_marked
    · exact h.data_held
    · exact h.ecn_eq
    · exact h.ecn_no_mix
    · exact h.head_zero_iff
    · exact h.headless
    · exact h.zero_source_route
    · exact h.zero_kept
  · intro h
    exact
      { total_last := h .totalLast
        reach_eq := h .reachEq
        fragments_ok := h .fragmentsOk
        blocks_marked := h .blocksMarked
        data_held := h .dataHeld
        ecn_eq := h .ecnEq
        ecn_no_mix := h .ecnNoMix
        head_zero_iff := h .headZeroIff
        headless := h .headless
        zero_source_route := h .zeroSourceRoute
        zero_kept := h .zeroKept }

section FieldFrame

variable {destined : List UInt8 → Bool} {dataMax i : Nat} {sl sl' : reasm.Slot}
    {q q' : FictionetSpec.Ip.Host.Reassembly} {bs bs' : Slice U8}

/-- A `SlotGathering` field holds after a step that keeps everything it reads. -/
theorem Fld.frame (f : Fld) (ha : ∀ p ∈ f.reads, p.Same sl q bs sl' q' bs')
    (h : f.holds destined dataMax i sl q bs) : f.holds destined dataMax i sl' q' bs' := by
  cases f with
  | totalLast =>
    have ht : sl'.total = sl.total := ha (.slot .total) (by simp [Fld.reads])
    have hl : q'.last = q.last := ha (.entry .last) (by simp [Fld.reads])
    show (sl'.total = reasm.UNKNOWN ∧ q'.last = none) ∨
      (sl'.total ≠ reasm.UNKNOWN ∧ q'.last = some sl'.total.val)
    rw [ht, hl]; exact h
  | reachEq =>
    have hr : sl'.reach = sl.reach := ha (.slot .reach) (by simp [Fld.reads])
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    show sl'.reach.val = (q'.fragments.map Fragment.finish).foldr max 0
    rw [hr, hfr]; exact h
  | fragmentsOk =>
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    have hl : q'.last = q.last := ha (.entry .last) (by simp [Fld.reads])
    show ∀ f ∈ q'.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧ f.ecn < 4 ∧
      (f.more = false → q'.last = some f.finish)
    rw [hfr, hl]; exact h
  | blocksMarked =>
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    have hbs : bs' = bs := ha .bytes (by simp [Fld.reads])
    show ∀ b < dataMax / 8, bs'.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
      ∃ f ∈ q'.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish
    rw [hfr, hbs]; exact h
  | dataHeld =>
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    have hbs : bs' = bs := ha .bytes (by simp [Fld.reads])
    show HoldsFirst bs' (slotBase dataMax i + 128) q'.fragments
    rw [hfr, hbs]; exact h
  | ecnEq =>
    have he : sl'.ecn = sl.ecn := ha (.slot .ecn) (by simp [Fld.reads])
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    show sl'.ecn.val = (q'.fragments.map Fragment.ecn).foldl (fun acc c => acc ||| 2 ^ c) 0
    rw [he, hfr]; exact h
  | ecnNoMix =>
    have he : sl'.ecn = sl.ecn := ha (.slot .ecn) (by simp [Fld.reads])
    show (sl'.ecn.val &&& 9) ≠ 9
    rw [he]; exact h
  | headZeroIff =>
    have hh : sl'.head = sl.head := ha (.slot .head) (by simp [Fld.reads])
    have hz : q'.zero = q.zero := ha (.entry .zero) (by simp [Fld.reads])
    show sl'.head.val = 0 ↔ q'.zero = none
    rw [hh, hz]; exact h
  | headless =>
    have hz : q'.zero = q.zero := ha (.entry .zero) (by simp [Fld.reads])
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    show q'.zero = none → ∀ f ∈ q'.fragments, f.start ≠ 0
    rw [hz, hfr]; exact h
  | zeroSourceRoute =>
    have hk : sl'.key = sl.key := ha (.slot .key) (by simp [Fld.reads])
    have hz : q'.zero = q.zero := ha (.entry .zero) (by simp [Fld.reads])
    show sl'.key.version = .V4 → ∀ z, q'.zero = some z →
      v4HeaderLen z.header = z.header.length ∧
      Whole.SourceRouteAllowed4 RfcFormIpReading.ipHostChoices z.header
    rw [hk, hz]; exact h
  | zeroKept =>
    have hh : sl'.head = sl.head := ha (.slot .head) (by simp [Fld.reads])
    have hc : sl'.cast = sl.cast := ha (.slot .cast) (by simp [Fld.reads])
    have hk : sl'.key = sl.key := ha (.slot .key) (by simp [Fld.reads])
    have hzr : sl'.zero = sl.zero := ha (.slot .zero) (by simp [Fld.reads])
    have hzq : sl'.zero_quote = sl.zero_quote := ha (.slot .zeroQuote) (by simp [Fld.reads])
    have hn : sl'.next = sl.next := ha (.slot .next) (by simp [Fld.reads])
    have hfd : sl'.field = sl.field := ha (.slot .field) (by simp [Fld.reads])
    have hz : q'.zero = q.zero := ha (.entry .zero) (by simp [Fld.reads])
    have hfr : q'.fragments = q.fragments := ha (.entry .fragments) (by simp [Fld.reads])
    have hbs : bs' = bs := ha .bytes (by simp [Fld.reads])
    subst hbs
    have hsl : sl' = { sl with phase := sl'.phase, deadline := sl'.deadline,
                               «first» := sl'.«first», turn := sl'.turn,
                               timeout_ms := sl'.timeout_ms,
                               total := sl'.total, reach := sl'.reach, ecn := sl'.ecn } := by
      cases sl; cases sl'
      dsimp only at hh hc hk hzr hzq hn hfd ⊢
      subst hh hc hk hzr hzq hn hfd
      rfl
    have hq : q' = { q with «first» := q'.«first», deadline := q'.deadline, last := q'.last, abandoned := q'.abandoned } := by
      cases q; cases q'
      dsimp only at hz hfr ⊢
      subst hz hfr
      rfl
    rw [hsl, hq]
    exact h

end FieldFrame

end SlotGatheringFrame

open SlotGatheringFrame

/-- Frame theorem for `SlotGathering`: a step that changes only what is in `changed`
keeps every field that reads none of it. -/
theorem SlotGathering.frame {destined : List UInt8 → Bool} {dataMax i : Nat}
    {sl sl' : reasm.Slot} {q q' : FictionetSpec.Ip.Host.Reassembly} {bs bs' : Slice U8}
    (h : SlotGathering destined dataMax bs i sl q) (changed : List GatherRead)
    (same : ∀ p, p ∉ changed → p.Same sl q bs sl' q' bs')
    (rest : ∀ f : Fld, f.Touched changed = true → f.holds destined dataMax i sl' q' bs') :
    SlotGathering destined dataMax bs' i sl' q' := by
  refine (gathering_iff destined dataMax bs' i sl' q').2 fun f => ?_
  cases ht : f.Touched changed with
  | true => exact rest f ht
  | false =>
    exact f.frame (fun p hp => same p (untouched ht p hp))
      ((gathering_iff destined dataMax bs i sl q).1 h f)

end IpLayerReassemble
