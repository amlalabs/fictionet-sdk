import IpLayerReassembleLayout
import IpLayerReassembleKeys

/-! # Reassembly invariants: `SlotWf`, `SlotMatches`, `ReasmWf`, `ReasmInv`, `ReasmHeldInv`

* `SlotWf`: one slot's shape: its pages form a list of distinct pages in the
  order of their place in the data, each mark 0 or 1, nothing marked past
  its reach, and no page when it gathers nothing.
* `ReasmMemSkip` / `ReasmMemOf`: the slots and the arena: every slot's shape, the held slot,
  distinct keys, slots sharing no page, a free page marking nothing, and
  `free_pages` the count of free pages.
* `ReasmWf`: the structure, with the bounds the code relies on.
* `SlotMatches`: an active slot against the RFC host's reassembly entry,
  through what it holds (`slotMark`, `slotByte`, `headBytes`).
* `ReasmInv` / `ReasmHeldInv`: the slots against the host's reassembly table. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerReassemble

open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- One slot's shape in the arena `bs` of `pages` pages, without the bound that
ties `total` to `reach`. -/
structure SlotWfNT (dataMax : Nat) (bs : Slice U8) (pages : Nat) (sl : reasm.Slot) : Prop where
  chain : Chain bs.val dataMax sl.pages.val (pagesOf bs.val dataMax sl)
  pagesLt : ∀ p ∈ pagesOf bs.val dataMax sl, p < pages
  sorted : (pagesOf bs.val dataMax sl).Pairwise
    (fun p q => pgIndex bs.val dataMax p < pgIndex bs.val dataMax q)
  indexFits : ∀ p ∈ pagesOf bs.val dataMax sl, pgIndex bs.val dataMax p * 512 < dataMax
  marks01 : ∀ p ∈ pagesOf bs.val dataMax sl, ∀ j < 64, pgMark bs.val dataMax p j ≤ 1
  inactiveEmpty : sl.phase.isActive = false → sl.pages.val = 65535
  reachBound : sl.reach.val ≤ dataMax
  headBound : sl.phase ≠ .Free → sl.head.val ≤ 128
  zeroBound : sl.phase ≠ .Free → sl.zero.val ≤ sl.reach.val
  tailClean : sl.phase ≠ .Free → ∀ b, ceilDiv8 sl.reach.val ≤ b → slotMark bs.val dataMax sl b = false
  keyCanon : sl.phase ≠ .Free → KeyCanonical sl.key

/-- A slot's end `total` is unknown or at least its `reach`, and within the data area. -/
abbrev SlotTotalOk (dataMax : Nat) (sl : reasm.Slot) : Prop :=
  sl.phase ≠ .Free →
    sl.total = reasm.UNKNOWN ∨ (sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ dataMax)

/-- One slot's shape. -/
structure SlotWf (dataMax : Nat) (bs : Slice U8) (pages : Nat) (sl : reasm.Slot) : Prop
    extends SlotWfNT dataMax bs pages sl where
  totalBound : SlotTotalOk dataMax sl

/-- Slot `i`'s shape, except that slot `x` may have a `total` below its `reach`: the
state between `place` and `ends` of an arriving IPv6 fragment. -/
def SlotWfExc (x : Nat) (dataMax : Nat) (bs : Slice U8) (pages : Nat) (i : Nat) (sl : reasm.Slot) :
    Prop :=
  SlotWfNT dataMax bs pages sl ∧ (i ≠ x → SlotTotalOk dataMax sl)

theorem SlotWf.toExc {dataMax pages : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWf dataMax bs pages sl) (x i : Nat) : SlotWfExc x dataMax bs pages i sl :=
  ⟨h.toSlotWfNT, fun _ => h.totalBound⟩

theorem SlotWfExc.toWf {x dataMax pages i : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWfExc x dataMax bs pages i sl) (hne : i ≠ x) : SlotWf dataMax bs pages sl :=
  { h.1 with totalBound := h.2 hne }

theorem SlotWfExc.toWf_of_total {x dataMax pages i : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWfExc x dataMax bs pages i sl) (ht : SlotTotalOk dataMax sl) :
    SlotWf dataMax bs pages sl :=
  { h.1 with totalBound := ht }

/-- The slots `ss` and the arena `bs` of `r`, each slot `i` meeting `P i`; slot `skip`
need not be the held slot exactly when it is `Held` (`free` of the slot handed up). -/
structure ReasmMemSkip {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (P : Nat → reasm.Slot → Prop) (skip : Nat)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  countLe : r.count.val ≤ ss.val.length
  arenaLe : arenaNat r.data_max.val r.pages.val ≤ bs.val.length
  slots : ∀ (i : Nat) (hi : i < r.count.val), P i (ss.val[i]'(Nat.lt_of_lt_of_le hi countLe))
  heldIff : ∀ (i : Nat) (hi : i < r.count.val), i ≠ skip →
    ((ss.val[i]'(Nat.lt_of_lt_of_le hi countLe)).phase = .Held ↔ i = r.holding.val)
  keysDistinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val), i ≠ j →
    (ss.val[i]'(Nat.lt_of_lt_of_le hi countLe)).phase.isActive = true →
    (ss.val[j]'(Nat.lt_of_lt_of_le hj countLe)).phase.isActive = true →
    (ss.val[i]'(Nat.lt_of_lt_of_le hi countLe)).key ≠ (ss.val[j]'(Nat.lt_of_lt_of_le hj countLe)).key
  pagesDisjoint : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val), i ≠ j →
    ∀ p ∈ pagesOf bs.val r.data_max.val (ss.val[i]'(Nat.lt_of_lt_of_le hi countLe)),
      p ∉ pagesOf bs.val r.data_max.val (ss.val[j]'(Nat.lt_of_lt_of_le hj countLe))
  freeClean : ∀ p < r.pages.val, pgIndex bs.val r.data_max.val p = 65534 →
    ∀ j < 64, pgMark bs.val r.data_max.val p j = 0
  freeCount : r.free_pages.val = freeCount bs.val r.data_max.val r.pages.val

/-- The slots `ss` and the arena `bs` of `r`, each slot `i` meeting `P i`. -/
abbrev ReasmMemOf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (P : Nat → reasm.Slot → Prop)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (ss : Slice reasm.Slot) (bs : Slice U8) : Prop :=
  ReasmMemSkip P r.count.val r ss bs

/-- The structural invariant of `reasm.Reassembly`, kept by every method. -/
structure ReasmWf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65472
  pagesBound : r.pages.val ≤ 65535
  holdingBound : r.holding.val ≤ r.count.val
  assembledBound : r.assembled.val ≤ r.count.val
  heldAssembled : r.holding.val < r.count.val → r.assembled = r.holding
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
    ReasmMemOf (fun _ sl => SlotWf r.data_max.val bs r.pages.val sl) r ss bs

/-- `ReasmWf` except that slot `x` may have a `total` below its `reach` (`SlotWfExc`). -/
structure ReasmWfExc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe) (x : Nat) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65472
  pagesBound : r.pages.val ≤ 65535
  holdingBound : r.holding.val ≤ r.count.val
  assembledBound : r.assembled.val ≤ r.count.val
  heldAssembled : r.holding.val < r.count.val → r.assembled = r.holding
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss ∧
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs ∧
    ReasmMemOf (fun i sl => SlotWfExc x r.data_max.val bs r.pages.val i sl) r ss bs

/-- The same slots and arena, each slot meeting a weaker predicate. -/
theorem ReasmMemSkip.mono {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {P Q : Nat → reasm.Slot → Prop} {skip : Nat}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {ss : Slice reasm.Slot} {bs : Slice U8} (h : ReasmMemSkip P skip r ss bs)
    (hPQ : ∀ (i : Nat) (hi : i < r.count.val),
      P i (ss.val[i]'(Nat.lt_of_lt_of_le hi h.countLe)) →
        Q i (ss.val[i]'(Nat.lt_of_lt_of_le hi h.countLe))) : ReasmMemSkip Q skip r ss bs where
  countLe := h.countLe
  arenaLe := h.arenaLe
  slots := fun i hi => hPQ i hi (h.slots i hi)
  heldIff := h.heldIff
  keysDistinct := h.keysDistinct
  pagesDisjoint := h.pagesDisjoint
  freeClean := h.freeClean
  freeCount := h.freeCount

theorem ReasmWf.toExc {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} (h : ReasmWf mem r) (x : Nat) :
    ReasmWfExc mem r x := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := h.memSlices
  exact { laws := h.laws, dataMaxBound := h.dataMaxBound, pagesBound := h.pagesBound,
          holdingBound := h.holdingBound, assembledBound := h.assembledBound,
          heldAssembled := h.heldAssembled,
          memSlices := ⟨ss, bs, hss, hbs, hm.mono fun i _ hw => hw.toExc x i⟩ }

/-- A `ReasmWfExc` whose slot `x` has an acceptable `total` is a `ReasmWf`. -/
theorem ReasmWfExc.toWf {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {x : Nat} (h : ReasmWfExc mem r x)
    (hx : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (hl : x < ss.val.length), SlotTotalOk r.data_max.val (ss.val[x]'hl)) : ReasmWf mem r := by
  obtain ⟨ss, bs, hss, hbs, hm⟩ := h.memSlices
  refine { laws := h.laws, dataMaxBound := h.dataMaxBound, pagesBound := h.pagesBound,
           holdingBound := h.holdingBound, assembledBound := h.assembledBound,
           heldAssembled := h.heldAssembled,
           memSlices := ⟨ss, bs, hss, hbs, hm.mono fun i hi hw => ?_⟩ }
  by_cases hix : i = x
  · subst hix
    exact hw.toWf_of_total (hx ss hss _)
  · exact hw.toWf hix

/-- An active slot against the RFC host's reassembly entry `(k, q)` under `cfg`. -/
structure SlotMatches (cfg : HostConfig) (dataMax : Nat) (bs : Slice U8)
    (sl : reasm.Slot) (k : FictionetSpec.Ip.Host.Key)
    (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  keyEq : k = keyOf sl.key
  keyCanon : KeyCanonical sl.key
  phaseMatch : (sl.phase = .Gathering ∧ q.abandoned = false) ∨
    (sl.phase = .Abandoned ∧ q.abandoned = true)
  deadlineEq : sl.deadline.val = min U64.max (q.first + timeout cfg k)
  firstEq : sl.first.val = q.first
  timeoutEq : sl.timeout_ms.val = timeout cfg k
  lastWitness : sl.phase = .Gathering → ∀ n, q.last = some n →
    ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n
  gathering : sl.phase = .Gathering →
    ((sl.total = reasm.UNKNOWN ∧ q.last = none) ∨
     (sl.total ≠ reasm.UNKNOWN ∧ q.last = some sl.total.val)) ∧
    sl.reach.val = q.reach ∧
    (∀ f ∈ q.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧ f.ecn < 4 ∧
      (f.more = false → q.last = some f.finish)) ∧
    (∀ b, slotMark bs.val dataMax sl b = true ↔
        ∃ f ∈ q.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish) ∧
    (∀ pos, (∃ f ∈ q.fragments, f.start ≤ pos ∧ pos < f.finish) →
      ∃ f ∈ q.fragments, f.byteAt pos = some (UInt8.ofBitVec (slotByte bs.val dataMax sl pos).bv)) ∧
    sl.ecn.val = (q.fragments.map Fragment.ecn).foldl (fun acc c => acc ||| 2 ^ c) 0 ∧
    (sl.ecn.val &&& 9) ≠ 9 ∧
    (sl.head.val = 0 ↔ q.zero = none) ∧
    (∀ z, q.zero = some z →
      0 < sl.head.val ∧ sl.head.val ≤ 128 ∧
      z.linkGroup = (linkOf sl.cast != .unicast) ∧
      (match sl.key.version with
       | .V4 =>
         wire (headBytes sl) = z.header ∧
         20 ≤ sl.head.val ∧ sl.head.val ≤ 60 ∧
         z.invoking.length = sl.head.val + sl.zero.val ∧
         z.invoking.take sl.head.val = z.header ∧
         wire (sl.zero_quote.val.take (min sl.zero.val 8)) =
           (z.invoking.drop sl.head.val).take (min sl.zero.val 8) ∧
         FictionetSpec.Ip.V4HeaderTrusted z.invoking ∧
         FictionetSpec.Ip.v4FragmentOffset z.invoking = 0 ∧
         FictionetSpec.Ip.v4MF z.invoking = true ∧
         FictionetSpec.Ip.v4HeaderLen z.invoking = sl.head.val ∧
         FictionetSpec.Ip.v4TotalLength z.invoking = z.invoking.length ∧
         source4 z.invoking = natBytes 4 (sl.key.source.val % 2 ^ 32) ∧
         destination4 z.invoking = natBytes 4 (sl.key.destination.val % 2 ^ 32) ∧
         destined4 cfg (destination4 z.invoking) = true ∧
         FictionetSpec.Ip.v4Protocol z.invoking = sl.key.protocol.val ∧
         byteAt z.header 1 % 4 ∈ q.fragments.map Fragment.ecn
       | .V6 =>
         sl.zero.val ≤ dataMax ∧
         sl.next.val = z.nextHeader ∧
         sl.field.val = z.nextHeaderField ∧
         (wire (headBytes sl)).set sl.field.val (UInt8.ofNat sl.next.val) = z.header ∧
         z.invoking = wire (headBytes sl) ++ wire sl.zero_quote.val ++
           wire (slotData bs.val dataMax sl sl.zero.val) ∧
         byteAt z.header 1 / 16 % 4 ∈ q.fragments.map Fragment.ecn ∧
         (∃ f0 ∈ q.fragments, f0.start = 0 ∧ f0.finish = sl.zero.val ∧ f0.more = true)))

/-- The slots of `r` against the RFC host's active reassembly table `qr`. A held slot
(`r.holding < r.count`) is not active. -/
structure ReasmInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) : Prop where
  wf : ReasmWf mem r
  pairwise : qr.Pairwise (fun a b => a.1 ≠ b.1)
  matchSlices : ∀ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    r.earliest.val = minWake (ss.val.take r.count.val) ∧
    (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length),
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr →
      ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length),
        (ss.val[i]'hilen).phase.isActive = true ∧
        SlotMatches cfg r.data_max.val bs (ss.val[i]'hilen) k q)

/-- One slot `heldAt < r.count` handed up (`Phase.Held`, key `heldKey`), every active
slot matching `qr`, which has no entry for `heldKey`. -/
structure ReasmHeldInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly))
    (heldAt : Usize) (heldKey : FictionetSpec.Ip.Host.Key) : Prop where
  wf : ReasmWf mem r
  holdingEq : r.holding = heldAt
  heldLt : heldAt.val < r.count.val
  notInQr : ∀ q, (heldKey, q) ∉ qr
  pairwise : qr.Pairwise (fun a b => a.1 ≠ b.1)
  matchSlices : ∀ (ss : Slice reasm.Slot) (bs : Slice U8),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs →
    r.earliest.val = minWake (ss.val.take r.count.val) ∧
    (∀ (hh : heldAt.val < ss.val.length), keyOf (ss.val[heldAt.val]'hh).key = heldKey) ∧
    (∀ (i : Nat), i < r.count.val → ∀ (hilen : i < ss.val.length),
      (ss.val[i]'hilen).phase.isActive = true →
        ∃ q, (keyOf (ss.val[i]'hilen).key, q) ∈ qr ∧
          SlotMatches cfg r.data_max.val bs (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr →
      ∃ (i : Nat), i < r.count.val ∧ ∃ (hilen : i < ss.val.length),
        (ss.val[i]'hilen).phase.isActive = true ∧
        SlotMatches cfg r.data_max.val bs (ss.val[i]'hilen) k q)

theorem ReasmHeldInv.toReasmInv {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe : Type}
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 G4 G6 Pe}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {heldAt : Usize} {heldKey : FictionetSpec.Ip.Host.Key}
    (h : ReasmHeldInv mem cfg r qr heldAt heldKey) : ReasmInv mem cfg r qr :=
  { wf := h.wf
    pairwise := h.pairwise
    matchSlices := fun ss bs hss hbs =>
      let ⟨he, _, ha, hq⟩ := h.matchSlices ss bs hss hbs
      ⟨he, ha, hq⟩ }

/-! ### Octets that agree on a slot's pages keep what it holds -/

theorem SlotWfNT.slotAgree {dataMax pages : Nat} {bs : Slice U8} {sl : reasm.Slot}
    (h : SlotWfNT dataMax bs pages sl) {bs' : List U8} (hag : PagesAgree bs.val bs' dataMax sl) :
    SlotAgree bs.val bs' dataMax sl :=
  slotAgree_of h.chain (h.sorted.imp (fun hlt => Nat.ne_of_lt hlt ∘ congrArg _)) hag

/-- A slot keeps its shape in octets that agree on its pages. -/
theorem SlotWfNT.of_agree {dataMax pages : Nat} {bs bs' : Slice U8} {sl : reasm.Slot}
    (h : SlotWfNT dataMax bs pages sl) (hag : PagesAgree bs.val bs'.val dataMax sl) :
    SlotWfNT dataMax bs' pages sl := by
  have ha := h.slotAgree hag
  have hpa : ∀ p ∈ pagesOf bs.val dataMax sl, PageAgree bs.val bs'.val dataMax p :=
    fun p hp => pageAgree_of (hag p hp)
  refine
    { chain := ?_
      pagesLt := ?_
      sorted := ?_
      indexFits := ?_
      marks01 := ?_
      inactiveEmpty := h.inactiveEmpty
      reachBound := h.reachBound
      headBound := h.headBound
      zeroBound := h.zeroBound
      tailClean := fun hne b hb => by rw [ha.mark b]; exact h.tailClean hne b hb
      keyCanon := h.keyCanon }
  · rw [ha.pages]; exact chain_of_agree h.chain (fun p hp => (hpa p hp).next)
  · rw [ha.pages]; exact h.pagesLt
  · rw [ha.pages]
    refine List.Pairwise.imp_of_mem ?_ h.sorted
    intro p q hp hq hlt
    rw [(hpa p hp).index, (hpa q hq).index]; exact hlt
  · rw [ha.pages]; intro p hp; rw [(hpa p hp).index]; exact h.indexFits p hp
  · rw [ha.pages]; intro p hp j hj; rw [(hpa p hp).mark j hj]; exact h.marks01 p hp j hj

theorem SlotWf.of_agree {dataMax pages : Nat} {bs bs' : Slice U8} {sl : reasm.Slot}
    (h : SlotWf dataMax bs pages sl) (hag : PagesAgree bs.val bs'.val dataMax sl) :
    SlotWf dataMax bs' pages sl :=
  { h.toSlotWfNT.of_agree hag with totalBound := h.totalBound }

/-- A slot matches the same entry in octets that agree on what it holds. -/
theorem SlotMatches.of_agree {cfg : HostConfig} {dataMax : Nat} {bs bs' : Slice U8}
    {sl : reasm.Slot} {k : FictionetSpec.Ip.Host.Key} {q : FictionetSpec.Ip.Host.Reassembly}
    (hm : SlotMatches cfg dataMax bs sl k q) (ha : SlotAgree bs.val bs'.val dataMax sl) :
    SlotMatches cfg dataMax bs' sl k q := by
  refine
    { keyEq := hm.keyEq
      keyCanon := hm.keyCanon
      phaseMatch := hm.phaseMatch
      deadlineEq := hm.deadlineEq
      firstEq := hm.firstEq
      timeoutEq := hm.timeoutEq
      lastWitness := hm.lastWitness
      gathering := fun hg => ?_ }
  obtain ⟨htot, hreach, hfrags, hblks, hdat, hecn, hecn9, hhd0, hzero⟩ := hm.gathering hg
  refine ⟨htot, hreach, hfrags, fun b => by rw [ha.mark b]; exact hblks b,
    fun pos hcov => by rw [ha.byte pos]; exact hdat pos hcov, hecn, hecn9, hhd0, ?_⟩
  intro z hz
  obtain ⟨hpos, hle128, hlg, hhdr⟩ := hzero z hz
  refine ⟨hpos, hle128, hlg, ?_⟩
  cases hv : sl.key.version with
  | V4 => rw [hv] at hhdr; exact hhdr
  | V6 => rw [hv] at hhdr; dsimp only at hhdr ⊢; rw [ha.data]; exact hhdr

end IpLayerReassemble
