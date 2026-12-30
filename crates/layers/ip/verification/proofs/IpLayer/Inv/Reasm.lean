import IpLayer.Lemmas.Reassemble.AnyMarkedLoop
import RfcFormIpReading

/-! # The reassembly invariants

`SlotWf` (one slot of the table is well formed), `SlotMatches` (a gathering
slot matches its RFC reassembly), `ReasmWf` (the table's slices), `ReasmInv`
(the table and the RFC state's reassemblies agree) and `ReasmHeldInv` (the
same while one slot is held). Their frame lemmas are in `Inv/Reasm/`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
set_option autoImplicit false

namespace IpLayerReassemble

section Engine

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open IpLayerWire
open FictionetSpec.Ip FictionetSpec.Ip.Host

/-- Structural well-formedness of a single slot `i` in `bs`, without the bound that ties `total` to `reach`. -/
structure SlotWfNT (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) : Prop where
  blocks01 : ∀ b < dataMax / 8,
    bs.val[slotBlocksOff dataMax i + b]? = some 0#u8 ∨
    bs.val[slotBlocksOff dataMax i + b]? = some 1#u8
  freeClean : sl.phase = .Free → ∀ b < dataMax / 8,
    bs.val[slotBlocksOff dataMax i + b]? = some 0#u8
  reachBound : sl.reach.val ≤ dataMax
  headBound : sl.phase ≠ .Free → sl.head.val ≤ 128
  zeroBound : sl.phase ≠ .Free → sl.zero.val ≤ sl.reach.val
  tailClean : sl.phase ≠ .Free → ∀ b, ceilDiv8 sl.reach.val ≤ b → b < dataMax / 8 →
    bs.val[slotBlocksOff dataMax i + b]? = some 0#u8
  keyCanon : sl.phase ≠ .Free → KeyCanonical sl.key

/-- A slot's end `total` is unknown or at least its `reach`, and within the data area. -/
abbrev SlotTotalOk (dataMax : Nat) (sl : reasm.Slot) : Prop :=
  sl.phase ≠ .Free →
    sl.total = reasm.UNKNOWN ∨ (sl.reach.val ≤ sl.total.val ∧ sl.total.val ≤ dataMax)

/-- Structural well-formedness of a single slot `i` in `bs`. -/
structure SlotWf (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) : Prop
    extends SlotWfNT dataMax bs i sl where
  totalBound : SlotTotalOk dataMax sl

/-- Well-formedness of slot `i`, except that slot `x` may have a `total` below its `reach`: the state
between `place` and `ends` of an arriving IPv6 fragment, where the end check is still to come. -/
def SlotWfExc (x : Nat) (dataMax : Nat) (bs : Slice U8) (i : Nat) (sl : reasm.Slot) : Prop :=
  SlotWfNT dataMax bs i sl ∧ (i ≠ x → SlotTotalOk dataMax sl)

theorem SlotWf.toExc {dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    (h : SlotWf dataMax bs i sl) (x : Nat) : SlotWfExc x dataMax bs i sl :=
  ⟨h.toSlotWfNT, fun _ => h.totalBound⟩

theorem SlotWfExc.toWf {x dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    (h : SlotWfExc x dataMax bs i sl) (hne : i ≠ x) : SlotWf dataMax bs i sl :=
  { h.1 with totalBound := h.2 hne }

theorem SlotWfExc.toWf_of_total {x dataMax : Nat} {bs : Slice U8} {i : Nat} {sl : reasm.Slot}
    (h : SlotWfExc x dataMax bs i sl) (ht : SlotTotalOk dataMax sl) : SlotWf dataMax bs i sl :=
  { h.1 with totalBound := ht }

/-- The first of `fragments` that covers the position `pos`. -/
def firstAt (fragments : List Fragment) (pos : Nat) : Option Fragment :=
  fragments.find? fun f => decide (f.start ≤ pos ∧ pos < f.finish)

/-- `bs` holds from `base`, at each position a fragment covers, the octet of the first one that does. -/
def HoldsFirst (bs : Slice U8) (base : Nat) (fragments : List Fragment) : Prop :=
  ∀ pos f, firstAt fragments pos = some f →
    ∃ u : U8, bs.val[base + pos]? = some u ∧ f.byteAt pos = some (UInt8.ofBitVec u.bv)

/-- `output` is the datagram of `n` octets in which each octet is that of the first fragment that covers it. -/
def ReassemblesFirst (fragments : List Fragment) (n : Nat) (output : List UInt8) : Prop :=
  output.length = n ∧
    ∀ pos byte, output[pos]? = some byte → ∃ f, firstAt fragments pos = some f ∧ f.byteAt pos = some byte

/-- What a `Gathering` slot `i` holds of the RFC reassembly entry `q`: its end, reach, fragments, marked
blocks, data bytes, ECN bits, and the kept headers of the first fragment. `destined` is the host's test for
its own IPv4 destinations (`destined4 cfg`), the only part of the host configuration the facts read. -/
structure SlotGathering (destined : List UInt8 → Bool) (dataMax : Nat) (bs : Slice U8) (i : Nat)
    (sl : reasm.Slot) (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  /-- The slot's `total` is unknown exactly when the entry has no last fragment, and is its end otherwise. -/
  total_last : (sl.total = reasm.UNKNOWN ∧ q.last = none) ∨
     (sl.total ≠ reasm.UNKNOWN ∧ q.last = some sl.total.val)
  reach_eq : sl.reach.val = q.reach
  fragments_ok : ∀ f ∈ q.fragments, Aligned f ∧ f.start % 8 = 0 ∧ f.finish ≤ dataMax ∧ f.ecn < 4 ∧
      (f.more = false → q.last = some f.finish)
  /-- A block is marked exactly when some fragment covers it. -/
  blocks_marked : ∀ b < dataMax / 8,
      bs.val[slotBlocksOff dataMax i + b]? = some 1#u8 ↔
        ∃ f ∈ q.fragments, f.start < f.finish ∧ f.start / 8 ≤ b ∧ b < ceilDiv8 f.finish
  /-- Every covered position holds the octet of the first fragment that covers it. -/
  data_held : HoldsFirst bs (slotBase dataMax i + 128) q.fragments
  /-- The slot's ECN bits are the set of the fragments' ECN codes. -/
  ecn_eq : sl.ecn.val = (q.fragments.map Fragment.ecn).foldl (fun acc c => acc ||| 2 ^ c) 0
  /-- The fragments never mix Not-ECT (bit 0) with CE (bit 3). -/
  ecn_no_mix : (sl.ecn.val &&& 9) ≠ 9
  head_zero_iff : sl.head.val = 0 ↔ q.zero = none
  /-- Before the headers are kept, no fragment came at offset zero. -/
  headless : q.zero = none → ∀ f ∈ q.fragments, f.start ≠ 0
  /-- A retained IPv4 first header contains the full IHL and has passed ingress policy. -/
  zero_source_route : sl.key.version = .V4 → ∀ z, q.zero = some z →
    FictionetSpec.Ip.v4HeaderLen z.header = z.header.length ∧
      FictionetSpec.Ip.Host.Whole.SourceRouteAllowed4 RfcFormIpReading.ipHostChoices z.header
  /-- The kept headers of the offset-zero fragment. An IPv4 slot still holds the data that came with them; an IPv6 slot
  holds it behind the kept Fragment header. -/
  zero_kept : ∀ z, q.zero = some z →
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

/-- Semantic match between an active concrete slot `i` (`Gathering` or `Abandoned`)
and an RFC reassembly entry `(k, q)` under host configuration `cfg`. -/
structure SlotMatches (cfg : HostConfig) (dataMax : Nat) (bs : Slice U8) (i : Nat)
    (sl : reasm.Slot) (k : FictionetSpec.Ip.Host.Key)
    (q : FictionetSpec.Ip.Host.Reassembly) : Prop where
  keyEq : k = keyOf sl.key
  keyCanon : KeyCanonical sl.key
  phaseMatch : (sl.phase = .Gathering ∧ q.abandoned = false) ∨
    (sl.phase = .Abandoned ∧ q.abandoned = true)
  deadlineEq : sl.deadline.val = min U64.max q.deadline
  firstEq : sl.first.val = q.first
  timeoutEq : q.deadline = q.first + sl.timeout_ms.val
  /-- The slot's timeout is at most half the clock range: it is the configured timeout when the slot opened. -/
  timeoutHalf : sl.timeout_ms.val ≤ U64.max / 2
  lastWitness : sl.phase = .Gathering → ∀ n, q.last = some n →
    ∃ f ∈ q.fragments, f.more = false ∧ f.finish = n
  gathering : sl.phase = .Gathering → SlotGathering (destined4 cfg) dataMax bs i sl q

/-- Slot `i` of `ss` is an active slot below `r.count` that matches the entry `(k, q)`. -/
structure ActiveSlotFor (cfg : HostConfig) (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss : Slice reasm.Slot) (bs : Slice U8) (k : FictionetSpec.Ip.Host.Key)
    (q : FictionetSpec.Ip.Host.Reassembly) (i : Nat) : Prop where
  lt_count : i < r.count.val
  lt_len : i < ss.val.length
  active : (ss.val[i]'lt_len).phase.isActive = true
  slot_matches : SlotMatches cfg r.data_max.val bs i (ss.val[i]'lt_len) k q

/-- The first `count` slots hold distinct arrival-order turns below `count`. -/
def TurnsValid (count : Nat) (ss : Slice reasm.Slot) : Prop :=
  (∀ (i : Nat) (_ : i < count) (hl : i < ss.val.length), (ss.val[i]'hl).turn.val < count) ∧
  (∀ (i j : Nat) (_ : i < count) (_ : j < count)
    (hli : i < ss.val.length) (hlj : j < ss.val.length),
    i ≠ j → (ss.val[i]'hli).turn ≠ (ss.val[j]'hlj).turn)

theorem TurnsValid.of_same {count : Nat} {ss ss' : Slice reasm.Slot}
    (h : TurnsValid count ss) (hlen : count ≤ ss.val.length)
    (hsame : ∀ (i : Nat) (_ : i < count) (hl : i < ss.val.length) (hl' : i < ss'.val.length),
      (ss'.val[i]'hl').turn = (ss.val[i]'hl).turn) : TurnsValid count ss' :=
  ⟨fun i hi hl' => by
      have hl : i < ss.val.length := by omega
      rw [hsame i hi hl hl']; exact h.1 i hi hl,
   fun i j hi hj hli' hlj' hne => by
      have hli : i < ss.val.length := by omega
      have hlj : j < ss.val.length := by omega
      rw [hsame i hi hli hli', hsame j hj hlj hlj']
      exact h.2 i j hi hj hli hlj hne⟩

/-- Active slots follow the arrival order of `qr`: whenever one entry precedes another in `qr`,
its slot has a strictly smaller `turn`. -/
def TurnsOrdered (count : Nat) (ss : Slice reasm.Slot)
    (qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)) : Prop :=
  ∀ (p q : Nat) (hp : p < q) (hq : q < qr.length)
    (i j : Nat) (_ : i < count) (_ : j < count)
    (hli : i < ss.val.length) (hlj : j < ss.val.length),
    (ss.val[i]'hli).phase.isActive = true → (ss.val[j]'hlj).phase.isActive = true →
    keyOf (ss.val[i]'hli).key = (qr[p]'(by omega)).1 →
    keyOf (ss.val[j]'hlj).key = (qr[q]'hq).1 →
    (ss.val[i]'hli).turn.val < (ss.val[j]'hlj).turn.val

theorem TurnsOrdered.nil (count : Nat) (ss : Slice reasm.Slot) : TurnsOrdered count ss [] :=
  fun _ _ _ hq => by cases hq

theorem TurnsOrdered.of_same {count : Nat} {ss ss' : Slice reasm.Slot}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : TurnsOrdered count ss qr) (hlen : count ≤ ss.val.length)
    (hsame : ∀ (i : Nat) (_ : i < count) (hl : i < ss.val.length) (hl' : i < ss'.val.length),
      (ss'.val[i]'hl').phase.isActive = true →
        (ss.val[i]'hl).phase.isActive = true ∧
        (ss'.val[i]'hl').key = (ss.val[i]'hl).key ∧
        (ss'.val[i]'hl').turn = (ss.val[i]'hl).turn) :
    TurnsOrdered count ss' qr := by
  intro p q hp hq i j hi hj hli' hlj' hai' haj' hki' hkj'
  have hli : i < ss.val.length := by omega
  have hlj : j < ss.val.length := by omega
  obtain ⟨hai, heqi, hti⟩ := hsame i hi hli hli' hai'
  obtain ⟨haj, heqj, htj⟩ := hsame j hj hlj hlj' haj'
  rw [hti, htj]
  exact h p q hp hq i j hi hj hli hlj hai haj (heqi ▸ hki') (heqj ▸ hkj')

theorem TurnsOrdered.of_keys_eq {count : Nat} {ss : Slice reasm.Slot}
    {qr qr' : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : TurnsOrdered count ss qr) (heq : qr'.map Prod.fst = qr.map Prod.fst) :
    TurnsOrdered count ss qr' := by
  intro p q hp hq i j hi hj hli hlj hai haj hki hkj
  have hlen : qr'.length = qr.length := by
    have := congrArg List.length heq; simpa using this
  have hkp : (qr'[p]'(by omega)).1 = (qr[p]'(by omega)).1 := by
    have := congrArg (fun l => l[p]?) heq
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem (by omega),
      List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  have hkq : (qr'[q]'hq).1 = (qr[q]'(by omega)).1 := by
    have := congrArg (fun l => l[q]?) heq
    rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hq,
      List.getElem?_eq_getElem (by omega)] at this
    exact Option.some.inj this
  exact h p q hp (by omega) i j hi hj hli hlj hai haj (hki.trans hkp) (hkj.trans hkq)

theorem TurnsOrdered.of_map_same_key {count : Nat} {ss : Slice reasm.Slot}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : TurnsOrdered count ss qr) (k : FictionetSpec.Ip.Host.Key) (r' : FictionetSpec.Ip.Host.Reassembly) :
    TurnsOrdered count ss (qr.map fun e => if e.1 = k then (k, r') else e) := by
  refine h.of_keys_eq ?_
  rw [List.map_map]
  refine List.map_congr_left fun e _ => ?_
  dsimp only [Function.comp]
  split <;> simp_all

theorem TurnsOrdered.of_tail {count : Nat} {ss : Slice reasm.Slot}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : TurnsOrdered count ss qr) : TurnsOrdered count ss qr.tail := by
  cases qr with
  | nil => exact TurnsOrdered.nil count ss
  | cons hd tl =>
    intro p q hp hq i j hi hj hli hlj hai haj hki hkj
    exact h (p + 1) (q + 1) (by omega) (by simp only [List.tail_cons] at hq; simp; omega)
      i j hi hj hli hlj hai haj hki hkj

private theorem filter_index_map {α : Type} (pred : α → Bool) :
    ∀ (l : List α) (p q : Nat) (hp : p < q) (hq : q < (l.filter pred).length),
      ∃ (p' q' : Nat) (hlt : p' < q') (hql : q' < l.length),
        (l.filter pred)[p]'(by omega) = l[p']'(by omega) ∧
        (l.filter pred)[q]'hq = l[q']'hql := by
  intro l
  induction l with
  | nil => intro _ _ _ hq; simp at hq
  | cons hd tl ih =>
    intro p q hp hq
    by_cases hpr : pred hd = true
    · simp only [List.filter_cons, hpr] at hq ⊢
      cases p with
      | zero =>
        cases q with
        | zero => omega
        | succ q1 =>
          have hq1 : q1 < (tl.filter pred).length := by simp at hq; omega
          have hmem : (tl.filter pred)[q1]'hq1 ∈ tl.filter pred := List.getElem_mem hq1
          have ⟨q', hq'l, hq'e⟩ := List.getElem_of_mem (List.mem_filter.mp hmem).1
          exact ⟨0, q' + 1, by omega, by simp; omega, rfl, hq'e.symm⟩
      | succ p1 =>
        cases q with
        | zero => omega
        | succ q1 =>
          obtain ⟨p', q', hlt, hql, hp', hq'⟩ := ih p1 q1 (by omega) (by simp at hq; omega)
          exact ⟨p' + 1, q' + 1, by omega, by simp; omega, hp', hq'⟩
    · simp only [List.filter_cons, hpr] at hq ⊢
      obtain ⟨p', q', hlt, hql, hp', hq'⟩ := ih p q hp hq
      exact ⟨p' + 1, q' + 1, by omega, by simp; omega, hp', hq'⟩

theorem TurnsOrdered.of_filter {count : Nat} {ss : Slice reasm.Slot}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    (h : TurnsOrdered count ss qr) (pred : FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly → Bool) :
    TurnsOrdered count ss (qr.filter pred) := by
  intro p q hp hq i j hi hj hli hlj hai haj hki hkj
  obtain ⟨p', q', hlt, hql, hp', hq'⟩ := filter_index_map pred qr p q hp hq
  exact h p' q' hlt hql i j hi hj hli hlj hai haj (hki.trans (congrArg Prod.fst hp'))
    (hkj.trans (congrArg Prod.fst hq'))

/-- The slot slice `ss` and octet slice `bs` of a reassembly `r`, read through `mem`: the first `r.count`
slots fit both, are well-formed, the held slot is the one at `r.holding`, active slots have distinct keys,
and slots carry distinct arrival-order turns below `r.count`. -/
structure ReasmSlices
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  count_le : r.count.val ≤ ss.length
  /-- The octet slice holds the bytes of `r.count` slots, and of one packet that stays inside the host. -/
  memory_fit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  slot_wf : ∀ (i : Nat) (hi : i < r.count.val),
      SlotWf r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at count_le; omega))
  held_iff : ∀ (i : Nat) (hi : i < r.count.val),
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase = .Held ↔ i = r.holding.val
  keys_distinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
      i ≠ j →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).key ≠
        (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).key
  turns_valid : TurnsValid r.count.val ss

/-- `ReasmSlices` except that slot `x` may have a `total` below its `reach` (`SlotWfExc`). -/
structure ReasmSlicesExc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Nat)
    (ss : Slice reasm.Slot) (bs : Slice U8) : Prop where
  slots_ref : mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss
  memory_ref : mem.coreconvertAsRefSelf_ReassemblySliceU8Inst.as_ref r.memory = ok bs
  count_le : r.count.val ≤ ss.length
  /-- The octet slice holds the bytes of `r.count` slots, and of one packet that stays inside the host. -/
  memory_fit : r.count.val * slotBytesNat r.data_max.val + slotBytesNat r.data_max.val ≤ bs.length
  slot_wf : ∀ (i : Nat) (hi : i < r.count.val),
      SlotWfExc x r.data_max.val bs i (ss.val[i]'(by simp only [Slice.length] at count_le; omega))
  held_iff : ∀ (i : Nat) (hi : i < r.count.val),
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase = .Held ↔ i = r.holding.val
  keys_distinct : ∀ (i j : Nat) (hi : i < r.count.val) (hj : j < r.count.val),
      i ≠ j →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).phase.isActive = true →
      (ss.val[i]'(by simp only [Slice.length] at count_le; omega)).key ≠
        (ss.val[j]'(by simp only [Slice.length] at count_le; omega)).key
  turns_valid : TurnsValid r.count.val ss

/-- Structural invariant of `reasm.Reassembly`, preserved by every primitive method
including intermediate steps of `v4::fragment`, `v6::gather`, and `unit_mut`. -/
structure ReasmWf
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65536
  dataMaxAligned : r.data_max.val % 8 = 0
  countPos : 0 < r.count.val
  holdingBound : r.holding.val ≤ r.count.val
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8), ReasmSlices mem r ss bs

/-- `ReasmWf` except that slot `x` may have a `total` below its `reach` (`SlotWfExc`): the state of an IPv6
reassembly between `place` and `ends`. -/
structure ReasmWfExc
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : Nat) : Prop where
  laws : ReasmSliceLaws mem
  dataMaxBound : r.data_max.val ≤ 65536
  dataMaxAligned : r.data_max.val % 8 = 0
  countPos : 0 < r.count.val
  holdingBound : r.holding.val ≤ r.count.val
  memSlices : ∃ (ss : Slice reasm.Slot) (bs : Slice U8), ReasmSlicesExc mem r x ss bs

theorem ReasmSlices.toExc
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {ss : Slice reasm.Slot} {bs : Slice U8}
    (h : ReasmSlices mem r ss bs) (x : Nat) : ReasmSlicesExc mem r x ss bs :=
  { h with slot_wf := fun i hi => (h.slot_wf i hi).toExc x }

theorem ReasmWf.toExc
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} (h : ReasmWf mem r) (x : Nat) :
    ReasmWfExc mem r x := by
  obtain ⟨ss, bs, hsl⟩ := h.memSlices
  exact { h with memSlices := ⟨ss, bs, hsl.toExc x⟩ }

/-- A well-formed `ReasmWfExc` whose slot `x` has an acceptable `total` is a `ReasmWf`. -/
theorem ReasmWfExc.toWf
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {x : Nat} (h : ReasmWfExc mem r x)
    (hx : ∀ ss, mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
      ∀ (hl : x < ss.val.length), SlotTotalOk r.data_max.val (ss.val[x]'hl)) : ReasmWf mem r := by
  obtain ⟨ss, bs, hsl⟩ := h.memSlices
  refine { h with memSlices := ⟨ss, bs, { hsl with slot_wf := fun i hi => ?_ }⟩ }
  by_cases hix : i = x
  · subst hix
    exact (hsl.slot_wf i hi).toWf_of_total (hx ss hsl.slots_ref _)
  · exact (hsl.slot_wf i hi).toWf hix

/-- Full invariant relating a `reasm.Reassembly` `r` to the RFC host's active
reassembly table `qr : List (Host.Key × Host.Reassembly)` (allowing an optional
held slot `r.holding < r.count`, which is not active). Supports arbitrary
`r.count.val ≥ 0`, `r.data_max.val ≤ 65536`, `r.data_max.val % 8 = 0`. -/
structure ReasmInv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr → ∃ (i : Nat), ActiveSlotFor cfg r ss bs k q i)
  turnOrder : ∀ (ss : Slice reasm.Slot),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    TurnsOrdered r.count.val ss qr

/-- Transient held-slot invariant: slot `heldAt < r.count` is in `Phase.Held`
with `r.holding = heldAt` and key `heldKey`, while all active slots (`≠ heldAt`)
match `qr` (with `heldKey` removed from `qr`). -/
structure ReasmHeldInv
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (cfg : HostConfig)
    (r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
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
          SlotMatches cfg r.data_max.val bs i (ss.val[i]'hilen) (keyOf (ss.val[i]'hilen).key) q) ∧
    (∀ k q, (k, q) ∈ qr → ∃ (i : Nat), ActiveSlotFor cfg r ss bs k q i)
  turnOrder : ∀ (ss : Slice reasm.Slot),
    mem.coreconvertAsRefSelf_SlotsSliceSlotInst.as_ref r.slots = ok ss →
    TurnsOrdered r.count.val ss qr

theorem ReasmHeldInv.toReasmInv
    {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {cfg : HostConfig}
    {r : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {qr : List (FictionetSpec.Ip.Host.Key × FictionetSpec.Ip.Host.Reassembly)}
    {heldAt : Usize} {heldKey : FictionetSpec.Ip.Host.Key}
    (h : ReasmHeldInv mem cfg r qr heldAt heldKey) : ReasmInv mem cfg r qr :=
  { wf := h.wf
    pairwise := h.pairwise
    matchSlices := fun ss bs hss hbs =>
      let ⟨he, _, ha, hq⟩ := h.matchSlices ss bs hss hbs
      ⟨he, ha, hq⟩
    turnOrder := h.turnOrder }

end Engine

end IpLayerReassemble
