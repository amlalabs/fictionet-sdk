import IpEngineSpec

/-! # A 576-octet datagram is received at the least storage budget

Spec-only. RFC 791 3.2 and RFC 1122 3.3.2: every host must be able to
receive a 576-octet datagram, whole or in fragments. `Config.Valid.budget`
asks for `datagramBudget = 2330` octets of state for it. These runs check
that floor through admission: under `budget2330` (`RfcExamples.config` with
`stateBudget := 2330`, a valid configuration, `budget2330_valid`) a run from
the start state takes

* a whole 576-octet TCP datagram (20 header octets, 556 data octets) as a
  delivery (`whole_run`); the state it ends in charges exactly 2330
  (`whole_storage`), so the floor is tight;
* the same data as two fragments, 552 then 4 data octets (`split_run`): the
  first is held for reassembly (`held_slot`), the second completes it, and
  the reassembled datagram is delivered (`split_delivered`: 2322 charged,
  the 572-octet first fragment kept as the invoking packet);
* the same data as 8 then 548 data octets (`split8_run`): the short zero
  fragment, a 28-octet invoking packet, 1234 charged (`split8_delivered`).

Every state of these runs is within the budget (each step is
`Admitted.accept`).

Whether the engine may drop instead (`Admitted.congested`) is not in
question here: each step below is an accepted transition. -/

namespace IpBudgetRuns

open IpSpec IpSpec.RfcExamples FictionetSpec.Ip

/-- `RfcExamples.config` at the least storage budget. -/
def budget2330 : Config := { config with stateBudget := 2330 }

theorem budget2330_valid : budget2330.Valid := by
  have v := config_valid
  exact { v with budget := by decide }

def remote : List UInt8 := [192, 0, 2, 1]
def me : List UInt8 := [198, 51, 100, 2]

/-- The 556 data octets. -/
def data : List UInt8 := List.replicate 556 7

/-- An IPv4 header for TCP from `remote` to `me`: Total Length `total`,
Identification 0x1234, More Fragments `more`, offset `offset` (8-octet units). -/
def header (total : Nat) (more : Bool) (offset : Nat) : List UInt8 :=
  withChecksum [0x45, 0, UInt8.ofNat (total / 256), UInt8.ofNat total, 0x12, 0x34,
    UInt8.ofNat ((if more then 32 else 0) + offset / 256), UInt8.ofNat offset, 64, 6, 0, 0,
    192, 0, 2, 1, 198, 51, 100, 2] 10

def whole : List UInt8 := header 576 false 0 ++ data
def first : List UInt8 := header 572 true 0 ++ data.take 552
def second : List UInt8 := header 24 false 69 ++ data.drop 552

/-! ## Whole -/

def wholeAfter : Machine :=
  start.deliver (delivery4 (stampHeader4 0 (some me) (header4 whole)) (payload4 whole)
    (datagram4 whole) (mayReport4 budget2330 (datagram4 whole) .unicast) (some me))

theorem specific (p : List UInt8) (dst : destination4 p = me) :
    SpecDest budget2330 false (destination4 p) (some me) := by
  rw [dst]
  unfold SpecDest
  simp only [Bool.false_eq_true, ↓reduceIte]
  split
  · rename_i group
    exact absurd group (by decide +kernel)
  · decide +kernel

theorem step_whole : Admitted budget2330 start (.packet4 whole .unicast) wholeAfter := by
  refine .accept (.packet4 _ wholeAfter _ _ _ ?_ (.done _ rfl rfl)) (by decide +kernel)
  apply Receive4.whole _ start wholeAfter
  · unfold WellFormed4 ChecksumVerifies; decide +kernel
  · unfold Addressed4; decide +kernel
  · unfold Clean4; decide +kernel
  · decide +kernel
  · exact Or.inl rfl
  · exact Dispatch4.upper _ (some me) (by decide +kernel) (by decide +kernel)
      (specific _ (by decide +kernel))

theorem whole_run : Admission.Steps (Admitted budget2330) start wholeAfter :=
  .step _ .refl step_whole

/-- The whole datagram's delivery uses the entire budget. -/
theorem whole_storage : wholeAfter.storage = datagramBudget ∧ datagramBudget = 2330 := by
  constructor <;> decide +kernel

/-! ## In two fragments -/

def g1 : Fragment := piece4 first
def g2 : Fragment := piece4 second
def key : Key := key4 first

def held : Machine :=
  start.put key (some (accumulate 0 (start.lookup key) g1 (zeroIf4 budget2330 first .unicast g1)))

theorem step_held : Admitted budget2330 start (.packet4 first .unicast) held := by
  refine .accept (.packet4 _ held _ _ _ ?_ (.done _ rfl rfl)) (by decide +kernel)
  have last : (accumulate start.now (start.lookup (key4 first)) (piece4 first)
      (zeroIf4 budget2330 first .unicast (piece4 first))).last = none := by decide +kernel
  apply Receive4.keep _ first _ (piece4 first)
  · unfold WellFormed4 ChecksumVerifies; decide +kernel
  · unfold Addressed4; decide +kernel
  · unfold Clean4; decide +kernel
  · decide +kernel
  · exact Or.inl rfl
  · decide +kernel
  · exact Or.inr (by decide +kernel)
  · intro r found
    have none_ : start.lookup (key4 first) = none := by decide +kernel
    rw [none_] at found
    cases found
  · rintro n z ⟨h, -⟩
    rw [last] at h
    cases h

/-- After the first fragment one reassembly is held, with its 552 octets. -/
theorem held_slot : held.slots.length = 1 ∧
    (held.slots.map (fun e => e.2.fragments)) = [[g1]] ∧ g1.bytes.length = 552 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- Two fragments, the second starting where the first ends, cover every
octet before the end. -/
theorem two_complete (f1 f2 : Fragment) (h1 : f1.start = 0) (h2 : f2.start = f1.bytes.length)
    (pos : Nat) (lt : pos < f2.finish) : ∃ f ∈ [f1, f2], f.start ≤ pos ∧ pos < f.finish := by
  by_cases low : pos < f1.bytes.length
  · exact ⟨f1, by simp, by omega, by simp [Fragment.finish, h1]; omega⟩
  · exact ⟨f2, by simp, by omega, lt⟩

/-- Their data, one after the other, is a reassembly of them. -/
theorem two_reassembles (f1 f2 : Fragment) (h1 : f1.start = 0)
    (h2 : f2.start = f1.bytes.length) :
    Reassembles [f1, f2] (f1.bytes.length + f2.bytes.length) (f1.bytes ++ f2.bytes) := by
  refine ⟨by simp, ?_⟩
  intro pos byte h
  by_cases low : pos < f1.bytes.length
  · refine ⟨f1, by simp, ?_⟩
    rw [List.getElem?_append_left low] at h
    simp [Fragment.byteAt, h1, h]
  · refine ⟨f2, by simp, ?_⟩
    rw [List.getElem?_append_right (by omega)] at h
    simp only [Fragment.byteAt, h2, show f1.bytes.length ≤ pos from by omega, ↓reduceIte]
    exact h

deriving instance DecidableEq for IpSpec.Zero

def zero : IpSpec.Zero := zero4of budget2330 first .unicast

def done : Reassembly :=
  accumulate held.now (held.lookup (key4 second)) g2 (zeroIf4 budget2330 second .unicast g2)

theorem done_fragments : done.fragments = [g1, g2] := by decide +kernel

def splitAfter : Machine :=
  (held.put (key4 second) none).deliver
    (delivery4 (stampHeader4 0 (some me) (reassembledEcn4 zero.header 556 0))
      (g1.bytes ++ g2.bytes) zero.invoking zero.reportable (some me))

theorem step_split : Admitted budget2330 held (.packet4 second .unicast) splitAfter := by
  refine .accept (.packet4 _ splitAfter _ _ _ ?_ (.done _ rfl rfl)) (by decide +kernel)
  have starts1 : g1.start = 0 := by decide +kernel
  have starts2 : g2.start = g1.bytes.length := by decide +kernel
  have sizes : g1.bytes.length + g2.bytes.length = 556 := by decide +kernel
  apply Receive4.finish _ splitAfter second _ (piece4 second) 556 zero
    (g1.bytes ++ g2.bytes) 0
  · unfold WellFormed4 ChecksumVerifies; decide +kernel
  · unfold Addressed4; decide +kernel
  · unfold Clean4; decide +kernel
  · decide +kernel
  · exact Or.inl rfl
  · decide +kernel
  · exact Or.inr (by decide +kernel)
  · intro r found
    obtain ⟨e0, mem0, -, rfl⟩ := lookup_mem found
    have slots : held.slots =
        [(key, accumulate 0 (start.lookup key) g1 (zeroIf4 budget2330 first .unicast g1))] := rfl
    rw [slots, List.mem_singleton] at mem0
    subst mem0
    refine ⟨fun n last => ?_, fun _ old mem => ?_⟩
    · have open_ : (accumulate 0 (start.lookup key) g1
          (zeroIf4 budget2330 first .unicast g1)).last = none := by decide +kernel
      rw [open_] at last
      cases last
    · have single : (accumulate 0 (start.lookup key) g1
          (zeroIf4 budget2330 first .unicast g1)).fragments = [g1] := by decide +kernel
      rw [single, List.mem_singleton] at mem
      subst mem
      decide +kernel
  · refine ⟨by decide +kernel, ⟨556, by decide +kernel, ?_⟩, by decide +kernel⟩
    intro pos lt
    have := two_complete g1 g2 starts1 starts2 pos (by
      have e : g2.finish = 556 := by decide +kernel
      omega)
    show ∃ f ∈ done.fragments, f.start ≤ pos ∧ pos < f.finish
    rw [done_fragments]
    exact this
  · decide +kernel
  · show Reassembles done.fragments 556 (g1.bytes ++ g2.bytes)
    rw [done_fragments, ← sizes]
    exact two_reassembles g1 g2 starts1 starts2
  · show ReassemblyEcn done.fragments 0
    rw [done_fragments]
    refine ⟨by decide, fun h => absurd h (by decide +kernel), ?_⟩
    intro code mem all
    have := all 0 (by decide +kernel)
    omega
  · exact Dispatch4.upper _ (some me) (by decide +kernel) (by decide +kernel)
      (specific _ (by decide +kernel))

theorem split_run : Admission.Steps (Admitted budget2330) start splitAfter :=
  .step _ (.step _ .refl step_held) step_split

/-- The two fragments are delivered as one datagram of 556 data octets, the
reassembly is released, and the state is within the budget. -/
theorem split_delivered : splitAfter.slots = [] ∧ splitAfter.delivered.length = 1 ∧
    (splitAfter.delivered.map (·.payload)) = [data] ∧
    zero.invoking = first ∧ splitAfter.storage = 2322 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-! ## The short zero fragment: 8 then 548 data octets -/

/-- The first fragment carries 8 data octets, so the invoking packet the
delivery keeps is 28 octets, not 572. -/
def first8 : List UInt8 := header 28 true 0 ++ data.take 8
def second548 : List UInt8 := header 568 false 1 ++ data.drop 8

def h1 : Fragment := piece4 first8
def h2 : Fragment := piece4 second548

def held8 : Machine :=
  start.put (key4 first8)
    (some (accumulate 0 (start.lookup (key4 first8)) h1 (zeroIf4 budget2330 first8 .unicast h1)))

theorem step_held8 : Admitted budget2330 start (.packet4 first8 .unicast) held8 := by
  refine .accept (.packet4 _ held8 _ _ _ ?_ (.done _ rfl rfl)) (by decide +kernel)
  have last : (accumulate start.now (start.lookup (key4 first8)) (piece4 first8)
      (zeroIf4 budget2330 first8 .unicast (piece4 first8))).last = none := by decide +kernel
  apply Receive4.keep _ first8 _ (piece4 first8)
  · unfold WellFormed4 ChecksumVerifies; decide +kernel
  · unfold Addressed4; decide +kernel
  · unfold Clean4; decide +kernel
  · decide +kernel
  · exact Or.inl rfl
  · decide +kernel
  · exact Or.inr (by decide +kernel)
  · intro r found
    have none_ : start.lookup (key4 first8) = none := by decide +kernel
    rw [none_] at found
    cases found
  · rintro n z ⟨h, -⟩
    rw [last] at h
    cases h

/-- After the 8-octet first fragment one reassembly is held, with its 8
octets. -/
theorem held8_slot : held8.slots.length = 1 ∧
    (held8.slots.map (fun e => e.2.fragments)) = [[h1]] ∧ h1.bytes.length = 8 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

def zero8 : IpSpec.Zero := zero4of budget2330 first8 .unicast

def done8 : Reassembly :=
  accumulate held8.now (held8.lookup (key4 second548)) h2
    (zeroIf4 budget2330 second548 .unicast h2)

theorem done8_fragments : done8.fragments = [h1, h2] := by decide +kernel

def splitAfter8 : Machine :=
  (held8.put (key4 second548) none).deliver
    (delivery4 (stampHeader4 0 (some me) (reassembledEcn4 zero8.header 556 0))
      (h1.bytes ++ h2.bytes) zero8.invoking zero8.reportable (some me))

theorem step_split8 : Admitted budget2330 held8 (.packet4 second548 .unicast) splitAfter8 := by
  refine .accept (.packet4 _ splitAfter8 _ _ _ ?_ (.done _ rfl rfl)) (by decide +kernel)
  have starts1 : h1.start = 0 := by decide +kernel
  have starts2 : h2.start = h1.bytes.length := by decide +kernel
  have sizes : h1.bytes.length + h2.bytes.length = 556 := by decide +kernel
  apply Receive4.finish _ splitAfter8 second548 _ (piece4 second548) 556 zero8
    (h1.bytes ++ h2.bytes) 0
  · unfold WellFormed4 ChecksumVerifies; decide +kernel
  · unfold Addressed4; decide +kernel
  · unfold Clean4; decide +kernel
  · decide +kernel
  · exact Or.inl rfl
  · decide +kernel
  · exact Or.inr (by decide +kernel)
  · intro r found
    obtain ⟨e0, mem0, -, rfl⟩ := lookup_mem found
    have slots : held8.slots =
        [(key4 first8, accumulate 0 (start.lookup (key4 first8)) h1
          (zeroIf4 budget2330 first8 .unicast h1))] := rfl
    rw [slots, List.mem_singleton] at mem0
    subst mem0
    refine ⟨fun n last => ?_, fun _ old mem => ?_⟩
    · have open_ : (accumulate 0 (start.lookup (key4 first8)) h1
          (zeroIf4 budget2330 first8 .unicast h1)).last = none := by decide +kernel
      rw [open_] at last
      cases last
    · have single : (accumulate 0 (start.lookup (key4 first8)) h1
          (zeroIf4 budget2330 first8 .unicast h1)).fragments = [h1] := by decide +kernel
      rw [single, List.mem_singleton] at mem
      subst mem
      decide +kernel
  · refine ⟨by decide +kernel, ⟨556, by decide +kernel, ?_⟩, by decide +kernel⟩
    intro pos lt
    have := two_complete h1 h2 starts1 starts2 pos (by
      have e : h2.finish = 556 := by decide +kernel
      omega)
    show ∃ f ∈ done8.fragments, f.start ≤ pos ∧ pos < f.finish
    rw [done8_fragments]
    exact this
  · decide +kernel
  · show Reassembles done8.fragments 556 (h1.bytes ++ h2.bytes)
    rw [done8_fragments, ← sizes]
    exact two_reassembles h1 h2 starts1 starts2
  · show ReassemblyEcn done8.fragments 0
    rw [done8_fragments]
    refine ⟨by decide, fun h => absurd h (by decide +kernel), ?_⟩
    intro code mem all
    have := all 0 (by decide +kernel)
    omega
  · exact Dispatch4.upper _ (some me) (by decide +kernel) (by decide +kernel)
      (specific _ (by decide +kernel))

theorem split8_run : Admission.Steps (Admitted budget2330) start splitAfter8 :=
  .step _ (.step _ .refl step_held8) step_split8

/-- The 8 + 548 fragmentation is delivered as the same 556 data octets, the
reassembly released, with the 28-octet first fragment as the invoking packet.
It charges 1088 octets less than 552 + 4 (two copies of 572 - 28). -/
theorem split8_delivered : splitAfter8.slots = [] ∧ splitAfter8.delivered.length = 1 ∧
    (splitAfter8.delivered.map (·.payload)) = [data] ∧
    zero8.invoking = first8 ∧ first8.length = 28 ∧ splitAfter8.storage = 1234 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel⟩

end IpBudgetRuns

#print axioms IpBudgetRuns.budget2330_valid
#print axioms IpBudgetRuns.whole_run
#print axioms IpBudgetRuns.whole_storage
#print axioms IpBudgetRuns.split_run
#print axioms IpBudgetRuns.held_slot
#print axioms IpBudgetRuns.split_delivered
#print axioms IpBudgetRuns.split8_run
#print axioms IpBudgetRuns.held8_slot
#print axioms IpBudgetRuns.split8_delivered
