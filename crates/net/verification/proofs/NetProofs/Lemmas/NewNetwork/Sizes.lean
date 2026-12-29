import NetProofs.Lemmas.Calls.OwnedOn
import TcpLayer.Top.Limits

/-! # How many octets a network needs

The one place the bodies of `iface::borrowed::octets` and of `and` are opened. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open NetCalls
open SameVec (thenOk)
open fictionet_block.region (Borrowed)

set_option autoImplicit false

namespace NetAccept

variable {blocks : List (Usize × Type × Usize)}

/-- `sum` is what `blocks` need together, or none when that is more than any memory has. -/
private def Sums (blocks : List (Usize × Type × Usize)) : Option Usize → Prop
  | some sum => EnoughForAll blocks sum
  | none => ∀ total, EnoughForAll blocks total → Usize.max < total

private theorem enough_append {times places : Usize} {T : Type} : ∀ {blocks total},
    EnoughForAll (blocks ++ [(times, T, places)]) total ↔
      ∃ sum one, EnoughForAll blocks sum ∧ EnoughFor T Borrowed places one ∧ total = sum + times.val * one.val := by
  intro blocks
  induction blocks with
  | nil => simp [EnoughForAll]
  | cons block rest ih =>
    intro total
    simp only [List.cons_append, EnoughForAll, ih]
    constructor
    · rintro ⟨first, _, is, ⟨sum, one, all, last, rfl⟩, rfl⟩
      exact ⟨_, one, ⟨first, sum, is, all, rfl⟩, last, by ring⟩
    · rintro ⟨_, one, ⟨first, sum, is, all, rfl⟩, last, rfl⟩
      exact ⟨first, _, is, ⟨sum, one, all, last, rfl⟩, by ring⟩

/-- The number is what the blocks cost, so there is one. -/
private theorem cost_all : ∀ {blocks total}, EnoughForAll blocks total →
    ((blocks.map fun block => block.1.val • costOf block.2.1 Borrowed block.2.2).sum : ℕ∞) = total := by
  intro blocks
  induction blocks with
  | nil => rintro _ rfl; rfl
  | cons block rest ih =>
    rintro _ ⟨one, more, enough, all, rfl⟩
    simp only [List.map_cons, List.sum_cons, ih all, costOf_enough enough]
    simp

private theorem EnoughForAll.one {m n : Nat} (first : EnoughForAll blocks m) (second : EnoughForAll blocks n) : m = n :=
  Nat.cast_inj.mp ((cost_all first).symm.trans (cost_all second))

/-- `and` adds `times` blocks to the sum. -/
private theorem and_adds (T : Type) (times places : Usize) {sum : Option Usize} (sums : Sums blocks sum) :
    ∃ more, fictionet_net.iface.borrowed.and T Borrowed sum times places = ok more ∧
      Sums (blocks ++ [(times, T, places)]) more := by
  unfold fictionet_net.iface.borrowed.and
  cases sum with
  | none =>
    refine ⟨none, thenOk (a := fictionet_block.room.octets T Borrowed places) rfl rfl, fun total all => ?_⟩
    obtain ⟨before, _, first, _, rfl⟩ := enough_append.mp all
    have := sums before first
    omega
  | some sum =>
    cases is : fictionet_block.room.octets T Borrowed places with
    | none =>
      refine ⟨none, thenOk (congrArg ok is) rfl, fun total all => ?_⟩
      obtain ⟨_, _, _, enough, _⟩ := enough_append.mp all
      cases is.symm.trans (Library.ok_inj enough)
    | some one =>
      have product := Usize.checked_mul_bv_spec one times
      cases mul : one.checked_mul times with
      | none =>
        refine ⟨none, thenOk (congrArg ok is) (thenOk (congrArg ok mul) rfl), fun total all => ?_⟩
        obtain ⟨_, _, _, enough, rfl⟩ := enough_append.mp all
        cases is.symm.trans (Library.ok_inj enough)
        rw [mul, Nat.mul_comm] at product
        exact product.trans_le (Nat.le_add_left _ _)
      | some all =>
        refine ⟨_, thenOk (congrArg ok is) (thenOk (congrArg ok mul) rfl), ?_⟩
        rw [mul, Nat.mul_comm] at product
        have total := Usize.checked_add_bv_spec sum all
        cases add : sum.checked_add all with
        | none =>
          intro n needs
          obtain ⟨before, _, first, enough, rfl⟩ := enough_append.mp needs
          cases is.symm.trans (Library.ok_inj enough)
          rw [add, product.2.1] at total
          rwa [first.one sums]
        | some more =>
          rw [add, product.2.1] at total
          exact enough_append.mpr ⟨_, one, sums, congrArg ok is, total.2.1⟩

/-- A step of the sum, and the rest on what it gives. -/
private theorem and_then {T Out : Type} {sum : Option Usize} {times places : Usize} {f : Option Usize → Result Out}
    {good : Result Out → Prop} (sums : Sums blocks sum)
    (rest : ∀ sum, Sums (blocks ++ [(times, T, places)]) sum → good (f sum)) :
    good (do let sum ← fictionet_net.iface.borrowed.and T Borrowed sum times places; f sum) := by
  obtain ⟨more, run, sums⟩ := and_adds T times places sums
  rw [run, bind_ok]
  exact rest more sums

/-- The numbers `Needs` counts with are one of each. -/
private theorem one_number {a b : Usize} {n : Nat} (first : a.val = n) (second : b.val = n) : a = b :=
  UScalar.eq_of_val_eq (first.trans second.symm)

/-- **The number is what the blocks of the network need together.** -/
private theorem octets_sizes {limits : NetLimits} {need : fictionet_net.net.limits.Layout} (laid : Laid limits (.Ok need)) :
    ∃ sized, fictionet_net.iface.borrowed.octets Borrowed (sizesOf limits) need = ok sized ∧ Sizes limits sized := by
  obtain ⟨taken, fits, -, neighbours, notices, reassembly, messages, bytes⟩ := laid
  obtain ⟨flights, counted, count⟩ := TcpTop.flight_runs_for_val limits.tcp.send_bytes
  unfold fictionet_net.iface.borrowed.octets
  rw [messages]
  have sums : Sums [] (some 0#usize) := rfl
  iterate 11 (refine and_then (good := fun run => ∃ sized, run = ok sized ∧ Sizes limits sized) sums ?_; clear sums; intro _ sums)
  rw [counted, bind_ok]
  iterate 9 (refine and_then (good := fun run => ∃ sized, run = ok sized ∧ Sizes limits sized) sums ?_; clear sums; intro _ sums)
  simp only [List.nil_append, List.cons_append] at sums
  rename_i sum
  cases sum with
  | some octets => exact ⟨_, rfl, taken, fits, flights, _, _, _, _, count, neighbours, notices, reassembly, bytes, sums⟩
  | none =>
    refine ⟨_, rfl, taken, fun _ octets needs => ?_⟩
    obtain ⟨_, _, _, _, _, count', neighbours', notices', reassembly', bytes', all⟩ := needs
    obtain rfl := one_number count' count
    obtain rfl := one_number neighbours' neighbours
    obtain rfl := one_number notices' notices
    obtain rfl := one_number reassembly' reassembly
    obtain rfl := one_number bytes' bytes
    exact sums octets all

/-- And what `Limits::try_memory_bytes` answers. -/
theorem limits_sizes (limits : NetLimits) :
    ∃ sized, fictionet_net.net.limits.Limits.try_memory_bytes limits = ok sized ∧ Sizes limits sized := by
  obtain ⟨answer, laidRun, laid⟩ := limits_layout_answers limits
  unfold fictionet_net.net.limits.Limits.try_memory_bytes
  rw [laidRun, bind_ok]
  cases answer with
  | Ok need =>
    simp only [sizes_run, bind_ok]
    exact octets_sizes laid
  | Err why =>
    refine ⟨_, rfl, ?_⟩
    cases why with
    | InvalidConfig => exact laid
    | Overflow => exact ⟨laid.1, fun fits => absurd fits laid.2⟩

/-- `Limits::memory_bytes` gives the number `try_memory_bytes` does, or panics. -/
theorem memory_bytes_iff (limits : NetLimits) (octets : Usize) :
    fictionet_net.net.limits.Limits.memory_bytes limits = ok octets ↔
      fictionet_net.net.limits.Limits.try_memory_bytes limits = ok (.Ok octets) := by
  obtain ⟨sized, run, _⟩ := limits_sizes limits
  unfold fictionet_net.net.limits.Limits.memory_bytes
  rw [run, bind_ok]
  rcases sized with _ | (_ | _) <;> simp

/-- It is what making the network takes of the heap. -/
theorem Needs.cost {limits : NetLimits} {octets : Nat} {cost : ℕ∞} (needs : Needs limits octets)
    (is : NetworkCost Borrowed limits cost) : cost = octets := by
  obtain ⟨_, _, _, _, _, count, neighbours, notices, reassembly, bytes, all⟩ := needs
  obtain ⟨_, _, _, _, _, count', neighbours', notices', reassembly', bytes', rfl⟩ := is
  obtain rfl := one_number count count'
  obtain rfl := one_number neighbours neighbours'
  obtain rfl := one_number notices notices'
  obtain rfl := one_number reassembly reassembly'
  obtain rfl := one_number bytes bytes'
  have one : (1#usize : Usize).val = 1 := rfl
  rw [← cost_all all]
  simp only [linkCost, ipCost, memoryCost, tcpRowsCost, udpRowsCost, rowsCost, tcpRowCost, queueCost, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one, one_nsmul, nsmul_add]
  abel

end NetAccept
