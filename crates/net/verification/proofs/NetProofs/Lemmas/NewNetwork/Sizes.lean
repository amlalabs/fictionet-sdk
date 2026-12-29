import NetProofs.Lemmas.Calls.HeapMemory
import NetProofs.Lemmas.NewNetwork.Conditions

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

/-- **The number is what the blocks of the network need together.** -/
private theorem octets_sizes (cfg : sockets.layout.SocketConfig) :
    ∃ sized, fictionet_net.iface.borrowed.octets Borrowed cfg = ok sized ∧ Sizes cfg sized := by
  obtain ⟨answer, layout, meaning⟩ := StackTop.SocketLayout.socket_layout_spec cfg
  unfold fictionet_net.iface.borrowed.octets
  rw [layout, bind_ok]
  cases answer with
  | Err why =>
    refine ⟨_, rfl, ?_⟩
    cases why with
    | InvalidConfig => exact meaning
    | Overflow => exact ⟨meaning.1, fun fits => absurd ((fits_iff cfg).mpr fits) meaning.2⟩
  | Ok need =>
    obtain ⟨taken, fits, -⟩ := meaning
    obtain ⟨flights, counted, count⟩ := TcpTop.flight_runs_for_val cfg.tcp.send_bytes
    have sums : Sums [] (some 0#usize) := rfl
    iterate 5 (refine and_then (good := fun run => ∃ sized, run = ok sized ∧ Sizes cfg sized) sums ?_; clear sums; intro _ sums)
    rw [counted, bind_ok]
    iterate 9 (refine and_then (good := fun run => ∃ sized, run = ok sized ∧ Sizes cfg sized) sums ?_; clear sums; intro _ sums)
    rename_i sum
    cases sum with
    | some octets => exact ⟨_, rfl, taken, (fits_iff cfg).mp fits, flights, count, sums⟩
    | none =>
      refine ⟨_, rfl, taken, fun _ octets needs => ?_⟩
      obtain ⟨flights', count', all⟩ := needs
      obtain rfl : flights' = flights := UScalar.eq_of_val_eq (count'.trans count.symm)
      exact sums octets all

/-- And what `Limits::try_memory_bytes` answers. -/
theorem limits_sizes (limits : NetLimits) :
    ∃ sized, fictionet_net.iface.borrowed.octets Borrowed (sizesOf limits) = ok sized ∧
      fictionet_net.net.limits.Limits.try_memory_bytes limits = ok sized ∧ Sizes (sizesOf limits) sized := by
  obtain ⟨sized, run, sizes⟩ := octets_sizes (sizesOf limits)
  refine ⟨sized, run, ?_, sizes⟩
  unfold fictionet_net.net.limits.Limits.try_memory_bytes fictionet_net.net.limits.Limits.config
  exact thenOk (a := sizesOf limits) rfl run

/-- `Limits::memory_bytes` gives the number `try_memory_bytes` does, or panics. -/
theorem memory_bytes_iff (limits : NetLimits) (octets : Usize) :
    fictionet_net.net.limits.Limits.memory_bytes limits = ok octets ↔
      fictionet_net.net.limits.Limits.try_memory_bytes limits = ok (.Ok octets) := by
  obtain ⟨sized, _, run, _⟩ := limits_sizes limits
  unfold fictionet_net.net.limits.Limits.memory_bytes
  rw [run, bind_ok]
  rcases sized with _ | (_ | _) <;> simp

/-- It is what making the network takes of the heap. -/
theorem Needs.cost {cfg : sockets.layout.SocketConfig} {octets : Nat} (needs : Needs cfg octets) {flights : Usize}
    (count : flights.val = 2 * (cfg.tcp.send_bytes.val / 17 + 2)) : memoryCost Borrowed cfg flights = octets := by
  obtain ⟨flights', count', all⟩ := needs
  obtain rfl : flights' = flights := UScalar.eq_of_val_eq (count'.trans count.symm)
  have one : (1#usize : Usize).val = 1 := rfl
  rw [← cost_all all]
  simp only [memoryCost, tcpRowsCost, udpRowsCost, rowsCost, tcpRowCost, queueCost, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, one, one_nsmul, nsmul_add]
  abel

end NetAccept
