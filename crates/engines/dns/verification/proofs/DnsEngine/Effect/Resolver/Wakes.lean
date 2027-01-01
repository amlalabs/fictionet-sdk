import DnsEngine.Record.Resolver.Held
import Millis

/-! # What `now` and `wake` answer -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

variable {M L S T C R D P : Type} {mem : resolver.Memory M L S T C R D P}
  {r : resolver.Resolver M L S T C R D P} {t : Tables}

/-- `now` counts whole milliseconds from the first reading of the clock. -/
theorem now_ok {now : fictionet_core.Time} (run : resolver.Resolver.impl.now mem r = ok now)
    (fits : r.opened.val + r.now.val ≤ U64.max / 1000) :
    now.micros.val = (r.opened.val + r.now.val) * 1000 := by
  obtain ⟨ms, sum, run⟩ := bind_ok_inv run
  obtain ⟨_, reads, value⟩ := Machines.from_millis_spec ms
  cases ok_inj (run.symm.trans reads)
  rw [value, add_val sum]
  omega

/-- The time `n` is before `until_`, where `none` is never. -/
private def Under (n : Nat) (until_ : Option U64) : Prop :=
  ∀ time, until_ = some time → n < time.val

private theorem earlier_ok {wake found : Option U64} {at_ : U64}
    (run : resolver.earlier wake at_ = ok found) (n : Nat) :
    Under n found ↔ Under n wake ∧ n < at_.val := by
  unfold resolver.earlier at run
  cases wake <;> simp only at run <;> try split at run
  all_goals
    cases ok_inj run
    simp_all [Under, UScalar.le_equiv]
  all_goals omega

/-- Until `n` a program need not look after the lookup: that is before its deadline, and before the
next time it acts, if that is to come. A lookup that is due needs a draw at once. -/
def Held.Naps (now : U64) (draw : Option Draw) (n : Nat) (row : lookup.LookupRow) : Prop :=
  row.state = .Live → n < row.deadline.val ∧ (now.val < row.next.val → n < row.next.val) ∧
    (row.next.val ≤ now.val → draw = none → n < now.val)

private theorem rows_ok {now : U64} {draw : Option Draw} {rows : Slice lookup.LookupRow}
    {found : Option U64} (n : Nat) (wake : Option U64) (i : Usize)
    (run : resolver.Resolver.wake_loop0 now draw wake rows i = ok found) :
    Under n found ↔ Under n wake ∧ ∀ row ∈ rows.val.drop i.val, Held.Naps now draw n row := by
  rw [resolver.Resolver.wake_loop0.eq_def] at run
  by_cases below : i.val < rows.val.length
  · simp only [show i < Slice.len rows by simpa using below, ↓reduceIte, bind_ok,
      index_eq rows i below] at run
    rw [List.drop_eq_getElem_cons below, List.forall_mem_cons]
    generalize rows.val[i.val] = row at run ⊢
    obtain ⟨live, lives, run⟩ := bind_ok_inv run
    obtain ⟨wake', wakes, run⟩ := bind_ok_inv run
    obtain ⟨next, step, run⟩ := bind_ok_inv run
    have step : next.val = i.val + 1 := by simpa using add_val step
    rw [rows_ok n wake' next run, step, ← and_assoc]
    refine and_congr_left fun _ => ?_
    cases state : row.state with
    | Free | Ended =>
      rw [state] at lives
      cases ok_inj lives
      cases ok_inj wakes
      simp [Held.Naps, state]
    | Live =>
      rw [state] at lives
      cases ok_inj lives
      obtain ⟨first, one, wakes⟩ := bind_ok_inv wakes
      have one := earlier_ok one n
      split at wakes <;> rename_i late
      · rw [earlier_ok wakes n, one]
        simp_all [Under, Held.Naps, UScalar.lt_equiv]
      · split at wakes <;> rename_i none_
        · rw [earlier_ok wakes n, one]
          simp_all [Under, Held.Naps, UScalar.lt_equiv]
        · cases ok_inj wakes
          rw [one]
          simp_all [Under, Held.Naps, UScalar.lt_equiv]
  · simp only [show ¬ i < Slice.len rows by simpa using below, ↓reduceIte] at run
    cases ok_inj run
    simp [List.drop_eq_nil_of_le (Nat.not_lt.1 below)]
termination_by rows.val.length - i.val
decreasing_by omega

private theorem links_ok {links : Slice connections.ConnectionRow}
    {found : Option U64} (n : Nat) (wake : Option U64) (i : Usize)
    (run : resolver.Resolver.wake_loop1 wake links i = ok found) :
    Under n found ↔ Under n wake ∧ ∀ conn ∈ links.val.drop i.val, ∀ deadline,
      conn.link = .Opening deadline → n < deadline.val := by
  rw [resolver.Resolver.wake_loop1.eq_def] at run
  by_cases below : i.val < links.val.length
  · simp only [show i < Slice.len links by simpa using below, ↓reduceIte, bind_ok,
      index_eq links i below] at run
    rw [List.drop_eq_getElem_cons below, List.forall_mem_cons]
    generalize links.val[i.val] = conn at run ⊢
    obtain ⟨wake', wakes, run⟩ := bind_ok_inv run
    obtain ⟨next, step, run⟩ := bind_ok_inv run
    have step : next.val = i.val + 1 := by simpa using add_val step
    rw [links_ok n wake' next run, step, ← and_assoc]
    refine and_congr_left fun _ => ?_
    cases link : conn.link <;> simp only [link] at wakes
    case Opening => rw [earlier_ok wakes n]; simp [Under]
    all_goals cases ok_inj wakes; simp
  · simp only [show ¬ i < Slice.len links by simpa using below, ↓reduceIte] at run
    cases ok_inj run
    simp [List.drop_eq_nil_of_le (Nat.not_lt.1 below)]
termination_by links.val.length - i.val
decreasing_by omega

/-- `wake` answers a time after `n` just when each lookup and each connection that is being opened
can be left alone until `n`. -/
theorem wake_ok (tables : TablesOf mem r t) {until_ : Option fictionet_core.Time}
    (run : resolver.Resolver.wake mem r = ok until_) {n : Nat}
    (fits : r.opened.val + n ≤ U64.max / 1000) :
    (∀ time, until_ = some time → (r.opened.val + n) * 1000 < time.micros.val) ↔
      (∀ slot x, t.held r.settings slot = some x → Held.Naps r.now r.draw n x.row) ∧
        ∀ conn ∈ t.connections.val, ∀ deadline, conn.link = .Opening deadline →
          n < deadline.val := by
  simp only [resolver.Resolver.wake, tables.lookups, tables.connections, bind_ok] at run
  obtain ⟨first, rows, run⟩ := bind_ok_inv run
  obtain ⟨second, links, run⟩ := bind_ok_inv run
  have rows := rows_ok n none 0#usize rows
  have links := links_ok n first 0#usize links
  have all : (∀ slot x, t.held r.settings slot = some x → Held.Naps r.now r.draw n x.row) ↔
      ∀ row ∈ t.lookups.val, Held.Naps r.now r.draw n row := by
    constructor
    · intro each row mem
      obtain ⟨k, below, rfl⟩ := List.getElem_of_mem mem
      obtain ⟨slot, rfl⟩ := usize_of_le (n := k) (m := Slice.len t.lookups) (by simpa using below.le)
      exact each slot _ (by rw [Tables.held, List.getElem?_eq_getElem below]; rfl)
    · rintro each slot x at_
      obtain ⟨row, there, rfl⟩ := Option.map_eq_some_iff.1 at_
      exact each row (List.mem_of_getElem? there)
  rw [all]
  simp only [List.drop_zero, UScalar.ofNatCore_val_eq] at rows links
  rw [show (∀ row ∈ t.lookups.val, Held.Naps r.now r.draw n row) ↔ Under n first by
    rw [rows]; simp [Under], ← links]
  cases second with
  | none => cases ok_inj run; simp [Under]
  | some at_ =>
    obtain ⟨time, reads, value⟩ :=
      Machines.from_millis_spec (core.num.U64.saturating_add r.opened at_)
    simp only [lift, bind_ok, reads] at run
    cases ok_inj run
    rw [Library.u64_saturating_add_val] at value
    simp only [Under, Option.some.injEq, forall_eq', value, U64.max_eq] at fits ⊢
    omega

end DnsResolver
