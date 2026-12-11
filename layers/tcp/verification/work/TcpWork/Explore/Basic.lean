import FictionetLayerTcp.Groups.assemble_Runs
import FictionetLayerTcp.Groups.flight_PacketRun
import CoreProofs.Lemmas.CountedBound

/-! # What a row step keeps of its tables' sizes, and the runs a walk reads

`Grows self out kE kS kF` says a step from the row `self` to the row `out`
grew its table of early runs by at most `kE` runs, its scoreboard by at most
`kS` and its flight table by at most `kF` groups. A call that reads a
table's size after a step changed the row bounds that size by the step's
`keeps` lemma (a `Grows` of the twin's run).

`Params NE NS NF L` and `Base self` mark the sizes and the row a walk
(`TcpWork.Explore.Tactic`) bounds against: the call's bound reads the
early runs, the scoreboard and the flight table through `NE`, `NS`, `NF`
and its segment through `L`. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

/-- The step from `self` to `out` grew the early runs by at most `kE`, the
scoreboard by at most `kS`, the flight table by at most `kF`. -/
def Grows {B E : Type _} (self out : conn.Conn B E) (kE kS kF : Nat) : Prop :=
  out.early.len.val ≤ self.early.len.val + kE ∧
    out.sacked.len.val ≤ self.sacked.len.val + kS ∧
    out.flight.len.val ≤ self.flight.len.val + kF

/-- A run table grew by at most `k` runs. -/
def RunsGrows {E : Type _} (self out : assemble.Runs E) (k : Nat) : Prop :=
  out.len.val ≤ self.len.val + k

/-- A flight table grew by at most `k` groups. -/
def FlightGrows {E : Type _} (self out : flight.Flight E) (k : Nat) : Prop :=
  out.len.val ≤ self.len.val + k

/-- The sizes a walk bounds against (a marker). -/
def Params (_NE _NS _NF _L : Nat) : Prop := True

/-- The row a walk relates the sizes of the rows it meets to (a marker). -/
def Base {B E : Type _} (_self : conn.Conn B E) : Prop := True

/-- The run table a walk relates the sizes of the tables it meets to (a
marker). -/
def BaseRuns {E : Type _} (_self : assemble.Runs E) : Prop := True

end fictionet_layer_tcp.Counted

namespace Counted

universe u v

unseal C
attribute [local implicit_reducible] C

theorem run_lift' {α : Type u} {m : Result α} {a : α} {c : Nat}
    (h : (Counted.lift m).run = ok (a, c)) : m = ok a ∧ c = 0 := by
  simp only [C.run, Counted.lift] at h
  obtain ⟨b, hb, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨hb, rfl⟩

theorem run_storage' {α : Type u} {m : Result α} {a : α} {c : Nat}
    (h : (Counted.storage m).run = ok (a, c)) : m = ok a ∧ c = 1 := by
  simp only [C.run, Counted.storage, Counted.costed] at h
  obtain ⟨b, hb, e⟩ := bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at e
  obtain ⟨rfl, rfl⟩ := e
  exact ⟨hb, rfl⟩

theorem run_tick' {a : PUnit.{u+1}} {c : Nat} (h : (Counted.tick.{u}).run = ok (a, c)) : c = 1 := by
  simp only [C.run, Counted.tick, ok.injEq, Prod.mk.injEq] at h
  omega

theorem run_copy' {T : Type u} {i : core.marker.Copy T} {s src r : Slice T} {c : Nat}
    (h : (Counted.copy_from_slice i s src).run = ok (r, c)) : c ≤ 1 + src.length :=
  (Bounded.copy_from_slice i s src).run_le h

theorem run_ite_inv {α : Type u} {p : Prop} [Decidable p] {a b : C α} {r : Result (α × Nat)}
    (h : (if p then a else b).run = r) : (p ∧ a.run = r) ∨ (¬p ∧ b.run = r) := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte] at h
    exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceIte] at h
    exact Or.inr ⟨hp, h⟩

theorem run_dite_inv {α : Type u} {p : Prop} [Decidable p] {a : p → C α} {b : ¬p → C α}
    {r : Result (α × Nat)} (h : (if hp : p then a hp else b hp).run = r) :
    (∃ hp : p, (a hp).run = r) ∨ (∃ hp : ¬p, (b hp).run = r) := by
  by_cases hp : p
  · simp only [hp, ↓reduceDIte] at h
    exact Or.inl ⟨hp, h⟩
  · simp only [hp, ↓reduceDIte] at h
    exact Or.inr ⟨hp, h⟩

theorem Bounded.of_run {α : Type u} {t : C α} {K : Nat}
    (h : ∀ r c, t.run = ok (r, c) → c ≤ K) : Bounded t K := by
  unfold Bounded
  exact h

end Counted
