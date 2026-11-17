import Opened
import ModbusEngineSpec

/-! # Admission as the spec's `Transition.opened`

TCP management notifies the engine of an accepted open with a `u64`
handle; the spec's `Input.opened` carries it as a natural number. Every
`u64` handle is usable once, `u64::MAX` included: the helper keeps the
newest admitted handle, not its successor, so the last handle needs no
unrepresentable `u64::MAX + 1`. The theorems below state the exact
acceptance condition of `Connections.opened` and its correspondence with
`Transition.opened` [TCP 4.2.1.1-2]:

* `opened_exact`: the helper accepts exactly when the handle is fresh
  (`nextConnection ≤ id`) and the provider's row is free (`ConnectionRoom`),
  and an accepted open represents the spec's post-state;
* `opened_simulates`: every enabled `Transition.opened` for a `u64` handle
  is an accepted call with the same post-state;
* `last_handle_accepted`: the witness of the old disagreement, handle
  `u64::MAX` in an empty table, is now accepted, as the spec allows.

The port policy (`ports` in `Transition.opened`) is TCP management's; the
helper does not check it, so the spec's premise is the caller's duty. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_modbus

namespace ModbusOpenedRefines

open ModbusInitial ModbusOpened

def roleOf : Role → Spec.Role
  | .Client => .client
  | .Server => .server

/-- The spec's port fields of a Rust record. -/
def localPort (x : Connection) : Fin 65536 := ⟨x.local_port.val, by scalar_tac⟩

def remotePort (x : Connection) : Fin 65536 := ⟨x.remote_port.val, by scalar_tac⟩

/-- A Rust record as the spec's live connection. -/
def toSpec (x : Connection) : Spec.Connection :=
  ⟨x.id.val, x.remote.val, localPort x, remotePort x, roleOf x.role, true⟩

/-- The notification of an accepted open, as the spec's input. -/
def input (x : Connection) : Spec.Input :=
  .opened x.id.val x.remote.val (localPort x) (remotePort x) (roleOf x.role)

/-- The records held in the rows, in row order. -/
def live {C : Usize} (rt : Connections C) : List (U64 × Connection) :=
  rt.rows.rows.val.filterMap id

/-- The Rust table represents the spec's connection component: the same
fresh-handle summary and, in some order, the same live connections. -/
def Represents {C : Usize} (rt : Connections C) (s : Spec.State) : Prop :=
  admittedNext rt = s.nextConnection ∧
    ((live rt).map (fun e => toSpec e.2)).Perm s.connections

/-- The spec's state after `Transition.opened` for `x`. -/
def after (s : Spec.State) (x : Connection) : Spec.State :=
  { s with
    nextConnection := x.id.val + 1
    connections := s.connections ++ [toSpec x] }

theorem filterMap_set_vacant {α : Type} :
    ∀ (l : List (Option α)) (j : Nat), l[j]? = some none → ∀ e : α,
    ((l.set j (some e)).filterMap id).Perm (l.filterMap id ++ [e])
  | [], j, h, _ => by simp at h
  | x :: l, 0, h, e => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h
    subst h
    have h1 : (((none : Option α) :: l).set 0 (some e)).filterMap id = e :: l.filterMap id := rfl
    have h2 : ((none : Option α) :: l).filterMap id = l.filterMap id := rfl
    rw [h1, h2]
    exact (List.perm_append_singleton _ _).symm
  | x :: l, j + 1, h, e => by
    simp only [List.getElem?_cons_succ] at h
    have ih := filterMap_set_vacant l j h e
    cases x with
    | none =>
      have h1 : (((none : Option α) :: l).set (j + 1) (some e)).filterMap id =
          (l.set j (some e)).filterMap id := rfl
      have h2 : ((none : Option α) :: l).filterMap id = l.filterMap id := rfl
      rw [h1, h2]
      exact ih
    | some a =>
      have h1 : ((some a :: l).set (j + 1) (some e)).filterMap id =
          a :: (l.set j (some e)).filterMap id := rfl
      have h2 : (some a :: l).filterMap id = a :: l.filterMap id := rfl
      rw [h1, h2, List.cons_append]
      exact ih.cons a

theorem vacant_iff {α : Type} :
    ∀ l : List (Option α), (l.findIdx? Option.isNone).isSome ↔ (l.filterMap id).length < l.length
  | [] => by simp
  | none :: l => by
    have h1 : ((none : Option α) :: l).filterMap id = l.filterMap id := rfl
    rw [h1]
    simp only [List.findIdx?_cons, Option.isNone_none, ↓reduceIte, Option.isSome_some,
      List.length_cons, true_iff]
    have := List.length_filterMap_le id l
    omega
  | some a :: l => by
    have ih := vacant_iff l
    have h1 : (some a :: l).filterMap id = a :: l.filterMap id := rfl
    rw [h1]
    simp only [List.findIdx?_cons, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
      Option.isSome_map, List.length_cons]
    rw [ih]
    omega

/-- The exact acceptance condition, and the represented post-state. -/
theorem opened_exact {C : Usize} (c : Spec.Config) (rt : Connections C) (s : Spec.State)
    (hr : Represents rt s) (hC : C.val = c.transport.connectionLimit) (x : Connection) :
    ∃ accepted next, Connections.opened rt x = ok (accepted, next) ∧
      (accepted = true ↔ s.nextConnection ≤ x.id.val ∧ Spec.ConnectionRoom c s) ∧
      (accepted = false → next = rt) ∧
      (accepted = true → Represents next (after s x)) := by
  obtain ⟨accepted, next, hcall, hiff, hno, hyes⟩ := opened_spec rt x
  have hlen : s.connections.length = (live rt).length := by
    rw [← hr.2.length_eq, List.length_map]
  have room : (rt.rows.rows.val.findIdx? Option.isNone).isSome ↔ Spec.ConnectionRoom c s := by
    rw [vacant_iff, Spec.ConnectionRoom, hlen, TableProofs.rows_length, hC]
    rfl
  refine ⟨accepted, next, hcall, ?_, hno, ?_⟩
  · rw [hiff, hr.1, room]
  · intro ha
    obtain ⟨_, hnext, j, hj, hrows⟩ := hyes ha
    refine ⟨by rw [hnext]; rfl, ?_⟩
    have hvac : rt.rows.rows.val[j]? = some none := by
      obtain ⟨hl, hnone, _⟩ := List.findIdx?_eq_some_iff_getElem.mp hj
      rw [List.getElem?_eq_getElem hl]
      cases h : rt.rows.rows.val[j] <;> simp_all
    have hp := filterMap_set_vacant _ j hvac (x.id, x)
    unfold live
    rw [hrows]
    refine (hp.map _).trans ?_
    simp only [List.map_append, List.map_cons, List.map_nil, after]
    exact hr.2.append_right _

/-- Every enabled spec open of a `u64` handle is an accepted call that
represents the spec's post-state. -/
theorem opened_simulates {C : Usize} (c : Spec.Config) (rt : Connections C) (s : Spec.State)
    (hr : Represents rt s) (hC : C.val = c.transport.connectionLimit) (x : Connection)
    {o : Spec.Observation} {t : Spec.State} (step : Spec.Transition c s (input x) o t) :
    ∃ next, Connections.opened rt x = ok (true, next) ∧ Represents next t := by
  cases step with
  | opened _ _ _ _ _ fresh _ reserved =>
    obtain ⟨accepted, next, hcall, hiff, _, hyes⟩ := opened_exact c rt s hr hC x
    have ha : accepted = true := hiff.mpr ⟨fresh, reserved⟩
    subst ha
    exact ⟨next, hcall, hyes rfl⟩

/-- An accepted call meets the spec rule's freshness and row premises. -/
theorem opened_admissible {C : Usize} (c : Spec.Config) (rt next : Connections C)
    (s : Spec.State) (hr : Represents rt s) (hC : C.val = c.transport.connectionLimit)
    (x : Connection) (hcall : Connections.opened rt x = ok (true, next)) :
    s.nextConnection ≤ x.id.val ∧ Spec.ConnectionRoom c s := by
  obtain ⟨accepted, next', hcall', hiff, _, _⟩ := opened_exact c rt s hr hC x
  rw [hcall] at hcall'
  simp only [ok.injEq, Prod.mk.injEq] at hcall'
  exact hiff.mp hcall'.1.symm

/-- The review's witness: in an empty table with a free row, the last
handle is accepted, as `Transition.opened` allows. -/
theorem last_handle_accepted {C : Usize} (rt : Connections C) (hempty : Empty rt)
    (hpos : 0 < C.val) (x : Connection) (hlast : x.id = core.num.U64.MAX) :
    ∃ next, Connections.opened rt x = ok (true, next) ∧ next.newest = some core.num.U64.MAX := by
  obtain ⟨accepted, next, hcall, hiff, _, hyes⟩ := opened_spec rt x
  have hfresh : admittedNext rt ≤ x.id.val := by
    simp [admittedNext, hempty.1]
  have hvac : (rt.rows.rows.val.findIdx? Option.isNone).isSome := by
    rw [hempty.2]
    cases hc : C.val with
    | zero => omega
    | succ n => simp [List.replicate_succ]
  have ha : accepted = true := hiff.mpr ⟨hfresh, hvac⟩
  subst ha
  exact ⟨next, hcall, (hyes rfl).1.trans (by rw [hlast])⟩

#print axioms opened_exact
#print axioms opened_simulates
#print axioms opened_admissible
#print axioms last_handle_accepted

end ModbusOpenedRefines
