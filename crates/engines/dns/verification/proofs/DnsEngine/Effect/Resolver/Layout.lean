import FictionetEngineDns.Groups.builder_Builder_layout
import Library

/-! # Which limits of a resolver have a layout -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsResolver

variable {A : Type}

/-- None of the limits is zero, and a `usize` counts the places that they need together, for the
servers of all lookups, and for the queries of all lookups with the ports that none goes from. -/
def LimitsFit (b : builder.Builder A) : Prop :=
  0 < b.limits.lookups.val ∧ 0 < b.limits.servers.val ∧ 0 < b.limits.work.val ∧
  0 < b.limits.connections.val ∧
  b.limits.lookups.val * b.limits.servers.val ≤ Usize.max ∧
  b.limits.lookups.val * b.limits.work.val + b.excluded_ports.val.length ≤ Usize.max

/-- `n` has a place for each server and each query of every lookup, and there is a port from
1024 up for each query beside the excluded ones. -/
structure Sized (b : builder.Builder A) (n : builder.Layout) : Prop where
  lookups : n.lookups = b.limits.lookups
  servers : n.servers.val = b.limits.lookups.val * b.limits.servers.val
  attempts : n.attempts.val = b.limits.lookups.val * b.limits.work.val
  connections : n.connections = b.limits.connections
  roundTrips : n.round_trips = round_trips.ROUND_TRIPS
  addresses : n.addresses = b.addresses.len
  ports : n.ports = b.excluded_ports.len
  room : b.limits.lookups.val * b.limits.work.val + b.excluded_ports.val.length < 64512

/-- All that `layout` answers. -/
theorem layout_answers (b : builder.Builder A) :
    (¬ LimitsFit b ∧ b.layout = ok (.Err .Limits)) ∨
    (LimitsFit b ∧
      64512 ≤ b.limits.lookups.val * b.limits.work.val + b.excluded_ports.val.length ∧
      ∃ needed most, b.layout = ok (.Err (.TooFewPorts needed most))) ∨
    (LimitsFit b ∧ ∃ n, b.layout = ok (.Ok n) ∧ Sized b n) := by
  have servers := Usize.checked_mul_bv_spec b.limits.lookups b.limits.servers
  have attempts := Usize.checked_mul_bv_spec b.limits.lookups b.limits.work
  unfold builder.Builder.layout LimitsFit
  simp only [lift, bind_ok]
  split
  · exact .inl ⟨by simp_all; scalar_tac, rfl⟩
  next some_ =>
  cases h : Usize.checked_mul b.limits.lookups b.limits.servers with
  | none => rw [h] at servers; exact .inl ⟨by scalar_tac, rfl⟩
  | some s =>
  cases h' : Usize.checked_mul b.limits.lookups b.limits.work with
  | none => rw [h'] at attempts; exact .inl ⟨by scalar_tac, rfl⟩
  | some a =>
  rw [h] at servers
  rw [h'] at attempts
  have ports := Usize.checked_add_bv_spec a b.excluded_ports.len
  have length : b.excluded_ports.len.val = b.excluded_ports.val.length := by simp
  dsimp only
  cases h'' : Usize.checked_add a b.excluded_ports.len with
  | none => rw [h''] at ports; exact .inl ⟨by scalar_tac, rfl⟩
  | some p =>
  rw [h''] at ports
  have fits : LimitsFit b := by unfold LimitsFit; simp at some_; scalar_tac
  dsimp only
  split
  next few =>
    obtain ⟨most, less, -⟩ := Library.ok_of_spec (Usize.sub_spec (x := builder.HIGH_PORTS)
      (y := 1#usize) (by simp [builder.HIGH_PORTS]))
    exact .inr (.inl ⟨fits, by simp only [builder.HIGH_PORTS] at few; scalar_tac, p, most,
      by rw [less, bind_ok]⟩)
  next room =>
    exact .inr (.inr ⟨fits, _, rfl, rfl, by scalar_tac, by scalar_tac, rfl, rfl, rfl, rfl,
      by simp only [builder.HIGH_PORTS] at room; scalar_tac⟩)

end DnsResolver
