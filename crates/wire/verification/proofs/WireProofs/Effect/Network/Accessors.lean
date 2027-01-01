module

import Millis
public import WireProofs.Lemmas.Model
public import WireProofs.Effect.Lookup.Routing
import all FictionetWire.Groups.Counts_count
import all FictionetWire.Groups.Due_Insts_Fictionet_wireHeapBefore_before
import all FictionetWire.Groups.Network_impl_at
import all FictionetWire.Groups.Network_impl_delivered
import all FictionetWire.Groups.Network_impl_drops
import all FictionetWire.Groups.Network_impl_held
import all FictionetWire.Groups.Network_impl_links
import all FictionetWire.Groups.Network_impl_now
import all FictionetWire.Groups.Network_impl_taken
import all FictionetWire.Groups.Network_port_for
import all FictionetWire.Groups.Network_routes
import all FictionetWire.Groups.lookup_Routing_impl_routes
import all FictionetWire.Groups.first_due
import all FictionetWire.Groups.later

@[expose] public section

/-! # Effect lemmas for small network functions and accessors

Effect lemmas for `later`, `Network::at`, `Counts::count`, `Due::before`,
`first_due`, `Network::port_for`, and the methods of `Network` that read a
field (`links`, `routes`, `now`, `taken`, `delivered`, `drops`, `held`).
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core NetBasic NetSetup NetHeap NetRanked NetModel

namespace NetBasics

/-- `u128::from` on a `u64` is the zero-extending cast `as u128`. -/
theorem from_u64 (x : U64) : core.convert.num.FromU128U64.from x = UScalar.cast .U128 x := rfl

/-- `step` through `u128::from` on a `u64`: it is the cast `as u128`. -/
@[step]
theorem from_u64_spec (x : U64) :
    lift (core.convert.num.FromU128U64.from x) ⦃ r => r = UScalar.cast .U128 x ⦄ := by
  simp only [lift, spec_ok, from_u64]

/-- `later` is the later of a due time and the clock. -/
theorem later_spec (due : U128) (now : Time) :
    fictionet_wire.later due now ⦃ r => r.val = max due.val (tval now) ⦄ := by
  unfold fictionet_wire.later
  rw [Machines.as_micros_eq, bind_ok]
  step as ⟨now1, h1⟩
  have hc : now1.val = tval now := by
    rw [h1]; unfold tval; scalar_tac
  split
  · rename_i h
    simp only [spec_ok]
    have : due.val < now1.val := by scalar_tac
    omega
  · rename_i h
    simp only [spec_ok]
    have : ¬ due.val < now1.val := by scalar_tac
    omega

/-- `at` sets the port the machine works at and nothing else; handing the
machine back changes nothing. -/
theorem at_spec (m : Net) (port : Usize) :
    fictionet_wire.Network.impl.at mem m port ⦃ r =>
      r.1 = { m with «at» := port } ∧ ∀ n, r.2 n = n ⦄ := by
  unfold fictionet_wire.Network.impl.at
  simp

/-- `count` adds one to the reason's count. -/
theorem count_spec (c : fictionet_wire.Counts) (reason : fictionet_wire.Reason)
    (room : (countsOf c).total < U64.max) :
    fictionet_wire.Counts.count c reason ⦃ r =>
      countsOf r = (countsOf c).add (reasonOf reason) ⦄ := by
  unfold fictionet_wire.Counts.count
  simp only [countsOf, NetworkSpec.Counts.total] at room
  cases reason <;> simp only <;> step as ⟨i, hi⟩ <;>
    simp [countsOf, reasonOf, NetworkSpec.Counts.add, hi]

theorem due_pure : PureB (fictionet_wire.Due.Insts.Fictionet_wireHeapBefore Packet) dueLt := by
  intro a b
  simp only [fictionet_wire.Due.Insts.Fictionet_wireHeapBefore.before, dueLt,
    UScalar.lt_equiv]
  by_cases h1 : a.deadline.val < b.deadline.val
  · simp [h1]
  · by_cases h2 : b.deadline.val < a.deadline.val
    · have h3 : a.deadline.val ≠ b.deadline.val := by omega
      simp [h1, h2, h3]
    · have h3 : a.deadline.val = b.deadline.val := by omega
      simp [h3]

/-- `first_due` reads the due time of the first row of a link with rows. -/
theorem first_due_spec (rows : Rows) (h : 0 < rows.val.length) :
    fictionet_wire.first_due rows ⦃ r =>
      r = (get rows.val 0).map (·.deadline) ⦄ := by
  unfold fictionet_wire.first_due
  step as ⟨o, ho⟩
  rw [get_eq _ _ h, ← ho]
  cases o <;> simp

/-- `port_for` answers the spec's route over the routes the machine has. -/
theorem port_for_spec {m : Net} {c : NetworkSpec.Config} (h : CInv m c)
    (wanted : fictionet_core.addresses.Address) :
    fictionet_wire.Network.port_for mem m wanted ⦃ p =>
      p.map (·.val) = NetworkSpec.route c.routes (NetHeader.specAddress wanted) ⦄ := by
  rw [← h.stands.routes]
  exact NetLookupBuild.port_for_route h.routing wanted

theorem links_eq (m : Net) :
    fictionet_wire.Network.impl.links mem m = ok m.links := by
  unfold fictionet_wire.Network.impl.links
  rfl

theorem routes_eq (m : Net) :
    fictionet_wire.Network.routes mem m = ok m.routing.routes := by
  unfold fictionet_wire.Network.routes fictionet_wire.lookup.Routing.impl.routes
  rfl

theorem now_eq (m : Net) :
    fictionet_wire.Network.impl.now mem m = ok m.now := by
  unfold fictionet_wire.Network.impl.now
  rfl

theorem taken_eq (m : Net) :
    fictionet_wire.Network.impl.taken mem m = ok m.taken := by
  unfold fictionet_wire.Network.impl.taken
  rfl

theorem delivered_eq (m : Net) :
    fictionet_wire.Network.impl.delivered mem m = ok m.delivered := by
  unfold fictionet_wire.Network.impl.delivered
  rfl

theorem drops_eq (m : Net) :
    fictionet_wire.Network.impl.drops mem m = ok m.drops := by
  unfold fictionet_wire.Network.impl.drops
  rfl

theorem held_eq (m : Net) :
    fictionet_wire.Network.impl.held mem m = ok m.held := by
  unfold fictionet_wire.Network.impl.held
  rfl

end NetBasics
