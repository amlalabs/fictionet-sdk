import FictionetRouter.Groups.table_Table_advance
import FictionetRouter.Groups.table_Table_now_ms
import CoreProofs.Clock
import StackProofs.Effect.Time.TotalMicros

/-! # Effect of `Table::advance` and `Table::now_ms`

This is the only file that unfolds `table.Table.advance` and
`table.Table.now_ms`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Table

/-- `Table::advance` advances `self.now` monotonically to `max self.now now`,
leaves every other field unchanged, and reports whether `self.expiry` is
strictly earlier than the new clock. -/
theorem advance_spec {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (now : fictionet_stack.time.Instant) :
    let nextNow := if now.micros > t.now.micros then now else t.now
    table.Table.advance portRoom routeRoom t now =
      ok (decide (t.expiry < nextNow.micros), { t with now := nextNow }) := by
  unfold table.Table.advance
  simp only [StackTime.total_micros_eq, bind_ok]
  by_cases h : now.micros > t.now.micros <;> simp [h]

/-- `Table::now_ms` always returns `self.now.micros` converted to non-negative
whole milliseconds. -/
theorem now_ms_spec {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) :
    ∃ ms : U64, table.Table.now_ms portRoom routeRoom t = ok ms ∧
      ms.val = t.now.micros.val.toNat / 1000 := by
  obtain ⟨ms, hms, hval⟩ := CoreClock.micros_to_ms_spec t.now.micros
  refine ⟨ms, ?_, hval⟩
  unfold table.Table.now_ms
  rw [StackTime.total_micros_eq, bind_ok, hms]

/-- `Table::advance` leaves `ports` and `routes` unchanged and never moves the
millisecond clock backwards, guaranteeing `after.now` is at least both `now`
and `t.now` in whole milliseconds. -/
theorem advance_frame {Ports Routes D : Type}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (t : table.Table Ports Routes) (now : fictionet_stack.time.Instant)
    {expired : Bool} {t' : table.Table Ports Routes}
    (h : table.Table.advance portRoom routeRoom t now = ok (expired, t')) :
    t'.ports = t.ports ∧ t'.routes = t.routes ∧
    t'.expiry = t.expiry ∧ t'.has_net = t.has_net ∧ t'.waiting = t.waiting ∧
    t'.limit = t.limit ∧ t'.identification = t.identification ∧
    now.micros.val.toNat / 1000 ≤ t'.now.micros.val.toNat / 1000 ∧
    t.now.micros.val.toNat / 1000 ≤ t'.now.micros.val.toNat / 1000 := by
  have hs := advance_spec portRoom routeRoom t now
  rw [hs] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨_, rfl⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · by_cases hgt : now.micros > t.now.micros
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _
    · simp only [hgt, ↓reduceIte]
      have hle : now.micros.val ≤ t.now.micros.val := by scalar_tac
      omega
  · by_cases hgt : now.micros > t.now.micros
    · simp only [hgt, ↓reduceIte]
      have hle : t.now.micros.val ≤ now.micros.val := by scalar_tac
      omega
    · simp only [hgt, ↓reduceIte]; exact Nat.le_refl _

end RouterProofs.Table
