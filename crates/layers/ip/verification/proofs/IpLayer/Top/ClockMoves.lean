import IpLayer.Effect.Host.RouteEnd

/-! # A call that leaves the routes and the wake, and brings the clock to its time at most: `ClockMoves` -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

abbrev hostRoutes (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) := (h.routes4, h.routes4_len, h.routes6, h.routes6_len)

/-- What a packet that stays inside may do, at `now`, to what the host waits for. -/
structure ClockMoves (now : U64) (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  routes : hostRoutes h' = hostRoutes h
  clock : h.now.val ≤ h'.now.val
  late : h'.now.val ≤ max h.now.val now.val
  want : h'.want_wake = h.want_wake

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {a b c : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

namespace ClockMoves

theorem same (routes : hostRoutes b = hostRoutes a) (clock : b.now = a.now) (want : b.want_wake = a.want_wake) :
    ClockMoves now a b :=
  ⟨routes, by rw [clock], by rw [clock]; exact Nat.le_max_left _ _, want⟩

theorem trans (first : ClockMoves now a b) (next : ClockMoves now b c) : ClockMoves now a c :=
  ⟨next.routes.trans first.routes, first.clock.trans next.clock,
    by have := first.late; have := next.late; omega, next.want.trans first.want⟩

theorem readable (moves : ClockMoves now a b) (read : IpEffect.RoutesReadable mem a) : IpEffect.RoutesReadable mem b := by
  obtain ⟨routes, -, -, -⟩ := moves
  cases a; cases b
  simp only [hostRoutes, Prod.mk.injEq] at routes
  obtain ⟨rfl, rfl, rfl, rfl⟩ := routes
  exact read

/-- A route that ends after a time still to come ends after it at the later clock too. -/
theorem lt_routeEnd (moves : ClockMoves now a b) {t : Nat} (before : t < IpEffect.routeEnd mem a) :
    t < IpEffect.routeEnd mem b := by
  obtain ⟨routes, clock, -, -⟩ := moves
  have later := IpEffect.lt_routeEnd_of_later clock before
  cases a; cases b
  simp only [hostRoutes, Prod.mk.injEq] at routes
  obtain ⟨rfl, rfl, rfl, rfl⟩ := routes
  exact later

end ClockMoves

end IpLayerMoves
