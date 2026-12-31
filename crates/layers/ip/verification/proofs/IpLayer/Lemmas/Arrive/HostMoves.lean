import IpLayer.Lemmas.Arrive.Answers
import IpLayer.Lemmas.Host.RedirOf
import IpLayer.Top.Join.HostParts
import CallTime

/-! # What a call may do to a host: `HostMoves` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerHost IpLayerTop
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

theorem call_time_le {now t : U64} (ran : fictionet_core.layer.call_time now = ok t) :
    t.val ≤ now.val := by
  rw [Machines.call_time_eq] at ran
  cases Library.ok_inj ran
  unfold Machines.callNow
  split
  · exact Nat.le_refl _
  · scalar_tac

/-- What the program sets of a host or configures it with, what the link reported of its IPv6
addresses, its router and its default routes, the reports of its groups still due, the wake a sender asked for, and what
IPv6 paths take. -/
abbrev hostSettings (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (h.config, (h.v4, h.v4_len),
    (h.routes4, h.routes4_len, h.default4), (h.routes6, h.routes6_len, h.default6), (h.route_limits, h.address_limits),
    (h.groups4, h.groups4_len), (h.groups6, h.groups6_len, h.reports), h.six, (h.v6, h.v6_len), h.want_wake,
    (h.payload_max, h.has_pmtu6, h.pmtu6, h.path_mtu_entries))

/-- What a call at `now` that is no setting and no report of the link may do to a host: its settings stay, its clock goes on
to `now` at most, the last IPv6 route stays or is cleared, no error counts in the limit on the rate of
IPv4 errors, and the wake it asked for stays. The Redirect in force stays, and the router in whose place it stands, unless the
call `learns` one. -/
structure HostMoves (now : U64) (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (learns : Prop := False) : Prop where
  settings : hostSettings h' = hostSettings h
  clock : h.now.val ≤ h'.now.val
  late : h'.now.val ≤ max h.now.val now.val
  last6 : (h'.last6 = h.last6 ∧ h'.last6_until = h.last6_until) ∨
    (h'.last6 = (0#u128, 0#u128, none) ∧ h'.last6_until = core.num.U64.MAX)
  limit4 : h'.limit4 = h.limit4
  want : h'.want_wake = h.want_wake
  redirect : redirOf h' = redirOf h ∨ learns
  router : h'.redirect4_router = h.redirect4_router ∨ learns

namespace HostMoves
variable {now : U64} {a b c h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {learns first_ next_ : Prop}

theorem same (settings : hostSettings h' = hostSettings h) (clock : h'.now = h.now)
    (last6 : h'.last6 = h.last6 ∧ h'.last6_until = h.last6_until)
    (limit4 : h'.limit4 = h.limit4 := by rfl)
    (want : h'.want_wake = h.want_wake := by rfl)
    (redirect : redirOf h' = redirOf h := by rfl) (router : h'.redirect4_router = h.redirect4_router := by rfl) :
    HostMoves now h h' learns :=
  ⟨settings, by rw [clock], by rw [clock]; omega, .inl last6, limit4, want, .inl redirect, .inl router⟩

theorem refl (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : HostMoves now h h learns :=
  same rfl rfl ⟨rfl, rfl⟩

theorem learning (moves : HostMoves now h h') : HostMoves now h h' learns :=
  { moves with
    redirect := .inl (moves.redirect.resolve_right id)
    router := .inl (moves.router.resolve_right id) }

/-- Two steps in a row, with what they did to the Redirect. -/
private theorem chain (first : HostMoves now a b first_) (next : HostMoves now b c next_)
    (redirect : redirOf c = redirOf a ∨ learns) (router : c.redirect4_router = a.redirect4_router ∨ learns) :
    HostMoves now a c learns where
  settings := next.settings.trans first.settings
  clock := first.clock.trans next.clock
  late := by have := first.late; have := next.late; omega
  last6 := by
    rcases next.last6 with ⟨l, u⟩ | cleared
    · rcases first.last6 with ⟨l', u'⟩ | ⟨l', u'⟩
      · exact .inl ⟨l.trans l', u.trans u'⟩
      · exact .inr ⟨l.trans l', u.trans u'⟩
    · exact .inr cleared
  limit4 := next.limit4.trans first.limit4
  want := next.want.trans first.want
  redirect
  router

theorem keeps (moves : HostMoves now h h') : redirOf h' = redirOf h := moves.redirect.resolve_right id

/-- Only the last step may learn a Redirect. -/
theorem trans (first : HostMoves now a b) (next : HostMoves now b c learns) : HostMoves now a c learns :=
  first.chain next (next.redirect.imp_left (·.trans first.keeps))
    (next.router.imp_left (·.trans (first.router.resolve_right id)))

/-- Only the first step may learn a Redirect. -/
theorem then_ (first : HostMoves now a b learns) (next : HostMoves now b c) : HostMoves now a c learns :=
  first.chain next (first.redirect.imp_left next.keeps.trans)
    (first.router.imp_left (next.router.resolve_right id).trans)

theorem at_time {t : U64} (moves : HostMoves t h h' learns) (le : t.val ≤ max h.now.val now.val) :
    HostMoves now h h' learns :=
  { moves with late := by have := moves.late; omega }

theorem to_clock {t : U64} (from_ : h.now.val ≤ t.val) (le : t.val ≤ max h.now.val now.val) :
    HostMoves now h { h with now := t } learns :=
  ⟨rfl, from_, le, .inl ⟨rfl, rfl⟩, rfl, rfl, .inl rfl, .inl rfl⟩

theorem of_owed {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : x = Std.bind x (fun r => ok (withOwedSameLimit4 h r))) (ran : x = ok h') :
    HostMoves now h h' learns := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  rw [frame]; exact same rfl rfl ⟨rfl, rfl⟩

end HostMoves

end IpLayerMoves
