import IpLayer.Lemmas.Arrive.Answers
import IpLayer.Top.Join.HostParts
import CallTime

/-! # What a call may do to a host: `HostMoves` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerTop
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

/-- What the program sets of a host or configures it with, and what the link reported of its IPv6
addresses and router. -/
abbrev hostSettings (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) :=
  (h.config, (h.v4, h.v4_len),
    (h.routes4, h.routes4_len), (h.routes6, h.routes6_len), (h.route_limits, h.address_limits),
    (h.groups4, h.groups4_len), (h.groups6, h.groups6_len), h.six, h.ident4)

/-- What a call at `now` that is no setting and no report of the link may do to a host: its settings stay, its clock goes on
to `now` at most, the last IPv6 route stays or is cleared, and no error counts in the limit on the rate of
IPv4 errors. -/
structure HostMoves (now : U64) (h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop where
  settings : hostSettings h' = hostSettings h
  clock : h.now.val ≤ h'.now.val
  late : h'.now.val ≤ max h.now.val now.val
  last6 : (h'.last6 = h.last6 ∧ h'.last6_until = h.last6_until) ∨
    (h'.last6 = (0#u128, 0#u128, none) ∧ h'.last6_until = core.num.U64.MAX)
  limit4 : h'.limit4 = h.limit4

namespace HostMoves
variable {now : U64} {a b c h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem same (settings : hostSettings h' = hostSettings h) (clock : h'.now = h.now)
    (last6 : h'.last6 = h.last6 ∧ h'.last6_until = h.last6_until)
    (limit4 : h'.limit4 = h.limit4 := by rfl) : HostMoves now h h' :=
  ⟨settings, by rw [clock], by rw [clock]; omega, .inl last6, limit4⟩

theorem refl (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : HostMoves now h h :=
  same rfl rfl ⟨rfl, rfl⟩

theorem trans (first : HostMoves now a b) (next : HostMoves now b c) : HostMoves now a c where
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

theorem at_time {t : U64} (moves : HostMoves t h h') (le : t.val ≤ max h.now.val now.val) :
    HostMoves now h h' :=
  { moves with late := by have := moves.late; omega }

theorem to_clock {t : U64} (from_ : h.now.val ≤ t.val) (le : t.val ≤ max h.now.val now.val) :
    HostMoves now h { h with now := t } :=
  ⟨rfl, from_, le, .inl ⟨rfl, rfl⟩, rfl⟩

theorem of_owed {x : Result (Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)}
    (frame : x = Std.bind x (fun r => ok (withOwedSameLimit4 h r))) (ran : x = ok h') :
    HostMoves now h h' := by
  rw [ran, Std.bind_ok, ok.injEq] at frame
  rw [frame]; exact same rfl rfl ⟨rfl, rfl⟩

end HostMoves

end IpLayerMoves
