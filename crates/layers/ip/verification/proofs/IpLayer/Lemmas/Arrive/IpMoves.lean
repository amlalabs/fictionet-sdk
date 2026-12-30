import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Lemmas.Arrive.SlotsMove

/-! # What a call may do to IP: `IpMoves` -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire
set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64} {learns opens4 : Prop}

/-- A fragment is not handed up at once: IP answers nothing, or that it holds the datagram of `version` it completed. -/
def FragmentAnswer (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (version : reasm.Version) {A T : Type}
    (out : fictionet_core.layer.Arrival A T × Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  out.1 = .Done ∨ out.1 = .Held ∧ SlotOf mem out.2.reasm.slots out.2.reasm.holding.val version

/-- The deferral and its retry are kept, or both are cleared. -/
def DeferralKept (ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop :=
  (ip'.deferred_at = ip.deferred_at ∧ ip'.retry = ip.retry) ∨
    (ip'.deferred_at = core.num.U64.MAX ∧ ip'.retry = none)

theorem DeferralKept.trans {a b c : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    (first : DeferralKept a b) (next : DeferralKept b c) : DeferralKept a c := by
  unfold DeferralKept at *
  grind

/-- What a call at `now` that is no setting and no report of the link may do to IP: `HostMoves`, every reassembly slot in
use times what it did or was opened in this call, one for IPv4 only if `opens4`, and the deferral is kept or cleared. -/
structure IpMoves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (learns : Prop := False) (opens4 : Prop := False) : Prop where
  host : HostMoves now ip.host ip'.host learns
  slots : SlotsMove mem ip.host.config.reassembly_timeout_ms ip.host.now ip'.host.now
    ip.reasm.slots ip'.reasm.slots opens4
  deferral : DeferralKept ip ip'

theorem HostMoves.imp {h h' : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {brings : Prop}
    (moves : HostMoves now h h' learns) (gives : learns → brings) : HostMoves now h h' brings :=
  { moves with redirect := moves.redirect.imp_right gives, router := moves.router.imp_right gives }

namespace IpMoves
variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {now : U64}
  {a b c : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem of_host (host : HostMoves now a.host b.host learns) (slots : b.reasm.slots = a.reasm.slots)
    (deferral : DeferralKept a b := by exact .inl ⟨rfl, rfl⟩) :
    IpMoves mem now a b learns opens4 := ⟨host, slots ▸ (SlotsKept.refl _).move _ _ _, deferral⟩

theorem of_kept (host : HostMoves now a.host b.host learns)
    (slots : SlotsKept mem a.reasm.slots b.reasm.slots)
    (deferral : DeferralKept a b := by exact .inl ⟨rfl, rfl⟩) :
    IpMoves mem now a b learns opens4 := ⟨host, slots.move _ _ _, deferral⟩

theorem refl (a : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : IpMoves mem now a a learns opens4 := of_host (.refl _) rfl

private theorem chain {first_ next_ : Prop} (first : IpMoves mem now a b first_ opens4) (next : IpMoves mem now b c next_ opens4)
    (host : HostMoves now a.host c.host learns) : IpMoves mem now a c learns opens4 := by
  refine ⟨host, ?_, first.deferral.trans next.deferral⟩
  have same : b.host.config.reassembly_timeout_ms = a.host.config.reassembly_timeout_ms :=
    congrArg (·.1.reassembly_timeout_ms) first.host.settings
  exact first.slots.trans (same ▸ next.slots) first.host.clock next.host.clock

theorem trans (first : IpMoves mem now a b False opens4) (next : IpMoves mem now b c learns opens4) :
    IpMoves mem now a c learns opens4 := first.chain next (first.host.trans next.host)

theorem then_ (first : IpMoves mem now a b learns opens4) (next : IpMoves mem now b c False opens4) :
    IpMoves mem now a c learns opens4 := first.chain next (first.host.then_ next.host)

theorem imp {brings brings4 : Prop} (moves : IpMoves mem now a b learns opens4) (gives : learns → brings)
    (gives4 : opens4 → brings4) : IpMoves mem now a b brings brings4 :=
  { moves with host := moves.host.imp gives, slots := moves.slots.imp gives4 }

theorem at_time {t : U64} (moves : IpMoves mem t a b learns opens4) (le : t.val ≤ max a.host.now.val now.val) :
    IpMoves mem now a b learns opens4 := ⟨moves.host.at_time le, moves.slots, moves.deferral⟩

end IpMoves

/-- A fragment's step after the slot is found: the clock moved to `at_` and the table edited. -/
theorem IpMoves.of_found {a b c : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {at_ : U64}
    (first : IpMoves mem at_ a b) (le : at_.val ≤ max a.host.now.val now.val)
    (host : c.host = { b.host with now := at_ }) (clock : b.host.now.val ≤ at_.val)
    (slots : SlotsMove mem b.host.config.reassembly_timeout_ms at_ at_ b.reasm.slots c.reasm.slots opens4)
    (deferral : DeferralKept b c := by exact .inl ⟨rfl, rfl⟩) :
    IpMoves mem now a c learns opens4 := by
  refine ((first.imp id False.elim).trans ⟨?_, ?_, deferral⟩).at_time le
  · rw [host]; exact .to_clock clock (by omega)
  · rw [host]
    intro i slot read used
    rcases slots i slot read used with kept | ⟨o, four⟩
    · exact .inl kept
    · exact .inr ⟨{ o with after := clock.trans o.after }, four⟩

/-- `ip` with the IPv6 table `six`, gateway `gateway6`, held IPv6 addresses `v6`, `v6_len`, the places
`default4`, `default6` its default routes are tried from, and the most a payload may have, which the link reports. -/
abbrev reported (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (six : Configured6) (gateway6 : U128)
    (v6 : A6) (v6_len default4 default6 : Usize) (payload_max : U32 × U32) : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 :=
  { ip with host := { ip.host with six, v6, v6_len, default4, default6, payload_max, config := { ip.host.config with gateway6 } } }

theorem IpMoves.reported (moves : IpMoves mem now ip ip' learns opens4) (six : Configured6) (gateway6 : U128)
    (v6 : A6) (v6_len default4 default6 : Usize) (payload_max : U32 × U32) :
    IpMoves mem now (reported ip six gateway6 v6 v6_len default4 default6 payload_max)
      (reported ip' six gateway6 v6 v6_len default4 default6 payload_max) learns opens4 := by
  refine ⟨{ moves.host with settings := ?_ }, moves.slots, moves.deferral⟩
  have same := moves.host.settings
  simp only [hostSettings, Prod.mk.injEq] at same ⊢
  exact ⟨by rw [same.1], same.2.1, ⟨same.2.2.1.1, same.2.2.1.2.1, trivial⟩, ⟨same.2.2.2.1.1, same.2.2.2.1.2.1, trivial⟩, same.2.2.2.2.1, same.2.2.2.2.2.1,
    same.2.2.2.2.2.2.1, trivial, trivial, same.2.2.2.2.2.2.2.2.2.1,
    trivial, same.2.2.2.2.2.2.2.2.2.2.2⟩

/-- What a report of the link at `now` may do to IP: it sets the marks of the IPv6 table, the router,
the gateway, the held IPv6 addresses, where the default routes are tried from and the most a payload may have, not the addresses
configured, and the rest is as in `IpMoves`. -/
structure LinkMoves (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (now : U64)
    (ip ip' : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (learns : Prop := False) (opens4 : Prop := False) : Prop where
  moves : IpMoves mem now (reported ip ip'.host.six ip'.host.config.gateway6 ip'.host.v6 ip'.host.v6_len ip'.host.default4
    ip'.host.default6 ip'.host.payload_max) ip' learns opens4
  places : ip'.host.six.addresses = ip.host.six.addresses ∧ ip'.host.six.len = ip.host.six.len

theorem IpMoves.kept (moves : IpMoves mem now ip ip' learns opens4) :
    ip'.host.config = ip.host.config ∧ ip'.host.six = ip.host.six := by
  have same := moves.host.settings
  simp only [hostSettings, Prod.mk.injEq] at same
  exact ⟨same.1, same.2.2.2.2.2.2.2.1⟩

theorem IpMoves.kept_v6 (moves : IpMoves mem now ip ip' learns opens4) :
    ip'.host.v6 = ip.host.v6 ∧ ip'.host.v6_len = ip.host.v6_len := by
  have same := moves.host.settings
  simp only [hostSettings, Prod.mk.injEq] at same
  exact same.2.2.2.2.2.2.2.2.1

theorem IpMoves.kept_defaults (moves : IpMoves mem now ip ip' learns opens4) :
    ip'.host.default4 = ip.host.default4 ∧ ip'.host.default6 = ip.host.default6 := by
  have same := moves.host.settings
  simp only [hostSettings, Prod.mk.injEq] at same
  exact ⟨same.2.2.1.2.2, same.2.2.2.1.2.2⟩

theorem IpMoves.kept_payload (moves : IpMoves mem now ip ip' learns opens4) : ip'.host.payload_max = ip.host.payload_max := by
  have same := moves.host.settings
  simp only [hostSettings, Prod.mk.injEq] at same
  exact same.2.2.2.2.2.2.2.2.2.2.1

theorem IpMoves.link (moves : IpMoves mem now ip ip' learns opens4) : LinkMoves mem now ip ip' learns opens4 := by
  obtain ⟨config, six⟩ := moves.kept
  obtain ⟨v6, v6_len⟩ := moves.kept_v6
  obtain ⟨default4, default6⟩ := moves.kept_defaults
  refine ⟨?_, by rw [six]; exact ⟨rfl, rfl⟩⟩
  rw [config, six, v6, v6_len, default4, default6, moves.kept_payload]; exact moves

namespace LinkMoves
variable {a b c : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- Only the first step may learn a Redirect. -/
theorem before (first : IpMoves mem now a b learns) (next : LinkMoves mem now b c) : LinkMoves mem now a c learns :=
  ⟨(first.reported _ _ _ _ _ _ _).then_ next.moves, by rw [← first.kept.2]; exact next.places⟩

theorem after (first : LinkMoves mem now a b) (next : IpMoves mem now b c learns) : LinkMoves mem now a c learns := by
  obtain ⟨config, six⟩ := next.kept
  obtain ⟨v6, v6_len⟩ := next.kept_v6
  obtain ⟨default4, default6⟩ := next.kept_defaults
  refine ⟨?_, by rw [six]; exact first.places⟩
  rw [config, six, v6, v6_len, default4, default6, next.kept_payload]; exact first.moves.trans next

theorem marked {six : Configured6}
    (places : six.addresses = a.host.six.addresses ∧ six.len = a.host.six.len)
    (next : LinkMoves mem now { a with host := { a.host with six } } b) : LinkMoves mem now a b :=
  ⟨next.moves, next.places.1.trans places.1, next.places.2.trans places.2⟩

theorem sized {payload_max : U32 × U32} (next : LinkMoves mem now { a with host := { a.host with payload_max } } b) :
    LinkMoves mem now a b := ⟨next.moves, next.places⟩

end LinkMoves

end IpLayerMoves
