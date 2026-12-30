import RttProofs

/-! # A timeout keeps the RTO at a second or more -/

open Aeneas Aeneas.Std Result WP

set_option autoImplicit false

namespace RttProofs

/-- `expire` answers no RTO below the least one, which is a second or more (RFC 6298 2.4). -/
theorem expire_floor {cfg : fictionet_core.rtt.TcpConfig} {before after : fictionet_core.rtt.Tcp} {syn : Bool}
    (valid : (config cfg).Valid) (bounded : (tcp before).Bounded) (floor : 1000 ≤ cfg.minimum.val)
    (run : fictionet_core.rtt.Tcp.expire cfg before syn = ok after) : 1000 ≤ after.rto.val := by
  have read := tcp_expire_spec cfg before syn valid bounded
  rw [run, spec_ok, RttFacts.expire_eq] at read
  change 1000 ≤ (tcp after).rto
  rw [read]
  have floor : 1000 ≤ (config cfg).minimum := floor
  have clock : 1000 ≤ RttSpec.clockLimit := by unfold RttSpec.clockLimit; decide
  cases cap : (config cfg).maximum with
  | none => dsimp only; omega
  | some value =>
    dsimp only
    have limits := valid.2.2
    simp [cap] at limits
    omega

end RttProofs
