import TcpProtoSpec.Endpoint.TimerExpiry

/-! # A timeout of the retransmission timer that does not come too early

`TimerExpiryOk` asks this of every timeout of a log. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerExpiryInTime

variable {Message : Type}

/-- A timeout at `t`, after `tr`, is not too early (RFC 6298 section 5, RFC 9293 3.8.3 (a)). -/
abbrev ExpiryInTime (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) (t : Nat) : Prop :=
  ExpiryAfterSend p a tr t ∧ TimeoutCountTakesTime p a tr t

/-- With no segment waiting for its timer the rules ask nothing. -/
theorem ExpiryInTime.of_no_position {p : RtoProfile} {a : Agreed} {tr : List (Entry Message)} {t : Nat}
    (none_ : earliestRtoPosition a tr = none) : ExpiryInTime p a tr t :=
  ⟨fun _ _ _ first => (nomatch (Option.or_eq_none_iff.mp none_).1.symm.trans first),
    fun _ _ _ _ first => (nomatch none_.symm.trans first)⟩

end TcpLayerExpiryInTime
