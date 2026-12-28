import TcpProtoSpec.Endpoint.WindowProbes

/-! # Where a timeout of the probes stands in the log -/

set_option autoImplicit false

namespace TcpProtoSpec

variable {Message : Type} {a : Agreed} {tr : List (Entry Message)} {i t : Nat}

/-- A timeout of the probes is an expiry of the retransmission timer or of the probes' timer. -/
theorem probeTimedOut.expired (timeout : probeTimedOut a tr i t) :
    tr[i]? = some (.timerExpired t) ∨ tr[i]? = some (.probeExpired t) :=
  timeout.symm.imp And.left And.left

theorem probeTimedOut.inside (timeout : probeTimedOut a tr i t) : i < tr.length :=
  timeout.expired.elim (fun at_ => (List.getElem?_eq_some_iff.mp at_).1) fun at_ => (List.getElem?_eq_some_iff.mp at_).1

end TcpProtoSpec
