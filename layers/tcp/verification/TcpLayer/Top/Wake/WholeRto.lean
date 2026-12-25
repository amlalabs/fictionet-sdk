import RfcFormTcpReading

/-! # The retransmission timeout of a host that keeps it in whole milliseconds

`wholeRto` is the timeout RFC 6298 asks for after a log, in whole milliseconds: a measured one is
rounded up, and it is the host's own that is doubled. -/

open TcpProtoSpec TcpProtoSpec.HostForm
set_option autoImplicit false

namespace TcpLayerRtoWhole
variable {Message : Type}

/-- The timeout in whole milliseconds after a measurement. A microsecond is allowed for what the two
gather; none while SRTT and 4 * RTTVAR are whole, since then neither was ever rounded. -/
def measuredRto (p : RtoProfile) (srtt rttvar : Rat) : Rat :=
  let exact := srtt + max p.granularity (4 * rttvar)
  p.bound (if srtt.den = 1 ∧ (4 * rttvar).den = 1 then exact else (exact + 1 / 1000).ceil)

/-- The retransmission timeout of a host that has it in whole milliseconds, after the log. It is the host's own that is
doubled: "The host MUST set RTO <- RTO * 2" (RFC 6298 5.5). -/
def wholeRto (p : RtoProfile) (a : Agreed) (tr : List (Entry Message)) : Rat :=
  (prefixes tr).foldl (fun whole pe =>
    let before := rtoAfter p a pe.1
    let after := rtoAfter p a (pe.1 ++ [pe.2])
    if before.backoffs < after.backoffs then p.cap.elim (2 * whole) (min (2 * whole))
    else match pe.2, after.estimate with
      | .rtt .., some (srtt, rttvar) => measuredRto p srtt rttvar
      | _, _ => if after.rto = before.rto then whole else after.rto) p.initial

end TcpLayerRtoWhole
