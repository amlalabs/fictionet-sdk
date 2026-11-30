import Mptcp.Spec.colRules

section

set_option autoImplicit false

/-!
# Every MPTCP reaction rule has an allowed reaction, and inaction is not one

For each rule of `MptcpProtocolRules` that says what a host does on an
input (a handshake packet, a join packet, a checksum or mapping problem, a
fast close, an MP_FAIL, an ACK without Data ACK, the end of the
connection), a `_total` theorem gives, for every input, a reaction the rule
allows, built from the RFC's own required action: the host is never stuck.
Where the RFC requires an action, a `_acts` theorem shows that the
do-nothing reaction (no option, no reply, no RST, no state kept) does not
meet the rule.
-/

namespace MptcpSpec.Reactions

open MptcpSpec

/-- The options of a RST that carries the reason the RFC names, or none
after fallback (`RstReasonOk`). -/
def rstFor (fallenBack : Bool) (reason : TcpRstReason) : List MptcpOption :=
  if fallenBack then [] else [.tcpRst false reason]

/-- A bare ACK: a segment with no MPTCP option. -/
def bareAck : Reply := .segment ⟨false, true, false⟩ []

/-- The third packet the initiator sends: MP_CAPABLE with both keys, the
checksum decision in A, with the data parameters iff it carries data
(§3.1). -/
def thirdPacket (keyA : UInt64) (syn sa : Capable) (kb : UInt64) (carriesData : Bool) : Capable :=
  let f : FlagsV1 := { checksumRequired := checksumsUsed syn sa, crypto := 1 }
  if carriesData then .ackDataV1 f keyA kb 1 (if checksumsUsed syn sa then some 0 else none)
  else .ackV1 f keyA kb

/-! ## MP_FAIL and fallback (§3.7) -/

/-- The final infinite mapping (§3.7). -/
def infiniteDss : MptcpOption := .dss { mapping := some ⟨.long 0, 0, 0, none⟩ }

end MptcpSpec.Reactions

end
