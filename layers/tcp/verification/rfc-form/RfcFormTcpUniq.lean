import RfcFormTcpUniqProtoRel
import RfcFormTcpUniqAcks
import RfcFormTcpUniqStartPrefix
import RfcFormTcpUniqProtoAlign
import RfcFormTcpUniqTags
import RfcFormTcpUniqOwnExt
import RfcFormTcpUniqDeadlines

/-! # Uniqueness of protocol boundaries and `needsAck` / `acksRx` across `HostReads`

Given a host log `l` read by `cs₁` (`HostReads ... (toHostLog l) cs₁`) and an
`Own`-extended log `l ++ ext` read by `cs₂` (`HostReads ... (toHostLog (l ++ ext)) cs₂`),
proves that:

1. **Protocol boundary alignment (`recReads_proto_align`):** Every incarnation
   `c₁ ∈ cs₁ nm` with non-empty protocol log aligns with an incarnation `c₂ ∈ cs₂ nm`
   via `ProtoRel` (exact equality on `c₁.proto`, or matching carried reopened SYN
   head with identical tail), extended on the right when `c₁` is live (`ended = false`).
   Moreover, a live last incarnation `c₁` maps to a non-superseded `c₂` whenever `ext`
   is `Own` (no `.received` events).

2. **`rcvShiftNow` / `sentAcks` / `receiveState` / `needsAck` / `acksRx` agreement:**
   * `sndState`'s `(iss, una, nxt, synAcked)` — hence `established` and `phase` —
     are independent of `a : Agreed` and invariant across `ProtoRel`.
   * Under `SynsWsConsistent c₁.proto` (`crossingSyns = false →` all `ourSyns` and
     all `peerSyns` agree on `wsValues.isEmpty`), `AgreedOk` at prefix `c₁.proto`
     uniquely fixes `rcvShiftNow a₁ q = rcvShiftNow a₂ q'` for every prefix `q` of
     `c₁.proto`.
   * Under `AllReopenClean (cs₁ nm)` (reopened carried SYN has `y.d.queued = []`
     and `y.seg.header.flags.fin = false`), `needsAck` and `acksRx` agree identically
     between `c₁` and `c₂` at every arrival in `c₁.proto`.

3. **Master extraction theorems from `HostCalls.form.Recoverable`:**
   * `ackDeadlinesOkCalls_of_recoverable`: `AckDeadlinesOkCalls l nm c₁.agreed c₁.proto`
     for every `c₁ ∈ cs₁ nm`.
   * `unacked_needsAck_deadline_of_recoverable`: every `needsAck` arrival in a live
     last incarnation `c₁` is either already acknowledged in `c₁.proto` (within
     `< r.t + ackDelayMs` or `AckDeferredBelow l nm r`), or `t' < r.t + ackDelayMs`,
     or `AckDeferredBelow l nm r`.
-/

open Machines
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpProtoSpec
namespace HostCalls
namespace Uniq

#print axioms recReads_proto_align
#print axioms activeOpen_pair
#print axioms recReads_live_last_proto
#print axioms recReads_live_last_owned
#print axioms recordAt_single_activeOpen
#print axioms recordAt_no_protocol_eq
#print axioms recReads_own_protocol_tag
#print axioms projected_tag_index_unique
#print axioms recReads_last_segment_pair
#print axioms recReads_live_owned_segment_pair
#print axioms needsAck_and_acksRx_eq
#print axioms ackDeadlinesOkCalls_of_recoverable
#print axioms unacked_needsAck_deadline_of_recoverable

end Uniq
end HostCalls
end TcpProtoSpec
