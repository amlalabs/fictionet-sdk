import TcpLayer.Lemmas.Handshake.Cookie.Seated.Match.LogFacts
import TcpLayer.Lemmas.Handshake.Cookie.Seated.Trace.NoPending

/-!
# The seated row's match: the fields that read the record's log and calls

The seated row (`seatRow`) against the seated log (`seatInc`, `seatCalls`):
the fields of `RowMatchesInc` that read the record's name, calls, settings,
phase and the ends of its log. Each holds because the listener's log in
LISTEN held them (`Opening.matched`, `Opening.clean`) and the two rebuilt
entries are a received <SYN> and a sent <SYN,ACK> (RFC 4987 §3.6), which put
the connection in SYN-RECEIVED (RFC 9293 §3.10.7.2) and call nothing.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopFrame

set_option autoImplicit false
set_option linter.unusedSimpArgs false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerCookieSeatedPremises

variable {M Bf Rn Rw Ow : Type}
  {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem} {config : memory.Config}
  {key : Std.Array U8 32#usize} {l : List (CallsEv Msg)} {nm : Nat} {row accepted : conn.Conn Bf Rn}
  {inc : Inc Msg} {eff : U64} {sg : arrive.Seg} {ends : conn.Ends} {peerMss : U16} {peerIsn : U32} {net : Network}
  {tag : Cookie.Tag} {localMss : Nat} {p : Pair Address} {a : Agreed} {r : Rx} {rm : RecvMore}
  {s : Tx} {sm : SendMore} {y : Rx} {start sent : U64} {ackOwed : Bool}

local notation "SEAT" => Seat laws config key l nm row accepted inc eff sg ends peerMss peerIsn deviceMtu net tag localMss p a r rm s sm y start sent

theorem seat_in_names (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .in_names :=
  names_seatCalls l nm p r rm s sm nm h.op.matched.in_names

theorem seat_not_ended (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .not_ended := by
  show ended (seatInc inc p a r rm s sm).proto = false
  rw [h.op.proto]; exact ended_rs h.op.shape

theorem seat_not_awaiting_rst (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .not_awaiting_rst := by
  show awaitingRstClose (seatInc inc p a r rm s sm).proto = false
  rw [h.op.proto]; exact awaitingRstClose_rs

theorem seat_not_pending_abort (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .not_pending_abort := by
  show pendingAbort a (seatInc inc p a r rm s sm).proto = false
  rw [h.op.proto]; exact pendingAbort_rs a h.op.shape

theorem seat_no_abort_call (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .no_abort_call := by
  show (entries (seatInc inc p a r rm s sm).log).any Entry.abortCall = false
  rw [seatInc_entries, List.any_append, h.op.matched.no_abort_call]
  rfl

theorem seat_no_owed_rst (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .no_owed_rst := by
  intro o ho
  change Reply.rst o ∈ owedReplies a (seatInc inc p a r rm s sm).proto at ho
  rw [h.op.proto, owedReplies_rs a h.op.shape] at ho
  cases ho

theorem seat_no_pending_obl (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .no_pending_obl := by
  show NoPendingEndpointObligations tcpEndpointConfig a (entries (seatInc inc p a r rm s sm).log)
    (seatInc inc p a r rm s sm).start.isReopened ((seatInc inc p a r rm s sm).own.any Ev.isRebuilt)
  rw [seatInc_entries, h.notReopened]
  exact (TcpLayerCookieTrace.cookie_seat_noPending tcpEndpointConfig a row.bound (entries inc.log)
    r rm s sm h.op.clean.2.2.1 h.op.synTaken).withCookie _

theorem seat_sent_le_now (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .sent_le_now := by
  intro t _
  rw [h.op.proto, bytesSent_rs h.op.shape, bytesSent_rs h.op.shape]

theorem seat_pair_eq (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .pair_eq := by
  intro _
  show endsToPair accepted.ends = p
  rw [h.acc.facts.ends_eq]
  exact h.op.pair

theorem seat_phase_eq (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .phase_eq := by
  show phase a (seatInc inc p a r rm s sm).proto = rowPhase (seatRow accepted ackOwed start sent eff)
  rw [h.op.proto, TcpLayerCookieTrace.phase_rs a h.op.shape, rowPhase, h.state]

theorem seat_listening_eq (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .listening_eq := by
  show listening (entries (seatInc inc p a r rm s sm).log) =
    (match (seatRow accepted ackOwed start sent eff).state with | .Listen => true | _ => false)
  rw [h.state]
  have hp : proj (entries (seatInc inc p a r rm s sm).log) = [.received r, .sent s] := h.op.proto
  unfold listening
  rw [hp, TcpLayerCookieTrace.peerSyn_rs h.op.shape]
  simp

theorem seat_live_sync (h : SEAT) :
    SeatFld deviceMtu laws l nm accepted ackOwed start sent eff inc p a r rm s sm .live_sync := by
  intro _
  refine ⟨?_, fun hs => by rw [h.state] at hs; cases hs⟩
  show connectionLive a (entries (seatInc inc p a r rm s sm).log)
    (seatInc inc p a r rm s sm).start.isReopened = true
  have hp : proj (entries (seatInc inc p a r rm s sm).log) = [.received r, .sent s] := h.op.proto
  rw [h.notReopened]
  unfold connectionLive
  rw [hp, ended_rs h.op.shape, seatInc_entries, List.any_append,
    openCall_any_of_listening (h.op.matched.listen_sync h.listening).2.1]
  rfl

end TcpLayerCookieSeatedPremises
