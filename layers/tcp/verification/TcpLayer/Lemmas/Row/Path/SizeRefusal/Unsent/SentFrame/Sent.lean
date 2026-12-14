import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Sim
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Readers
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Karn
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.AfterFin
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Offered
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.OfferedSyn
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Resent
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.IdleSent
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.ArmIdle
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SentCold
import FictionetLayerTcp.Groups.output_Conn_fin_unsent

/-! # `output::Conn::sent` keeps the path MSS

`Conn::sent` neither reads nor writes `send_cold.path_mss` (native
`layers/tcp/src/output.rs`): run on a row with the path MSS set, it answers
what it answers on the original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

/-- Map the cold send state in the tuple carried through retransmission. -/
@[reducible] def mapSendFields {T0 T1 T2 T3 T4 T5 T6 T7 T8 T9 T10 T11 T12 T13 T14 T15 T16 T17 T18
    T19 T20 T21 T22 T23 T25 T26 T27 T28 T29 T30 T31 T32 T33 T34 T35 T36 T37 T38 T39 T40 T41
    T42 T43 R : Type}
    (fields : SendFields)
    (p : T0 × T1 × T2 × T3 × T4 × T5 × T6 × T7 × T8 × T9 × T10 × T11 × T12 × T13 × T14 × T15 ×
      T16 × T17 × T18 × T19 × T20 × T21 × T22 × T23 × U64 × T25 × T26 × T27 × T28 × T29 × T30 ×
      T31 × T32 × T33 × T34 × T35 × T36 × T37 × T38 × T39 × T40 × T41 × T42 × T43 × conn.SendCold × R) :
    T0 × T1 × T2 × T3 × T4 × T5 × T6 × T7 × T8 × T9 × T10 × T11 × T12 × T13 × T14 × T15 ×
      T16 × T17 × T18 × T19 × T20 × T21 × T22 × T23 × U64 × T25 × T26 × T27 × T28 × T29 × T30 ×
      T31 × T32 × T33 × T34 × T35 × T36 × T37 × T38 × T39 × T40 × T41 × T42 × T43 × conn.SendCold × R :=
  let (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow, lastRxAckWindow,
    lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed, retransmit, persist, timeWait, ack,
    idleTimer, wake, send, recv, congestion, waitV6, rtt, minRtt, rttConfig, opened, isn,
    probesUnanswered, probeAnswered, twAtFar, lastHeard, keepAliveFrom, lastKeepAlive,
    outstandingSince, keepAliveAt, userTimeoutAt, softError, retrans, karn, challenge, ecn, cold,
    rest) := p
  (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow, lastRxAckWindow,
    lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed, retransmit, persist, timeWait, ack,
    idleTimer, wake, send, recv, congestion, fields.waitToken.getD waitV6, rtt, minRtt, rttConfig, opened, isn,
    probesUnanswered, probeAnswered, twAtFar, lastHeard, keepAliveFrom, lastKeepAlive,
    outstandingSince, keepAliveAt, userTimeoutAt, softError, retrans, karn, challenge, ecn, fields.cold cold,
    rest)

macro_rules
  | `(tactic| send_bind $fields) => `(tactic|
      ((refine bind_sim (mapSendFields $fields) ?_ (fun _ => ?_));
        (path_aux (repeat send_sim $fields));
        (path_aux (path_split; dsimp only [mapSendFields]; repeat send_sim $fields))))

theorem sent_fields {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (built : output.Built) (now : U64) :
    output.Conn.sent iR iM eR eM (SendFields.row fields c) built now =
      SendFields.row fields <$> output.Conn.sent iR iM eR eM c built now := by
  unfold output.Conn.sent
  repeat send_sim fields

theorem sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (built : output.Built) (now : U64) :
    output.Conn.sent iR iM eR eM (setPath pm c) built now =
      setPath pm <$> output.Conn.sent iR iM eR eM c built now :=
  sent_fields iR iM eR eM ⟨some pm, none⟩ c built now

/-- A run of `Conn::sent` that answers `r` answers `r` with the path MSS set
when run on the row with the path MSS set. -/
theorem sent_ok_path {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (pm : U64) {c r : conn.Conn B E} {built : output.Built} {now : U64}
    (h : output.Conn.sent iR iM eR eM c built now = ok r) :
    output.Conn.sent iR iM eR eM (setPath pm c) built now = ok (setPath pm r) :=
  ok_of_sim (sent_path iR iM eR eM pm c built now) h

/-- Clearing the IPv6 waiter before a send commits the same row with its
waiter cleared. The send consumes the prepared segment independently. -/
theorem sent_ok_clear_wait {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c r : conn.Conn B E} {built : output.Built} {now : U64}
    (h : output.Conn.sent iR iM eR eM c built now = ok r) :
    output.Conn.sent iR iM eR eM { c with incarnation.wait_v6 := 0#u64 } built now =
      ok { r with incarnation.wait_v6 := 0#u64 } :=
  ok_of_sim (sent_fields iR iM eR eM ⟨none, some 0#u64⟩ c built now) h

#print axioms sent_ok_clear_wait

end TcpLayerSentFrame
