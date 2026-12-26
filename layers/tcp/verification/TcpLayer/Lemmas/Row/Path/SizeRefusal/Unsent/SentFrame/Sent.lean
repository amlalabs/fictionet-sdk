import Library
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
import FictionetLayerTcp.Groups.output_Conn_resend_waits
import FictionetLayerTcp.Groups.output_Conn_sent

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
@[reducible] def mapSendFields
    {State AckOwed Idle Resend KeepAliveOwed TsRecent ColdMask HasRxAckWindow LastRxAckWindow
      LastAckSent LastSend Ends TxBaseSum TxMaxLen Agreed Retransmit Persist TimeWait Ack IdleTimer
      Wake Send Recv Congestion Rtt MinRtt RttConfig Opened Isn ProbesUnanswered ProbeAnswered
      TwAtFar LastHeard KeepAliveFrom LastKeepAlive OutstandingSince KeepAliveAt UserTimeoutAt
      Ended Retrans Karn Challenge Ecn RecvCold Cc IsnChosenAt RecoveryExit Settings NextRttConfig
      Orphaned Owes Now Bound ListenerPort Reset Generation Rest : Type}
    (fields : SendFields)
    (p : State × AckOwed × Idle × Resend × KeepAliveOwed × TsRecent × ColdMask × HasRxAckWindow ×
      LastRxAckWindow × LastAckSent × LastSend × Ends × TxBaseSum × TxMaxLen × Agreed ×
      Retransmit × Persist × TimeWait × Ack × IdleTimer × Wake × Send × Recv × Congestion × U64 ×
      Rtt × MinRtt × RttConfig × Opened × Isn × ProbesUnanswered × ProbeAnswered × TwAtFar ×
      LastHeard × KeepAliveFrom × LastKeepAlive × OutstandingSince × KeepAliveAt × UserTimeoutAt × Ended ×
      Option fictionet_interface_datagrams.IcmpMessage × Retrans × Karn × Challenge × Ecn ×
      conn.SendCold × RecvCold × Cc × IsnChosenAt × RecoveryExit × Settings × NextRttConfig ×
      Orphaned × Owes × Bool × Now × Bound × ListenerPort × Reset × Generation × conn.Reports × Rest) :=
  let (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow,
    lastRxAckWindow, lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed, retransmit, persist,
    timeWait, ack, idleTimer, wake, send, recv, congestion, waitV6, rtt, minRtt, rttConfig, opened,
    isn, probesUnanswered, probeAnswered, twAtFar, lastHeard, keepAliveFrom, lastKeepAlive,
    outstandingSince, keepAliveAt, userTimeoutAt, ended, softError, retrans, karn, challenge, ecn, cold,
    recvCold, cc, isnChosenAt, recoveryExit, settings, nextRttConfig, orphaned, owes, changed,
    now, bound, listenerPort, reset, generation, reports, rest) := p
  (state, ackOwed, idle, resend, keepAliveOwed, tsRecent, coldMask, hasRxAckWindow, lastRxAckWindow,
    lastAckSent, lastSend, ends, txBaseSum, txMaxLen, agreed, retransmit, persist, timeWait, ack,
    idleTimer, wake, send, recv, congestion, fields.waitToken.getD waitV6, rtt, minRtt, rttConfig,
    opened, isn, probesUnanswered, probeAnswered, twAtFar, lastHeard, keepAliveFrom, lastKeepAlive,
    outstandingSince, keepAliveAt, userTimeoutAt, ended, fields.softError.or softError, retrans, karn,
    challenge, ecn, fields.cold cold, recvCold, cc, isnChosenAt, recoveryExit, settings,
    nextRttConfig, orphaned, owes, (if fields.markChanged then true else changed), now, bound,
    listenerPort, reset, generation, fields.reports.getD reports, rest)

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

/-- A run on the row with these fields set is a run on the row itself, with the fields set in the answer. -/
theorem sent_of_fields {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    (fields : SendFields) {c r : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM (fields.row c) built now = ok r) :
    ∃ sent, output.Conn.sent iR iM eR eM c built now = ok sent ∧ r = fields.row sent := by
  rw [sent_fields] at run
  obtain ⟨sent, read, set⟩ := Library.bind_ok_inv run
  exact ⟨sent, read, (Library.ok_inj set).symm⟩

/-- `sent_of_fields` for a row that stopped waiting for its link address. -/
theorem sent_of_unwaited {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c r : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM { c with incarnation.wait_v6 := 0#u128 } built now = ok r) :
    ∃ sent, output.Conn.sent iR iM eR eM c built now = ok sent ∧ r = { sent with incarnation.wait_v6 := 0#u128 } :=
  sent_of_fields { waitToken := some 0#u64 } run

theorem sent_path {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (pm : U64) (c : conn.Conn B E) (built : output.Built) (now : U64) :
    output.Conn.sent iR iM eR eM (setPath pm c) built now =
      setPath pm <$> output.Conn.sent iR iM eR eM c built now :=
  sent_fields iR iM eR eM { pathMss := some pm } c built now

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
    output.Conn.sent iR iM eR eM { c with incarnation.wait_v6 := 0#u128 } built now =
      ok { r with incarnation.wait_v6 := 0#u128 } :=
  ok_of_sim (sent_fields iR iM eR eM { waitToken := some 0#u64 } c built now) h

/-- Committing a prepared segment preserves its existing waiter. The caller
that counts a refused transmission as lost clears the marker separately. -/
theorem sent_keeps_waiter {B E : Type} {iR : core.convert.AsRef B (Slice U8)}
    {iM : core.convert.AsMut B (Slice U8)} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)}
    {c r : conn.Conn B E} {built : output.Built} {now : U64}
    (run : output.Conn.sent iR iM eR eM c built now = ok r) :
    r.incarnation.wait_v6 = c.incarnation.wait_v6 := by
  have unchanged := ok_of_sim (sent_fields iR iM eR eM { waitToken := some c.incarnation.wait_v6 } c built now) run
  change output.Conn.sent iR iM eR eM c built now =
    ok { r with incarnation.wait_v6 := c.incarnation.wait_v6 } at unchanged
  have same := Result.ok_injective (run.symm.trans unchanged)
  have token := congrArg (fun row : conn.Conn B E => row.incarnation.wait_v6) same
  exact token

#print axioms sent_keeps_waiter
#print axioms sent_ok_clear_wait

end TcpLayerSentFrame
