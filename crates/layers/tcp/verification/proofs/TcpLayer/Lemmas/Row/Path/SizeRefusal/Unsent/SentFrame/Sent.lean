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
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.EndProbes
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.Zwp
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SentCold
import TcpLayer.Lemmas.Row.Path.SizeRefusal.Unsent.SentFrame.SkipSacked
import FictionetLayerTcp.Groups.output_Conn_resend_waits
import FictionetLayerTcp.Groups.output_Conn_sent

/-! # `output::Conn::sent` keeps the path MSS

`Conn::sent` neither reads nor writes `send_cold.path_mss` (native
`crates/layers/tcp/src/output.rs`): run on a row with the path MSS set, it answers
what it answers on the original row, with the path MSS set.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerSentFrame

/-- Six components kept, and the rest of the tuple mapped. -/
@[reducible] def past6 {A B C D E F T T' : Type} (h : T → T') : A × B × C × D × E × F × T → A × B × C × D × E × F × T'
  | (a, b, c, d, e, f, t) => (a, b, c, d, e, f, h t)

/-- The fields set in the tuple of row fields that `Conn::sent` carries, from the wait for an address on. -/
@[reducible] def mapSendFields {Rtt MinRtt RttConfig Opened Isn Probes Answered TwAtFar Heard Since From Last KeepAt TimeoutAt
      Ended Retrans Karn Challenge Ecn RecvCold Cc IsnAt Exit Settings NextRtt Orphaned Owes Now Bound Port Reset
      Generation Rest : Type} (fields : SendFields) :
    U128 × Rtt × MinRtt × RttConfig × Opened × Isn × Probes × Answered × TwAtFar × Heard × Since × From × Last × KeepAt ×
      TimeoutAt × Ended × Option fictionet_interface_datagrams.IcmpMessage × Retrans × Karn × Challenge × Ecn ×
      conn.SendCold × RecvCold × Cc × IsnAt × Exit × Settings × NextRtt × Orphaned × Owes × Bool × Now × Bound × Port ×
      Reset × Generation × conn.Reports × Rest →
    U128 × Rtt × MinRtt × RttConfig × Opened × Isn × Probes × Answered × TwAtFar × Heard × Since × From × Last × KeepAt ×
      TimeoutAt × Ended × Option fictionet_interface_datagrams.IcmpMessage × Retrans × Karn × Challenge × Ecn ×
      conn.SendCold × RecvCold × Cc × IsnAt × Exit × Settings × NextRtt × Orphaned × Owes × Bool × Now × Bound × Port ×
      Reset × Generation × conn.Reports × Rest
  | (waitV6, rtt, minRtt, rttConfig, opened, isn, probes, answered, twAtFar, heard, since, from_, last, keepAt, timeoutAt,
      ended, softError, retrans, karn, challenge, ecn, cold, recvCold, cc, isnAt, exit, settings, nextRtt, orphaned,
      owes, changed, now, bound, port, reset, generation, reports, rest) =>
    (fields.waitToken.getD waitV6, rtt, minRtt, rttConfig, opened, isn, probes, answered, twAtFar, heard, since, from_, last,
      keepAt, timeoutAt, ended, fields.softError.or softError, retrans, karn, challenge, ecn, fields.cold cold, recvCold,
      cc, isnAt, exit, settings, nextRtt, orphaned, owes, (if fields.markChanged then true else changed), now, bound,
      port, reset, generation, fields.reports.getD reports, rest)

-- `sent_cold` leaves the time of the last send out of its tuple.
macro_rules
  | `(tactic| send_bind $fields) => `(tactic|
      ((first
          | refine bind_sim (past6 (past6 (past6 (mapSendFields $fields)))) ?_ (fun _ => ?_)
          | refine bind_sim (fun p => (p.1, past6 (past6 (past6 (mapSendFields $fields))) p.2)) ?_ (fun _ => ?_));
        (path_aux (repeat send_sim $fields));
        (path_aux (path_split; dsimp only [past6, mapSendFields]; repeat send_sim $fields))))

/-- A run on the row with these fields set is a run on the row itself, with the fields set in the answer, where the
row waits for no address. -/
theorem sent_fields {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (fields : SendFields) (c : conn.Conn B E) (built : output.Built) (now : U64) :
    output.Conn.sent iR iM eR eM (fields.row c) built now =
      fields.sent.row <$> output.Conn.sent iR iM eR eM c built now := by
  unfold output.Conn.sent
  repeat send_sim fields.sent

section

variable {B E : Type} {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
  {c r : conn.Conn B E} {built : output.Built} {now : U64}

/-- `sent_fields`, read backwards from the answer. -/
theorem sent_of_fields (fields : SendFields)
    (run : output.Conn.sent iR iM eR eM (fields.row c) built now = ok r) :
    ∃ sent, output.Conn.sent iR iM eR eM c built now = ok sent ∧ r = fields.sent.row sent := by
  rw [sent_fields] at run
  obtain ⟨sent, read, set⟩ := Library.bind_ok_inv run
  exact ⟨sent, read, (Library.ok_inj set).symm⟩

/-- The wait for an address ends with the segment sent. -/
theorem sent_ends_wait (run : output.Conn.sent iR iM eR eM c built now = ok r) : r.incarnation.wait_v6 = 0#u128 := by
  obtain ⟨_, _, rfl⟩ := sent_of_fields {} run
  rfl

/-- A run of `Conn::sent` that answers `r` answers `r` with the path MSS set
when run on the row with the path MSS set. -/
theorem sent_ok_path (pm : U64) (run : output.Conn.sent iR iM eR eM c built now = ok r) :
    output.Conn.sent iR iM eR eM (setPath pm c) built now = ok (setPath pm r) := by
  refine (ok_of_sim (sent_fields iR iM eR eM { pathMss := some pm } c built now) run).trans (congrArg ok ?_)
  change { setPath pm r with incarnation.wait_v6 := 0#u128 } = setPath pm r
  rw [← sent_ends_wait run]

end

end TcpLayerSentFrame
