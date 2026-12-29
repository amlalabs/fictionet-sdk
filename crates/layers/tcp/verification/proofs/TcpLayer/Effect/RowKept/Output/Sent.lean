import TcpLayer.Effect.RowKept.Walk
import TcpLayer.Effect.Output.Sent
import TcpLayer.Effect.RowKept.Output.Resent
import TcpLayer.Effect.RowKept.Alive.IdleSent
import TcpLayer.Effect.RowKept.Output.AfterFinSent
import TcpLayer.Effect.RowKept.Output.SentKarn
import TcpLayer.Effect.RowKept.Output.SkipSacked
import TcpLayer.Effect.RowKept.Arrive.OfferedSyn
import TcpLayer.Effect.RowKept.Arrive.Offered
import TcpLayer.Effect.RowKept.Output.SentCold
import TcpLayer.Effect.RowKept.Alive.ArmIdle

/-! # `output::Conn::sent` keeps its row (`RowKept`)

Read stage by stage from its run (`TcpEffect.sent_effect`): each stage
keeps the row it was given. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpRowKept

theorem «fictionet_layer_tcp.output.Conn.sent» {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}
    {self : conn.Conn B E} {built : output.Built} {now : U64} {r : conn.Conn B E}
    (h : output.Conn.sent iR iM eR eM self built now = ok r) :
    RowKept eM r self := by
  cases (TcpEffect.sent_effect iR iM eR eM self built now r).mp h with
  | @mk f0 f1 s1 s2 s3 s4 moved s5 s6 s7 out dataEnd endSeq idle t1 t2 repair resend idleR endR karn
      frec skip ack retrans synfin tail =>
    have e1 : RowKept eM s1 self := by
      cases resend <;> (kept_facts; kept_close)
    have e2 : RowKept eM s2 s1 := by
      cases idleR <;> (kept_facts; kept_close)
    have e3 : RowKept eM s3 s2 := by
      cases endR <;> (kept_facts; kept_close)
    have e4 : RowKept eM s4 s3 := by
      cases karn <;> (kept_facts; kept_close)
    have skipped : RowKept eM moved s4 := by
      cases skip <;> (kept_facts; kept_close)
    have e5 : RowKept eM s5 moved := by
      cases ack <;> (kept_facts; kept_close)
    have e6 : RowKept eM s6 s5 := by
      cases retrans <;> (kept_facts; kept_close)
    have e7 : RowKept eM s7 s6 := by
      cases synfin <;> (kept_facts; kept_close)
    have e8 : RowKept eM r s7 := by
      cases tail with
      | @mk unsent moreText s8 s9 _ arm settle _ =>
        have a7 : RowKept eM (TcpEffect.sentPersist s7 built.plan unsent now t2).1 s7 := by
          unfold TcpEffect.sentPersist
          split_ifs <;> exact .same rfl rfl rfl
        have a8 : RowKept eM s8 (TcpEffect.sentPersist s7 built.plan unsent now t2).1 := by
          cases arm <;> (kept_facts; kept_close)
        have a9 : RowKept eM s9 s8 := by
          cases settle <;> kept_close
        unfold TcpEffect.sentFinalRow
        split <;> exact (a9.trans (a8.trans a7)).written rfl rfl rfl
    exact e8.trans (e7.trans (e6.trans (e5.trans (skipped.trans (e4.trans (e3.trans (e2.trans (e1))))))))

end TcpRowKept
