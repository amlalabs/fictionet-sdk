import FictionetLayerTcpCounted.output_Conn_retransmit_timeout
import TcpLayer.Effect.Conn.RefreshColdMask
import TcpLayer.Effect.Output.RetransmitTimeout
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.AliveConnArmIdle
import TcpWork.Keeps.ArriveConnCloseRow
import TcpWork.Keeps.ArriveConnPassiveBackToListen
import TcpWork.Keeps.AssembleRunsClear
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Keeps.ConnConnRefreshColdMask
import TcpWork.Keeps.OutputConnBackoffWaitingFirst

/-! # What `output.Conn.retransmit_timeout` keeps of the row

On a retransmission timeout the row gives up (back to LISTEN, or closed),
backs off for a first segment, or empties the scoreboard and goes back to
SND.UNA. It grows no table and raises no open span: `shrinks_retransmit_timeout`
reads it off the outcomes of a timeout (`RetransmitTimeoutRun`), and
`output.Conn.retransmit_timeout.keeps` states it of the twin's run. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

private theorem cleared {runs out : assemble.Runs E}
    (h : _root_.fictionet_layer_tcp.assemble.Runs.clear i3 i4 runs = ok out) : out.len.val = 0 := by
  obtain ⟨c, hc⟩ := (assemble.Runs.clear.erase i3 i4 runs out).mp h
  exact assemble.Runs.clear.keeps _ _ runs out c hc

theorem shrinks_retransmit_timeout {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.retransmit_timeout i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  have counted {c : conn.Conn B E}
      (clear : _root_.fictionet_layer_tcp.conn.Conn.clear_limited_transmit i1 i2 i3 i4
        (TcpLayerRetransmitTimeout.retransmitCancelled self) = ok c) :
      Shrinks self (TcpLayerRetransmitTimeout.advised c) :=
    (Shrinks.trans shrinks_frame (shrinks_clear_limited_transmit clear)).trans shrinks_frame
  cases (TcpLayerRetransmitTimeout.retransmit_timeout_effect i1 i2 i3 i4 self now out).mp h with
  | listen clear _ _ _ _ back => exact (counted clear).trans (shrinks_passive_back_to_listen back)
  | close clear _ _ _ _ _ early sacked closed =>
    refine ((counted clear).trans ?_).trans (shrinks_close_row closed)
    exact .of_le ((cleared sacked).trans_le (Nat.zero_le _)) ((cleared early).trans_le (Nat.zero_le _))
      le_rfl rfl rfl rfl
  | waitingFirst clear _ _ _ backoff => exact (counted clear).trans (shrinks_backoff_waiting_first backoff)
  | @retransmit c x _ _ _ _ _ un rto _ _ _ _ t clear _ _ _ sacked _ _ refresh _ _ _ rearm =>
    obtain ⟨_, shaped⟩ := TcpLayerTier1.refresh_cold_mask_eq i1 i2 i3 i4 _
    -- SND.NXT goes back to SND.UNA: for a SYN that is the ISS.
    have back : Shrinks (TcpLayerRetransmitTimeout.advised c)
        (TcpLayerRetransmitTimeout.rearmed c x t un now rto) := by
      obtain rfl := Library.ok_inj (shaped.symm.trans refresh)
      exact .of_seated ((cleared sacked).trans_le (Nat.zero_le _)) le_rfl le_rfl (ite_eq_right_iff.mpr Eq.symm)
    refine ((counted clear).trans back).trans ?_
    cases rearm with
    | arm _ armed => exact Shrinks.trans shrinks_frame (shrinks_arm_idle armed)
    | keep _ => exact .refl _

theorem output.Conn.retransmit_timeout.keeps
    (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
    (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))
    (self : conn.Conn B E) (now : Std.U64) (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.retransmit_timeout i1 i2 i3 i4 self now).run = ok (out, c)) :
    Shrinks self out :=
  shrinks_retransmit_timeout ((output.Conn.retransmit_timeout.erase i1 i2 i3 i4 self now out).mpr ⟨c, h⟩)

end fictionet_layer_tcp.Counted
