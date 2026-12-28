import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.FlightFlightCancelRetry
import TcpWork.Keeps.AliveConnPutOff
import TcpWork.Keeps.ConnConnClearLimitedTransmit
import TcpWork.Keeps.ArriveConnPassiveBackToListen
import TcpWork.Keeps.AliveConnDeleteTimedOut
import TcpWork.Keeps.OutputConnBackoffWaitingFirst
import TcpWork.Keeps.OutputConnTimeoutCounted
import TcpWork.Keeps.AssembleRunsClear
import TcpWork.Keeps.ConnConnRefreshColdMask
import FictionetLayerTcpCounted.output_Conn_retransmit_timeout

/-! # What `output.Conn.retransmit_timeout` keeps of the row

On a retransmission timeout the row gives up (back to LISTEN, or closed),
backs off for a first segment, or empties the scoreboard and goes back to
SND.UNA. It grows no table and raises no open span:
`output.Conn.retransmit_timeout.keeps` reads it off the twin's run
(`keep_walk`), and `shrinks_retransmit_timeout` states it of the translated
function. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.retransmit_timeout.keeps {B : Type _} {E : Type _} (coreconvertAsRefBSliceU8Inst : core.convert.AsRef
  B (Slice Std.U8)) (coreconvertAsMutBSliceU8Inst : core.convert.AsMut B (Slice
  Std.U8)) (coreconvertAsRefESliceRunInst : core.convert.AsRef E (Slice
  assemble.Run)) (coreconvertAsMutESliceRunInst : core.convert.AsMut E (Slice
  assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : conn.Conn B E) (c : Nat)
    (h : (output.Conn.retransmit_timeout coreconvertAsRefBSliceU8Inst coreconvertAsMutBSliceU8Inst coreconvertAsRefESliceRunInst coreconvertAsMutESliceRunInst self now).run = ok (out, c)) :
    Shrinks self out := by
  unfold output.Conn.retransmit_timeout at h
  keep_walk h

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem shrinks_retransmit_timeout {self out : conn.Conn B E} {now : Std.U64}
    (h : _root_.fictionet_layer_tcp.output.Conn.retransmit_timeout i1 i2 i3 i4 self now = ok out) :
    Shrinks self out := by
  obtain ⟨c, hc⟩ := (output.Conn.retransmit_timeout.erase i1 i2 i3 i4 self now out).mp h
  exact output.Conn.retransmit_timeout.keeps _ _ _ _ self now out c hc

end fictionet_layer_tcp.Counted
