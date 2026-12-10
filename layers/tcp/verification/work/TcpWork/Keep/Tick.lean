import FictionetLayerTcpCounted.output_Conn_backoff_waiting_first
import TcpWork.Keep.Alive
import TcpWork.Keep.EndTimeWait
import TcpWork.Keep.ListenAgain
import TcpWork.Keep.RefreshColdMask
import TcpWork.Keep.ClearLimitedTransmit

/-! # A row's tick

`output.Conn.backoff_waiting_first`, `output.Conn.retransmit_timeout` and
`output.Conn.tick` back off, clear the scoreboard, cancel the flight's
retry, or close the row: none raises what a plan reads. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
  {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
  {i4 : core.convert.AsMut E (Slice assemble.Run)}

theorem output.Conn.backoff_waiting_first.keep {self : conn.Conn B E} {now : Std.U64} {syn : Bool} {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.backoff_waiting_first i1 i2 i3 i4 self now syn).run = ok (out, c)) : Shrinks self out := by
  unfold output.Conn.backoff_waiting_first at h
  keep_chain h
  keep_close h

theorem output.Conn.retransmit_timeout.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.retransmit_timeout i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out := by
  unfold output.Conn.retransmit_timeout at h
  keep_chain h
  keep_close h

theorem output.Conn.tick.keep {self : conn.Conn B E} {now : Std.U64} {out : conn.Conn B E} {c : Nat}
    (h : (output.Conn.tick i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out := by
  unfold output.Conn.tick at h
  keep_chain h
  keep_close h

end fictionet_layer_tcp.Counted
