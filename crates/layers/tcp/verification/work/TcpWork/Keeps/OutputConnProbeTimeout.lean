import FictionetLayerTcpCounted.output_Conn_probe_timeout
import TcpWork.Explore.KeepWalk
import TcpWork.Explore.Shrinks
import TcpWork.Keeps.OutputConnTimeoutCounted

/-! # What `output.Conn.probe_timeout` keeps of the row

A timeout of the probes is counted, which may end the row, or a probe is owed. It grows no table and raises no
open span. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem output.Conn.probe_timeout.keeps {B : Type _} {E : Type _} (i1 : core.convert.AsRef B (Slice Std.U8))
    (i2 : core.convert.AsMut B (Slice Std.U8)) (i3 : core.convert.AsRef E (Slice assemble.Run))
    (i4 : core.convert.AsMut E (Slice assemble.Run)) (self : conn.Conn B E) (now : Std.U64)
    (out : Bool × conn.Conn B E) (c : Nat)
    (h : (output.Conn.probe_timeout i1 i2 i3 i4 self now).run = ok (out, c)) : Shrinks self out.2 := by
  unfold output.Conn.probe_timeout at h
  keep_walk h

theorem shrinks_probe_timeout {B E : Type} {i1 : core.convert.AsRef B (Slice Std.U8)}
    {i2 : core.convert.AsMut B (Slice Std.U8)} {i3 : core.convert.AsRef E (Slice assemble.Run)}
    {i4 : core.convert.AsMut E (Slice assemble.Run)} {self : conn.Conn B E} {now : Std.U64} {out : Bool × conn.Conn B E}
    (h : _root_.fictionet_layer_tcp.output.Conn.probe_timeout i1 i2 i3 i4 self now = ok out) :
    Shrinks self out.2 := by
  obtain ⟨c, hc⟩ := (output.Conn.probe_timeout.erase i1 i2 i3 i4 self now out).mp h
  exact output.Conn.probe_timeout.keeps _ _ _ _ self now out c hc

end fictionet_layer_tcp.Counted
