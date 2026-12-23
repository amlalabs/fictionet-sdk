import TcpLayer.Effect.Arrive.ArriveOpenGeneralWith.Run
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.TextSeg

/-! # What a processed segment with SYN says of its row

A segment with SYN goes past the fourth check only when it is old, on a SYN-RECEIVED row that would
go back to LISTEN (`TcpEffect.OpenReads.synEnds`). `OldSyn` states that with what such a row has:
no octets held, and its urgent pointer not below RCV.NXT. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopDataGeneralRx

set_option autoImplicit false

namespace TcpLayerOldSyn

variable {B E : Type}

/-- The segment `s` with SYN, read as `sg`, is old on the SYN-RECEIVED row `c`. -/
structure OldSyn (c : conn.Conn B E) (sg : arrive.Seg) (s : Segment) : Prop where
  /-- It is in the receive window: the allowance for a zero window is for segments without SYN. -/
  inWindow : rxInWin c s = true
  /-- Its number is below RCV.NXT. -/
  old : TcpLayerAcceptable.lifted c.recv.next.val sg.seq.val < c.recv.next.val
  state : c.state = .SynReceived
  /-- A reset would take the row back to LISTEN. -/
  passive : TcpLayerReturnsToListen.returnsToListen c = true
  empty : c.recv_buffer.len.val = 0
  urgent : c.recv.next.val ≤ c.recv.urgent.val

/-- A processed segment has no SYN, or is an old SYN. -/
abbrev PastSyn (c : conn.Conn B E) (sg : arrive.Seg) (s : Segment) : Prop :=
  s.header.flags.syn = true → OldSyn c sg s

theorem past_of_no_syn {c : conn.Conn B E} {sg : arrive.Seg} {s : Segment}
    (noSyn : s.header.flags.syn = false) : PastSyn c sg s :=
  fun syn => absurd (noSyn.symm.trans syn) (by decide)

/-- A processed segment outside the window has no SYN. -/
theorem PastSyn.no_syn {c : conn.Conn B E} {sg : arrive.Seg} {s : Segment} (past : PastSyn c sg s)
    (outside : rxInWin c s = false) : s.header.flags.syn = false := by
  cases syn : s.header.flags.syn
  · rfl
  · exact absurd ((past syn).inWindow.symm.trans outside) (by decide)

end TcpLayerOldSyn
