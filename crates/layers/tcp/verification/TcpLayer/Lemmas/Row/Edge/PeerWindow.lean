import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.OfSynSpec

/-! # The window of a segment, read by the log and by the row -/

open Aeneas Aeneas.Std
open TcpProtoSpec TcpProtoSpec.HostForm
open fictionet_layer_tcp
open TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerTopCloseArriveClosingGoMatch

/-- The log's reading of the peer's window is the native one: the window of a segment with SYN is
not scaled (RFC 7323 section 2.2). -/
theorem peerWindow_offered {sg : arrive.Seg} {s : Segment} (rel : SegRel sg s) (shift : U8) :
    peerWindow s shift.val = TcpEffect.offeredWindow shift sg := by
  have field : s.header.window.toNat = sg.window.val := by
    have small : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
    rw [rel.window, UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt small
  rw [TcpLayerTopCloseArriveAckOfSynSpec.offeredWindow_flags, ← rel.flags, ← field]
  rfl

end TcpLayerTopCloseArriveClosingGoMatch
