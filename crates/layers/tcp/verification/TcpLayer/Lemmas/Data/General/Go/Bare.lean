import TcpLayer.Lemmas.Data.General.OpenBranch.GoReply

/-! # Which arrivals the pacing does not read

A segment in the window, or one that carries a FIN, is no bare segment outside
the window (`emptyOutside`). -/

open fictionet_layer_tcp
open TcpProtoSpec TcpLayerTopDataGeneralRx

set_option autoImplicit false

namespace TcpLayerGoReply

variable {B E : Type}

theorem emptyOutside_accept {c : conn.Conn B E} {s : Segment} (accepted : rxVerd c s = .accept) :
    emptyOutside c s = false := by
  simp [emptyOutside, rxInWin_of_accept accepted]

theorem emptyOutside_fin {c : conn.Conn B E} {s : Segment} (fin : s.header.flags.fin = true) :
    emptyOutside c s = false := by
  simp [emptyOutside, fin]

/-- The pacing withholds no reply to such a segment. -/
theorem goReplyPaced_of_answered {c : conn.Conn B E} {s : Segment}
    (answered : emptyOutside c s = false) : goReplyPaced c s = false := by
  simp [goReplyPaced, answered]

end TcpLayerGoReply
