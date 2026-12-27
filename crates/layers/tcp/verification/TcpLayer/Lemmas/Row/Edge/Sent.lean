import TcpLayer.Lemmas.Row.Edge.Offer
import TcpProtoSpec.ZeroWindow

/-! # A segment sent keeps the window and the highest edge

RFC 9293 section 3.10.7.4 takes SND.WND from the segments of the peer only. -/

open Aeneas Aeneas.Std
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerEdge

theorem wnd_snoc_sent (a : Agreed) (p : List Event) (t : Tx) :
    (sndState a (p ++ [.sent t])).wnd = (sndState a p).wnd := by
  rw [ZeroWindow.sndState_append]
  unfold sndStep
  dsimp only
  split
  · rfl
  · split
    · split <;> rfl
    · rfl

end TcpLayerEdge

namespace TcpLayerTopInv

theorem EdgeSync.snoc_sent {a : Agreed} {p : List Event} {t : Tx} {iss una wl2 window taken edge : U64}
    (old : EdgeSync iss una wl2 window taken edge (sndState a p).wnd (maxOfferedEdge a p)) :
    EdgeSync iss una wl2 window taken edge (sndState a (p ++ [.sent t])).wnd
      (maxOfferedEdge a (p ++ [.sent t])) := by
  rw [TcpLayerEdge.wnd_snoc_sent, TcpLayerEdge.maxOfferedEdge_not_received (fun _ same => by cases same)]
  exact old

end TcpLayerTopInv
