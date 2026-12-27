import TcpLayer.Lemmas.Row.Edge.Offer
import TcpLayer.Lemmas.Close.Helpers.StateOfSnocAbortRstTcbs

/-! # The window fields before our SYN goes

With no SYN of ours in the log there is no SND.WND and no edge, whatever window the row keeps from
the SYN of the peer. -/

open Aeneas Aeneas.Std
open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopInv

theorem EdgeSync.of_no_syn {a : Agreed} {p : List Event} {iss una wl2 window taken edge : U64}
    (unsent : ourSyns p = []) (low : edge.val ≤ 4294967296) (small : taken.val ≤ 1073725440)
    (unacked : una.val ≤ iss.val) :
    EdgeSync iss una wl2 window taken edge (sndState a p).wnd (maxOfferedEdge a p) := by
  rw [TcpLayerTopCloseHelpers.sndState_init_of_ourSyns_nil a p unsent]
  exact .of_unset (TcpLayerEdge.maxOfferedEdge_no_syn unsent) low small unacked

end TcpLayerTopInv
