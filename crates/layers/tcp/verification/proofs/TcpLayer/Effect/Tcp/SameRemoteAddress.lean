import FictionetLayerTcp.Groups.same_remote_address
import TcpLayer.Top.CallForm.NetworkAddrs

/-! # `same_remote_address`, the one place proofs read it -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- It compares the remote addresses of two ends. -/
theorem same_remote_address_eq (a b : conn.Ends) :
    same_remote_address a b =
      ok (decide (TcpLayerTop.remoteAddrOf a.network = TcpLayerTop.remoteAddrOf b.network)) := by
  unfold same_remote_address
  cases a.network <;> cases b.network <;>
    simp [TcpLayerTop.remoteAddrOf, UScalar.eq_equiv_bv_eq]

end TcpEffect
