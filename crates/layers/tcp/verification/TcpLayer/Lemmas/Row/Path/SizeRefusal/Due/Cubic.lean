import TcpLayer.Lemmas.Handshake.Arrive.Icmp.End.Path.Cong

/-! # CUBIC's congestion-avoidance bounds after a size refusal's path report

The ICMP version, `cubic_bounds_after_path_report`, takes the suffix `.icmp`,
the path event, then the congestion record. A size refusal logs no `.icmp`:
the path event and the congestion record that keeps the window. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopHandshakeArriveIcmpEnd

set_option autoImplicit false

namespace TcpLayerSizeRefusal

theorem cubic_bounds_after_size_report {M : Type}
    (a : Agreed) (tr : List (Entry M)) (reportAt : Nat)
    (path : Event) (prior recorded : CongestionVars)
    (read : congestionNow tr = some prior) (cwnd : recorded.cwnd = prior.cwnd) :
    cubicCaBounds a ((tr ++ [.wire path]) ++ [.congestion reportAt recorded]) =
      cubicCaBounds a tr := by
  have pathRead : congestionNow (tr ++ [.wire path]) = some prior := by
    rw [TcpLayerTopCloseArriveOpenFinRfc.congestionNow_snoc_nonCong
        tr (.wire path) (fun _ _ => nofun) (fun _ _ => nofun)]
    exact read
  have reportKept : cubicCaBounds a ((tr ++ [.wire path]) ++ [.congestion reportAt recorded]) =
      cubicCaBounds a (tr ++ [.wire path]) := by
    unfold cubicCaBounds
    rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [pathRead, cwnd, Nat.lt_irrefl, ↓reduceIte]
  rw [reportKept, cubicCaBounds_snoc_quiet a tr (.wire path)
      (fun _ _ => nofun) (fun _ _ => nofun) (fun _ => nofun)]

end TcpLayerSizeRefusal
