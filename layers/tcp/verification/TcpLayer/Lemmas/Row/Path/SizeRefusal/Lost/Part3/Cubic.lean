import TcpLayer.Lemmas.Row.Path.SizeRefusal.Due.Cubic

/-! # CUBIC's congestion-avoidance bounds across the record after a lost segment

A congestion record that keeps cwnd leaves CUBIC's congestion-avoidance
bounds (`cubicCaBounds`) as they were: only a record that lowers cwnd
resets them. So the row's `cubic_sync` clause carries over the record that
follows a lost segment's `.sent`, the row unchanged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- A congestion record that does not lower cwnd keeps `cubicCaBounds`. -/
theorem record_cubic_bounds {M : Type} (a : Agreed) (tr : List (Entry M)) (t : Nat)
    (previous current : CongestionVars)
    (prior : congestionNow tr = some previous) (kept : previous.cwnd ≤ current.cwnd) :
    cubicCaBounds a (tr ++ [.congestion t current]) = cubicCaBounds a tr := by
  unfold cubicCaBounds
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp only [prior, Nat.not_lt.mpr kept, ↓reduceIte]

/-- The row's `cubic_sync` clause carries over a congestion record that does
not lower cwnd, the row unchanged. -/
theorem record_cubic_sync {B E : Type} {row : conn.Conn B E} {mid next : Inc Msg}
    {t : Nat} {previous current : CongestionVars}
    (before : rowCubicSync row mid)
    (log : entries next.log = entries mid.log ++ [.congestion t current])
    (agreement : next.agreed = mid.agreed)
    (prior : congestionNow (entries mid.log) = some previous)
    (kept : previous.cwnd ≤ current.cwnd) :
    rowCubicSync row next := by
  have protocol : next.proto = mid.proto := by
    change proj (entries next.log) = proj (entries mid.log)
    rw [log, TcpLayerTopDataRfc.proj_append]
    exact List.append_nil _
  intro four live epoch
  obtain ⟨connected, rest⟩ := before four live epoch
  refine ⟨by rwa [agreement, protocol], ?_⟩
  rw [agreement, log, record_cubic_bounds mid.agreed (entries mid.log) t previous current prior kept]
  exact rest

end TcpLayerSizeRefusal
