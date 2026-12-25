import TcpLayer.Lemmas.Late.ByClock
import TcpLayer.Lemmas.Late.Clock
import TcpLayer.Lemmas.Late.Connection
import TcpLayer.Top.Calls.OpenNow
import TcpLayer.Top.Calls.Relation

/-! # No reading of the log is ahead of the host's clock

What `Top/Wake/InTime.lean` counts from: the segments sent and received, the user calls, and the time
TIME-WAIT started or started again. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopJoin TcpLayerLetGo

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List TcpSettleEv} {h : List LayerEvSettle}

/-- The latest time in the RFC log is the time held by the TCP host. -/
theorem latest_eq_host_clock (rel : TcpRel mem laws config key cookieKey deviceMtu s l h) :
    (tcpForm config key cookieKey deviceMtu).latest l = s.clock.val := by
  simpa only [Rfc.clock, show callTime 0#u64 = 0 from rfl, Nat.zero_max, Nat.max_zero]
    using clock_of_rel rel 0#u64

theorem log_by_clock (rel : TcpRel mem laws config key cookieKey deviceMtu s l h)
    {cs : Nat → List (Inc Msg)}
    (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog (project l)) cs (tcpCookieTags cookieKey))
    {nm : Nat} (named : nm ∈ names (toHostLog (project l))) {c : Inc Msg} {log : List (Ev Msg)}
    (now_ : current (cs nm) (subLog nm (toHostLog (project l))).length = some (c, log)) :
    (∀ x more, .sent x more ∈ entries log → x.t ≤ s.clock.val) ∧
      (∀ x more, .received x more ∈ entries log → x.t ≤ s.clock.val) ∧
      (∀ at_ call, .user at_ call ∈ entries log → at_ ≤ s.clock.val) ∧
      twAnchor c.agreed (proj (entries log)) ≤ s.clock.val := by
  obtain ⟨-, _, inv, -⟩ := rel
  obtain ⟨member, rfl⟩ := open_now reads named now_
  exact ⟨fun _ _ there => moves_by_clock inv.toRel reads named member there trivial,
    fun _ _ there => moves_by_clock inv.toRel reads named member there trivial,
    fun _ _ there => moves_by_clock inv.toRel reads named member there trivial,
    anchor_by_clock inv.toRel reads named member⟩

end TcpTop
