import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.IdleWake
import TcpLayer.Top.Calls.Relation

/-! # `Tcp::idle_wake`

The stack reads it where TCP's part of a poll ends, to leave TCP alone until then: an answer that is not 0 is
the wake of `Layer::wake`, for a table of any size, and 0 has one of the reasons `TcpEffect.NoIdleWake` lists. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostCalls TcpLayerTopInv TcpLayerTopJoin

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s : Tcp M Bf Rn Rw Ow} {log : List TcpSettleEv} {h : List LayerEvSettle}

/-- `Tcp::idle_wake` returns. An answer that is not 0 is the wake, and says that the host has nothing to do
before it; 0 has a reason. -/
theorem idle_wake_eq_wake
    (rows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    {count : Usize} (counted : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count) :
    ∃ w, Tcp.idle_wake mem s = ok w ∧
      (w ≠ 0#u64 → TcpEffect.IdleWake mem s count w ∧ (tcpTakes mem).LayerInst.wake s = ok w) ∧
      (w = 0#u64 → TcpEffect.NoIdleWake mem s count) := by
  obtain ⟨w, run, wake, reason⟩ := TcpEffect.Tcp.idle_wake_spec rows s counted
  exact ⟨w, run, fun nonzero => (wake nonzero).imp_right (TcpEffect.Tcp.layer_wake_eq mem s).trans, reason⟩

/-- So it is in every state the host reaches. -/
theorem idleWake (rel : TcpRel mem laws config key cookieKey deviceMtu s log h) :
    ∃ w count, Tcp.idle_wake mem s = ok w ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count ∧
      (w ≠ 0#u64 → TcpEffect.IdleWake mem s count w ∧ (tcpTakes mem).LayerInst.wake s = ok w) ∧
      (w = 0#u64 → TcpEffect.NoIdleWake mem s count) := by
  obtain ⟨_, _, base, _⟩ := rel
  obtain ⟨_, _, rows, _⟩ := base.witness
  obtain ⟨count, counted, _⟩ := rows.1.count_ok
  obtain ⟨w, run, rest⟩ := idle_wake_eq_wake laws.rows counted
  exact ⟨w, count, run, counted, rest⟩

end TcpTop
