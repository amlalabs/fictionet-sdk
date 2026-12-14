import TcpLayer.Top.Join.ResolutionHost.Frame
import TcpLayer.Top.Join.ResolutionHost.OpenWaiter
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.HostOpenActive
import TcpLayer.Effect.Tcp.HostOpenPassive

/-! # Passive OPEN keeps already accounted resolution waiters -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTopJoin

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

theorem waiter_flush_row_reset (laws : TcpStorageLaws mem) {s s1 : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (flush : Tcp.flush_row_reset mem s at_ = ok s1) : WaiterKept mem s s1 := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s1).mp flush with
  | vacant slot => exact .of_vacant laws slot rfl
  | quiet slot _ => exact .of_same_back laws slot rfl
  | owed slot _ owe =>
    obtain ⟨_, _, _, rfl⟩ := TcpEffect.owe_with_ts_frame mem owe
    exact .of_write laws slot rfl (Or.inl rfl)

theorem waiter_host_open_passive (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    {at_ : Usize} {port : U16} {bound : fictionet_interface_streams.tcp.TcpBound}
    {x : fictionet_interface_streams.tcp.TcpHostAnswer}
    (run : Tcp.host_open_passive mem s at_ port bound = ok (x, s')) :
    WaiterKept mem s s' := by
  cases (TcpLayerHostOpenPassive.host_open_passive_effect mem s at_ port bound x s').mp run with
  | vacant | refused | busy => exact .refl s
  | gone _ _ _ flush _ slot =>
    exact (waiter_flush_row_reset laws flush).trans (.of_vacant laws slot rfl)
  | opened _ _ _ flush _ slot _ opened =>
    have cleared := congrArg Prod.snd ((TcpEffect.open_passive_waiter opened).2 rfl)
    exact (waiter_flush_row_reset laws flush).trans (.of_write laws slot rfl (Or.inr cleared))
  | failed _ _ _ flush _ slot _ failed _ =>
    have same := (TcpEffect.open_passive_waiter failed).1 _ rfl
    exact (waiter_flush_row_reset laws flush).trans
      (.of_write laws slot rfl (Or.inl (congrArg TcpEffect.waiter same)))

end TcpLayerTopJoin
