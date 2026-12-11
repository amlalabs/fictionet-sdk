import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Lemmas.NoHangs.Fixed.Store
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.StepClock

/-! # Owing a reset keeps the arena counts

`queue_owed` writes the owed arena through `as_mut`, a slice of the length it
read (`Slice.update` keeps the length), and writes no row; `owe_with_ts` owes
through it; `flush_row_reset` writes its row back, its send buffer as it was, and owes
the row's reset;
`step_clock` moves the clock alone. Each keeps `Fixed`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

/-- `queue_owed` keeps the owed places and writes no row. -/
theorem queue_owed_owed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {o : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow}
    (h : Tcp.queue_owed mem s o = ok r) :
    r.2.rows = s.rows ∧ owedPlaces mem r.2 = owedPlaces mem s := by
  cases (TcpEffect.queue_owed_effect mem s o r).mp h with
  | full asMut _ => exact ⟨rfl, owedPlaces_back laws asMut rfl rfl⟩
  | queued asMut _ _ _ write _ =>
    exact ⟨rfl, owedPlaces_back laws asMut (TcpLayerQueue.update_len write) rfl⟩

theorem queue_owed_fixed (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {o : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow}
    (h : Tcp.queue_owed mem s o = ok r) (hq : Fixed mem s₁ s) : Fixed mem s₁ r.2 :=
  hq.of_owed (by rw [(queue_owed_owed laws h).1]) (queue_owed_owed laws h).2
    (by rw [(queue_owed_owed laws h).1])

/-- `owe_with_ts` keeps the owed places and writes no row. -/
theorem owe_with_ts_owed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsP : Bool} {tsV tsE : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsP tsV tsE = ok s') :
    s'.rows = s.rows ∧ owedPlaces mem s' = owedPlaces mem s := by
  rcases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsP tsV tsE s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, owedPlaces_congr rfl⟩
  all_goals exact queue_owed_owed laws ((TcpEffect.queue_owed_effect mem _ _ _).mpr q)

theorem owe_with_ts_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsP : Bool} {tsV tsE : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsP tsV tsE = ok s') (hq : Fixed mem s₁ s) :
    Fixed mem s₁ s' :=
  hq.of_owed (by rw [(owe_with_ts_owed laws h).1]) (owe_with_ts_owed laws h).2
    (by rw [(owe_with_ts_owed laws h).1])

theorem flush_row_reset_fixed (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (h : Tcp.flush_row_reset mem s at_ = ok s') (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s').mp h with
  | vacant slot => exact hq.of_frame (count_none laws slot) rfl (ticks_none laws slot)
  | quiet slot _ => exact hq.of_frame (count_some laws slot _) rfl (ticks_some laws slot rfl)
  | owed slot _ owe =>
    exact owe_with_ts_fixed laws owe
      (hq.of_frame (count_some laws slot _) rfl (ticks_some laws slot rfl))

theorem step_clock_fixed {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (h : Tcp.step_clock mem s now = ok (t, s')) (hq : Fixed mem s₁ s) : Fixed mem s₁ s' := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq.of_frame rfl rfl rfl)

end TcpLayerNoHangs
