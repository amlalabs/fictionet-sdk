import FictionetLayerTcpCounted.Tcp_choose_rows_cold_loop
import FictionetLayerTcpCounted.Tcp_maybe_clear_deferred
import FictionetLayerTcpCounted.Tcp_next_owed_loop
import TcpLayer.Effect.Tcp.NextOwed
import TcpLayer.Lemmas.NoHangs.Fixed.Frame
import TcpLayer.Lemmas.Queue.OwedKeeps
import TcpWork.Explore.Rows
import TcpWork.Hosts.StepClockRows

/-! # Choosing keeps the owed ring's places

A step of `Tcp.choose_len` may queue a reset and pass over one that waits. The ring keeps its places. -/

open Aeneas Aeneas.Std Result Counted
open TcpLayerNoHangs (owedPlaces owedPlaces_back owedPlaces_congr)

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}

private theorem places_keeper (laws : TcpLayerTopInv.TcpStorageLaws mem) (places : Nat) :
    TcpLayerQueue.OwedOnly mem (fun s => owedPlaces mem s = places) where
  frame _ _ before same _ _ _ := (owedPlaces_congr same).trans before
  owe run before := by
    refine Eq.trans ?_ before
    rcases (TcpEffect.owe_with_ts_effect mem _ _ _ _ _ _ _ _ _).mp run with _ | _ | ⟨_, queued⟩ | ⟨_, queued⟩
    · rfl
    · rfl
    all_goals
      cases queued with
      | full lent _ => exact owedPlaces_back laws lent rfl rfl
      | queued lent _ _ _ write _ => exact owedPlaces_back laws lent (TcpLayerQueue.update_len write) rfl

theorem Tcp.step_clock.keeps_places {s : Tcp M Bf Rn Rw Ow} {now e : Std.U64} {out : Tcp M Bf Rn Rw Ow} {c : Nat}
    (run : (Tcp.step_clock mem s now).run = ok ((e, out), c)) : owedPlaces mem out = owedPlaces mem s :=
  owedPlaces_congr (Tcp.step_clock_owed mem s now e out c run)

theorem Tcp.maybe_clear_deferred.keeps_places (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {s out : Tcp M Bf Rn Rw Ow} {now : Std.U64} {c : Nat}
    (run : (Tcp.maybe_clear_deferred mem s now).run = ok (out, c)) : owedPlaces mem out = owedPlaces mem s :=
  TcpLayerQueue.maybe_clear_deferred_keeps (places_keeper laws _) s out now rfl
    ((Tcp.maybe_clear_deferred.erase mem s now _).mpr ⟨_, run⟩)

theorem Tcp.offer.keeps_places (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {at_ : Std.Usize} {now : Std.U64} {out : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (run : (Tcp.offer mem s at_ now).run = ok (out, c)) : owedPlaces mem out.2 = owedPlaces mem s :=
  TcpLayerQueue.offer_keeps (places_keeper laws _) s at_ now out.1 out.2 rfl
    ((Tcp.offer.erase mem s at_ now _).mpr ⟨_, run⟩)

theorem Tcp.choose_rows_cold.keeps_places (laws : TcpLayerTopInv.TcpStorageLaws mem)
    {s : Tcp M Bf Rn Rw Ow} {now : Std.U64} {reply : Bool} {out : Option (Std.Usize × Std.Usize) × Tcp M Bf Rn Rw Ow} {c : Nat}
    (run : (Tcp.choose_rows_cold mem s now reply).run = ok (out, c)) : owedPlaces mem out.2 = owedPlaces mem s :=
  TcpLayerQueue.choose_rows_cold_keeps (places_keeper laws _) s now reply out.1 out.2 rfl
    ((Tcp.choose_rows_cold.erase mem s now reply _).mpr ⟨_, run⟩)

/-- It writes neither the rows nor the ring. -/
theorem Tcp.next_owed.keeps {s : Tcp M Bf Rn Rw Ow} {out : Option Std.Usize × Tcp M Bf Rn Rw Ow} {c : Nat}
    (run : (Tcp.next_owed mem s).run = ok (out, c)) :
    TableKeeps mem s.rows out.2.rows ∧ owedPlaces mem out.2 = owedPlaces mem s := by
  obtain ⟨answer, after⟩ := out
  cases TcpEffect.Tcp.next_owed_run ((Tcp.next_owed.erase mem s _).mpr ⟨_, run⟩) <;>
    exact ⟨TableKeeps.refl _, owedPlaces_congr rfl⟩

end fictionet_layer_tcp.Counted
