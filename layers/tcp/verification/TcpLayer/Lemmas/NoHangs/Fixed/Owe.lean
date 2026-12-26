import TcpLayer.Lemmas.NoHangs.Fixed.HostKept
import TcpLayer.Lemmas.NoHangs.Fixed.Store
import TcpLayer.Lemmas.Queue.ChooseLenQueue
import TcpLayer.Effect.Tcp.QueueOwed
import TcpLayer.Effect.Tcp.OweWithTs
import TcpLayer.Effect.Tcp.FlushRowReset
import TcpLayer.Effect.Tcp.StepClock

/-! # Owing a reset keeps the arena counts

`queue_owed` writes the owed arena through `as_mut`, a slice of the length it
read (`Slice.update` keeps the length) with the first reset still first, and writes no row; `owe_with_ts` owes
through it; `flush_row_reset` writes its row back, its send buffer as it was, and owes
the row's reset;
`step_clock` moves the clock alone. Each keeps `HostKept`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNoHangs

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s₁ : Tcp M Bf Rn Rw Ow}

theorem queue_owed_kept (laws : TcpStorageLaws mem) {s : Tcp M Bf Rn Rw Ow} {o : Owed}
    {r : Bool × Tcp M Bf Rn Rw Ow}
    (h : Tcp.queue_owed mem s o = ok r) (lives : PlainHost mem s → o.hop_limit ≠ some 0#u8) (hq : HostKept mem s₁ s) :
    HostKept mem s₁ r.2 := by
  obtain ⟨places, _, read, again, back⟩ := laws.owed s.owed
  cases (TcpEffect.queue_owed_effect mem s o r).mp h with
  | full asMut _ =>
    refine ⟨hq.table, (owedPlaces_back laws asMut rfl rfl).trans hq.owed, hq.time, fun on =>
      ⟨(hq.reset on).1, fun owed first => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans asMut)
    obtain ⟨some_, _, read', at_⟩ := (hq.reset on).2 owed first
    obtain rfl := Library.ok_inj (read.symm.trans read')
    exact ⟨some_, _, back _ rfl, at_⟩
  | @queued _ written _ tail slot _ asMut room sum wrap write grow =>
    refine ⟨hq.table, (owedPlaces_back laws asMut (TcpLayerQueue.update_len write) rfl).trans hq.owed, hq.time,
      fun on => ⟨(hq.reset on).1, fun owed first => ?_⟩⟩
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans asMut)
    obtain ⟨some_, _, read', at_⟩ := (hq.reset on).2 owed first
    obtain rfl := Library.ok_inj (read.symm.trans read')
    have start : s.owed_start.val < places.val.length := (List.getElem?_eq_some_iff.mp at_).1
    have total := TcpLayerArrive.add_ok _ _ _ sum
    have len := TcpLayerArrive.add_ok _ _ _ grow
    have other : slot.val ≠ s.owed_start.val := by
      unfold TcpEffect.wrapAt at wrap
      split at wrap
      · have := TcpLayerArrive.sub_ok _ _ _ wrap
        scalar_tac
      · obtain rfl := Library.ok_inj wrap
        scalar_tac
    refine ⟨by rw [len]; omega, _, back _ (TcpLayerQueue.update_len write), ?_⟩
    have inside : slot.val < places.length := by
      by_contra outside
      unfold Slice.update at write
      rw [show places.val[slot.val]? = none from List.getElem?_eq_none (by simpa [Slice.length] using outside)] at write
      simp at write
    obtain ⟨_, again, rfl⟩ := Library.ok_of_spec (Slice.update_spec places slot o inside)
    obtain rfl := Library.ok_inj (again.symm.trans write)
    simpa [List.getElem?_set_ne other] using at_

theorem owe_with_ts_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {ends : conn.Ends}
    {reply : arrive.Reply}
    {tos : U8} {hop : Option U8} {tsP : Bool} {tsV tsE : U32}
    (h : Tcp.owe_with_ts mem s ends reply tos hop tsP tsV tsE = ok s') (lives : PlainHost mem s → hop ≠ some 0#u8)
    (hq : HostKept mem s₁ s) :
    HostKept mem s₁ s' := by
  rcases (TcpEffect.owe_with_ts_effect mem s ends reply tos hop tsP tsV tsE s').mp h with
    _ | _ | ⟨_, q⟩ | ⟨_, q⟩
  · exact hq
  · exact hq.of_frame (.refl _)
  · exact queue_owed_kept laws ((TcpEffect.queue_owed_effect mem _ _ _).mpr q) lives hq
  · exact queue_owed_kept laws ((TcpEffect.queue_owed_effect mem _ _ _).mpr q) (fun plain => lives { plain with })
      (hq.of_frame (.refl _))

theorem flush_row_reset_kept (laws : TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow} {at_ : Usize}
    (h : Tcp.flush_row_reset mem s at_ = ok s') (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  cases (TcpLayerFlushRowReset.flush_row_reset_effect mem s at_ s').mp h with
  | vacant slot => exact hq.of_frame (.none laws slot)
  | quiet slot _ => exact hq.of_frame (.some laws slot (.same rfl rfl rfl))
  | owed slot _ owe =>
    exact owe_with_ts_kept laws owe
      (hq.of_frame (.some laws slot (.same rfl rfl rfl)))

theorem step_clock_kept {s s' : Tcp M Bf Rn Rw Ow} {now t : U64}
    (h : Tcp.step_clock mem s now = ok (t, s')) (hq : HostKept mem s₁ s) : HostKept mem s₁ s' := by
  rw [TcpLayerStepClock.step_clock_ite] at h
  split at h <;> (obtain ⟨-, rfl⟩ := Library.ok_pair_inj h; exact hq.of_frame (.refl _))

end TcpLayerNoHangs
