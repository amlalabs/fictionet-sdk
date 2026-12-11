import FictionetStackCounted.tx_drain_udp_pulls_loop
import CoreProofs.Lemmas.CountedBound
import UdpLayer.Step.Driven.SendError

/-! # Work of draining the ordinary UDP completion -/

open Aeneas Aeneas.Std Result Counted
open fictionet_layer_udp UdpLayerSim UdpLayerRfc UdpQueue
set_option autoImplicit false

namespace fictionet_stack.Counted

variable {M B P R AD : Type} (mem : memory.Memory M B P R AD)

private theorem drain_udp_inactive (udp : Udp M B P R AD) (now : U64) :
    Bounded (tx.drain_udp_pulls_loop mem udp now false) 0 := by
  rw [tx.drain_udp_pulls_loop]
  exact Bounded.pure udp

private theorem drain_udp_empty (udp : Udp M B P R AD) (now : U64)
    (empty : udp.send_error = none) :
    Bounded (tx.drain_udp_pulls_loop mem udp now true) 1 := by
  rw [tx.drain_udp_pulls_loop]
  simp only [↓reduceIte, empty]
  have stop := drain_udp_inactive mem udp now
  bound_done

theorem tx.drain_udp_pulls_loop_ordinary_work (udp : Udp M B P R AD)
    (now : U64) (active : Bool)
    (ordinary : ∀ reason, udp.send_error = some reason → udp.send_error_at ≠ UNFIT) :
    Bounded (tx.drain_udp_pulls_loop mem udp now active) 3 := by
  cases active with
  | false => exact (drain_udp_inactive mem udp now).mono (by decide)
  | true =>
    cases error : udp.send_error with
    | none => exact (drain_udp_empty mem udp now error).mono (by decide)
    | some reason =>
      have fit := ordinary reason error
      rw [tx.drain_udp_pulls_loop]
      simp only [↓reduceIte, error]
      unfold fictionet_layer_udp.Counted.Udp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8FromUdpUsizeSharedASliceU8IcmpMessagePortUnreachableDatagramSharedASliceU8RecvErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
      simp only [error, fit, ↓reduceIte]
      have stop := drain_udp_empty mem { udp with send_error := none } now rfl
      bound_done

theorem tx.drain_udp_pulls_ordinary_work (udp : Udp M B P R AD) (now : U64)
    (ordinary : ∀ reason, udp.send_error = some reason → udp.send_error_at ≠ UNFIT) :
    Bounded (tx.drain_udp_pulls mem udp now) 4 := by
  unfold tx.drain_udp_pulls
  have loop := tx.drain_udp_pulls_loop_ordinary_work mem udp now true ordinary
  bound_done

/-- A state related by the UDP invariant satisfies the ordinary completion premise. -/
private theorem drain_udp_sim_ordinary {c : Cfg} {udp : Udp M B P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c udp q ups n) :
    ∀ reason, udp.send_error = some reason → udp.send_error_at ≠ UNFIT := by
  intro reason error
  rcases hs.config.send_error with h | h
  · rw [error] at h; cases h
  · exact h

theorem tx.drain_udp_pulls_loop_work {c : Cfg} {udp : Udp M B P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c udp q ups n)
    (now : U64) (active : Bool) :
    Bounded (tx.drain_udp_pulls_loop mem udp now active) 3 :=
  tx.drain_udp_pulls_loop_ordinary_work mem udp now active (drain_udp_sim_ordinary mem hs)

theorem tx.drain_udp_pulls_work {c : Cfg} {udp : Udp M B P R AD}
    {q : Udp.Host.Run} {ups : List Up'} {n : Usize} (hs : Sim mem c udp q ups n)
    (now : U64) : Bounded (tx.drain_udp_pulls mem udp now) 4 :=
  tx.drain_udp_pulls_ordinary_work mem udp now (drain_udp_sim_ordinary mem hs)

end fictionet_stack.Counted
