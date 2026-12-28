import FictionetLayerTcpCounted.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_deferred
import TcpLayer.Effect.Conn.SetRetransmit
import TcpLayer.Effect.Output.ArmDeferredFirst
import TcpWork.Calls.AliveConnPutOff
import TcpWork.Calls.TcpTakeOwed
import TcpWork.Hosts.StepClockRows

/-! # Work of `deferred`

The clock stepped, the chosen row's first segment and the text it holds back timed, and its segment put off
(`alive.Conn.put_off.work`), a fixed number of steps. An owed reset is put off in fewer, or at the last clock taken
from the ring's `O` places (`Tcp.take_owed.work`). A row whose first segment is put off now starts no wait for
text, so the two timers together take the steps of one (`arm_then_wait`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

section
variable {B E : Type} (i1 : core.convert.AsRef B (Slice Std.U8)) (i2 : core.convert.AsMut B (Slice Std.U8))
  (i3 : core.convert.AsRef E (Slice assemble.Run)) (i4 : core.convert.AsMut E (Slice assemble.Run))

private theorem arm_unchanged {row : conn.Conn B E} {plan : output.Plan} (now : Std.U64)
    (off : TcpEffect.armDeferredEligible row plan = false) :
    Bounded (output.Conn.arm_deferred_first i1 i2 i3 i4 row plan now) 1 := by
  unfold output.Conn.arm_deferred_first
  cases handoff : row.incarnation.retrans.first_handoff <;> cases state : row.incarnation.state <;>
    simp only [TcpEffect.armDeferredEligible, TcpEffect.armDeferredActiveState, handoff, state] at off ⊢ <;>
    bound_walk <;> bound_prep <;> first | scalar_tac | simp_all [Std.lift]

private theorem no_wait {row : conn.Conn B E} (handoff : row.incarnation.retrans.first_handoff = .Deferred) :
    Bounded (output.Conn.start_wait i1 i2 i3 i4 row) 1 := by
  unfold output.Conn.start_wait
  simp only [handoff]
  bound_done

private theorem arm_then_wait (row : conn.Conn B E) (plan : output.Plan) (now : Std.U64) :
    Bounded (C.bind (output.Conn.arm_deferred_first i1 i2 i3 i4 row plan now) (output.Conn.start_wait i1 i2 i3 i4))
      38 := by
  cases off : TcpEffect.armDeferredEligible row plan with
  | false => exact ((arm_unchanged i1 i2 i3 i4 now off).bind (output.Conn.start_wait.bounded i1 i2 i3 i4)).mono (by decide)
  | true =>
    refine (Bounded.bind_dep (output.Conn.arm_deferred_first.bounded i1 i2 i3 i4 row plan now)
      fun armed c run => no_wait i1 i2 i3 i4 ?_).mono (by decide)
    cases (TcpEffect.arm_deferred_first_effect i1 i2 i3 i4 row plan now armed).mp
      ((output.Conn.arm_deferred_first.erase i1 i2 i3 i4 row plan now armed).mpr ⟨c, run⟩) with
    | unchanged not_elig => exact absurd (off.symm.trans not_elig) (by decide)
    | armed _ _ set_ok =>
      rw [conn.Conn.set_retransmit_eq] at set_ok
      rw [← Library.ok_inj set_ok]
      rfl
end

theorem Tcp.deferred_chosen.work {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) :
    Bounded (Tcp.deferred_chosen mem self now) (63 + 6 * O) := by
  have places : ∀ e s1 c, (Tcp.step_clock mem self now).run = ok ((e, s1), c) →
      ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut s1.owed = ok (places, back) →
        places.length ≤ O :=
    fun e s1 c stepped => Tcp.step_clock_owed mem self now e s1 c stepped ▸ hO
  have mark := @alive.Conn.put_off.work Bf Rn
  obtain ⟨timed, bounded, joined⟩ : ∃ timed : conn.Conn Bf Rn → output.Plan → Std.U64 → C (conn.Conn Bf Rn),
      (∀ row plan now, Bounded (timed row plan now) 38) ∧
      ∀ row plan now (rest : conn.Conn Bf Rn → C (Rw × output.Built)),
        C.bind (output.Conn.arm_deferred_first mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst row plan now)
          (fun armed => C.bind (output.Conn.start_wait mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst armed) rest) = C.bind (timed row plan now) rest :=
    ⟨_, arm_then_wait _ _ _ _, fun _ _ _ _ => (c_bind_assoc _ _ _).symm⟩
  unfold Tcp.deferred_chosen
  generalize @alive.Conn.put_off Bf Rn = put at mark ⊢
  simp only [joined]
  bound_done

theorem Tcp.deferred.work {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)
    (self : Tcp M Bf Rn Rw Ow) {O : Nat}
    (hO : ∀ places back, mem.coreconvertAsMutSelf_OwedSliceOwedInst.as_mut self.owed = ok (places, back) →
      places.length ≤ O)
    (now : Std.U64) :
    Bounded (Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred mem self now) (64 + 6 * O) :=
  (Bounded.bind_tick (Tcp.deferred_chosen.work mem self hO now)).mono (by omega)

end fictionet_layer_tcp.Counted
