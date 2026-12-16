import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSetup
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Effect.Output.Sent.Helpers

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- The initial-window bit can remain set while native TX, RX and
limited-transmit work are all clear. -/
theorem loopback_refresh_hot_mask
    (before after : LoopbackTcpRow)
    (refresh : conn.Conn.refresh_cold_mask bRef bMut eRef eMut before = ok after)
    (tx : coldTx before = false) (rx : coldRx before = false)
    (limited : before.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0) :
    after.incarnation.cold_mask.val &&& 19 = 0 := by
  obtain ⟨shifted, shift, run, _, _⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_eval bRef bMut eRef eMut before
  have zeroShift : (UScalar.cast_fromBool .U8 false) <<< 1#i32 = ok 0#u8 := rfl
  rw [rx, zeroShift] at shift
  have zero : shifted = 0#u8 := (Result.ok_injective shift).symm
  rw [tx, zero] at run
  have same := Result.ok_injective (refresh.symm.trans run)
  rw [same]
  change (((UScalar.cast_fromBool .U8 false ||| 0#u8) |||
    (before.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))).val &&& 19) = 0
  simp only [UScalar.val_or, UScalar.val_and]
  have zeroVal : (UScalar.cast_fromBool .U8 false).val = 0 := rfl
  have z : (0#u8 : U8).val = 0 := rfl
  rw [zeroVal, z, Nat.zero_or, Nat.zero_or, Nat.and_assoc]
  rw [show ((conn.COLD_DEFERRED.val ||| conn.COLD_IW.val) ||| conn.COLD_LIMITED.val) &&& 19 =
    conn.COLD_LIMITED.val by rw [conn.COLD_DEFERRED_val, conn.COLD_IW_val, conn.COLD_LIMITED_val]; decide]
  exact limited

/-- SYN-ACK timer arming retains a clear R1 advice flag. -/
theorem loopback_syn_ack_arm_r1_clear
    (seated mid : LoopbackTcpRow) (plan : output.Plan) (next : U64)
    (sameUna : seated.incarnation.send.max = mid.incarnation.send.una)
    (past : (next != plan.seq) = true)
    (far : mid.incarnation.timers.retransmit = seq.FAR)
    (clear : mid.incarnation.retrans.r1_advised = false) :
    (TcpEffect.sentArmFields seated mid mid plan next 0#u64 1000#u64 false).retrans.r1_advised =
      false := by
  cases handoff : mid.incarnation.retrans.first_handoff <;>
    simp [TcpEffect.sentArmFields, past, far, sameUna, handoff, clear]

#print axioms loopback_refresh_hot_mask
#print axioms loopback_syn_ack_arm_r1_clear

end StackGlue.Poll
