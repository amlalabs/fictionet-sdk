import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeFinalAckAdvance
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeHotMask
import TcpLayer.Lemmas.Arrive.AdvanceUnaHotFields

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open StackEffect.StorageSliceVec TcpLayerTopInv

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

theorem loopback_hot_mask_projection {n : Nat}
    (hot : n &&& 19 = 0) (bits : Nat) (subset : 19 &&& bits = bits) :
    n &&& bits = 0 := by
  rw [← subset, ← Nat.and_assoc, hot, Nat.zero_and]

/-- Actual SYN acknowledgment recomputes the TX and RX flags and retains the
limited-transmit bit from the native SYN-ACK row. -/
theorem loopback_server_ack_of_syn_hot_mask
    (before opened : LoopbackTcpRow) (wireSeq : U32) (ack : U64)
    (state : before.incarnation.state = .SynReceived)
    (fin : before.incarnation.send.fin = .None)
    (shift : before.incarnation.agreed.send_shift = 0#u8)
    (positive : before.incarnation.send.window = 8192#u64)
    (tx : coldTx before = false) (rx : coldRx before = false)
    (hot : before.incarnation.cold_mask.val &&& 19 = 0)
    (openCall : arrive.Conn.ack_of_syn bRef bMut eRef eMut before wireSeq 8192#u16 ack = ok opened) :
    opened.incarnation.cold_mask.val &&& 19 = 0 ∧
      opened.incarnation.congestion = before.incarnation.congestion := by
  have nativeShift : (UScalar.cast .U64 (8192#u16 : U16)) <<< before.incarnation.agreed.send_shift =
      ok 8192#u64 := by
    have cast : UScalar.cast .U64 (8192#u16 : U16) = 8192#u64 := by
      apply UScalar.eq_of_val_eq
      rw [UScalar.cast_val_eq]
      scalar_tac
    rw [shift, cast]
    obtain ⟨result, run, val⟩ := Library.ok_of_spec
      (U64.ShiftLeft_spec (8192#u64 : U64) 0#u8 (by decide))
    have fit : 8192 < U64.size := by scalar_tac
    rwa [show result = 8192#u64 from UScalar.eq_of_val_eq (by
      simpa [Nat.mod_eq_of_lt fit] using val.1)] at run
  match (TcpEffect.ack_of_syn_effect bRef bMut eRef eMut before wireSeq 8192#u16 ack opened).mp
    openCall with
  | .finWait1 _ queued _ _ _ => exact False.elim (queued fin)
  | .other noSyn _ _ _ => exact False.elim (noSyn state)
  | .established (wnd := wnd) (pos := pos) _ _ shifted _ refresh =>
    have actual : wnd = 8192#u64 := Result.ok_injective (shifted.symm.trans nativeShift)
    let input : LoopbackTcpRow :=
      { before with
        incarnation := { before.incarnation with
          state := .Established
          send := TcpEffect.ackOfSynSend before.incarnation.send wnd pos ack }
        changed := true }
    have sent : TcpLayerTopInv.coldTx input = TcpLayerTopInv.coldTx before := by
      simp [input, coldTx, conn.Conn.tos, conn.Conn.hop_limit, conn.Conn.ecn, conn.Conn.agreed,
        conn.Conn.send_cold, conn.Conn.congestion, conn.Conn.state, conn.Conn.send,
        TcpEffect.ackOfSynSend, state, positive, actual]
    have limited : input.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val = 0 :=
      loopback_hot_mask_projection hot conn.COLD_LIMITED.val (by rw [conn.COLD_LIMITED_val]; decide)
    have retained :=
      TcpLayerArrive.refresh_cold_mask_only_mask bRef bMut eRef eMut _ _ refresh
    refine ⟨loopback_refresh_hot_mask input opened refresh (sent.trans tx) rx limited, ?_⟩
    obtain ⟨_, same⟩ := retained
    rw [same]

/-- The native progressing final ACK keeps the exact hot mask projection from
the opened row, while its initial-window marker can still change. -/
theorem loopback_server_advance_final_ack_hot_fields
    (opening advanced : LoopbackTcpRow) (window : U16) (ack : U64) (stamps : Option (U32 × U32))
    (hot : opening.incarnation.cold_mask.val &&& 19 = 0)
    (noFast : opening.incarnation.congestion.recovery ≠ .Fast)
    (run : arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput opening window)
      ack stamps = ok advanced) :
    advanced.incarnation.cold_mask.val &&& 19 = 0 ∧
      (opening.incarnation.congestion.cwnd.val ≤ 1073725440 →
        opening.incarnation.congestion.cwnd.val ≤ advanced.incarnation.congestion.cwnd.val) := by
  have rxAndLimited :
      (opening.incarnation.cold_mask &&& (conn.COLD_RX ||| conn.COLD_LIMITED)) = 0#u8 := by
    apply UScalar.eq_of_val_eq
    rw [UScalar.val_and, UScalar.val_or, conn.COLD_RX_val, conn.COLD_LIMITED_val]
    exact loopback_hot_mask_projection hot 18 (by decide)
  obtain ⟨keeps, grows⟩ := TcpEffect.advance_una_hot_fields bRef bMut eRef eMut run rxAndLimited noFast
  exact ⟨(keeps 19 (by rw [conn.COLD_IW_val]; decide)).trans hot, grows⟩

theorem loopback_server_advance_final_ack_hot_mask
    (opening advanced : LoopbackTcpRow) (window : U16) (ack : U64) (stamps : Option (U32 × U32))
    (hot : opening.incarnation.cold_mask.val &&& 19 = 0)
    (noFast : opening.incarnation.congestion.recovery ≠ .Fast)
    (run : arrive.Conn.advance_una bRef bMut eRef eMut (loopbackServerAckAdvanceInput opening window)
      ack stamps = ok advanced) :
    advanced.incarnation.cold_mask.val &&& 19 = 0 :=
  (loopback_server_advance_final_ack_hot_fields opening advanced window ack stamps hot noFast run).1

#print axioms loopback_server_ack_of_syn_hot_mask
#print axioms loopback_server_advance_final_ack_hot_mask

end StackGlue.Poll
