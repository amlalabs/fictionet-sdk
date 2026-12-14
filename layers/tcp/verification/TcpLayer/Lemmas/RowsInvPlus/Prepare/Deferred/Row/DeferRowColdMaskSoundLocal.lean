import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Frame.Reads.RowMatchesIncRowFrame
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Chosen
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Conn.Constants
import TcpLayer.Effect.Tcp.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersChosen (deferRow canArmDeferredFirst firstDeferredEvent)
open TcpLayerStepClock (effNow effNow_val stepped stepped_clock step_clock_eq)
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec add_ok)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowsInvPlusPrepare

section RowDeferredPlus
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-! # TcpLayerTopRowsInvPlusPrepare: Layer.deferred on a prepared row: the deferred row with reads -/

theorem deferRow_cold_bit_local (m : U8) :
    ((m ||| conn.COLD_DEFERRED).val &&& conn.COLD_DEFERRED.val) ≠ 0 := by
  have hdef : conn.COLD_DEFERRED.val = 4 := conn.COLD_DEFERRED_val
  rw [UScalar.val_or, hdef]
  intro h0
  have hb : ((m.val ||| 4) &&& 4).testBit 2 = (0 : Nat).testBit 2 := congrArg (·.testBit 2) h0
  rw [Nat.testBit_and, Nat.testBit_or, show (4 : Nat).testBit 2 = true from rfl,
    Bool.or_true, Bool.true_and] at hb
  cases hb

theorem deferRow_cold_mask_sound_local {c : conn.Conn Bf Rn}
    (h : ColdMaskSound c) : ColdMaskSound (deferRow c) := by
  have hor_tx : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX) =
      (c.cold_mask &&& conn.COLD_TX) := by
    apply UScalar.eq_of_val_eq
    have h1 : (conn.COLD_DEFERRED.bv &&& conn.COLD_TX.bv) = 0#8 := by
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_TX_eq]; decide
    have hbv : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_TX).bv =
        (c.cold_mask &&& conn.COLD_TX).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : c.cold_mask.bv[i] <;> cases hd : conn.COLD_DEFERRED.bv[i] <;>
        cases ht : conn.COLD_TX.bv[i] <;> simp [hm, hd, ht] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  have hor_rx : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX) =
      (c.cold_mask &&& conn.COLD_RX) := by
    apply UScalar.eq_of_val_eq
    have h1 : (conn.COLD_DEFERRED.bv &&& conn.COLD_RX.bv) = 0#8 := by
      rewrite [conn.COLD_DEFERRED_eq, conn.COLD_RX_eq]; decide
    have hbv : ((c.cold_mask ||| conn.COLD_DEFERRED) &&& conn.COLD_RX).bv =
        (c.cold_mask &&& conn.COLD_RX).bv := by
      apply BitVec.eq_of_getElem_eq
      intro i hi
      have hi1 := congrArg (fun x : BitVec 8 => x[i]) h1
      simp only [UScalar.bv_and, UScalar.bv_or, BitVec.getElem_and, BitVec.getElem_or,
        BitVec.getElem_zero] at hi1 ⊢
      cases hm : c.cold_mask.bv[i] <;> cases hd : conn.COLD_DEFERRED.bv[i] <;>
        cases hr : conn.COLD_RX.bv[i] <;> simp [hm, hd, hr] at hi1 ⊢
    exact congrArg BitVec.toNat hbv
  refine ⟨fun htx => ?_, fun hrx => ?_⟩
  · change ((c.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_TX.val) ≠ 0
    rw [← UScalar.val_and, hor_tx, UScalar.val_and]; exact h.1 htx
  · change ((c.cold_mask ||| conn.COLD_DEFERRED).val &&& conn.COLD_RX.val) ≠ 0
    rw [← UScalar.val_and, hor_rx, UScalar.val_and]; exact h.2 hrx

theorem or_deferred_rows_ne_zero_local (m : U8) : (m ||| DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hbv0 : (m ||| DEFERRED_ROWS).bv = 0#8 := by rw [h0]; rfl
  have hi := congrArg (fun x : BitVec 8 => x[0]) hbv0
  have hd : DEFERRED_ROWS.bv[0] = true := by rewrite [DEFERRED_ROWS_eq]; decide
  simp [UScalar.bv_or, hd] at hi

theorem or_deferred_rows_and_rows_ne_zero_local (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS) ≠ 0#u8 := by
  intro h0
  have hv : ((m ||| DEFERRED_ROWS) &&& DEFERRED_ROWS).val = 0 := congrArg UScalar.val h0
  rw [UScalar.val_and, UScalar.val_or] at hv
  have hr : DEFERRED_ROWS.val = 1 := DEFERRED_ROWS_val
  rw [hr] at hv
  have hb : ((m.val ||| 1) &&& 1).testBit 0 = (0 : Nat).testBit 0 := congrArg (·.testBit 0) hv
  simp [Nat.testBit_and, Nat.testBit_or] at hb

theorem or_deferred_rows_and_owed_eq_local (m : U8) :
    ((m ||| DEFERRED_ROWS) &&& DEFERRED_OWED) = (m &&& DEFERRED_OWED) := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or, UScalar.val_and]
  have hr : DEFERRED_ROWS.val = 1 := DEFERRED_ROWS_val
  have ho : DEFERRED_OWED.val = 2 := DEFERRED_OWED_val
  rw [hr, ho]
  apply Nat.eq_of_testBit_eq; intro k
  simp only [Nat.testBit_and, Nat.testBit_or]
  cases k with
  | zero => simp
  | succ k' =>
    have : (1 : Nat).testBit (k' + 1) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le (by decide : 1 < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [this]

theorem deferred_mask_bits_or_rows_local (m : U8)
    (h : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8) :
    ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  have hm : (m &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by rw [h]; rfl
  have hbv : ((m ||| DEFERRED_ROWS) &&& ~~~(DEFERRED_ROWS ||| DEFERRED_OWED)).bv = 0#8 := by
    apply BitVec.eq_of_getElem_eq
    intro i hi
    have hmi := congrArg (fun x : BitVec 8 => x[i]) hm
    simp only [UScalar.bv_and, UScalar.bv_not, UScalar.bv_or,
      BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_or, BitVec.getElem_zero] at hmi ⊢
    cases hm1 : m.bv[i] <;> cases hr1 : DEFERRED_ROWS.bv[i] <;>
      cases ho1 : DEFERRED_OWED.bv[i] <;> simp [hm1, hr1, ho1] at hmi ⊢
  exact congrArg BitVec.toNat hbv

theorem rowMatches_first_arm_local
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (empty : row.send.una = row.send.max)
    (notTw : row.state ≠ .TimeWait) (now probe deadline wake : U64)
    (kept : row.ecn.timer_hold = true → deadline.val = seq.FAR.val) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm { row with incarnation := { row.incarnation with
      retrans := { row.incarnation.retrans with
        retry_since := now
        probe_since := probe
        r1_advised := false
        retransmissions := 0#u8
        first_handoff := .Deferred }
      timers := { row.incarnation.timers with retransmit := deadline, wake := wake } } } inc := by
  have noFlight : ¬ row.send.una.val < row.send.max.val := by rw [empty]; exact Nat.lt_irrefl _
  refine { old with
    ecn_sync := ?_
    retrans_sync := fun _ flight => (noFlight flight).elim
    retrans_timer_ge_lastSend := fun _ _ flight => (noFlight flight).elim
    tw_retransmit_clear := fun tw => (notTw tw).elim }
  intro tuple
  obtain ⟨ever, mark, req, echo, cwr, cwrBack, reduced, delayed, redOff, redLe⟩ := old.ecn_sync tuple
  refine ⟨ever, mark, req, echo, cwr, cwrBack, reduced, ?_, redOff, redLe⟩
  intro live
  dsimp only
  intro i x m read process ece eligible window c current below noTimer
  have held := (delayed live i x m read process ece eligible window c current below noTimer).1
  refine ⟨held, ?_⟩
  rw [kept held]
  exact min_le_right _ _

theorem rmi_deferRow_local
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    (old : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc) :
    RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm (deferRow c) inc :=
  TcpLayerTopFrame.rowMatchesInc_row_frame
    (fun f p _ => by cases p <;> simp [TcpLayerTopFrame.Part.Same, deferRow, TcpLayerUser.connSynTimestampOffer])
    old

end RowDeferredPlus
end TcpLayerTopRowsInvPlusPrepare
