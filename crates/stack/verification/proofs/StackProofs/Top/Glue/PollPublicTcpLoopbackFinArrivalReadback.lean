import StackProofs.Top.Glue.PollPublicTcpLoopbackFinWire
import TcpLayer.Effect.Arrive.ArriveFin
import TcpLayer.Effect.Assemble.RunsClear
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskEval
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask

/-! # Native readback of the first established FIN's preserved send state -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp TcpEffect
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

private abbrev bRef := vecTcpMemory.coreconvertAsRefSelf_BufferSliceU8Inst
private abbrev bMut := vecTcpMemory.coreconvertAsMutSelf_BufferSliceU8Inst
private abbrev eRef := vecTcpMemory.coreconvertAsRefSelf_RunsSliceRunInst
private abbrev eMut := vecTcpMemory.coreconvertAsMutSelf_RunsSliceRunInst

/-- Fields outside receive-side FIN accounting on the idle-Off path. -/
structure LoopbackFinArrivalReadback (before after : LoopbackTcpRow) : Prop where
  timers : after.incarnation.timers = before.incarnation.timers
  idle : after.incarnation.idle = before.incarnation.idle
  resend : after.incarnation.resend = before.incarnation.resend
  keepAlive : after.incarnation.keep_alive_owed = before.incarnation.keep_alive_owed
  flight : after.flight = before.flight
  ends : after.incarnation.ends = before.incarnation.ends
  now : after.now = before.now
  checksum : TcpLayerTopInv.TxChecksumAndMtuOk before → TcpLayerTopInv.TxChecksumAndMtuOk after
  coldClear : before.early.len = 0#usize → TcpLayerTopInv.coldTx before = false →
    after.incarnation.cold_mask &&& conn.COLD_TX = 0#u8
  limited : after.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
    before.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
  rtt : after.incarnation.rtt = before.incarnation.rtt
  rttConfig : after.incarnation.rtt_config = before.incarnation.rtt_config
  congestion : after.incarnation.congestion = before.incarnation.congestion
  cc : after.incarnation.cc = before.incarnation.cc
  sacked : after.sacked = before.sacked
  early : after.early.len = 0#usize
  runs : after.early.rows = before.early.rows
  lastKeepAlive : after.incarnation.last_keep_alive = before.incarnation.last_keep_alive
  noFar : after.incarnation.tw_at_far = before.incarnation.tw_at_far
  cold : TcpLayerTopInv.ColdMaskSound after
  settings : after.settings = before.settings

private theorem shifted_rx_disjoint (cold : Bool) (shifted : U8) (mask : Nat)
    (shift : UScalar.cast_fromBool .U8 cold <<< 1#i32 = ok shifted)
    (disjoint : 2 &&& mask = 0) :
    shifted.val &&& mask = 0 := by
  obtain ⟨v, run, value, _⟩ := Library.ok_of_spec
    (UScalar.ShiftLeft_IScalar_spec (UScalar.cast_fromBool .U8 cold) 1#i32
      (UScalar.size .U8) (by decide) (by decide) rfl)
  have same := Library.ok_inj (shift.symm.trans run)
  rw [same, value]
  have sumSize : UScalar.size .U8 = 256 := by simp only [UScalar.size, UScalarTy.numBits]; decide
  have shiftOne : (1#i32).toNat = 1 := rfl
  rw [sumSize, shiftOne]
  cases cold
  · change 0 &&& mask = 0
    exact Nat.zero_and mask
  · exact disjoint

/-- Native first-FIN accounting on the established row keeps all timer
coordinates and refreshes the transmit bit after clearing the early queue. -/
theorem loopback_fin_arrival_readback (before after : LoopbackTcpRow)
    (established : before.incarnation.state = .Established)
    (fresh : before.incarnation.recv.fin = false) (idle : before.incarnation.idle = .Off)
    (bounded : before.incarnation.recv.next.val + 1 < seq.LIMIT.val)
    (run : arrive.Conn.arrive_fin bRef bMut eRef eMut before = ok after) :
    LoopbackFinArrivalReadback before after := by
  have bound64 : before.incarnation.recv.next.val + (1#u64).val ≤ U64.max := by
    have limit := seq.LIMIT_val
    rw [U64.max_eq]
    change before.incarnation.recv.next.val + 1 ≤ 18446744073709551615
    omega
  obtain ⟨next, add, _⟩ := Library.ok_of_spec
    (U64.add_spec (x := before.incarnation.recv.next) (y := 1#u64) bound64)
  let received : LoopbackTcpRow := { before with
    incarnation.recv.next := next
    incarnation.recv.fin := true
    early.len := 0#usize
    early.dropped := 0#u64 }
  obtain ⟨shifted, shift, refresh, _, _⟩ :=
    TcpLayerTopTimersTickRow.refresh_cold_mask_eval bRef bMut eRef eMut received
  let mask : U8 := (UScalar.cast_fromBool .U8 (TcpLayerTopInv.coldTx received) ||| shifted) |||
    (received.incarnation.cold_mask &&& ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED))
  let updated : LoopbackTcpRow := { received with incarnation.cold_mask := mask }
  have refreshRun : conn.Conn.refresh_cold_mask bRef bMut eRef eMut received = ok updated := refresh
  let closed : LoopbackTcpRow := { updated with
    incarnation.state := .CloseWait
    incarnation.ack_owed := true
    changed := true }
  have idleRun : alive.Conn.idle_on bRef bMut eRef eMut closed = ok false := by
    unfold alive.Conn.idle_on
    change (match before.incarnation.idle with | .Off => ok false | .On => ok true) = _
    rw [idle]
  have finish : arrive.Conn.arrive_fin bRef bMut eRef eMut before = ok closed := by
    rw [TcpEffect.arrive_fin_eq]
    simp only [fresh, Bool.false_eq_true, ↓reduceIte, add, Std.bind_ok, TcpEffect.runs_clear_eq]
    change (do
      let c ← conn.Conn.refresh_cold_mask bRef bMut eRef eMut received
      _) = ok closed
    rw [refreshRun, Std.bind_ok]
    have state : updated.incarnation.state = .Established := established
    rw [state]
    change (do
      let b ← alive.Conn.idle_on bRef bMut eRef eMut closed
      if b then alive.Conn.arm_idle bRef bMut eRef eMut closed else ok closed) = ok closed
    simp only [idleRun, Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
  have exactAfter := Library.ok_inj (run.symm.trans finish)
  subst after
  have limited : mask.val &&& conn.COLD_LIMITED.val =
      before.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val := by
    have kept : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&&
        conn.COLD_LIMITED.val = conn.COLD_LIMITED.val := by
      simp only [UScalar.val_or, conn.COLD_DEFERRED_val, conn.COLD_IW_val, conn.COLD_LIMITED_val]
      decide
    have tx : (UScalar.cast_fromBool .U8 (TcpLayerTopInv.coldTx received)).val &&&
        conn.COLD_LIMITED.val = 0 := by
      rw [conn.COLD_LIMITED_val]
      cases TcpLayerTopInv.coldTx received <;> decide
    unfold mask
    rw [UScalar.val_or, UScalar.val_or, Nat.and_or_distrib_right, Nat.and_or_distrib_right,
      tx, shifted_rx_disjoint _ _ _ shift (by rw [conn.COLD_LIMITED_val]; decide),
      UScalar.val_and, Nat.and_assoc, kept, Nat.zero_or, Nat.zero_or]
  have sound := (TcpLayerTopTimersTickCalmMask.refresh_cold_mask_sound bRef bMut eRef eMut received updated
    refreshRun).2
  have tx : TcpLayerTopInv.coldTx closed = TcpLayerTopInv.coldTx updated := by
    unfold TcpLayerTopInv.coldTx conn.Conn.state
    dsimp only [closed]
    rw [show updated.incarnation.state = .Established from established]
  have cold : TcpLayerTopInv.ColdMaskSound closed :=
    ⟨fun active => sound.1 (tx ▸ active), fun active => sound.2 active⟩
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, id, ?_, limited, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, cold, rfl⟩
  intro empty beforeHot
  have hot : TcpLayerTopInv.coldTx received = false :=
    (congrArg (fun len => TcpLayerTopInv.coldTx { received with early.len := len }) empty.symm).trans beforeHot
  change mask &&& conn.COLD_TX = 0#u8
  apply UScalar.eq_of_val_eq
  have kept : ((conn.COLD_DEFERRED ||| conn.COLD_IW) ||| conn.COLD_LIMITED).val &&& conn.COLD_TX.val = 0 := by
    simp only [UScalar.val_or, conn.COLD_DEFERRED_val, conn.COLD_IW_val, conn.COLD_LIMITED_val, conn.COLD_TX_val]
    decide
  unfold mask
  rw [hot, UScalar.val_and, UScalar.val_or, UScalar.val_or, Nat.and_or_distrib_right,
    Nat.and_or_distrib_right, shifted_rx_disjoint _ _ _ shift (by rw [conn.COLD_TX_val]; decide),
    UScalar.val_and, Nat.and_assoc, kept]
  change 0 &&& conn.COLD_TX.val ||| 0 ||| (received.incarnation.cold_mask.val &&& 0) = 0
  simp

#print axioms loopback_fin_arrival_readback

end StackGlue.Poll
