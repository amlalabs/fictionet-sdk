import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.TcpPrepare
import CoreProofs.Lemmas.Loop.Admissible
import StorageLaws
import FictionetStack.Groups.iface_egress_InterfaceOf_turn
import FictionetStack.Groups.sockets_udp_UdpSockets_tx_len
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import FictionetLayerTcp.Groups.Tcp_choose_len_loop0
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import StackProofs.Effect.Tx.TcpFirst
import FictionetStack.Groups.sockets_udp_UdpSockets_first_waiting_loop
import FictionetStack.Groups.sockets_udp_UdpSockets_waiting

/-! # Pair turn dispatch and transport fast-path soundness

Decomposes `InterfaceOf.turn` across both pair turns (primary turn, fallback
on `Went.Nothing`, and skipped-primary branches) and proves soundness of
`Tcp.single_row_idle_wake`, `Udp.send_error`, and `UdpSockets.waiting = false`
for the `TCP_IDLE` and `UDP_EMPTY` fast paths. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

open Machines.Storage (RowsAgree)

namespace StackGlue.Poll

open StackGlue (tcpLayer udpLayer)

private theorem usize_zero_add_one : 0#usize + 1#usize = ok 1#usize := by
  obtain ⟨v, hAdd, hVal⟩ := Library.ok_of_spec
    (Usize.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
  have hEq : v = 1#usize := by scalar_tac
  simpa only [hEq] using hAdd

private theorem far_val : fictionet_layer_tcp.seq.FAR.val = U64.max := by
  unfold fictionet_layer_tcp.seq.FAR core.num.U64.MAX
  simp [U64.max_eq]
  rfl

private theorem far_sub_one :
    ∃ v : U64, fictionet_layer_tcp.seq.FAR - 1#u64 = ok v ∧ v ≤ fictionet_layer_tcp.seq.FAR := by
  obtain ⟨v, hSub, hVal⟩ := Library.ok_of_spec
    (U64.sub_spec (x := fictionet_layer_tcp.seq.FAR) (y := 1#u64) (by rw [far_val]; scalar_tac))
  refine ⟨v, hSub, ?_⟩
  have := far_val
  scalar_tac

private theorem clock_at_le (now : U64) :
    ∃ now1 : U64, fictionet_layer_tcp.seq.clock_at now = ok now1 ∧ now1 ≤ now := by
  unfold fictionet_layer_tcp.seq.clock_at
  by_cases hLt : now < fictionet_layer_tcp.seq.FAR
  · exact ⟨now, by simp only [hLt, ↓reduceIte], le_refl _⟩
  · have hEq : now = fictionet_layer_tcp.seq.FAR := by
      have := far_val
      scalar_tac
    obtain ⟨v, hSub, hLe⟩ := far_sub_one
    exact ⟨v, by simp only [hLt, ↓reduceIte, hSub], hEq ▸ hLe⟩

section TurnDispatch

variable {D : Type} {R MB : Usize}
variable {TM UM TE UE B Runs Rows Owed Meta Payload UdpRows Addresses : Type}
variable (IS_IP : Bool) (driver : device.Device D)
variable (tcpMem : sockets.TcpMemory TM TE B Runs Rows Owed)
variable (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)

/-- On TCP's turn (`s.stack.turn = .First`), `InterfaceOf.turn` runs `tcp_turn`
when `tcpDue` (else `Nothing`), and falls back to `udp_turn` with `tcp_due = false`
if and only if TCP returned `Nothing` and `udpMay` is `true`. -/
theorem turn_tcp_first_eq
    (s : iface.InterfaceOf R MB) (ts : time.Instant) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (tcpFirst : s.stack.turn = .First) :
    iface.egress.InterfaceOf.turn IS_IP driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s ts dev set udpMay changed
          else
            ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s1 ts dev1 set1 false changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) := by
  unfold iface.egress.InterfaceOf.turn
  simp only [StackEffect.Tx.tcp_first_eq]
  simp only [tcpFirst, bind_ok, ↓reduceIte]
  cases tcpDue with
  | true =>
    change ((iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s ts dev set udpMay changed >>=
      fun (first1, self2, device2, socket_set2, changed2) => ok (self2, device2, socket_set2, changed2, first1)) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [↓reduceIte, bind_assoc_eq, bind_tc_ok]
    apply congrArg (fun f => iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem
      s ts dev set udpMay changed >>= f)
    funext x
    rcases x with ⟨first, s1, dev1, set1, changed1⟩
    cases first <;> rfl
  | false =>
    change (ok (s, dev, set, changed, iface.Went.Nothing) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok]
    rfl

/-- On UDP's turn (`s.stack.turn = .Second`), `InterfaceOf.turn` runs `udp_turn`
when `udpMay` (else `Nothing`), and falls back to `tcp_turn` with `udp_may = false`
if and only if UDP returned `Nothing` and `tcpDue` is `true`. -/
theorem turn_udp_first_eq
    (s : iface.InterfaceOf R MB) (ts : time.Instant) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (tcpDue udpMay changed : Bool)
    (udpFirst : s.stack.turn = .Second) :
    iface.egress.InterfaceOf.turn IS_IP driver tcpMem udpMem s ts dev set (tcpDue, udpMay) changed =
      (do
        let (first, s1, dev1, set1, changed1) ←
          if udpMay then
            iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s ts dev set tcpDue changed
          else
            ok (iface.Went.Nothing, s, dev, set, changed)
        match first with
        | .Nothing =>
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem s1 ts dev1 set1 false changed1
          else ok (iface.Went.Nothing, s1, dev1, set1, changed1)
        | other => ok (other, s1, dev1, set1, changed1)) := by
  unfold iface.egress.InterfaceOf.turn
  simp only [StackEffect.Tx.tcp_first_eq]
  simp only [udpFirst, bind_ok, Bool.false_eq_true, ↓reduceIte]
  cases udpMay with
  | true =>
    change ((iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem s ts dev set tcpDue changed >>=
      fun (first1, self2, device2, socket_set2, changed2) => ok (self2, device2, socket_set2, changed2, first1)) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [↓reduceIte, bind_assoc_eq, bind_tc_ok]
    apply congrArg (fun f => iface.egress.InterfaceOf.udp_turn IS_IP driver tcpMem udpMem
      s ts dev set tcpDue changed >>= f)
    funext x
    rcases x with ⟨first, s1, dev1, set1, changed1⟩
    cases first <;> rfl
  | false =>
    change (ok (s, dev, set, changed, iface.Went.Nothing) >>=
      fun (self1, device1, socket_set1, changed1, first) =>
        match first with
        | iface.Went.Sent => ok (iface.Went.Sent, self1, device1, socket_set1, changed1)
        | iface.Went.Retry => ok (iface.Went.Retry, self1, device1, socket_set1, changed1)
        | iface.Went.Nothing =>
          if tcpDue then
            iface.egress.InterfaceOf.tcp_turn IS_IP driver tcpMem udpMem self1 ts device1 socket_set1 false changed1
          else ok (iface.Went.Nothing, self1, device1, socket_set1, changed1)
        | iface.Went.Full => ok (iface.Went.Full, self1, device1, socket_set1, changed1)) = _
    simp only [Bool.false_eq_true, ↓reduceIte, bind_tc_ok, bind_ok]
    rfl

/-- When neither transport is eligible (`tcpDue = false`, `udpMay = false`),
`InterfaceOf.turn` returns `Nothing` with every state and `Related` unchanged. -/
theorem turn_both_skipped_eq
    (s : iface.InterfaceOf R MB) (ts : time.Instant) (dev : D)
    (set : sockets.SocketSet TM UM TE B Runs Rows Owed UE Meta Payload UdpRows Addresses)
    (control : Control)
    (joined : Joined R MB TM UM B Runs Rows Owed Meta Payload UdpRows Addresses)
    (changed : Bool)
    (related : Related s set control joined) :
    iface.egress.InterfaceOf.turn IS_IP driver tcpMem udpMem s ts dev set (false, false) changed =
      ok (.Nothing, s, dev, set, changed) ∧
    Related s set control joined := by
  refine ⟨?_, related⟩
  cases hTurn : s.stack.turn with
  | First =>
    rw [turn_tcp_first_eq IS_IP driver tcpMem udpMem s ts dev set false false changed hTurn]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  | Second =>
    rw [turn_udp_first_eq IS_IP driver tcpMem udpMem s ts dev set false false changed hTurn]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]

end TurnDispatch

section TcpFastPath

variable {M B Runs Rows Owed : Type}
variable (mem : fictionet_layer_tcp.memory.Memory M B Runs Rows Owed)

theorem owed_or_mask_zero (owed : Usize) (mask : U8)
    (hZero : (owed ||| UScalar.cast .Usize mask) = 0#usize) :
    owed = 0#usize ∧ mask = 0#u8 := by
  have maskCast : (UScalar.cast .Usize mask).val = mask.val := by
    rw [UScalar.cast_val_eq]
    have hlt : mask.val < 2 ^ UScalarTy.Usize.numBits := by
      have h8 : mask.val < 256 := by scalar_tac
      have hmin : 256 ≤ 2 ^ UScalarTy.Usize.numBits := by
        cases System.Platform.numBits_eq <;> simp_all [UScalarTy.numBits]
      omega
    exact Nat.mod_eq_of_lt hlt
  have hVal : owed.val ||| (UScalar.cast .Usize mask).val = 0 := by
    rw [← UScalar.val_or, hZero]; rfl
  rw [Nat.or_eq_zero_iff] at hVal
  exact ⟨UScalar.eq_of_val_eq hVal.1, UScalar.eq_of_val_eq (maskCast ▸ hVal.2)⟩

/-- When `single_row_idle_wake` returns a nonzero wake, `Tcp.wake` returns that
exact same wake under `RowsLawful`. -/
theorem single_row_idle_wake_eq_wake
    (rowsLaw : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : fictionet_layer_tcp.Tcp M B Runs Rows Owed) (wake : U64)
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake mem t = ok wake)
    (nz : wake ≠ 0#u64) :
    (tcpLayer mem).wake t = ok wake := by
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at fast
  simp only [lift, bind_ok] at fast
  split at fast
  · rename_i zeroMask
    obtain ⟨count, hCount, fast⟩ := Library.bind_ok_inv fast
    split at fast
    · rename_i leOne
      obtain ⟨half, hHalf, fast⟩ := Library.bind_ok_inv fast
      split at fast
      · rename_i clockLow
        obtain ⟨rowOpt, hRow, fast⟩ := Library.bind_ok_inv fast
        cases rowOpt with
        | none =>
          obtain rfl := Library.ok_inj fast
          exact (nz rfl).elim
        | some row =>
          dsimp only at fast
          split at fast
          · obtain rfl := Library.ok_inj fast
            exact (nz rfl).elim
          · rename_i notOwes
            obtain rfl := Library.ok_inj fast
            obtain ⟨hOwedZero, hDefZero⟩ := owed_or_mask_zero t.owed_len t.deferred_mask zeroMask
            have hCountNeZero : count ≠ 0#usize := by
              intro h0
              have hNone := rowsLaw.2.2.1 t.rows count 0#usize hCount (by rw [h0])
              have hEq := Library.ok_inj (hNone.symm.trans hRow)
              cases hEq
            have hCountOne : count = 1#usize := by scalar_tac
            change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem t = _
            unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
              fictionet_layer_tcp.Tcp.earliest
            have hNotGt0 : ¬ (0#usize > 0#usize) := lt_irrefl _
            simp only [hOwedZero, hDefZero, lift, bind_ok, hNotGt0, decide_false, Bool.false_and,
              bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hCount, hCountOne]
            rw [fictionet_layer_tcp.Tcp.earliest_loop.eq_def]
            have lt01 : 0#usize < 1#usize := by scalar_tac
            simp only [lt01, ↓reduceIte, hRow, bind_ok, notOwes, Bool.false_eq_true]
            simp only [usize_zero_add_one, bind_ok]
            by_cases hlt : row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
            · simp only [hlt, ↓reduceIte, bind_ok]
              rw [fictionet_layer_tcp.Tcp.earliest_loop.eq_def]
              have notLt11 : ¬ (1#usize < 1#usize) := lt_irrefl _
              have notGe : ¬ (t.clock ≥ half) := not_le.mpr clockLow
              simp only [notLt11, ↓reduceIte, hHalf, bind_ok, Bool.and_eq_true, decide_eq_true_eq,
                notGe, and_false]
            · have hEq : row.incarnation.timers.wake = fictionet_layer_tcp.seq.FAR := by
                have := far_val
                scalar_tac
              simp only [hlt, ↓reduceIte, bind_ok]
              rw [fictionet_layer_tcp.Tcp.earliest_loop.eq_def]
              have notLt11 : ¬ (1#usize < 1#usize) := lt_irrefl _
              have notGe : ¬ (t.clock ≥ half) := not_le.mpr clockLow
              simp only [notLt11, ↓reduceIte, hHalf, bind_ok, Bool.and_eq_true, decide_eq_true_eq,
                notGe, and_false, hEq]
      · obtain rfl := Library.ok_inj fast
        exact (nz rfl).elim
    · obtain rfl := Library.ok_inj fast
      exact (nz rfl).elim
  · obtain rfl := Library.ok_inj fast
    exact (nz rfl).elim

/-- When `single_row_idle_wake` returns a nonzero wake strictly after `now` and
`t.clock`, `Tcp.prepare t now` returns `none` and its writeback preserves the row observations. -/
theorem single_row_idle_wake_prepare_none
    (rowsLaw : Machines.Storage.RowsLawful
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (t : fictionet_layer_tcp.Tcp M B Runs Rows Owed) (now wake : U64)
    (fast : fictionet_layer_tcp.Tcp.single_row_idle_wake mem t = ok wake)
    (nz : wake ≠ 0#u64) (before : now < wake) (clockBefore : t.clock < wake) :
    ∃ rows',
      (tcpLayer mem).prepare t now = ok (none, { t with rows := rows', prepared := .Nothing }) ∧
      RowsAgree mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst t.rows rows' := by
  unfold fictionet_layer_tcp.Tcp.single_row_idle_wake at fast
  simp only [lift, bind_ok] at fast
  split at fast
  · rename_i zeroMask
    obtain ⟨count, hCount, fast⟩ := Library.bind_ok_inv fast
    split at fast
    · rename_i leOne
      obtain ⟨half, hHalf, fast⟩ := Library.bind_ok_inv fast
      split at fast
      · rename_i clockLow
        obtain ⟨rowOpt, hRow, fast⟩ := Library.bind_ok_inv fast
        cases rowOpt with
        | none =>
          obtain rfl := Library.ok_inj fast
          exact (nz rfl).elim
        | some row =>
          dsimp only at fast
          split at fast
          · obtain rfl := Library.ok_inj fast
            exact (nz rfl).elim
          · rename_i notOwes
            obtain rfl := Library.ok_inj fast
            obtain ⟨hOwedZero, hDefZero⟩ := owed_or_mask_zero t.owed_len t.deferred_mask zeroMask
            have hCountNeZero : count ≠ 0#usize := by
              intro h0
              have hNone := rowsLaw.2.2.1 t.rows count 0#usize hCount (by rw [h0])
              have hEq := Library.ok_inj (hNone.symm.trans hRow)
              cases hEq
            have hCountOne : count = 1#usize := by scalar_tac
            obtain ⟨oMut, back, hRowEq, hRowMut⟩ := rowsLaw.1 t.rows 0#usize
            rw [hRow, ok.injEq] at hRowEq
            subst oMut
            have hBackLaws := rowsLaw.2.1 t.rows 0#usize row back hRowMut row
            obtain ⟨now1, hClockAt, hNow1Le⟩ := clock_at_le now
            have hNow1Lt : now1 < row.incarnation.timers.wake := lt_of_le_of_lt hNow1Le before
            have hStartZero : (if t.turn < 1#usize then ok t.turn else ok 0#usize : Result Usize) = ok 0#usize := by
              by_cases hTurn : t.turn < 1#usize
              · have h0 : t.turn = 0#usize := by scalar_tac
                simp only [h0, ite_self]
              · simp only [hTurn, ↓reduceIte]
            have hOfferNone :
                fictionet_layer_tcp.Tcp.offer mem t 0#usize now1 =
                  ok (none, { t with rows := back (some row) }) := by
              unfold fictionet_layer_tcp.Tcp.offer
              simp only [hRowMut, bind_ok, uncurry_apply_pair]
              by_cases hLtFar : row.incarnation.timers.wake < fictionet_layer_tcp.seq.FAR
              · simp only [hLtFar, ↓reduceIte]
                by_cases hCmp : now1 < t.clock
                · have hNotLe : ¬ (row.incarnation.timers.wake ≤ t.clock) := not_le.mpr clockBefore
                  simp only [hCmp, ↓reduceIte, bind_ok, hNotLe, notOwes, Bool.false_eq_true]
                · have hNotLe : ¬ (row.incarnation.timers.wake ≤ now1) := not_le.mpr hNow1Lt
                  simp only [hCmp, ↓reduceIte, bind_ok, hNotLe, notOwes, Bool.false_eq_true]
              · simp only [hLtFar, ↓reduceIte]
                split
                · have rowEta : ∀ st, row.incarnation.state = st →
                      { row with incarnation := { row.incarnation with state := st } } = row := by
                    intro st hSt
                    cases row with
                    | mk inc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                      cases inc
                      dsimp only at hSt ⊢
                      rw [hSt]
                  cases hSt : row.incarnation.state with
                  | FinWait2 | TimeWait =>
                    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte]
                    by_cases hCmp : now1 < t.clock
                    · have hNotLe : ¬ (row.incarnation.timers.wake ≤ t.clock) := not_le.mpr clockBefore
                      simp only [hCmp, ↓reduceIte, bind_ok, hNotLe]
                      rw [rowEta _ hSt]
                    · have hNotLe : ¬ (row.incarnation.timers.wake ≤ now1) := not_le.mpr hNow1Lt
                      simp only [hCmp, ↓reduceIte, bind_ok, hNotLe]
                      rw [rowEta _ hSt]
                  | Closed | Listen | SynSent | SynReceived | Established | FinWait1 | CloseWait
                    | Closing | LastAck =>
                    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
                    rw [rowEta _ hSt]
                · rfl
            refine ⟨back (some row), ?_, ⟨?_, ?_⟩⟩
            · change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                mem t now = _
              unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
                fictionet_layer_tcp.Tcp.choose_len
              have hNotGt0 : ¬ (0#usize > 0#usize) := lt_irrefl _
              have gt01 : 1#usize > 0#usize := by scalar_tac
              simp only [hClockAt, hOwedZero, hDefZero, hNotGt0, decide_false, bne_self_eq_false,
                Bool.or_self, Bool.false_eq_true, ↓reduceIte, hCount, hCountOne, bind_ok, gt01,
                hStartZero]
              rw [fictionet_layer_tcp.Tcp.choose_len_loop1.eq_def]
              simp only [hOfferNone, usize_zero_add_one, ite_self, bind_ok, uncurry_apply_pair,
                ↓reduceIte, core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
                hOwedZero, hDefZero]
            · exact hBackLaws.1.symm
            · intro j
              rw [hBackLaws.2 j]
              split
              · rename_i hEq; rw [hEq, hRow]
              · rfl
      · obtain rfl := Library.ok_inj fast
        exact (nz rfl).elim
    · obtain rfl := Library.ok_inj fast
      exact (nz rfl).elim
  · obtain rfl := Library.ok_inj fast
    exact (nz rfl).elim

/-- With zero TCP rows, no owed resets, and no deferred mask, `Tcp.prepare`
always returns `none` and clears `prepared`. -/
theorem tcp_empty_rows_prepare_none
    (t : fictionet_layer_tcp.Tcp M B Runs Rows Owed) (now : U64)
    (owedZero : t.owed_len = 0#usize) (defZero : t.deferred_mask = 0#u8)
    (noRows : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count t.rows = ok 0#usize) :
    (tcpLayer mem).prepare t now = ok (none, { t with prepared := .Nothing }) := by
  obtain ⟨now1, hClockAt, -⟩ := clock_at_le now
  have hNotGt0 : ¬ (0#usize > 0#usize) := lt_irrefl _
  change fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    mem t now = _
  unfold fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    fictionet_layer_tcp.Tcp.choose_len
  simp only [hClockAt, owedZero, defZero, noRows, hNotGt0, decide_false, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, bind_ok, uncurry_apply_pair, ↓reduceIte]

end TcpFastPath

section UdpFastPath

variable {UM UE Meta Payload UdpRows Addresses : Type}

/-- Whenever `u.send_error` is `some`, `Udp.prepare` returns `none` and clears `chosen`. -/
theorem udp_send_error_prepare_none
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64)
    (hasErr : u.send_error.isSome = true) :
    (udpLayer mem).prepare u now = ok (none, { u with chosen := core.num.Usize.MAX }) := by
  cases hErr : u.send_error with
  | none => rw [hErr] at hasErr; cases hasErr
  | some why =>
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u now = _
    unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    simp only [hErr]

private theorem next_sender_loop_empty
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (r : UdpRows) (count : Usize)
    (empty : ∀ (i : Usize) s, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row r i = ok (some s) → s.tx.len = 0#usize) :
    ∀ n (atIdx seen : Usize), count.val - seen.val = n → atIdx < count ∨ seen = count →
      fictionet_layer_udp.Udp.next_sender_loop mem r count atIdx seen = ok none := by
  intro n
  induction n with
  | zero =>
    intro atIdx seen hDiff _
    have hNotLt : ¬ (seen < count) := by scalar_tac
    rw [fictionet_layer_udp.Udp.next_sender_loop.eq_def]
    simp only [hNotLt, ↓reduceIte]
  | succ k ih =>
    intro atIdx seen hDiff hAt
    have hLt : seen < count := by scalar_tac
    have hAtLt : atIdx < count := by
      rcases hAt with h | h
      · exact h
      · exfalso; subst h; exact lt_irrefl _ hLt
    obtain ⟨seen1, hSeenAdd, hSeenVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, hAtAdd, hAtVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    obtain ⟨o, _, hRow, _⟩ := rowsLaw.1 r atIdx
    have hDiff' : count.val - seen1.val = k := by scalar_tac
    have hNext : (if at1 = count then
        fictionet_layer_udp.Udp.next_sender_loop mem r count 0#usize seen1
      else
        fictionet_layer_udp.Udp.next_sender_loop mem r count at1 seen1) = ok none := by
      by_cases hWrap : at1 = count
      · simp only [hWrap, ↓reduceIte]
        exact ih 0#usize seen1 hDiff' (Or.inl (by scalar_tac))
      · simp only [hWrap, ↓reduceIte]
        have hLt' : at1 < count := by
          have hNe : at1.val ≠ count.val := fun h => hWrap (UScalar.eq_of_val_eq h)
          scalar_tac
        exact ih at1 seen1 hDiff' (Or.inl hLt')
    rw [fictionet_layer_udp.Udp.next_sender_loop.eq_def]
    simp only [hLt, ↓reduceIte, hRow, bind_ok]
    cases o with
    | none =>
      simp only [hSeenAdd, hAtAdd, bind_ok]
      exact hNext
    | some s =>
      have hZero := empty atIdx s hAtLt hRow
      simp only [hZero, lt_irrefl, ↓reduceIte, hSeenAdd, hAtAdd, bind_ok]
      exact hNext

private theorem next_sender_deferred_loop_empty
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (r : UdpRows) (count : Usize)
    (empty : ∀ (i : Usize) s, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row r i = ok (some s) → s.tx.len = 0#usize) :
    ∀ n (atIdx seen : Usize), count.val - seen.val = n → atIdx < count ∨ seen = count →
      fictionet_layer_udp.Udp.next_sender_deferred_loop mem r count atIdx seen = ok none := by
  intro n
  induction n with
  | zero =>
    intro atIdx seen hDiff _
    have hNotLt : ¬ (seen < count) := by scalar_tac
    rw [fictionet_layer_udp.Udp.next_sender_deferred_loop.eq_def]
    simp only [hNotLt, ↓reduceIte]
  | succ k ih =>
    intro atIdx seen hDiff hAt
    have hLt : seen < count := by scalar_tac
    have hAtLt : atIdx < count := by
      rcases hAt with h | h
      · exact h
      · exfalso; subst h; exact lt_irrefl _ hLt
    obtain ⟨seen1, hSeenAdd, hSeenVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := seen) (y := 1#usize) (by scalar_tac))
    obtain ⟨at1, hAtAdd, hAtVal⟩ := Library.ok_of_spec
      (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
    obtain ⟨o, _, hRow, _⟩ := rowsLaw.1 r atIdx
    have hDiff' : count.val - seen1.val = k := by scalar_tac
    have hNext : (if at1 = count then
        fictionet_layer_udp.Udp.next_sender_deferred_loop mem r count 0#usize seen1
      else
        fictionet_layer_udp.Udp.next_sender_deferred_loop mem r count at1 seen1) = ok none := by
      by_cases hWrap : at1 = count
      · simp only [hWrap, ↓reduceIte]
        exact ih 0#usize seen1 hDiff' (Or.inl (by scalar_tac))
      · simp only [hWrap, ↓reduceIte]
        have hLt' : at1 < count := by
          have hNe : at1.val ≠ count.val := fun h => hWrap (UScalar.eq_of_val_eq h)
          scalar_tac
        exact ih at1 seen1 hDiff' (Or.inl hLt')
    rw [fictionet_layer_udp.Udp.next_sender_deferred_loop.eq_def]
    simp only [hLt, ↓reduceIte, hRow, bind_ok]
    cases o with
    | none =>
      simp only [hSeenAdd, hAtAdd, bind_ok]
      exact hNext
    | some s =>
      have hZero := empty atIdx s hAtLt hRow
      simp only [hZero, lt_irrefl, ↓reduceIte, hSeenAdd, hAtAdd, bind_ok]
      exact hNext

private theorem next_sender_empty
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (count : Usize)
    (hCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
    (empty : ∀ (i : Usize) s, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some s) → s.tx.len = 0#usize) :
    fictionet_layer_udp.Udp.next_sender mem u = ok none := by
  unfold fictionet_layer_udp.Udp.next_sender
  simp only [hCount, bind_ok]
  by_cases hT : u.turn < count
  · simp only [hT, ↓reduceIte, bind_ok]
    exact next_sender_loop_empty mem rowsLaw u.rows count empty count.val u.turn 0#usize
      (by simp) (Or.inl hT)
  · simp only [hT, ↓reduceIte, bind_ok]
    have hStart : 0#usize < count ∨ 0#usize = count := by
      by_cases h0 : count = 0#usize
      · exact Or.inr h0.symm
      · exact Or.inl (by scalar_tac)
    exact next_sender_loop_empty mem rowsLaw u.rows count empty count.val 0#usize 0#usize
      (by simp) hStart

private theorem next_sender_deferred_empty
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (count : Usize)
    (hCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
    (empty : ∀ (i : Usize) s, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some s) → s.tx.len = 0#usize) :
    fictionet_layer_udp.Udp.next_sender_deferred mem u = ok none := by
  unfold fictionet_layer_udp.Udp.next_sender_deferred
  simp only [hCount, bind_ok]
  by_cases hT : u.turn < count
  · simp only [hT, ↓reduceIte, bind_ok]
    exact next_sender_deferred_loop_empty mem rowsLaw u.rows count empty count.val u.turn 0#usize
      (by simp) (Or.inl hT)
  · simp only [hT, ↓reduceIte, bind_ok]
    have hStart : 0#usize < count ∨ 0#usize = count := by
      by_cases h0 : count = 0#usize
      · exact Or.inr h0.symm
      · exact Or.inl (by scalar_tac)
    exact next_sender_deferred_loop_empty mem rowsLaw u.rows count empty count.val 0#usize 0#usize
      (by simp) hStart

/-- When every UDP row has an empty TX queue and `deferred_at` is either
`U64.MAX` or `now`, `Udp.prepare` returns `none` and only clears `chosen`. -/
theorem udp_empty_rows_prepare_none
    (mem : fictionet_layer_udp.memory.Memory UM Meta Payload UdpRows Addresses)
    (rowsLaw : Machines.Storage.RowsLawful mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (u : fictionet_layer_udp.Udp UM Meta Payload UdpRows Addresses) (now : U64) (count : Usize)
    (hCount : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count u.rows = ok count)
    (empty : ∀ (i : Usize) s, i < count →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row u.rows i = ok (some s) → s.tx.len = 0#usize)
    (noClear : u.deferred_at = core.num.U64.MAX ∨ u.deferred_at = now) :
    (udpLayer mem).prepare u now = ok (none, { u with chosen := core.num.Usize.MAX }) := by
  cases hErr : u.send_error with
  | some why =>
    simpa only [hErr] using udp_send_error_prepare_none mem u now (by simp [hErr])
  | none =>
    change fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem u now = _
    unfold fictionet_layer_udp.Udp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
    by_cases hMax : u.deferred_at = core.num.U64.MAX
    · have hNext := next_sender_empty mem rowsLaw u count hCount empty
      simp only [hErr, hMax, ↓reduceIte, hNext, bind_ok, uncurry_apply_pair]
    · have hNow : u.deferred_at = now := noClear.resolve_left hMax
      have hNext := next_sender_deferred_empty mem rowsLaw u count hCount empty
      have hMaybe : fictionet_layer_udp.Udp.next_sender_maybe_deferred mem u now = ok (none, u) := by
        unfold fictionet_layer_udp.Udp.next_sender_maybe_deferred
        simp only [hNow, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hNext, bind_ok]
      simp only [hErr, hMax, ↓reduceIte, hMaybe, bind_ok, uncurry_apply_pair]

private theorem first_waiting_loop_max_empty
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses)
    (rows : Usize) :
    ∀ (atIdx out : Usize),
      sockets.udp.UdpSockets.first_waiting_loop udpMem us rows atIdx = ok out →
      out = core.num.Usize.MAX →
      ∀ (i : Usize) s, atIdx ≤ i → i < rows →
        udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          us.udp.rows i = ok (some s) →
        s.tx.len = 0#usize := by
  apply sockets.udp.UdpSockets.first_waiting_loop.fixpoint_induct udpMem us rows
    (motive := fun loop => ∀ atIdx out, loop atIdx = ok out → out = core.num.Usize.MAX →
      ∀ (i : Usize) s, atIdx ≤ i → i < rows →
        udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
          us.udp.rows i = ok (some s) →
        s.tx.len = 0#usize)
  · exact Loop.answers_admissible1 _
  · intro loop ih atIdx out returned isMax i s hLe hLt hRow
    by_cases hAtLt : atIdx < rows
    · simp only [hAtLt, ↓reduceIte] at returned
      obtain ⟨len, hTx, rest⟩ := Library.bind_ok_inv returned
      by_cases hPos : len > 0#usize
      · simp only [hPos, ↓reduceIte] at rest
        have hOutEq : atIdx = out := Library.ok_inj rest
        have hAtMax : atIdx = core.num.Usize.MAX := hOutEq.trans isMax
        have hMaxVal : core.num.Usize.MAX.val = Usize.max := rfl
        have hNotMax : atIdx.val < core.num.Usize.MAX.val := by scalar_tac
        rw [hAtMax] at hNotMax
        exact (lt_irrefl _ hNotMax).elim
      · simp only [hPos, ↓reduceIte] at rest
        obtain ⟨at1, hAdd, rest⟩ := Library.bind_ok_inv rest
        by_cases hEq : i = atIdx
        · subst hEq
          unfold sockets.udp.UdpSockets.tx_len at hTx
          simp only [hRow, bind_ok, ok.injEq] at hTx
          subst hTx
          scalar_tac
        · have hAt1Le : at1 ≤ i := by
            obtain ⟨v, hAdd', hVal⟩ := Library.ok_of_spec
              (Usize.add_spec (x := atIdx) (y := 1#usize) (by scalar_tac))
            have hEqV : at1 = v := Library.ok_inj (hAdd.symm.trans hAdd')
            subst hEqV
            have hNe : atIdx.val ≠ i.val := fun h => hEq (UScalar.eq_of_val_eq h).symm
            scalar_tac
          exact ih at1 out rest isMax i s hAt1Le hLt hRow
    · exfalso
      exact hAtLt (lt_of_le_of_lt hLe hLt)

/-- When `UdpSockets.waiting` returns `false` (and `count = 0` implies all rows
empty), every row in `us.udp.rows` has an empty TX queue. -/
theorem udp_not_waiting_rows_empty
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (count : Usize)
    (hCount : udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count)
    (noNamedEmpty : us.count = 0#usize → ∀ (i : Usize) s, i < count →
      udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        us.udp.rows i = ok (some s) → s.tx.len = 0#usize)
    (notWaiting : sockets.udp.UdpSockets.waiting udpMem us = ok false) :
    ∀ (i : Usize) s, i < count →
      udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        us.udp.rows i = ok (some s) → s.tx.len = 0#usize := by
  unfold sockets.udp.UdpSockets.waiting at notWaiting
  by_cases hZero : us.count = 0#usize
  · exact noNamedEmpty hZero
  · simp only [hZero, ↓reduceIte] at notWaiting
    have hRows : sockets.udp.UdpSockets.rows udpMem us = ok count := hCount
    simp only [hRows, bind_ok] at notWaiting
    by_cases hOne : count = 1#usize
    · simp only [hOne, ↓reduceIte] at notWaiting
      obtain ⟨len, hTx, hRes⟩ := Library.bind_ok_inv notWaiting
      simp only [ok.injEq, decide_eq_false_iff_not] at hRes
      intro i s hLt hRow
      have hI0 : i = 0#usize := by scalar_tac
      subst hI0
      unfold sockets.udp.UdpSockets.tx_len at hTx
      simp only [hRow, bind_ok, ok.injEq] at hTx
      subst hTx
      scalar_tac
    · simp only [hOne, ↓reduceIte] at notWaiting
      obtain ⟨idx, hFirst, hRes⟩ := Library.bind_ok_inv notWaiting
      simp only [ok.injEq, bne_eq_false_iff_eq] at hRes
      unfold sockets.udp.UdpSockets.first_waiting at hFirst
      simp only [hRows, bind_ok] at hFirst
      intro i s hLt hRow
      exact first_waiting_loop_max_empty udpMem us count 0#usize idx hFirst hRes i s
        (by scalar_tac) hLt hRow

/-- Soundness of the `udp_may = false` and `UDP_EMPTY = true` fast paths:
either a pending `send_error` or `UdpSockets.waiting = false` forces
`Udp.prepare` to return `none` with only `chosen := Usize.MAX`. -/
theorem udp_not_may_prepare_none
    (udpMem : sockets.UdpMemory UM UE Meta Payload UdpRows Addresses)
    (rowsLaw : Machines.Storage.RowsLawful
      udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst)
    (us : sockets.udp.UdpSockets UM UE Meta Payload UdpRows Addresses) (now : U64) (count : Usize)
    (hCount : udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count
      us.udp.rows = ok count)
    (noNamedEmpty : us.count = 0#usize → ∀ (i : Usize) s, i < count →
      udpMem.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.row
        us.udp.rows i = ok (some s) → s.tx.len = 0#usize)
    (noClear : us.udp.deferred_at = core.num.U64.MAX ∨ us.udp.deferred_at = now)
    (notMay : us.udp.send_error.isSome = true ∨ sockets.udp.UdpSockets.waiting udpMem us = ok false) :
    (udpLayer udpMem.fictionet_layer_udpmemoryMemoryInst).prepare us.udp now =
      ok (none, { us.udp with chosen := core.num.Usize.MAX }) := by
  rcases notMay with hErr | hNotWaiting
  · exact udp_send_error_prepare_none udpMem.fictionet_layer_udpmemoryMemoryInst us.udp now hErr
  · exact udp_empty_rows_prepare_none udpMem.fictionet_layer_udpmemoryMemoryInst rowsLaw us.udp now count
      hCount (udp_not_waiting_rows_empty udpMem us count hCount noNamedEmpty hNotWaiting) noClear

end UdpFastPath

#print axioms turn_tcp_first_eq
#print axioms turn_udp_first_eq
#print axioms turn_both_skipped_eq
#print axioms single_row_idle_wake_eq_wake
#print axioms single_row_idle_wake_prepare_none
#print axioms tcp_empty_rows_prepare_none
#print axioms udp_send_error_prepare_none
#print axioms udp_empty_rows_prepare_none
#print axioms udp_not_waiting_rows_empty
#print axioms udp_not_may_prepare_none

end StackGlue.Poll
