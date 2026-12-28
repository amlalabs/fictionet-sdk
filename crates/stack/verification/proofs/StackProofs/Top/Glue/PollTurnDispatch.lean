import StackProofs.Top.Glue.PollRelation
import StackProofs.Top.Glue.TcpPrepare
import CoreProofs.Lemmas.Loop.Admissible
import StorageLaws
import FictionetStack.Groups.iface_egress_InterfaceOf_turn
import FictionetStack.Groups.sockets_udp_UdpSockets_tx_len
import FictionetLayerTcp.Groups.Tcp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_wake
import FictionetLayerUdp.Groups.Udp_Insts_Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal_prepare
import StackProofs.Effect.Tx.TcpFirst
import FictionetStack.Groups.sockets_udp_UdpSockets_first_waiting_loop
import FictionetStack.Groups.sockets_udp_UdpSockets_waiting

/-! # Pair turn dispatch and transport fast-path soundness

Decomposes `InterfaceOf.turn` across both pair turns (primary turn, fallback
on `Went.Nothing`, and skipped-primary branches) and proves soundness of
`Udp.send_error` and `UdpSockets.waiting = false` for the `UDP_EMPTY` fast path. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

open StackGlue (tcpLayer udpLayer)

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

end TurnDispatch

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

end UdpFastPath

#print axioms turn_tcp_first_eq
#print axioms turn_udp_first_eq
#print axioms udp_send_error_prepare_none
#print axioms udp_empty_rows_prepare_none
end StackGlue.Poll
