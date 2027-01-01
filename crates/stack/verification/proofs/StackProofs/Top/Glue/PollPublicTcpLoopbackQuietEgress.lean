import StackProofs.Top.Glue.PollEgressIdle
import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollPublicTcpLoopbackPollRunners
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareTcpIp

/-! # A frame cycle that sends nothing but changes the host

The scan of the rows can clear a mark in a row and still find nothing to send.
`bare_ip_loopback_egress_quiet_multi` is for a scan that leaves the host as it was. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll


private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem thenOk {α β : Type} {run : Result α} {a : α} {f : α → Result β} {target : Result β}
    (first : run = ok a) (rest : f a = target) :
    (do let x ← run; f x) = target := by
  rw [first, Std.bind_ok, rest]

private theorem thenOk2 {α β γ : Type} {run : Result (α × β)} {a : α} {b : β}
    {f : α → β → Result γ} {target : Result γ}
    (first : run = ok (a, b)) (rest : f a b = target) :
    (do let (x, y) ← run; f x y) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk3 {α β γ δ : Type} {run : Result (α × β × γ)} {a : α} {b : β} {c : γ}
    {f : α → β → γ → Result δ} {target : Result δ}
    (first : run = ok (a, b, c)) (rest : f a b c = target) :
    (do let (x, y, z) ← run; f x y z) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4 {α β γ δ ε : Type} {run : Result (α × β × γ × δ)} {a : α} {b : β} {c : γ}
    {d : δ} {f : α → β → γ → δ → Result ε} {target : Result ε}
    (first : run = ok (a, b, c, d)) (rest : f a b c d = target) :
    (do let (x, y, z, w) ← run; f x y z w) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk5 {α β γ δ ε ζ : Type} {run : Result (α × β × γ × δ × ε)} {a : α} {b : β}
    {c : γ} {d : δ} {e : ε} {f : α → β → γ → δ → ε → Result ζ} {target : Result ζ}
    (first : run = ok (a, b, c, d, e)) (rest : f a b c d e = target) :
    (do let (x, y, z, w, v) ← run; f x y z w v) = target := by
  rw [first, Std.bind_ok]; exact rest

private theorem thenOk4_2 {α β γ δ ε ζ : Type} {run : Result ((α × β) × γ × δ × ε)}
    {a : α} {b : β} {c : γ} {d : δ} {e : ε}
    {f : α → β → γ → δ → ε → Result ζ} {target : Result ζ}
    (first : run = ok ((a, b), c, d, e)) (rest : f a b c d e = target) :
    (do let ((x, y), z, w, v) ← run; f x y z w v) = target := by
  rw [first, Std.bind_ok]; exact rest

/-- After an arrival, the scan answers "nothing" with the host `hostAfter`, and the cycle keeps
that host. -/
theorem bare_ip_loopback_egress_quiet_after
    (start : ifaceOn! lm im) (ss ssOut : AppVecSockets) (hostAfter : AppVecTcpHost) (finChg : Bool)
    (hQuiet : BareIpLoopbackStackQuiet start.stack)
    (hDue : ss.tcp.due_at = 0#u64)
    (hInput : ss.tcp.input = true)
    (hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
        vecTcpMemory ss.tcp.host 0#u64 = ok (none, hostAfter))
    (hAfterRep : hostAfter.reports_owed = false)
    (hFinPoll : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem
        { ss with tcp := { ss.tcp with host := hostAfter, now := 0#u64, input := false, touched := true } } =
      ok (finChg, ssOut)) :
    iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss true true =
      ok (.SocketStateChanged, { start with local_turns := 0#u8 }, ⟨[], none⟩, ssOut) := by
  let ifc : ifaceOn! lm im := { start with local_turns := 0#u8 }
  replace hQuiet : BareIpLoopbackStackQuiet ifc.stack := hQuiet
  let ssNow : AppVecSockets := { ss with tcp := { ss.tcp with now := 0#u64 } }
  let ssQuiet : AppVecSockets := { ss with tcp := { ss.tcp with host := hostAfter, now := 0#u64 } }
  let ssDone : AppVecSockets := { ss with tcp := { ss.tcp with
    host := hostAfter, now := 0#u64, input := false, touched := true } }
  have hStep : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow =
      ok (.Nothing, ifc, ⟨[], none⟩, ssQuiet) := by
    unfold iface.egress.InterfaceOf.tcp_step; rw [ite_eq_left rfl]
    have hPrep : tx.Stack.prepare_tcp_ip lm.mem im.mem vecTcpMemory ifc.stack ss.tcp.host =
        ok (.None, ifc.stack, hostAfter) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle (by rw [hQuiet.lastNow]; exact hPrepQuiet)).run
    apply thenOk3 hPrep; rfl
  have hTurnLoop : iface.egress.InterfaceOf.tcp_turn_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ssNow ifc loopbackZeroInstant ⟨[], none⟩ false false =
      ok (ifc, ⟨[], none⟩, ssQuiet, false, .Nothing) := by
    rw [iface.egress.InterfaceOf.tcp_turn_loop]; apply thenOk4 hStep; rfl
  have hTcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow false true =
      ok (.Nothing, ifc, ⟨[], none⟩, ssDone, true) := by
    unfold iface.egress.InterfaceOf.tcp_turn; apply thenOk5 hTurnLoop; dsimp only
    unfold sockets.tcp.TcpSockets.egress_done
    rw [show ssQuiet.tcp.input = true from hInput]
    simp only [Bool.or_true, ↓reduceIte, Std.bind_ok]
    rfl
  have hTurn : iface.egress.InterfaceOf.turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow (true, false) true =
      ok (.Nothing, ifc, ⟨[], none⟩, ssDone, true) := by
    unfold iface.egress.InterfaceOf.turn
    cases hT : ifc.stack.turn
    · apply thenOk (show tx.Stack.tcp_first lm.mem im.mem ifc.stack = ok true by simp only [StackEffect.Tx.tcp_first_eq]; rw [hT])
      rw [ite_eq_left rfl]
      apply thenOk5 (a := ifc) (b := ⟨[], none⟩) (c := ssDone) (d := true) (e := iface.Went.Nothing)
        (by rw [ite_eq_left rfl]; exact thenOk5 hTcpTurn rfl)
      rw [ite_eq_right (by decide : ¬ false = true)]
    · apply thenOk (show tx.Stack.tcp_first lm.mem im.mem ifc.stack = ok false by simp only [StackEffect.Tx.tcp_first_eq]; rw [hT])
      rw [ite_eq_right (by decide : ¬ false = true)]
      apply thenOk5 (a := ifc) (b := ⟨[], none⟩) (c := ssNow) (d := true) (e := iface.Went.Nothing)
        (by rw [ite_eq_right (by decide : ¬ false = true)])
      rw [ite_eq_left rfl]; exact hTcpTurn
  have hLoop : iface.egress.InterfaceOf.egress_until_blocked_loop true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss true = ok ((true, false), ifc, ⟨[], none⟩, ssDone) := by
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop]
    apply thenOk (show Stack.impl.last_now lm.mem im.mem ifc.stack = ok 0#u64 by
      simp only [StackEffect.last_now_eq]; exact congrArg ok hQuiet.lastNow)
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk (show sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory
      { ss.tcp with now := 0#u64 } 0#u64 = ok true by
      unfold sockets.tcp.TcpSockets.egress_due; rw [hDue]; simp)
    apply thenOk2 (a := ss.udp) (b := false) (by rw [ite_eq_left rfl])
    have owes : StackEffect.owesNow ifc.stack = ok false :=
      StackEffect.owesNow_empty hQuiet.ipOwesNone hQuiet.linkOwedUpLen
    rw [ite_eq_left rfl]
    exact thenOk5 hTurn (by
      simp only [StackEffect.quiet_unasked hQuiet.lookups owes, Std.bind_ok,
        Std.uncurry_apply_pair])
  have hUntil : iface.egress.InterfaceOf.egress_until_blocked true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss true = ok ((true, false), ifc, ⟨[], none⟩, ssDone) := by
    exact (egress_until_blocked_idle hQuiet.inside (bare_ip_loopback_lower_drain_idle ifc loopbackZeroInstant ⟨[], none⟩ true
        hQuiet)).trans hLoop
  have hForQueues : iface.egress.InterfaceOf.egress_for_queues true true false lm.mem im.mem
      bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss true = ok (true, ifc, ⟨[], none⟩, ssDone) := by
    unfold iface.egress.InterfaceOf.egress_for_queues
    apply thenOk4_2 hUntil
    rw [ite_eq_right (by decide : ¬ false = true)]
  have hEgressLoop : iface.egress.InterfaceOf.egress_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss true true =
      ok (true, ifc, ⟨[], none⟩, ssDone) := by
    unfold iface.egress.InterfaceOf.egress_loop; rw [ite_eq_left rfl]; exact hForQueues
  unfold iface.InterfaceOf.finish_frame_cycle
  apply thenOk4 hEgressLoop
  refine thenOk ((StackEffect.last_now_eq _).trans (congrArg ok hQuiet.lastNow)) ?_
  rw [end_egress_poll_quiet (ss := ssDone) hAfterRep (.inr (Nat.zero_le _))]
  apply thenOk2 hFinPoll
  rw [Bool.true_or]; rw [StackEffect.poll_result_of_eq, ite_eq_left rfl, Std.bind_ok]

#print axioms bare_ip_loopback_egress_quiet_after

end StackGlue.Poll
