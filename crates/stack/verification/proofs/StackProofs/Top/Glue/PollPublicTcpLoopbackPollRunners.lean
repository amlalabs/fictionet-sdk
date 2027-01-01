import StackProofs.Top.Glue.PollEgressIdle
import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Effect.Iface.Quiet
import StackProofs.Top.Glue.PollPublicTcpApplicationOps
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynIngress
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp

/-! # Bare-IP loopback multi-row TCP poll runners

Provides the handshake-independent poll runners for constructive bare-IP
loopback TCP echo, graceful close, and settling traces across both two-row
(`handoffFullUnarmed`) and three-row (`handoffWithRearm`) fixtures:
1. Concrete 6-byte echo payload `b"hello\n"` (`loopbackEchoPayload`) and
   unified two/three-row TCP table helpers (`loopbackTcpRowsOf`).
2. The parametric `finish_frame_cycle` runner without a frame
   (`bare_ip_loopback_egress_quiet_multi`) and synced `InterfaceOf.poll`
   wrapper (`bare_ip_loopback_poll_synced`, `bare_ip_loopback_receive_empty`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {im : _root_.Ip.Calls.IpMemory}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off
private abbrev tcpRows := vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst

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

private theorem wireBytes_eq_tb (l : List U8) : wireBytes l = TcpSegmentRfc.tb l := by
  unfold TcpSegmentRfc.tb
  apply List.map_congr_left
  intro x _
  show UInt8.ofBitVec x.bv = UInt8.ofBitVec (BitVec.ofNat 8 x.val)
  congr 1; apply BitVec.eq_of_toNat_eq
  have hB : x.val < 256 := x.hBounds
  simp

/-! ### Concrete 6-byte echo payload and two/three-row TCP table helpers -/

/-- Concrete 6-byte echo payload `b"hello\n"`. -/
def loopbackEchoPayload : Slice U8 :=
  Slice.from [104#u8, 101#u8, 108#u8, 108#u8, 111#u8, 10#u8] (by scalar_tac)

/-- A poll that sends nothing inside the host leaves the count as the one before it did. -/
theorem turns_unspent {s : ifaceOn! lm im} (none_ : s.local_turns = 0#u8) : { s with local_turns := 0#u8 } = s := by rw [← none_]

theorem loopbackEchoPayload_len : loopbackEchoPayload.length = 6 := by
  simp [loopbackEchoPayload, Slice.length]

theorem loopbackEchoPayload_len_usize : loopbackEchoPayload.len = 6#usize :=
  UScalar.eq_of_val_eq (by simpa [Slice.len_val] using loopbackEchoPayload_len)

/-- Unified owned TCP row vector for both two-row (`extra = none`) and
three-row (`extra = some r2`) loopback fixtures. -/
def loopbackTcpRowsOf (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    alloc.vec.Vec LoopbackTcpRow :=
  match extra with
  | none => loopbackTwoTcpRows r0 r1
  | some r2 => alloc.vec.Vec.from [r0, r1, r2] (by scalar_tac)

private theorem vec_rows_at (v : alloc.vec.Vec LoopbackTcpRow) (idx : Usize) :
    tcpRows.row v idx = ok v.slice.val[idx.val]? := by
  change layer.Rows.Blanket.row (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v idx = ok v.slice.val[idx.val]?
  unfold layer.Rows.Blanket.row
  exact thenOk (a := v.slice) rfl rfl

private theorem vec_rows_mut (v : alloc.vec.Vec LoopbackTcpRow) (idx : Usize) :
    tcpRows.row_mut v idx =
      ok (v.slice.val[idx.val]?, fun next => alloc.vec.Vec.mk (v.slice.set_opt idx next)) := by
  change layer.Rows.Blanket.row_mut (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v idx = _
  unfold layer.Rows.Blanket.row_mut
  refine thenOk (a := (v.slice, fun s => alloc.vec.Vec.mk s)) rfl ?_
  change (do
    let (old, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice LoopbackTcpRow)
      v.slice idx
    ok (old, fun next => alloc.vec.Vec.mk (back next))) = _
  exact thenOk rfl rfl

theorem loopbackTcpRowsOf_count (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    tcpRows.count (loopbackTcpRowsOf r0 r1 extra) =
      ok (match extra with | none => 2#usize | some _ => 3#usize) := by
  rw [loopback_rows_count]; cases extra <;> rfl

theorem loopbackTcpRowsOf_row0 (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    tcpRows.row (loopbackTcpRowsOf r0 r1 extra) 0#usize = ok (some r0) := by
  rw [vec_rows_at]; cases extra <;> rfl

theorem loopbackTcpRowsOf_row1 (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    tcpRows.row (loopbackTcpRowsOf r0 r1 extra) 1#usize = ok (some r1) := by
  rw [vec_rows_at]; cases extra <;> rfl

theorem loopbackTcpRowsOf_row2 (r0 r1 r2 : LoopbackTcpRow) :
    tcpRows.row (loopbackTcpRowsOf r0 r1 (some r2)) 2#usize = ok (some r2) := by
  rw [vec_rows_at]; rfl

theorem loopbackTcpRowsOf_row_mut0 (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    ∃ put, tcpRows.row_mut (loopbackTcpRowsOf r0 r1 extra) 0#usize = ok (some r0, put) ∧
      ∀ r0', put (some r0') = loopbackTcpRowsOf r0' r1 extra := by
  refine ⟨fun next => alloc.vec.Vec.mk ((loopbackTcpRowsOf r0 r1 extra).slice.set_opt 0#usize next),
    ?_, fun r0' => ?_⟩
  · rw [vec_rows_mut]; cases extra <;> rfl
  · cases extra with
    | none => rfl
    | some r2 => apply alloc.vec.Vec.ext; rfl

theorem loopbackTcpRowsOf_row_mut1 (r0 r1 : LoopbackTcpRow) (extra : Option LoopbackTcpRow) :
    ∃ put, tcpRows.row_mut (loopbackTcpRowsOf r0 r1 extra) 1#usize = ok (some r1, put) ∧
      ∀ r1', put (some r1') = loopbackTcpRowsOf r0 r1' extra := by
  refine ⟨fun next => alloc.vec.Vec.mk ((loopbackTcpRowsOf r0 r1 extra).slice.set_opt 1#usize next),
    ?_, fun r1' => ?_⟩
  · rw [vec_rows_mut]; cases extra <;> rfl
  · cases extra with
    | none => rfl
    | some r2 => apply alloc.vec.Vec.ext; rfl

/-! ### Reusable bare-IP loopback egress and full poll runners (2-row and 3-row) -/

/-- Reusable bare-IP loopback quiet-egress `finish_frame_cycle` (when `prepare`
emits nothing after `receive_frames` marked `received = true`, `touched = true`),
parametric over `finish_egress_poll`. -/
theorem bare_ip_loopback_egress_quiet_multi
    (start : ifaceOn! lm im) (ss ssOut : AppVecSockets) (finChg : Bool)
    (hQuiet : BareIpLoopbackStackQuiet start.stack)
    (hDue : ss.tcp.due_at = 0#u64)
    (hInput : ss.tcp.input = true)
    (hRep : ss.tcp.host.reports_owed = false)
    (hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
        vecTcpMemory ss.tcp.host 0#u64 = ok (none, ss.tcp.host))
    (hFinPoll : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem
        { ss with tcp := { ss.tcp with now := 0#u64, input := false, touched := true } } =
      ok (finChg, ssOut)) :
    iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss true true =
      ok (.SocketStateChanged, { start with local_turns := 0#u8 }, ⟨[], none⟩, ssOut) := by
  let ifc : ifaceOn! lm im := { start with local_turns := 0#u8 }
  replace hQuiet : BareIpLoopbackStackQuiet ifc.stack := hQuiet
  let ssNow : AppVecSockets := { ss with tcp := { ss.tcp with now := 0#u64 } }
  let ssDone : AppVecSockets := { ss with tcp := { ss.tcp with now := 0#u64, input := false, touched := true } }
  have hStep : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow =
      ok (.Nothing, ifc, ⟨[], none⟩, ssNow) := by
    unfold iface.egress.InterfaceOf.tcp_step; rw [ite_eq_left rfl]
    have hPrep : tx.Stack.prepare_tcp_ip lm.mem im.mem vecTcpMemory ifc.stack ss.tcp.host =
        ok (.None, ifc.stack, ss.tcp.host) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle (by rw [hQuiet.lastNow]; exact hPrepQuiet)).run
    apply thenOk3 hPrep; rfl
  have hTurnLoop : iface.egress.InterfaceOf.tcp_turn_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ssNow ifc loopbackZeroInstant ⟨[], none⟩ false false =
      ok (ifc, ⟨[], none⟩, ssNow, false, .Nothing) := by
    rw [iface.egress.InterfaceOf.tcp_turn_loop]; apply thenOk4 hStep; rfl
  have hTcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow false true =
      ok (.Nothing, ifc, ⟨[], none⟩, ssDone, true) := by
    unfold iface.egress.InterfaceOf.tcp_turn; apply thenOk5 hTurnLoop; dsimp only
    unfold sockets.tcp.TcpSockets.egress_done
    rw [show ssNow.tcp.input = true from hInput]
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
  rw [end_egress_poll_quiet (ss := ssDone) hRep (.inr (Nat.zero_le _))]
  apply thenOk2 hFinPoll
  rw [Bool.true_or]; rw [StackEffect.poll_result_of_eq, ite_eq_left rfl, Std.bind_ok]

/-- Full `InterfaceOf.poll` wrapper when `config_gen` is already synced. The poll first
sets the table's clock to the stack's, which is `0` here. -/
theorem bare_ip_loopback_poll_synced
    (ifc ifcRx ifcPull ifcOut : ifaceOn! lm im)
    (dev devRx devOut : BareIpLoopbackState)
    (ss ssPre ssRx ssPull ssOut : AppVecSockets) (received pulled : Bool) (res : iface.PollResult)
    (hQuiet : BareIpLoopbackStackQuiet ifc.stack)
    (hNow : ifc.now = loopbackZeroInstant)
    (hChg : ifc.changed = false)
    (hCfg : ss.config_gen = ifc.stack.config_gen)
    (fine : ss.tcp.host.micros = 0#u64)
    (hPrePull : iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpSockMem ifc
        (tableClocked ss 0#u64) = ok (true, ifc, ssPre))
    (hRecv : iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant dev ssPre =
      ok (received, ifcRx, devRx, ssRx))
    (hPull : iface.InterfaceOf.pull_phase lm.mem im.mem vecTcpSocketsMemory udpSockMem ifcRx ssRx =
      ok (pulled, ifcPull, ssPull))
    (hFin : iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem ifcPull loopbackZeroInstant devRx ssPull received pulled =
      ok (res, ifcOut, devOut, ssOut)) :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      ifc loopbackZeroInstant dev ss = ok (res, ifcOut, devOut, ssOut) := by
  have hAdv : iface.InterfaceOf.advance_time lm.mem im.mem ifc loopbackZeroInstant = ok (loopbackZeroInstant, ifc) := by
    unfold iface.InterfaceOf.advance_time; rw [hNow]
    apply thenOk (a := 0#u64) rfl; apply thenOk (a := 0#u64) rfl; rw [ite_eq_left rfl]
  rw [poll_dispatch, hQuiet.medium]
  dsimp only
  rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
    ifc ifc ifc loopbackZeroInstant loopbackZeroInstant dev ss hAdv (by simp [hChg])]
  rw [hQuiet.lastNow, clock_micros_zero hNow, clockedSockets_fine _ fine, hCfg, ite_eq_right (by simp)]
  apply thenOk3 hPrePull
  apply thenOk4 hRecv
  apply thenOk3 hPull
  exact hFin

/-- Empty-queue `receive_frames` on `bareIpLoopbackDevice`. -/
theorem bare_ip_loopback_receive_empty
    (ifc : ifaceOn! lm im) (ss : AppVecSockets) :
    iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ss =
      ok (false, ifc, ⟨[], none⟩, ss) := by
  unfold iface.ingress.InterfaceOf.receive_frames
  rw [iface.ingress.InterfaceOf.receive_frames_loop]
  apply thenOk2 (a := (none : Option (Slice U8)))
    (b := ({ queue := [], pending := none } : BareIpLoopbackState)) rfl
  rfl

#print axioms loopbackEchoPayload_len
#print axioms bare_ip_loopback_egress_quiet_multi
#print axioms bare_ip_loopback_poll_synced
#print axioms bare_ip_loopback_receive_empty

end StackGlue.Poll
