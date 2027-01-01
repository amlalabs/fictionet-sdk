import TcpLayer.Top.Calls.IdleWake
import StackProofs.Top.Glue.PollEgressIdle
import StackProofs.Top.Glue.TcpPullQuiet
import StackProofs.Effect.Iface.Quiet
import StackProofs.Effect.Sockets.FinishEgressPoll
import StackProofs.Top.Glue.PollPublicTcpLoopbackExchangeSynTx
import StackProofs.Top.Glue.TcpBareEmit
import FictionetStack.Groups.iface_InterfaceOf_finish_frame_cycle
import FictionetStack.Groups.iface_egress_InterfaceOf_turn
import FictionetStack.Groups.iface_egress_InterfaceOf_tcp_turn_loop
import FictionetStack.Groups.iface_InterfaceOf
import FictionetStack.Groups.iface_egress_lent
import FictionetStack.Groups.Stack_clamped_now
import FictionetStack.Groups.is_error
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_for_queues
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop

/-! # A poll of the bare-IP loopback in which TCP emits one frame

`send_tcp_ip`, `tcp_step`, `tcp_turn_loop`, `tcp_turn`, `turn`, `egress_until_blocked`, `egress_for_queues`,
`egress_loop` and `finish_frame_cycle` over `bareIpLoopbackDevice`, for a table of any size. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack fictionet_layer_tcp
open StackEffect.StorageSliceVec

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory} {arenas : lm.Arenas}
  {im : IpMemory} {ipArenas : im.Arenas}

namespace StackGlue.Poll

local notation:max "wireBytes" l:max => List.map (fun (x : U8) => UInt8.ofBitVec (UScalar.bv x)) l

private abbrev udpSockMem := vecUdpSocketsMemory .Off

private theorem wireBytes_eq_tb (l : List U8) : wireBytes l = TcpSegmentRfc.tb l := by
  unfold TcpSegmentRfc.tb
  apply List.map_congr_left
  intro x _
  show UInt8.ofBitVec x.bv = UInt8.ofBitVec (BitVec.ofNat 8 x.val)
  congr 1
  apply BitVec.eq_of_toNat_eq
  have hB : x.val < 256 := x.hBounds
  simp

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

private theorem bare_ip_loopback_lent_ok (stamp : fictionet_core.Time) (len : Usize) :
    ∃ (buf : Slice U8) (back : Option (Slice U8) → BareIpLoopbackState),
      iface.egress.lent bareIpLoopbackDevice ⟨[], none⟩ stamp len = ok (some buf, back) ∧
      buf.len = len ∧
      ∀ frame : Slice U8, back (some frame) = ⟨[], some frame⟩ := by
  unfold iface.egress.lent
  dsimp only [bareIpLoopbackDevice]
  let buf := grantUsedPrefix (bareIpLoopbackStorage.backing ⟨[], none⟩ len) len
    (bareIpLoopbackStorage.backingFits ⟨[], none⟩ stamp len _ _ rfl)
  have hLen : buf.len = len := grantUsedPrefix_len _ _ _
  have hGe : buf.len ≥ len := le_of_eq hLen.symm
  refine ⟨buf, fun o1 => ⟨[], some (match o1 with | some s1 => s1 | none => buf)⟩,
    ?_, hLen, fun _ => rfl⟩
  rw [Std.bind_ok]
  change (if buf.len ≥ len then _ else _) = _
  rw [ite_eq_left hGe]
  dsimp only [buf, bareIpLoopbackStorage]
  congr 1; congr 1; funext o1; cases o1 <;> rfl

private theorem full_prefix_idx_mut (input : Slice U8) (total : Usize) (hEq : total = input.len) :
    ∃ back : Slice U8 → Slice U8,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        input { «end» := total } = ok (input, back) ∧
      ∀ updated : Slice U8, updated.length = input.length → back updated = updated := by
  subst total
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.len_val, le_refl, ↓reduceIte]
  have whole : Slice.from (input.val.slice 0 input.length) (by
      simp [List.slice_zero_j, Slice.length]) = input := by
    apply Slice.ext; simp [List.slice_zero_j, Slice.length]
  rw [whole]
  refine ⟨_, rfl, ?_⟩
  intro updated same
  apply Slice.ext
  have lengths : updated.val.length = input.val.length := same
  simp [List.setSlice!, lengths]

private theorem drop20_idx_mut (input : Slice U8) (total segLen : Usize)
    (hLen : input.length = total.val) (hTot : total.val = 20 + segLen.val) :
    ∃ (pay : Slice U8) (putPay : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        input { start := 20#usize, «end» := total } = ok (pay, putPay) ∧
      pay.length = segLen.val ∧
      ∀ body : Slice U8, body.length = segLen.val →
        (putPay body).length = total.val ∧ (putPay body).val.drop 20 = body.val := by
  have h20 : (20#usize : Usize).val = 20 := rfl
  obtain ⟨⟨pay, putPay⟩, hIdx, _, hPayLen, hPut⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec
      { start := 20#usize, «end» := total } input
      (by show (20#usize : Usize).val ≤ total.val; omega)
      (by show total.val ≤ input.length; omega))
  refine ⟨pay, putPay, hIdx, by
    have hPL : pay.length = total.val - (20#usize : Usize).val := hPayLen
    omega, ?_⟩
  intro body hBodyLen
  have hVal : (putPay body).val = input.val.setSlice! 20 body.val := by
    rw [hPut body]; simp [Slice.setSlice!, h20]
  have hOutLen : (putPay body).length = total.val := by
    show (putPay body).val.length = total.val; rw [hVal, List.length_setSlice!]; exact hLen
  have hDrop : (putPay body).val.drop 20 = body.val := by
    have hInL : input.val.length = total.val := hLen
    have hBodyL : body.val.length = segLen.val := hBodyLen
    rw [hVal, List.setSlice!]
    have hMin : min body.val.length (input.val.length - 20) = body.val.length :=
      Nat.min_eq_left (by omega)
    rw [hMin, List.take_of_length_le (le_refl _),
      show 20 + body.val.length = input.val.length by omega, List.drop_length, List.append_nil,
      List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    simp
  exact ⟨hOutLen, hDrop⟩

theorem finish_egress_poll_no_pending (ss : AppVecSockets)
    (hTouched : ss.tcp.touched = true) (hRoom : ss.tcp.room_given = false)
    (hPend : ss.tcp.pending = false) (unswept : ss.udp.leaving = 0#usize) :
    sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem ss =
      ok (ss.arrived_changed || (ss.tcp.called || ss.tcp.reported),
        { ss with
          tcp := { ss.tcp with touched := false, called := false, reported := false }
          arrived_changed := false }) := by
  rw [StackEffect.socketSet_finish_egress_poll_unswept unswept]
  unfold sockets.upper.SocketSet.finish_tcp_poll
  rw [hTouched, ite_eq_left rfl]
  apply thenOk2 (a := ss.tcp.entries) (b := (ss.tcp.epoch, false))
    (by rw [hRoom, ite_eq_right (by decide : ¬ false = true)])
  simp [hRoom, hPend]

/-- The rows of a table of the loopback are those of its vector. -/
theorem loopback_rows_count (v : alloc.vec.Vec LoopbackTcpRow) :
    vecTcpMemory.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count v = ok v.slice.len := by
  change layer.Rows.Blanket.count (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v = ok v.slice.len
  unfold layer.Rows.Blanket.count
  exact thenOk (a := v.slice) rfl rfl

/-- The `finish_frame_cycle` of a poll in which TCP emits exactly one frame and then has nothing at `now = 0`.
The deadline that the poll leaves is the answer of `Tcp::idle_wake`, whatever it is. -/
theorem bare_ip_loopback_egress_one_tcp_frame
    (start : ifaceOn! lm im) (ss : AppVecSockets) (ssOut : U64 → AppVecSockets)
    (hostPrep hostAfter : AppVecTcpHost)
    (req : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)
    (segLen total : Usize) (segBytes : List UInt8) (received : Bool)
    (hQuiet : BareIpLoopbackStackQuiet start.stack)
    (hDue : ss.tcp.due_at = 0#u64)
    (hSrc : req.source = .V4 loopbackIpv4Octets)
    (hDst : req.destination = .V4 loopbackIpv4Octets)
    (hProto : req.protocol = 6#u8)
    (hHop : req.hop_limit = none)
    (hDf : req.df_mode = .Want)
    (hPay32 : req.payload.val = segLen.val)
    (hSegBound : segLen.val ≤ 1480)
    (hTotAdd : (20#usize + segLen : Result Usize) = ok total)
    (hTotVal : total.val = 20 + segLen.val)
    (hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
        vecTcpMemory ss.tcp.host 0#u64 =
      ok (some { len := segLen, requested := req, least := 0#usize }, hostPrep))
    (hEmit : ∀ out : Slice U8, out.length = segLen.val →
      ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit
          vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
        out'.length = segLen.val ∧
        TcpSegmentRfc.tb out'.val = segBytes)
    (hAfterDef : hostAfter.deferred_mask = 0#u8)
    (hAfterRep : hostAfter.reports_owed = false)
    (hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.prepare
        vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter))
    (hFinPoll : ∀ due, ∃ changed, sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem
        { ss with tcp := { ss.tcp with
          host := hostAfter, now := 0#u64, due_at := due, input := false, touched := true } } =
      ok (changed, ssOut due)) :
    ∃ (due : U64) (ip' : StackEffect.StackIp im) (frame : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram),
      let ifc' : ifaceOn! lm im :=
        { start with local_turns := 0#u8, stack := { start.stack with ip := ip', turn := .Second } }
      iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss received true =
        ok (.SocketStateChanged, ifc', ⟨[frame], none⟩, ssOut due) ∧
      BareIpLoopbackStackQuiet ifc'.stack ∧
      frame.length = total.val ∧
      FictionetSpec.Ip.Ipv4Encodes d (wireBytes frame.val) ∧
      d.header.ihl.toNat = 5 ∧ d.header.totalLength.toNat = total.val ∧
      d.header.tos.toNat = req.tos.val ∧ d.header.identification.toNat = 0 ∧
      d.header.df = true ∧ d.header.mf = false ∧ d.header.fragmentOffset.toNat = 0 ∧
      d.header.ttl.toNat = 64 ∧ d.header.protocol.toNat = 6 ∧
      d.header.src.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.dst.toNat = bareIpLoopbackCidr.address.val ∧
      d.header.options = [] ∧
      d.payload = segBytes := by
  let ifc : ifaceOn! lm im := { start with local_turns := 0#u8 }
  replace hQuiet : BareIpLoopbackStackQuiet ifc.stack := hQuiet
  let plan : tx.IpPlan := { hdr_len := 20#usize, total := total, request := req }
  obtain ⟨_, _, hTxHdr⟩ :=
    bare_ip_loopback_tx_ip_header_tcp { ifc.stack with turn := .First } req
      { hQuiet with } hSrc hDst hHop (by change req.payload.val ≤ 1480; omega)
  have hPrepIp : tx.Stack.prepare_tcp_ip lm.mem im.mem vecTcpMemory ifc.stack ss.tcp.host =
      ok (.Emit plan, { ifc.stack with turn := .First }, hostPrep) := by
    exact (StackEffect.Tx.PrepareTcpIp.emit (by rw [hQuiet.lastNow]; exact hPrep)
      ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans hTxHdr) hTotAdd
      (StackEffect.Tx.turns_back_loopback hQuiet.ipLoopback hQuiet.medium _)).run
  obtain ⟨buf, putBuf, hLent, hBufLen, hPutBuf⟩ := bare_ip_loopback_lent_ok loopbackZeroInstant total
  have hBufLength : buf.length = total.val := by
    have := congrArg UScalar.val hBufLen; simpa [Slice.len_val] using this
  obtain ⟨backFull, hIdxFull, hBackFullId⟩ := full_prefix_idx_mut buf total hBufLen.symm
  obtain ⟨pay, putPay, hIdxPay, hPayLen, hPutPaySpec⟩ :=
    drop20_idx_mut buf total segLen hBufLength hTotVal
  obtain ⟨body, hEmitCall, hBodyLen, hBodyBytes⟩ := hEmit pay hPayLen
  obtain ⟨hPutPayLen, hPutPayDrop⟩ := hPutPaySpec body hBodyLen
  have hBackFull : backFull (putPay body) = putPay body := hBackFullId (putPay body) (by omega)
  have hPutPaySliceLen : total = (putPay body).len :=
    UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hPutPayLen.symm)
  obtain ⟨backPkt, hIdxPkt, hBackPktId⟩ := full_prefix_idx_mut (putPay body) total hPutPaySliceLen
  obtain ⟨host', frame, d, hWrap, hQuiet', hFrameLen, _, hEnc, hIhl, hTotD, hTos, hId,
      hDfD, hMf, hOff, hTtl, hPr, hSrcD, hDstD, hOpts, hPayD⟩ :=
    bare_ip_loopback_ip_wrap_tcp { ifc.stack with turn := .First } req (putPay body)
      { hQuiet with } hSrc hDst hProto hHop hDf (by omega) (by omega)
  let ip' : StackEffect.StackIp im := { ifc.stack.ip with host := host' }
  have hBackPkt : backPkt frame = frame := hBackPktId frame hFrameLen
  have hPayEq : d.payload = segBytes := by
    rw [hPayD, ← List.map_drop, hPutPayDrop, wireBytes_eq_tb, hBodyBytes]
  have hEmitIp : tx.Stack.emit_tcp_ip lm.mem im.mem vecTcpMemory { ifc.stack with turn := .First } hostPrep
      plan buf = ok ({ ifc.stack with ip := ip', turn := .Second }, hostAfter, frame) := by
    unfold tx.Stack.emit_tcp_ip
    have h20Le : (20#usize : Usize) ≤ buf.len := by rw [hBufLen]; change 20 ≤ total.val; omega
    have hTotLe : total ≤ buf.len := le_of_eq hBufLen.symm
    simp only [plan, h20Le, hTotLe, ↓reduceIte, hIdxFull, hIdxPay, hQuiet.lastNow, hEmitCall,
      hBackFull, hIdxPkt, hWrap, hBackPkt, ip', Std.bind_ok, Std.uncurry_apply_pair]
  let ssNow : AppVecSockets := { ss with tcp := { ss.tcp with now := 0#u64 } }
  let ssSent : AppVecSockets := { ssNow with tcp := { ssNow.tcp with host := hostAfter } }
  let ifcSent : ifaceOn! lm im :=
    { ifc with stack := { ifc.stack with ip := ip', turn := .Second } }
  have hStep1 : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow =
      ok (.Sent, ifcSent, ⟨[frame], none⟩, ssSent) := by
    unfold iface.egress.InterfaceOf.tcp_step; rw [ite_eq_left rfl]
    apply thenOk3 hPrepIp; dsimp only
    let ssPrep : AppVecSockets := { ssNow with tcp := { ssNow.tcp with host := hostPrep } }
    have hSend : iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory
        udpSockMem { ifc.stack with turn := .First } ssPrep plan loopbackZeroInstant ⟨[], none⟩ =
        ok (true, { ifc.stack with ip := ip', turn := .Second }, ssSent, ⟨[frame], none⟩) := by
      exact StackEffect.Tx.SendTcpIp.run (.sent hLent hEmitIp (by rw [hPutBuf frame]; rfl))
    apply thenOk4 hSend; rw [ite_eq_left rfl]
  obtain ⟨due, idle, -⟩ := TcpTop.idle_wake_eq_wake vecTcpStorageLaws.rows
    (loopback_rows_count hostAfter.rows)
  let ssIdle : AppVecSockets := { ssSent with tcp := { ssSent.tcp with due_at := due } }
  have hStep2 : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifcSent loopbackZeroInstant ⟨[frame], none⟩ ssIdle =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, ssIdle) := by
    unfold iface.egress.InterfaceOf.tcp_step; rw [ite_eq_left rfl]
    have hPrep2 : tx.Stack.prepare_tcp_ip lm.mem im.mem vecTcpMemory ifcSent.stack hostAfter =
        ok (.None, ifcSent.stack, hostAfter) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle
        (by rw [show ifcSent.stack.last_now = 0#u64 from hQuiet.lastNow]; exact hPrepQuiet)).run
    apply thenOk3 hPrep2; rfl
  have hTurnLoop : iface.egress.InterfaceOf.tcp_turn_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ssNow ifc loopbackZeroInstant ⟨[], none⟩ false false =
      ok (ifcSent, ⟨[frame], none⟩, ssIdle, true, .Nothing) := by
    rw [iface.egress.InterfaceOf.tcp_turn_loop]; apply thenOk4 hStep1
    apply thenOk idle
    by_cases future : due > ssSent.tcp.now
    · rw [ite_eq_left future]
    · rw [ite_eq_right future, ite_eq_right (by decide : ¬ false = true), iface.egress.InterfaceOf.tcp_turn_loop]
      apply thenOk4 hStep2; rfl
  let ssDone : AppVecSockets :=
    { ss with tcp := { ss.tcp with
      host := hostAfter, now := 0#u64, due_at := due, input := false, touched := true } }
  have hTcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow false received =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, ssDone, true) := by
    unfold iface.egress.InterfaceOf.tcp_turn; apply thenOk5 hTurnLoop; dsimp only
    unfold sockets.tcp.TcpSockets.egress_done
    rw [ite_eq_left (by simp), Std.bind_ok, Bool.or_true]
  have hTurn : iface.egress.InterfaceOf.turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow (true, false) received =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, ssDone, true) := by
    unfold iface.egress.InterfaceOf.turn
    cases hT : ifc.stack.turn
    · apply thenOk (show tx.Stack.tcp_first lm.mem im.mem ifc.stack = ok true by simp only [StackEffect.Tx.tcp_first_eq]; rw [hT])
      rw [ite_eq_left rfl]
      apply thenOk5 (a := ifcSent) (b := ⟨[frame], none⟩) (c := ssDone) (d := true) (e := iface.Went.Nothing)
        (by rw [ite_eq_left rfl]; exact thenOk5 hTcpTurn rfl)
      rw [ite_eq_right (by decide : ¬ false = true)]
    · apply thenOk (show tx.Stack.tcp_first lm.mem im.mem ifc.stack = ok false by simp only [StackEffect.Tx.tcp_first_eq]; rw [hT])
      rw [ite_eq_right (by decide : ¬ false = true)]
      apply thenOk5 (a := ifc) (b := ⟨[], none⟩) (c := ssNow) (d := received) (e := iface.Went.Nothing)
        (by rw [ite_eq_right (by decide : ¬ false = true)])
      rw [ite_eq_left rfl]; exact hTcpTurn
  have hLoop : iface.egress.InterfaceOf.egress_until_blocked_loop true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok ((true, false), ifcSent, ⟨[frame], none⟩, ssDone) := by
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop]
    apply thenOk (show Stack.impl.last_now lm.mem im.mem ifc.stack = ok 0#u64 by
      simp only [StackEffect.last_now_eq]; exact congrArg ok hQuiet.lastNow)
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk (show sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory
      { ss.tcp with now := 0#u64 } 0#u64 = ok true by
      unfold sockets.tcp.TcpSockets.egress_due; rw [hDue]; simp)
    apply thenOk2 (a := ss.udp) (b := false) (by rw [ite_eq_left rfl])
    have owes : StackEffect.owesNow ifcSent.stack = ok false :=
      StackEffect.owesNow_empty hQuiet'.ipOwesNone hQuiet'.linkOwedUpLen
    rw [ite_eq_left rfl]
    exact thenOk5 hTurn (by
      simp only [StackEffect.quiet_unasked (s := ifcSent) hQuiet'.lookups owes, Std.bind_ok,
        Std.uncurry_apply_pair])
  have hUntil : iface.egress.InterfaceOf.egress_until_blocked true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok ((true, false), ifcSent, ⟨[frame], none⟩, ssDone) := by
    exact (egress_until_blocked_idle hQuiet.inside
      (bare_ip_loopback_lower_drain_idle ifc loopbackZeroInstant ⟨[], none⟩ received hQuiet)).trans hLoop
  have hForQueues : iface.egress.InterfaceOf.egress_for_queues true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok (true, ifcSent, ⟨[frame], none⟩, ssDone) := by
    unfold iface.egress.InterfaceOf.egress_for_queues
    apply thenOk4_2 hUntil
    rw [ite_eq_right (by decide : ¬ false = true)]
  have hEgressLoop : iface.egress.InterfaceOf.egress_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss received true =
      ok (true, ifcSent, ⟨[frame], none⟩, ssDone) := by
    unfold iface.egress.InterfaceOf.egress_loop; rw [ite_eq_left rfl]; exact hForQueues
  refine ⟨due, ip', frame, d, ?_, hQuiet', by omega, hEnc, hIhl, by omega, hTos, hId, hDfD, hMf, hOff,
    hTtl, hPr, hSrcD, hDstD, hOpts, hPayEq⟩
  unfold iface.InterfaceOf.finish_frame_cycle
  apply thenOk4 hEgressLoop
  refine thenOk ((StackEffect.last_now_eq _).trans (congrArg ok hQuiet'.lastNow)) ?_
  rw [end_egress_poll_quiet (ss := ssDone) hAfterRep (.inl hAfterDef)]
  obtain ⟨_, finish⟩ := hFinPoll due
  apply thenOk2 finish
  rw [Bool.true_or]; rw [StackEffect.poll_result_of_eq, ite_eq_left rfl, Std.bind_ok]

end StackGlue.Poll
