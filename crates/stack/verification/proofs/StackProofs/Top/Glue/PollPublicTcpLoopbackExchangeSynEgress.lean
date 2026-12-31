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
import FictionetStack.Groups.sockets_ListenEndpoint
import FictionetStack.Groups.iface_egress_lent
import FictionetStack.Groups.Stack_clamped_now
import FictionetStack.Groups.is_error
import StackProofs.Effect.Iface.PollResultOf
import StackProofs.Effect.Stack.LastNow
import StackProofs.Effect.Tx.TcpFirst
import StackProofs.Effect.Tx.PrepareTcpIp
import StackProofs.Effect.Tx.SendTcpIp
import FictionetStack.Groups.iface_InterfaceOf_poll
import FictionetStack.Groups.iface_InterfaceOf_poll_medium
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_for_queues
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_loop
import FictionetStack.Groups.iface_egress_InterfaceOf_egress_until_blocked_loop
import FictionetStack.Groups.iface_InterfaceOf_advance_time
import FictionetStack.Groups.iface_ingress_InterfaceOf_receive_frames_loop
import StackProofs.Top.Glue.ClockedSocketsSelf

/-! # Bare-IP loopback TCP first poll: SYN egress

Proves:
1. A reusable bare-IP loopback single-TCP-frame egress lemma covering
   `send_tcp_ip`, `tcp_step`, `tcp_turn_loop`, `tcp_turn`, `turn`,
   `egress_until_blocked`, `egress_for_queues`, `egress_loop`, and
   `finish_frame_cycle` over `bareIpLoopbackDevice`.
2. The actual first poll (`InterfaceOf.poll` at `loopbackZeroInstant` on an empty
   `bareIpLoopbackDevice`): syncs `config_gen`, observes no incoming frames,
   emits the exact 52-byte IPv4+TCP SYN frame (`Ipv4Encodes` + RFC
   `TcpProtoSpec.WireRoundTrip.encode`) into `dev.queue = [synFrame]`,
   and preserves `BareIpLoopbackStackQuiet`. -/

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

private theorem bare_ip_loopback_lent_ok (stamp : time.Instant) (len : Usize) :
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

private theorem full_prefix_index_mut (input : Slice U8) (total : Usize) (hEq : total = input.len) :
    ∃ back : Slice U8 → Slice U8,
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        input { «end» := total } = ok (input, back) ∧
      ∀ updated : Slice U8, updated.length = input.length → back updated = updated := by
  subst total
  simp only [core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, Slice.len_val, le_refl, ↓reduceIte]
  have whole : Slice.from (input.val.slice 0 input.length) (by
      simp [List.slice_zero_j, Slice.length]) = input := by
    apply Slice.ext
    simp [List.slice_zero_j, Slice.length]
  rw [whole]
  refine ⟨_, rfl, ?_⟩
  intro updated same
  apply Slice.ext
  have lengths : updated.val.length = input.val.length := same
  simp [List.setSlice!, lengths]

private theorem drop20_index_mut (input : Slice U8) (total segLen : Usize)
    (hLen : input.length = total.val) (hTot : total.val = 20 + segLen.val) :
    ∃ (pay : Slice U8) (putPay : Slice U8 → Slice U8),
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8)
        input { start := 20#usize, «end» := total } = ok (pay, putPay) ∧
      pay.length = segLen.val ∧
      ∀ body : Slice U8, body.length = segLen.val →
        (putPay body).length = total.val ∧ (putPay body).val.drop 20 = body.val := by
  have h20 : (20#usize : Usize).val = 20 := rfl
  obtain ⟨⟨pay, putPay⟩, hIdx, hPayVal, hPayLen, hPut⟩ := Library.ok_of_spec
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
    show (putPay body).val.length = total.val
    rw [hVal, List.length_setSlice!]; exact hLen
  have hDrop : (putPay body).val.drop 20 = body.val := by
    have hInL : input.val.length = total.val := hLen
    have hBodyL : body.val.length = segLen.val := hBodyLen
    rw [hVal]
    have hSet : input.val.setSlice! 20 body.val = input.val.take 20 ++ body.val := by
      rw [List.setSlice!]
      have hMin : min body.val.length (input.val.length - 20) = body.val.length :=
        Nat.min_eq_left (by omega)
      rw [hMin, List.take_of_length_le (le_refl _),
        show 20 + body.val.length = input.val.length by omega, List.drop_length, List.append_nil]
    rw [hSet, List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    simp
  exact ⟨hOutLen, hDrop⟩

private theorem single_row_idle_wake_two (host : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (hRows : host.rows = loopbackTwoTcpRows r0 r1)
    (hOwed : host.owed_len = 0#usize) (hDef : host.deferred_mask = 0#u8) :
    Tcp.single_row_idle_wake vecTcpMemory host = ok 0#u64 := by
  unfold Tcp.single_row_idle_wake
  rw [hOwed, hDef]
  have hCastU8 : UScalar.cast .Usize (0#u8 : U8) = 0#usize :=
    UScalar.eq_of_val_eq (by rw [UScalar.cast_val_eq]; decide)
  rw [hCastU8]
  apply thenOk (a := 0#usize) rfl
  apply thenOk (a := 0#usize) (by simp [lift]; decide)
  rw [ite_eq_left rfl, hRows]
  apply thenOk (loopback_row_count r0 r1)
  rw [ite_eq_right (by decide : ¬ (2#usize : Usize) ≤ 1#usize)]

/-- Reusable bare-IP loopback single-TCP-frame egress lemma covering
`finish_frame_cycle` over `bareIpLoopbackDevice` when TCP emits exactly one
frame and then becomes quiet at `now = 0`. -/
theorem bare_ip_loopback_egress_one_tcp_frame
    (start : ifaceOn! lm im) (ss : AppVecSockets)
    (hostPrep hostAfter : AppVecTcpHost) (r0' r1' : LoopbackTcpRow)
    (req : fictionet_interface_datagrams.IpSend U32 Unit)
    (segLen total : Usize) (segBytes : List UInt8) (received : Bool)
    (hQuiet : BareIpLoopbackStackQuiet start.stack)
    (hDue : ss.tcp.due_at = 0#u64)
    (hPend : ss.tcp.pending = false)
    (hRoom : ss.tcp.room_given = false) (unswept : ss.udp.leaving = 0#usize)
    (hSrc : req.source = .V4 loopbackIpv4Octets)
    (hDst : req.destination = .V4 loopbackIpv4Octets)
    (hProto : req.protocol = 6#u8)
    (hHop : req.hop_limit = none)
    (hDf : req.df_mode = .Want)
    (hPay32 : req.payload.val = segLen.val)
    (hSegBound : segLen.val ≤ 1480)
    (hTotAdd : (20#usize + segLen : Result Usize) = ok total)
    (hTotVal : total.val = 20 + segLen.val)
    (hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        vecTcpMemory ss.tcp.host 0#u64 =
      ok (some { len := segLen, requested := req, least := 0#usize }, hostPrep))
    (hEmit : ∀ out : Slice U8, out.length = segLen.val →
      ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
          vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
        out'.length = segLen.val ∧
        TcpSegmentRfc.tb out'.val = segBytes)
    (hAfterRows : hostAfter.rows = loopbackTwoTcpRows r0' r1')
    (hAfterOwed : hostAfter.owed_len = 0#usize)
    (hAfterDef : hostAfter.deferred_mask = 0#u8)
    (hAfterRep : hostAfter.reports_owed = false)
    (hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter)) :
    ∃ (ip' : StackEffect.StackIp im) (frame : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram),
      let ifc' : ifaceOn! lm im :=
        { start with local_turns := 0#u8, stack := { start.stack with ip := ip', turn := .Second } }
      let ss' : AppVecSockets :=
        { ss with
          tcp := { ss.tcp with
            host := hostAfter, now := 0#u64, input := false,
            touched := false, called := false, reported := false },
          arrived_changed := false }
      iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss received true =
        ok (.SocketStateChanged, ifc', ⟨[frame], none⟩, ss') ∧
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
  obtain ⟨totalBytes, _, hTxHdr⟩ :=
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
  obtain ⟨backFull, hIdxFull, hBackFullId⟩ := full_prefix_index_mut buf total hBufLen.symm
  obtain ⟨pay, putPay, hIdxPay, hPayLen, hPutPaySpec⟩ :=
    drop20_index_mut buf total segLen hBufLength hTotVal
  obtain ⟨body, hEmitCall, hBodyLen, hBodyBytes⟩ := hEmit pay hPayLen
  obtain ⟨hPutPayLen, hPutPayDrop⟩ := hPutPaySpec body hBodyLen
  have hBackFull : backFull (putPay body) = putPay body :=
    hBackFullId (putPay body) (by omega)
  have hPutPaySliceLen : total = (putPay body).len := by
    apply UScalar.eq_of_val_eq; simpa [Slice.len_val] using hPutPayLen.symm
  obtain ⟨backPkt, hIdxPkt, hBackPktId⟩ := full_prefix_index_mut (putPay body) total hPutPaySliceLen
  obtain ⟨ip', frame, d, hWrap, hQuiet', hFrameLen, _, hEnc, hIhl, hTotD, hTos, hId,
      hDfD, hMf, hOff, hTtl, hPr, hSrcD, hDstD, hOpts, hPayD⟩ :=
    bare_ip_loopback_ip_wrap_tcp { ifc.stack with turn := .First } req (putPay body)
      { hQuiet with } hSrc hDst hProto hHop hDf (by omega) (by omega)
  have hBackPkt : backPkt frame = frame := hBackPktId frame hFrameLen
  have hPayEq : d.payload = segBytes := by
    rw [hPayD, ← List.map_drop, hPutPayDrop, wireBytes_eq_tb, hBodyBytes]
  have hEmitIp : tx.Stack.emit_tcp_ip lm.mem im.mem vecTcpMemory { ifc.stack with turn := .First } hostPrep
      plan buf = ok ({ ifc.stack with ip := ip', turn := .Second }, hostAfter, frame) := by
    unfold tx.Stack.emit_tcp_ip
    have h20Le : (20#usize : Usize) ≤ buf.len := by rw [hBufLen]; change 20 ≤ total.val; omega
    have hTotLe : total ≤ buf.len := le_of_eq hBufLen.symm
    simp only [plan, h20Le, hTotLe, ↓reduceIte, hIdxFull, hIdxPay, hQuiet.lastNow, hEmitCall,
      hBackFull, hIdxPkt, hWrap, hBackPkt, Std.bind_ok, Std.uncurry_apply_pair]
  let ssNow : AppVecSockets := { ss with tcp := { ss.tcp with now := 0#u64 } }
  let ssSent : AppVecSockets := { ssNow with tcp := { ssNow.tcp with host := hostAfter } }
  let ifcSent : ifaceOn! lm im :=
    { ifc with stack := { ifc.stack with ip := ip', turn := .Second } }
  have hStep1 : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow =
      ok (.Sent, ifcSent, ⟨[frame], none⟩, ssSent) := by
    unfold iface.egress.InterfaceOf.tcp_step
    rw [ite_eq_left rfl]
    apply thenOk3 hPrepIp
    dsimp only
    let ssPrep : AppVecSockets := { ssNow with tcp := { ssNow.tcp with host := hostPrep } }
    have hSend : iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory
        udpSockMem { ifc.stack with turn := .First } ssPrep plan loopbackZeroInstant ⟨[], none⟩ =
        ok (true, { ifc.stack with ip := ip', turn := .Second }, ssSent, ⟨[frame], none⟩) := by
      exact StackEffect.Tx.SendTcpIp.run (.sent hLent hEmitIp (by rw [hPutBuf frame]; rfl))
    apply thenOk4 hSend
    rw [ite_eq_left rfl]
  have hStep2 : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifcSent loopbackZeroInstant ⟨[frame], none⟩ ssSent =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, ssSent) := by
    unfold iface.egress.InterfaceOf.tcp_step
    rw [ite_eq_left rfl]
    have hPrep2 : tx.Stack.prepare_tcp_ip lm.mem im.mem vecTcpMemory ifcSent.stack hostAfter =
        ok (.None, ifcSent.stack, hostAfter) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle
        (by rw [show ifcSent.stack.last_now = 0#u64 from hQuiet.lastNow]; exact hPrepQuiet)).run
    apply thenOk3 hPrep2
    rfl
  have hTurnLoop : iface.egress.InterfaceOf.tcp_turn_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ssNow ifc loopbackZeroInstant ⟨[], none⟩ false false =
      ok (ifcSent, ⟨[frame], none⟩, ssSent, true, .Nothing) := by
    rw [iface.egress.InterfaceOf.tcp_turn_loop]
    apply thenOk4 hStep1
    have hWake0 : Tcp.single_row_idle_wake vecTcpMemory hostAfter = ok 0#u64 :=
      single_row_idle_wake_two hostAfter r0' r1' hAfterRows hAfterOwed hAfterDef
    apply thenOk hWake0
    rw [ite_eq_right (by decide : ¬ ((0#u64 : U64) != 0#u64) = true)]
    rw [iface.egress.InterfaceOf.tcp_turn_loop]
    apply thenOk4 hStep2
    rfl
  let tsDone : sockets.tcp.TcpSockets Unit (alloc.vec.Vec sockets.TcpEntry) (alloc.vec.Vec U8)
      (alloc.vec.Vec fictionet_layer_tcp.assemble.Run) (alloc.vec.Vec LoopbackTcpRow)
      (alloc.vec.Vec fictionet_layer_tcp.Owed) :=
    { ssSent.tcp with input := false, touched := true }
  have hTcpTurn : iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow false received =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }, true) := by
    unfold iface.egress.InterfaceOf.tcp_turn
    apply thenOk5 hTurnLoop
    dsimp only
    unfold sockets.tcp.TcpSockets.egress_done
    rw [ite_eq_left (by simp), Std.bind_ok, Bool.or_true]
  have hTurn : iface.egress.InterfaceOf.turn true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow (true, false) received =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }, true) := by
    unfold iface.egress.InterfaceOf.turn
    cases hT : ifc.stack.turn
    · have hFirst : tx.Stack.tcp_first lm.mem im.mem ifc.stack = ok true := by
        simp only [StackEffect.Tx.tcp_first_eq]; rw [hT]
      apply thenOk hFirst
      rw [ite_eq_left rfl]
      have hStep : (if true = true then do
          let (first1, self2, device2, socket_set2, changed2) ←
            iface.egress.InterfaceOf.tcp_turn true lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory
              udpSockMem ifc loopbackZeroInstant ⟨[], none⟩ ssNow false received
          ok (self2, device2, socket_set2, changed2, first1)
        else ok (ifc, ⟨[], none⟩, ssNow, received, iface.Went.Nothing)) =
          ok (ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }, true, iface.Went.Nothing) := by
        rw [ite_eq_left rfl]; exact thenOk5 hTcpTurn rfl
      apply thenOk5 hStep
      rw [ite_eq_right (by decide : ¬ false = true)]
    · have hFirst : tx.Stack.tcp_first lm.mem im.mem ifc.stack = ok false := by
        simp only [StackEffect.Tx.tcp_first_eq]; rw [hT]
      apply thenOk hFirst
      rw [ite_eq_right (by decide : ¬ false = true)]
      apply thenOk5 (a := ifc) (b := ⟨[], none⟩) (c := ssNow) (d := received) (e := iface.Went.Nothing)
        (by rw [ite_eq_right (by decide : ¬ false = true)])
      rw [ite_eq_left rfl]
      exact hTcpTurn
  have hLoop : iface.egress.InterfaceOf.egress_until_blocked_loop true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok ((true, false), ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }) := by
    rw [iface.egress.InterfaceOf.egress_until_blocked_loop]
    have hLast : Stack.impl.last_now lm.mem im.mem ifc.stack = ok 0#u64 := by
      simp only [StackEffect.last_now_eq]; exact congrArg ok hQuiet.lastNow
    have hDueOk : sockets.tcp.TcpSockets.egress_due vecTcpSocketsMemory
        { ss.tcp with now := 0#u64 } 0#u64 = ok true := by
      unfold sockets.tcp.TcpSockets.egress_due; rw [hDue]; simp
    apply thenOk hLast
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk hDueOk
    apply thenOk2 (a := ss.udp) (b := false) (by rw [ite_eq_left rfl])
    have owes : StackEffect.owesNow ifcSent.stack = ok false :=
      StackEffect.owesNow_empty hQuiet'.ipIcmpLen hQuiet'.linkOwedUpLen
    rw [ite_eq_left rfl]
    exact thenOk5 hTurn (by
      simp only [StackEffect.quiet_unasked (s := ifcSent) hQuiet'.lookups owes, Std.bind_ok,
        Std.uncurry_apply_pair])
  have hLower := bare_ip_loopback_lower_drain_idle ifc loopbackZeroInstant
    ⟨[], none⟩ received hQuiet
  have hUntil : iface.egress.InterfaceOf.egress_until_blocked true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok ((true, false), ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }) := by
    exact (egress_until_blocked_idle hQuiet.inside hLower).trans hLoop
  have hForQueues : iface.egress.InterfaceOf.egress_for_queues true true false lm.mem im.mem
      bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok (true, ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }) := by
    unfold iface.egress.InterfaceOf.egress_for_queues
    apply thenOk4_2 hUntil
    rw [ite_eq_right (by decide : ¬ false = true)]
  have hEgressLoop : iface.egress.InterfaceOf.egress_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss received true =
      ok (true, ifcSent, ⟨[frame], none⟩, { ssSent with tcp := tsDone }) := by
    unfold iface.egress.InterfaceOf.egress_loop
    rw [ite_eq_left rfl]
    exact hForQueues
  refine ⟨ip', frame, d, ?_, hQuiet', by omega, hEnc, hIhl, by omega, hTos, hId, hDfD, hMf, hOff,
    hTtl, hPr, hSrcD, hDstD, hOpts, hPayEq⟩
  unfold iface.InterfaceOf.finish_frame_cycle
  apply thenOk4 hEgressLoop
  refine thenOk ((StackEffect.last_now_eq _).trans (congrArg ok hQuiet'.lastNow)) ?_
  rw [end_egress_poll_quiet (ss := { ssSent with tcp := tsDone }) hAfterRep (.inl hAfterDef)]
  have hFinPoll : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem
      { ssSent with tcp := tsDone } =
      ok (ssSent.arrived_changed || (tsDone.called || tsDone.reported),
        { ssSent with
          tcp := { tsDone with touched := false, called := false, reported := false },
          arrived_changed := false }) := by
    rw [StackEffect.socketSet_finish_egress_poll_unswept (ss := { ssSent with tcp := tsDone }) unswept]
    unfold sockets.upper.SocketSet.finish_tcp_poll
    have hTouched : tsDone.touched = true := rfl
    have hRoom' : tsDone.room_given = false := hRoom
    have hPend' : tsDone.pending = false := hPend
    rw [hTouched, ite_eq_left rfl]
    apply thenOk2 (a := tsDone.entries) (b := (tsDone.epoch, false))
      (by rw [hRoom', ite_eq_right (by decide : ¬ false = true)])
    simp [hRoom', hPend']
  apply thenOk2 hFinPoll
  rw [Bool.true_or]
  rw [StackEffect.poll_result_of_eq, ite_eq_left rfl, Std.bind_ok]

/-- Result bundle for the first poll: bare-IP loopback SYN egress from the opened
server/client pair on an empty `bareIpLoopbackDevice`. -/
structure BareIpLoopbackPoll1SynOutcome
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) where
  synTx : BareIpLoopbackSynTxOutcome opened
  iface1 : ifaceOn! lm im
  synFrame : Slice U8
  ss1 : AppVecSockets
  ipDatagram : FictionetSpec.Ip.Ipv4Datagram
  poll1 :
    iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 loopbackZeroInstant ⟨[], none⟩ opened.ssConnect =
      ok (.SocketStateChanged, iface1, ⟨[synFrame], none⟩, ss1)
  quiet1 : BareIpLoopbackStackQuiet iface1.stack
  iface1Now : iface1.now = loopbackZeroInstant
  iface1Changed : iface1.changed = false
  iface1ConfigGen : iface1.stack.config_gen = f.iface1.stack.config_gen
  ss1ConfigGen : ss1.config_gen = iface1.stack.config_gen
  ss1TcpHost : ss1.tcp.host = synTx.hostAfter
  ss1TcpDueAt : ss1.tcp.due_at = 0#u64
  ss1TcpInput : ss1.tcp.input = false
  ss1TcpTouched : ss1.tcp.touched = false
  ss1TcpCalled : ss1.tcp.called = false
  ss1TcpReported : ss1.tcp.reported = false
  ss1TcpPending : ss1.tcp.pending = false
  ss1TcpRoomGiven : ss1.tcp.room_given = false
  ss1TcpCount : ss1.tcp.count = 2#usize
  ss1NoUdp : NoUdpSocket ss1.udp
  ss1UdpSendErr : ss1.udp.udp.send_error = none
  ss1UdpDeferredAt : ss1.udp.udp.deferred_at = core.num.U64.MAX
  ss1TcpSet : ss1.tcp.set = opened.ssConnect.tcp.set
  ss1TcpEntries : ss1.tcp.entries = opened.ssConnect.tcp.entries
  frameLen : synFrame.length = 52
  ipv4Encodes : FictionetSpec.Ip.Ipv4Encodes ipDatagram (wireBytes synFrame.val)
  ipIhl : ipDatagram.header.ihl.toNat = 5
  ipTotalLen : ipDatagram.header.totalLength.toNat = 52
  ipTos : ipDatagram.header.tos.toNat = 0
  ipId : ipDatagram.header.identification.toNat = 0
  ipDf : ipDatagram.header.df = true
  ipMf : ipDatagram.header.mf = false
  ipFragOff : ipDatagram.header.fragmentOffset.toNat = 0
  ipTtl : ipDatagram.header.ttl.toNat = 64
  ipProto : ipDatagram.header.protocol.toNat = 6
  ipSrc : ipDatagram.header.src.toNat = bareIpLoopbackCidr.address.val
  ipDst : ipDatagram.header.dst.toNat = bareIpLoopbackCidr.address.val
  ipOptions : ipDatagram.header.options = []
  ipPayloadSyn :
    ipDatagram.payload =
      TcpProtoSpec.WireRoundTrip.encode
        (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
        (loopbackSynSpec serverPort clientPort synTx.iss32)

/-- The actual first poll on the opened bare-IP loopback server/client pair: emits the
exact 52-byte IPv4+TCP SYN frame into `bareIpLoopbackDevice` with zero caller
poll or setup premises. -/
theorem bare_ip_loopback_tcp_poll1_syn_egress
    {sources : fictionet_layer_link.Sources} {ports : entropy.PortSource} {ipv4Ids : fictionet_core.entropy.Ipv4IdKey}
    {id : U32} {tcpKey udpKey : Array U8 32#usize}
    {f : BareIpLoopbackTcpPairFixture arenas ipArenas sources ports ipv4Ids loopbackZeroInstant id tcpKey udpKey}
    {serverPort clientPort : U16}
    (opened : BareIpLoopbackTcpOpenedState f serverPort clientPort) :
    Nonempty (BareIpLoopbackPoll1SynOutcome opened) := by
  obtain ⟨synTx⟩ := bare_ip_loopback_tcp_syn_tx opened
  obtain ⟨hQuiet0, hNow0, hChg0⟩ := bare_ip_loopback_configured_quiet f loopback_zero_instant_ms
  have hGenNe0 : f.iface1.stack.config_gen ≠ 0#u64 := hQuiet0.configGenNz
  obtain ⟨udpSynced, hSyncCall, hSyncedNoUdp, hSyncedUdpErr, hSyncedUdpDef⟩ :=
    bare_ip_loopback_sync_sockets_slow_empty_udp f.iface1 opened.ssConnect hQuiet0
      f.deviceMtu opened.hostDeviceMtu opened.hostDeferredMask
      (by rw [opened.configGenEq]; decide)
      (by rw [opened.udpEq]; exact f.udpSendErr)
      (by rw [opened.udpEq]; exact f.udpDeferredAt)
      (by rw [opened.udpEq]; exact f.udpRowsEq)
  let ssSynced : AppVecSockets :=
    { opened.ssConnect with
      tcp := { opened.ssConnect.tcp with due_at := 0#u64, input := true, touched := true },
      udp := udpSynced,
      config_gen := f.iface1.stack.config_gen }
  have hNoUdp0 : NoUdpSocket ssSynced.udp := by
    exact hSyncedNoUdp (by rw [opened.udpEq]; exact f.noUdp)
  have hPull := bare_ip_loopback_pull_phase_quiet f.iface1 ssSynced hQuiet0
    opened.hostReportsOwed hSyncedUdpErr hNoUdp0
  have hPull2 := bare_ip_loopback_pull_phase_quiet f.iface1 { ssSynced with udp_quiet := true } hQuiet0
    opened.hostReportsOwed hSyncedUdpErr hNoUdp0
  have hEgress := bare_ip_loopback_egress_one_tcp_frame f.iface1
    { ssSynced with udp_quiet := true } synTx.hostPrep synTx.hostAfter
    opened.listenRow synTx.rowAfter loopbackSynIpSend 32#usize 52#usize
    (TcpProtoSpec.WireRoundTrip.encode
      (TcpSegmentRfc.netOf (.V4 bareIpLoopbackCidr.address bareIpLoopbackCidr.address))
      (loopbackSynSpec serverPort clientPort synTx.iss32)) false hQuiet0
    rfl opened.tcpPending opened.tcpRoomGiven hNoUdp0.leaving
    rfl rfl (by unfold loopbackSynIpSend PROTOCOL; rfl) rfl rfl (by decide) (by decide)
    (StackDifftest.usize_add_eq 20#usize 32#usize 52#usize rfl) (by decide)
    synTx.prepareSyn synTx.emitSyn
    (by rw [synTx.hostAfterEq]) (by rw [synTx.hostAfterEq]; exact opened.hostOwedLen)
    (by rw [synTx.hostAfterEq]; exact opened.hostDeferredMask)
        (by rw [synTx.hostAfterEq]; exact opened.hostReportsOwed) synTx.prepareQuiet
  obtain ⟨ip1, synFrame, d, hFin, hQuiet1, hFLen, hEnc, hIhl, hTot, hTos, hId, hDf, hMf, hOff,
      hTtl, hPr, hSrc, hDst, hOpts, hPay⟩ := hEgress
  let iface1 : ifaceOn! lm im :=
    { f.iface1 with local_turns := 0#u8, stack := { f.iface1.stack with ip := ip1, turn := .Second } }
  let ss1 : AppVecSockets :=
    { ssSynced with
      udp_quiet := true
      arrived_changed := false
      tcp := { ssSynced.tcp with
        host := synTx.hostAfter, now := 0#u64, input := false,
        touched := false, called := false, reported := false } }
  have hPoll1 : iface.InterfaceOf.poll lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 loopbackZeroInstant ⟨[], none⟩ opened.ssConnect =
      ok (.SocketStateChanged, iface1, ⟨[synFrame], none⟩, ss1) := by
    have hAdv : iface.InterfaceOf.advance_time lm.mem im.mem f.iface1 loopbackZeroInstant =
        ok (loopbackZeroInstant, f.iface1) := by
      unfold iface.InterfaceOf.advance_time
      rw [hNow0]
      apply thenOk (a := 0#i64) rfl
      apply thenOk (a := 0#i64) rfl
      rw [ite_eq_left rfl]
    rw [poll_dispatch, hQuiet0.medium]
    dsimp only
    rw [poll_medium_dispatch true bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem
      f.iface1 f.iface1 f.iface1 loopbackZeroInstant loopbackZeroInstant ⟨[], none⟩ opened.ssConnect
      hAdv (by simp [hChg0])]
    rw [hQuiet0.lastNow, clock_micros_zero hNow0,
      clockedSockets_self _ opened.tcpNow opened.hostMicros, opened.configGenEq]
    have hBne : ((0#u64 : U64) != f.iface1.stack.config_gen) = true := by
      simp [bne_iff_ne, Ne.symm hGenNe0]
    rw [ite_eq_left hBne]
    apply thenOk (tcp_loopback_has_aux_flag_false_of_clear 0#u64 (by decide))
    rw [ite_eq_right (by decide : ¬ false = true)]
    apply thenOk hSyncCall
    apply thenOk3 hPull
    have hRecvEmpty : iface.ingress.InterfaceOf.receive_frames true false lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem f.iface1 loopbackZeroInstant ⟨[], none⟩ { ssSynced with udp_quiet := true } =
        ok (false, f.iface1, ⟨[], none⟩, { ssSynced with udp_quiet := true }) := by
      unfold iface.ingress.InterfaceOf.receive_frames
      rw [iface.ingress.InterfaceOf.receive_frames_loop]
      apply thenOk2 (a := (none : Option (Slice U8)))
        (b := ({ queue := [], pending := none } : BareIpLoopbackState)) rfl
      rfl
    apply thenOk4 hRecvEmpty
    apply thenOk3 hPull2
    exact hFin
  exact ⟨{
    synTx, iface1, synFrame, ss1, ipDatagram := d,
    poll1 := hPoll1, quiet1 := hQuiet1, iface1Now := hNow0, iface1Changed := hChg0,
    iface1ConfigGen := rfl, ss1ConfigGen := rfl,
    ss1TcpHost := rfl, ss1TcpDueAt := rfl,
    ss1TcpInput := rfl, ss1TcpTouched := rfl, ss1TcpCalled := rfl, ss1TcpReported := rfl,
    ss1TcpPending := opened.tcpPending,
    ss1TcpRoomGiven := opened.tcpRoomGiven,
    ss1TcpCount := opened.tcpCount,
    ss1NoUdp := hNoUdp0, ss1UdpSendErr := hSyncedUdpErr, ss1UdpDeferredAt := hSyncedUdpDef,
    ss1TcpSet := rfl,
    ss1TcpEntries := rfl,
    frameLen := hFLen, ipv4Encodes := hEnc, ipIhl := hIhl, ipTotalLen := hTot, ipTos := hTos,
    ipId := hId, ipDf := hDf, ipMf := hMf, ipFragOff := hOff, ipTtl := hTtl, ipProto := hPr,
    ipSrc := hSrc, ipDst := hDst, ipOptions := hOpts, ipPayloadSyn := hPay }⟩

#print axioms bare_ip_loopback_egress_one_tcp_frame
#print axioms BareIpLoopbackPoll1SynOutcome
#print axioms bare_ip_loopback_tcp_poll1_syn_egress

end StackGlue.Poll
