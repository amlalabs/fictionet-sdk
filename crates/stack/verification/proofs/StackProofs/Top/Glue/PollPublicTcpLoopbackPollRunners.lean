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
2. `single_row_idle_wake_of_rows` returning `0#u64` for both two-row and
   three-row tables.
3. Parametric `finish_frame_cycle` runners
   (`bare_ip_loopback_egress_one_tcp_frame_multi`,
   `bare_ip_loopback_egress_quiet_multi`) and synced `InterfaceOf.poll`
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

private theorem vec_rows_count (v : alloc.vec.Vec LoopbackTcpRow) :
    tcpRows.count v = ok v.slice.len := by
  change layer.Rows.Blanket.count (alloc.vec.Vec.Insts.CoreConvertAsRefSlice LoopbackTcpRow)
    (alloc.vec.Vec.Insts.CoreConvertAsMutSlice LoopbackTcpRow) v = ok v.slice.len
  unfold layer.Rows.Blanket.count
  exact thenOk (a := v.slice) rfl rfl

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
  rw [vec_rows_count]; cases extra <;> rfl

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

/-- `single_row_idle_wake` returns `0#u64` on both two-row and three-row tables
whenever `owed_len = 0` and `deferred_mask = 0`. -/
theorem single_row_idle_wake_of_rows (host : AppVecTcpHost) (r0 r1 : LoopbackTcpRow)
    (extra : Option LoopbackTcpRow)
    (hRows : host.rows = loopbackTcpRowsOf r0 r1 extra)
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
  apply thenOk (loopbackTcpRowsOf_count r0 r1 extra)
  cases extra with
  | none => rw [ite_eq_right (by decide : ¬ (2#usize : Usize) ≤ 1#usize)]
  | some _ => rw [ite_eq_right (by decide : ¬ (3#usize : Usize) ≤ 1#usize)]

/-! ### Reusable bare-IP loopback egress and full poll runners (2-row and 3-row) -/

private theorem bare_ip_loopback_lent_multi (stamp : time.Instant) (len : Usize) :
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

/-- Reusable bare-IP loopback single-TCP-frame `finish_frame_cycle` covering
both two-row and three-row tables and arbitrary `finish_egress_poll` handling. -/
theorem bare_ip_loopback_egress_one_tcp_frame_multi
    (start : ifaceOn! lm im) (ss ssOut : AppVecSockets)
    (hostPrep hostAfter : AppVecTcpHost) (r0' r1' : LoopbackTcpRow) (extra : Option LoopbackTcpRow)
    (req : fictionet_interface_datagrams.IpSend U32 Unit)
    (segLen total : Usize) (segBytes : List UInt8) (received finChg : Bool)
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
    (hPrep : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        vecTcpMemory ss.tcp.host 0#u64 =
      ok (some { len := segLen, requested := req, least := 0#usize }, hostPrep))
    (hEmit : ∀ out : Slice U8, out.length = segLen.val →
      ∃ out' : Slice U8,
        Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
          vecTcpMemory hostPrep 0#u64 out = ok (hostAfter, out') ∧
        out'.length = segLen.val ∧
        TcpSegmentRfc.tb out'.val = segBytes)
    (hAfterRows : hostAfter.rows = loopbackTcpRowsOf r0' r1' extra)
    (hAfterOwed : hostAfter.owed_len = 0#usize)
    (hAfterDef : hostAfter.deferred_mask = 0#u8)
    (hAfterRep : hostAfter.reports_owed = false)
    (hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
        vecTcpMemory hostAfter 0#u64 = ok (none, hostAfter))
    (hFinPoll : sockets.upper.SocketSet.finish_egress_poll vecTcpSocketsMemory udpSockMem
        { ss with tcp := { ss.tcp with host := hostAfter, now := 0#u64, input := false, touched := true } } =
      ok (finChg, ssOut)) :
    ∃ (ip' : StackEffect.StackIp im) (frame : Slice U8) (d : FictionetSpec.Ip.Ipv4Datagram),
      let ifc' : ifaceOn! lm im :=
        { start with local_turns := 0#u8, stack := { start.stack with ip := ip', turn := .Second } }
      iface.InterfaceOf.finish_frame_cycle true lm.mem im.mem bareIpLoopbackDevice
        vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss received true =
        ok (.SocketStateChanged, ifc', ⟨[frame], none⟩, ssOut) ∧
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
  obtain ⟨buf, putBuf, hLent, hBufLen, hPutBuf⟩ := bare_ip_loopback_lent_multi loopbackZeroInstant total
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
    unfold iface.egress.InterfaceOf.tcp_step; rw [ite_eq_left rfl]
    apply thenOk3 hPrepIp; dsimp only
    let ssPrep : AppVecSockets := { ssNow with tcp := { ssNow.tcp with host := hostPrep } }
    have hSend : iface.egress.InterfaceOf.send_tcp_ip lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory
        udpSockMem { ifc.stack with turn := .First } ssPrep plan loopbackZeroInstant ⟨[], none⟩ =
        ok (true, { ifc.stack with ip := ip', turn := .Second }, ssSent, ⟨[frame], none⟩) := by
      exact StackEffect.Tx.SendTcpIp.run (.sent hLent hEmitIp (by rw [hPutBuf frame]; rfl))
    apply thenOk4 hSend; rw [ite_eq_left rfl]
  have hStep2 : iface.egress.InterfaceOf.tcp_step true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ifcSent loopbackZeroInstant ⟨[frame], none⟩ ssSent =
      ok (.Nothing, ifcSent, ⟨[frame], none⟩, ssSent) := by
    unfold iface.egress.InterfaceOf.tcp_step; rw [ite_eq_left rfl]
    have hPrep2 : tx.Stack.prepare_tcp_ip lm.mem im.mem vecTcpMemory ifcSent.stack hostAfter =
        ok (.None, ifcSent.stack, hostAfter) := by
      exact (StackEffect.Tx.PrepareTcpIp.idle
        (by rw [show ifcSent.stack.last_now = 0#u64 from hQuiet.lastNow]; exact hPrepQuiet)).run
    apply thenOk3 hPrep2; rfl
  have hTurnLoop : iface.egress.InterfaceOf.tcp_turn_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem ssNow ifc loopbackZeroInstant ⟨[], none⟩ false false =
      ok (ifcSent, ⟨[frame], none⟩, ssSent, true, .Nothing) := by
    rw [iface.egress.InterfaceOf.tcp_turn_loop]; apply thenOk4 hStep1
    apply thenOk (single_row_idle_wake_of_rows hostAfter r0' r1' extra hAfterRows hAfterOwed hAfterDef)
    rw [ite_eq_right (by decide : ¬ ((0#u64 : U64) != 0#u64) = true),
      iface.egress.InterfaceOf.tcp_turn_loop]
    apply thenOk4 hStep2; rfl
  let ssDone : AppVecSockets :=
    { ss with tcp := { ss.tcp with host := hostAfter, now := 0#u64, input := false, touched := true } }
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
      StackEffect.owesNow_empty hQuiet'.ipIcmpLen hQuiet'.linkOwedUpLen
    rw [ite_eq_left rfl]
    exact thenOk5 hTurn (by
      simp only [StackEffect.quiet_unasked (s := ifcSent) hQuiet'.lookups owes, Std.bind_ok,
        Std.uncurry_apply_pair])
  have hUntil : iface.egress.InterfaceOf.egress_until_blocked true true false
      lm.mem im.mem bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok ((true, false), ifcSent, ⟨[frame], none⟩, ssDone) := by
    exact (egress_until_blocked_idle hQuiet.inside (bare_ip_loopback_lower_drain_idle ifc loopbackZeroInstant ⟨[], none⟩ received
        hQuiet)).trans hLoop
  have hForQueues : iface.egress.InterfaceOf.egress_for_queues true true false lm.mem im.mem
      bareIpLoopbackDevice vecTcpSocketsMemory udpSockMem ifc loopbackZeroInstant ⟨[], none⟩
      ss received = ok (true, ifcSent, ⟨[frame], none⟩, ssDone) := by
    unfold iface.egress.InterfaceOf.egress_for_queues
    apply thenOk4_2 hUntil
    rw [ite_eq_right (by decide : ¬ false = true)]
  have hEgressLoop : iface.egress.InterfaceOf.egress_loop true lm.mem im.mem bareIpLoopbackDevice
      vecTcpSocketsMemory udpSockMem start loopbackZeroInstant ⟨[], none⟩ ss received true =
      ok (true, ifcSent, ⟨[frame], none⟩, ssDone) := by
    unfold iface.egress.InterfaceOf.egress_loop; rw [ite_eq_left rfl]; exact hForQueues
  refine ⟨ip', frame, d, ?_, hQuiet', by omega, hEnc, hIhl, by omega, hTos, hId, hDfD, hMf, hOff,
    hTtl, hPr, hSrcD, hDstD, hOpts, hPayEq⟩
  unfold iface.InterfaceOf.finish_frame_cycle
  apply thenOk4 hEgressLoop
  refine thenOk ((StackEffect.last_now_eq _).trans (congrArg ok hQuiet'.lastNow)) ?_
  rw [end_egress_poll_quiet (ss := ssDone) hAfterRep (.inl hAfterDef)]
  apply thenOk2 hFinPoll
  rw [Bool.true_or]; rw [StackEffect.poll_result_of_eq, ite_eq_left rfl, Std.bind_ok]

/-- Reusable bare-IP loopback quiet-egress `finish_frame_cycle` (when `prepare`
emits nothing after `receive_frames` marked `received = true`, `touched = true`),
parametric over `finish_egress_poll`. -/
theorem bare_ip_loopback_egress_quiet_multi
    (start : ifaceOn! lm im) (ss ssOut : AppVecSockets) (finChg : Bool)
    (hQuiet : BareIpLoopbackStackQuiet start.stack)
    (hDue : ss.tcp.due_at = 0#u64)
    (hInput : ss.tcp.input = true)
    (hRep : ss.tcp.host.reports_owed = false)
    (hPrepQuiet : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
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
      StackEffect.owesNow_empty hQuiet.ipIcmpLen hQuiet.linkOwedUpLen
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
    apply thenOk (a := 0#i64) rfl; apply thenOk (a := 0#i64) rfl; rw [ite_eq_left rfl]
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
#print axioms single_row_idle_wake_of_rows
#print axioms bare_ip_loopback_egress_one_tcp_frame_multi
#print axioms bare_ip_loopback_egress_quiet_multi
#print axioms bare_ip_loopback_poll_synced
#print axioms bare_ip_loopback_receive_empty

end StackGlue.Poll
