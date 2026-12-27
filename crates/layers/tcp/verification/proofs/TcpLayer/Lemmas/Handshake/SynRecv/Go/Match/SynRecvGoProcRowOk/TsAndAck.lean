import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk.RecvFields
open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopHandshakeSynRecvGoMatch

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}


section Recv

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}

open TcpLayerTopDataGeneralGoTextSpec (RcvSyncAt RecvBufAt RecvEarlyAt)
open TcpLayerTopDataGeneralGoAckObs (cwndOnly_proj proto_procInc)
open TcpLayerTopDataRunsMem (boardSeqs)



open TcpLayerTopDataGeneralGoAckBuf (finAt) in
/-- **`written_eq` and `send_buf_bytes` of the processed SYN-RECEIVED row**:
the ACK stage drops the text the ACK covers from the send buffer
(`synRecv_go_ack_send`), the receive tail keeps the send side, and our FIN
is not sent (`hfin0`, `SynRecvEnv.fin`), so
`TcpLayerTopDataGeneralGoAckBuf.written_eq_go` and `send_buf_bytes_go` apply.
`hsmb` is the old row's `RowsInv.send_max_le_buf`. -/
theorem synRecv_go_send_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hui : c.send.una = c.send.iss) (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    (hsmb : c.send.max.val ≤ textStart c + c.send_buffer.len.val +
      (match c.send.fin with | .Sent at' => if c.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.written_eq.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (.received x m :: es)) ∧
    Fld.send_buf_bytes.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0)
    hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, hsend, -, -, -, -, -, -, -, -, -, -, -, -, -, hbuf⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst past hack hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨ack, -, -, -, hadv, hin2, -, -, h2una, -, -, -, -, -, -, -, h2len, h2bytes, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have hack_eq : c'.send.una = ack := by rw [hsend]; exact h2una
  have wf0 := wf
  have hConnected := wf0.connected
  obtain ⟨_, issUna, unaNxt, nxtMax, maxLimit, -⟩ := hConnected hft
  -- Our FIN is not sent.
  have hfinAt : finAt c = (match c.send.fin with
      | .None => seq.FAR.val | .Queued => seq.FAR.val | .Sent at' => at'.val) := by
    unfold finAt
    rcases hfin0 with h0 | h0 <;> rw [h0]
  have hfinpos : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' →
      (c.send.una.val ≤ at'.val → at'.val = textStart c + c.send_buffer.len.val) ∧
      (at'.val < c.send.una.val → c.send_buffer.len.val = 0) := by
    intro at' h
    rcases hfin0 with h0 | h0 <;> rw [h0] at h <;> cases h
  have hiu := congrArg UScalar.val hui
  have hiss_max : c.send.iss.val < c.send.max.val := by omega
  have hmax_far : c.send.max.val < seq.FAR.val :=
    Nat.lt_of_lt_of_le maxLimit (by rewrite [seq.LIMIT_eq, seq.FAR_eq]; decide)
  have huna'' : c'.send.una.val = if c.send.una.val < ack.val then ack.val else c.send.una.val := by
    simp only [hadv, ↓reduceIte]
    rw [hack_eq]
  have hts : textStart c = max c.send.una.val (c.send.iss.val + 1) := rfl
  have hlen' : c'.send_buffer.len.val =
      if c.send.una.val < ack.val then
        c.send_buffer.len.val - min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val
      else c.send_buffer.len.val := by
    simp only [hadv, ↓reduceIte]
    rw [hbuf, h2len, hfinAt, hts]
    rcases hfin0 with h0 | h0 <;> simp only [h0] <;> omega
  have hbytes' : ∀ k, k < c'.send_buffer.len.val →
      ringByteAt (bufLaw laws) c'.send_buffer k =
        ringByteAt (bufLaw laws) c.send_buffer
          (k + if c.send.una.val < ack.val then
            min (min ack.val (finAt c) - textStart c) c.send_buffer.len.val else 0) := by
    intro j hj
    rw [hbuf] at hj ⊢
    simp only [hadv, ↓reduceIte]
    rw [h2bytes j hj, hfinAt, hts]
    congr 1
    rw [h2len] at hj
    rcases hfin0 with h0 | h0 <;> simp only [h0] at hj ⊢ <;> omega
  exact ⟨TcpLayerTopDataGeneralGoAckBuf.written_eq_go hm hft hes hiss_max (by omega) (by omega)
      hmax_far hsmb hfinpos hin2 k.iss k.max huna'' hlen',
    TcpLayerTopDataGeneralGoAckBuf.send_buf_bytes_go hm hft hes hiss_max (by omega) (by omega)
      hmax_far hsmb hfinpos hin2 k.iss k.fin huna'' hlen' hbytes'⟩

#print axioms synRecv_go_send_fields

open TcpLayerTopHandshakeSynRecvClassifyEnv (SynRecvEnv) in
/-- **`ts_sync` of the processed SYN-RECEIVED row** against the record's new
last log: the processed decision `x` (RFC 7323 sections 4.3 and 5.3, through
`TcpLayerTopDataGeneralGo.tsSync_snoc_open_take`, or `tsSync_snoc_open_untaken` for a
segment the zero-window allowance lets through, on the old row's
`SynRecvEnv` timestamp facts), the octets sent unchanged by a received
segment and its reaction (`TcpLayerTopDataGeneralGoAdvRow.ts_sync_react`), and
the clock, the agreement, Last.ACK.sent and the window's right edge kept by
every step of the run (the ACK stage `synRecv_go_ack_send`, `heard`, the ECN
steps, `arrive_text` through `arrive_text_ts_at`, the final `owes`). -/
theorem synRecv_go_ts_sync {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : SynRecvEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    -- the decision
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg) (hact : x.d.action = .process)
    (htsv : rxTsOn c = true → x.d.tsVal = rxTsVal c x.seg) (hinv : x.d.invalidate = rxInv c x.seg)
    (hinw : x.d.inWindow = rxInWin c x.seg) (hxt : x.t = c.now.val)
    (hes : ∀ e ∈ es, ReactEntry e) :
    Fld.ts_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (.received x m :: es)) := by
  apply TcpLayerTopDataGeneralGoAdvRow.ts_sync_react (l := l') (nm := nm') hes
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, h2rc, h2recv, -, -, h2now, h2agr, h2rec, h2las,
    h2tsat, h2tsb, -⟩ := synRecv_go_ack_send state wf hgo
  have wf0 := wf
  have recvRing := wf0.recv_ring
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 :=
    (TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row state wf hgo).1
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, h5st, h5recv, -, -, -, keep, -, hst6, hc6,
    ackT, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst past hack (fun _ => env.fin) hverd hrfin hnoKept hbytes hgo hrun
  have hfr := keep.frame
  unfold TcpLayerTopCloseArriveFinTake.TailFrame at hfr
  have f6 : c6.recv.edge = c5.recv.edge ∧ c6.send_cold = c5.send_cold := by
    rw [hfr]; exact ⟨rfl, rfl⟩
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  -- `heard` keeps the timestamp fields.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h3tsb : c3.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [hc3eq]; exact h2tsb
  have h3tsat : c3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [hc3eq]; exact h2tsat
  -- The ECN steps keep what `note_timestamp` left.
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold = c4.recv_cold ∧ c5.send_cold = c4.send_cold := by
    rw [(TcpLayerOldSyn.settled_shape settled).1]
    show p.ts_recent = c4.ts_recent ∧ p.last_ack_sent = c4.last_ack_sent ∧
      p.recv_cold = c4.recv_cold ∧ p.send_cold = c4.send_cold
    by_cases hce : rxInWin c seg = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask, hm5, hmask⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl⟩
    · have hoff : rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off := by
        intro hi hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hi, hc, he⟩ hce
      rw [hc5b hoff]
      exact ⟨rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields.
  have h43 : c4.send_cold = c3.send_cold := by
    by_cases hon4 : rxInWin c seg = true ∧ c3.agreed.stamps = .On
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
          (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) c3 sg (by rw [h3nxt]; exact recvLimit)
      rw [hc4a hon4.1 hon4.2] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
    · have hoff : rxInWin c seg = true → c3.agreed.stamps = .Off := fun hi => by
        cases hs : c3.agreed.stamps
        · rfl
        · exact absurd ⟨hi, hs⟩ hon4
      rw [hc4b hoff]
  -- The text stage.
  have h6st : c6.state ≠ .TimeWait := by
    rcases hst6 with ⟨e, -⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩), -⟩
    · rw [e, h5st]
      rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    · rw [e]; intro h'; cases h'
    · rw [e]; intro h'; cases h'
  have h6cl : c6.state ≠ .Closed := by
    rcases hst6 with ⟨e, -⟩ | ⟨-, (⟨-, e⟩ | ⟨-, e⟩), -⟩
    · rw [e, h5st]
      rcases h2 with h | h | h <;> rw [h] <;> intro h' <;> cases h'
    · rw [e]; intro h'; cases h'
    · rw [e]; intro h'; cases h'
  have h6ts : c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at ∧
      c6.ts_recent = c5.ts_recent ∧ c6.last_ack_sent = c5.last_ack_sent := by
    rcases TcpLayerTopDataGeneralGo.arrive_text_ts_at mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst hc6 with (h | h) | h
    · exact absurd h h6st
    · exact absurd h h6cl
    · exact h
  have h6at := h6ts.1
  -- The fields of `c'`, against `c`.
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack
    (fun _ => env.fin) hverd hrfin hnoKept hbytes hgo hrun
  have hcagr : c'.agreed.stamps = c.agreed.stamps := by rw [k.agreed]
  have hcnow : c'.now = c.now := k.now
  have hcedge : c'.recv.edge = c.recv.edge := by
    rw [hc']; change c6.recv.edge = c.recv.edge; rw [f6.1, h5recv]
  have hcnext : c.recv.next.val ≤ c'.recv.next.val := by
    rw [hc']; have h := ackT.1; rw [h5recv] at h; exact h
  have hctsb : c'.send_cold.ts_bytes = c.send_cold.ts_bytes := by
    rw [hc']
    change c6.send_cold.ts_bytes = c.send_cold.ts_bytes
    rw [f6.2, h54.2.2.2, h43, h3tsb]
  have hctsat : c'.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by
    rw [hc']
    change c6.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at
    rw [f6.2, h54.2.2.2, h43, h3tsat]
  -- The log.
  have hproto : (procInc inc [.received x m]).proto = inc.proto ++ [.received x] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received x m]).agreed = inc.agreed := rfl
  intro _ hon
  show (_ → _) ∧ _
  rw [hproto, hagr]
  have hon_c : c.agreed.stamps = .On := by rw [← hcagr]; exact hon
  have hon' : rxTsOn c = true := by simp [rxTsOn, hon_c]
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := hm.ts_sync hft hon_c
  -- The timestamp state after the arrival.
  have htsSome := env.ts_some hon'
  obtain ⟨tc, htc⟩ : ∃ tc, tsState inc.agreed inc.proto = some tc := by
    cases h0 : tsState inc.agreed inc.proto with
    | none => rw [h0] at htsSome; cases htsSome
    | some tc => exact ⟨tc, rfl⟩
  have hsync := env.ts_sync hon' tc htc
  obtain ⟨-, -, -, -, h7, h8⟩ := (hm.ts_sync hft hon_c).2.2.2.2.2.2 tc htc
  have h3on : c3.agreed.stamps = .On := by rw [h3agr]; exact hon_c
  -- RFC 7323 section 4.3: an acceptable segment's TSval is recorded (`note_timestamp`); one let
  -- through by the zero-window allowance is not taken and records nothing.
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ : ∃ tc',
      tsState inc.agreed (inc.proto ++ [.received x]) = some tc' ∧
      TcpLayerTopDataGeneralRx.TsSync c4 tc' ∧ c4.last_ack_sent = c.last_ack_sent ∧
      c4.now = c.now := by
    cases hin : rxInWin c seg
    · have e4 : c4 = c3 := hc4b (fun h => by rw [hin] at h; cases h)
      rw [e4]
      obtain ⟨tc', htc', hs⟩ := TcpLayerTopDataGeneralGo.tsSync_snoc_open_untaken inc.agreed
        inc.proto (x := x) (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase)
        env.paws hon' (by rw [env.ts_now]; exact hon') htc hsync (by rw [hxseg]; exact hrst) hinv
        hinw (by rw [hxseg]; exact hin) hxt h3rec h3las h3at h3now
      exact ⟨tc', htc', hs, h3las, h3now⟩
    · exact TcpLayerTopDataGeneralGo.tsSync_snoc_open_take inc.agreed inc.proto
        (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ env.phase) env.paws hon'
        (x := x) (by rw [env.ts_now]; exact hon') htc hsync (by rw [hxseg]; exact hseg)
        (by rw [hxseg]; exact hack) (by rw [hxseg]; exact hrst) hact
        (htsv hon') hinv hinw (by rw [hxseg]; exact hin) hxt
        hlo recvLimit hwnd
        (by
          rw [hxseg]
          show seg.segLen ≤ 65537
          have h1 := hseg.text
          have h2 := hseg.text_le
          simp only [Segment.segLen]
          split <;> split <;> omega)
        nxtEdge h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hin h3on)
  obtain ⟨s1, s2, s3, s4⟩ := hsync'
  simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
  refine ⟨fun _ => by rw [htc']; rfl, ?_, ?_, o4, ?_, ?_, ?_⟩
  · rw [hctsb]; exact o2
  · rw [hctsat, hcnow]; exact o3
  · rw [hctsat, hctsb]; exact o5
  · intro t ht
    rw [hctsat] at ht
    exact o6 t ht
  · intro tc2 htc2
    rw [htc'] at htc2
    obtain rfl := Option.some.inj htc2
    have e1 : c'.ts_recent = c4.ts_recent := by
      rw [hc']; change c6.ts_recent = _; rw [h6ts.2.1]; exact h54.1
    have e2 : c'.last_ack_sent = c4.last_ack_sent := by
      rw [hc']; change c6.last_ack_sent = _; rw [h6ts.2.2]; exact h54.2.1
    have e3 : c'.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
      rw [hc']; change c6.recv_cold.ts_recent_at = _; rw [h6at, h54.2.2.1]
    have e4 : c'.now = c4.now := by rw [hcnow, h4now]
    rw [e1, e2, e3, e4]
    refine ⟨s1, s2, s3, s4, ?_, ?_⟩
    · rw [h4las]; omega
    · rw [h4las, hcedge]; exact h8

#print axioms synRecv_go_ts_sync

/-- The ACK stage of a SYN-RECEIVED row keeps the delayed-ACK timer and the
reports: `accept_ack` on `synAckedRow` (`accept_ack_stage_detail_spec`) keeps
them, and without a sent FIN (`hfin0`) the stage's row is its result. -/
theorem synRecv_go_ack_timer {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    c2.timers.ack = c.timers.ack ∧ c2.reports = c.reports := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have sendRing := wf0.send_ring
  have board := wf0.sack_board
  have hConnected := wf0.connected
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  obtain ⟨ack, -, hout, hle, hadv⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have ackInside : TcpEffect.AckInside c ack := by
    by_contra outside
    have := hout outside
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack.val ≤ c.incarnation.send.max.val := ackInside.high
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val :=
    ackInside.window_low
  have advancing : c.incarnation.send.una.val < ack.val := by
    by_contra h
    have := hle ackInside (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
  rw [hacc] at hgo
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have state6 : opened.state = .Established ∨ opened.state = .FinWait1 ∨ opened.state = .FinWait2 ∨
      opened.state = .CloseWait ∨ opened.state = .Closing ∨ opened.state = .LastAck := by
    rcases openedState with e | f
    · exact Or.inl e
    · exact Or.inr (Or.inl f)
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨step3, c3', r, hrun3, -, -, -, -, r_rep, -, -, r_tack, -, -, -, -, -, -, -, r_after⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_stage_detail_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange state6
      mask sendRing
      (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  rw [hgo] at hrun3
  obtain ⟨hs3, hs4⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hrun3)
  subst hs3 hs4
  have hnf : (match opened.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) = false := by
    change (match c.incarnation.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) = false
    rcases hfin0 with h0 | h0
    · have h0' : c.incarnation.send.fin = .None := h0
      rw [h0']
    · have h0' : c.incarnation.send.fin = .Queued := h0
      rw [h0']
  rw [(r_after.1 hnf).2]
  exact ⟨r_tack, r_rep⟩

#print axioms synRecv_go_ack_timer

/-- **`ack_allowance_sync` and `ack_timer_unacked` of the processed
SYN-RECEIVED row**: the steps before the text stage keep the receiving side
and the delayed-ACK timer (`synRecv_go_ack_timer`,
`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape`); the text stage on the
row in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 raises the octets not yet
acknowledged by at most one (`TcpLayerTopDataGeneralGoSameAck.arrive_text_unack_open`,
then `TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react`) and arms the
timer only over unacknowledged text (`TcpLayerTopDataGeneralGo.arrive_text_arm_open`,
from the old row's `ack_timer_unacked`); the final `owes` step keeps both. -/
theorem synRecv_go_ack_fields {M Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hm : TcpLayerTopFrame.RowMatchesIncButKarn deviceMtu (bufLaw laws) (runsLaw laws) l nm c inc)
    (hfin0 : c.send.fin = .None ∨ c.send.fin = .Queued)
    -- the receive premises of `open_tail_shape`
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hruns : RunsInv (runsLaw laws) c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + (((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      ((bufLaw laws).view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hnot : ¬ inBoard (boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hph : phase inc.agreed inc.proto = .synReceived) (hxseg : x.seg = seg)
    (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hxp : x.d.throttled = rxReplyPaced c seg .process := by rfl) :
    Fld.ack_allowance_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) ∧
    Fld.ack_timer_unacked.holds deviceMtu (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have h2ack := (synRecv_go_ack_timer state wf hfin0 hgo).1
  have wf0 := wf
  have hConnected := wf0.connected
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  -- The receive tail, with or without <FIN>.
  obtain ⟨-, c3, c4, p, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, settled, -, h5recv, -, -, -, -, -, -, -, ackT, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out state wf hlo hwnd hruns hroom hnot
      hseg hrst past hack (fun _ => hfin0) hverd hrfin hnoKept hbytes hgo hrun
  have hc' : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } :=
    TcpLayerTopHandshakeSynRecvGoTail.final_row hfinal
  obtain ⟨-, -, -, -, h5ack, -⟩ :=
    TcpLayerOldSyn.entered_shape (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b settled
  have hU5 : c5.timers.ack ≠ seq.FAR → 0 < c5.recv.unacknowledged.val := by
    rw [h5ack, h2ack, h5recv]
    exact hm.ack_timer_unacked hft hnss
  refine ⟨?_, ?_⟩
  · refine TcpLayerTopDataGeneralGoAdvRow.ack_allowance_sync_react hm hft hnss
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)
      (TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es) rfl hact ?_ ?_
    rw [hc']
    change c6.recv.unacknowledged.val ≤ c.recv.unacknowledged.val + 1
    rw [← h5recv]
    exact ackT.2.2.1
    intro withheld
    have paced := (TcpLayerTopHandshakeSynRecvGoTail.withheld_eq hxseg hact hacc hxp hverd).symm.trans withheld
    have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst past hack (fun _ => hfin0)
      hverd hrfin hnoKept hbytes hgo hrun
    exact ⟨(TcpLayerTopHandshakeSynRecvGoTail.synRecv_go_reply state wf hlo hwnd hseg hrst past hack
        hverd hgo hrun (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> nofun)
        (by rcases k.live_state with h | h | h | h | h <;> rw [h] <;> nofun)).2 paced,
      synRecv_go_owed_ack_kept hph hact (Or.inr withheld)
        (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)⟩
  · change HasFourTuple c'.state → c'.state ≠ .SynSent → c'.timers.ack ≠ seq.FAR →
      0 < c'.recv.unacknowledged.val
    intro _ _
    rw [hc']
    exact ackT.2.2.2.1 hU5

#print axioms synRecv_go_ack_fields

end Recv

end TcpLayerTopHandshakeSynRecvGoMatch
