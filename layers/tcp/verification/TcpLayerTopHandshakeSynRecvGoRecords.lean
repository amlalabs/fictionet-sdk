import TcpLayerTopHandshakeSynRecvGoMatch
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopRowsInvPlusClose

/-! # The row records of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoRecords`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
Before the ACK, SND.UNA = ISS and SND.MAX <= ISS + 1 (`RowReads.synrecv_max`),
so the ACK covers everything sent: after it SND.UNA = SND.MAX.

The parts of `TcpLayerTopRowsInvPlus.RowRecords` of the processed row against
the record's new last log (the arrival and its reaction entries):

* `synRecv_go_path_mss`: the ACK stage (`accept_ack` on `synAckedRow`,
  `accept_ack_sync_retransmit_spec`) and the receive tail (`open_tail_shape`)
  keep the learned path MSS.
* `synRecv_go_rowSackCong`: `RowSackCong`. With SND.UNA = SND.MAX the
  scoreboard (`SackBoardInv`, `synRecv_go_tail_rows`) has no run, so it is
  covered against any log (`RowSackCong.of_empty`).
* `synRecv_go_rowPathCong`: `RowPathCong`. The path MSS, the ends, the
  agreement (`synRecv_go_keep`) and SMSS (`SynRecvGoCongNative.mss`) are the
  old row's, and the arrival and its reaction entries log no path-MTU event
  (`pathLimit_append_quiet`).

The premises are `synRecv_go_keep`'s.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerTopHandshakeSynRecvGoMatch

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoRecords

variable {M B E Rw Ow : Type}

/-- **The processed SYN-RECEIVED row keeps the learned path MSS** (see the
module comment). -/
theorem synRecv_go_path_mss
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    c'.send_cold.path_mss = c.send_cold.path_mss := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  have limit : seq.LIMIT.val = 2 ^ 62 := by unfold seq.LIMIT; decide
  -- The ACK stage: `accept_ack` on the row `synAckedRow` makes keeps the path MSS.
  have h2pm : c2.send_cold.path_mss = c.send_cold.path_mss := by
    obtain ⟨ack, -, hout, hle, hadv⟩ :=
      TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
        (by rw [limit] at recvLimit; exact recvLimit) shift
    have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack.val := by
      by_contra h
      have := hout (Or.inl (by omega))
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    have hin2 : ack.val ≤ c.incarnation.send.max.val := by
      by_contra h
      have := hout (Or.inr (by omega))
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    have advancing : c.incarnation.send.una.val < ack.val := by
      by_contra h
      have := hle hin1 hin2 (by omega)
      rw [hgo] at this
      cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
    obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv hin1 hin2 advancing
    have hgo' := hgo
    rw [hacc] at hgo'
    let opened := synAckedRow c w mw wl1 ack cm
    have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
    have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
      change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
      apply span.trans_lt
      simp only [UScalarTy.numBits]
      rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
    have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
        ack.val ≤ opened.send.max.val :=
      ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
    obtain ⟨step', next', run', core, -⟩ :=
      TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack inRange
        (by rcases openedState with e | f
            · exact Or.inl e
            · exact Or.inr (Or.inl f))
        mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
        (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
    obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans run'))
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hpm, -⟩ := core
    rw [sameNext]
    exact hpm
  -- The receive tail keeps the cold send state.
  obtain ⟨-, -, hstFin, h3Fin, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  have hst' := hstFin hfin
  have h3 := h3Fin hfin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rw [← hst']; exact h3
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, post, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have post' := post
  dsimp only [ArriveTextOpenPost] at post'
  obtain ⟨shape6, -⟩ := post'
  have hcold : c'.send_cold = c2.send_cold := by rw [hc', shape6, hc5s]
  rw [hcold]
  exact h2pm

#print axioms synRecv_go_path_mss

/-- **`RowSackCong` of the processed SYN-RECEIVED row** against any log (see
the module comment). `hui` and `hmax1` are SND.UNA = ISS and
`RowReads.synrecv_max` of the old row. -/
theorem synRecv_go_rowSackCong
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    (inc' : Inc Msg)
    (hhist : HasFourTuple c'.state → sackedBlocksSinceRto inc'.agreed (entries inc'.log) = []) :
    TcpLayerTopRowSack.RowSackCong (runsLaw laws) c' inc' := by
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun hf => by rw [hfin] at hf; cases hf) hverd
    hrfin hnoKept hbytes hgo hrun
  rw [hfin] at k
  obtain ⟨-, -, -, -, -, -, -, hsack, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
      hnoKept hbytes hgo hrun
  -- The ACK covers everything sent: SND.UNA = SND.MAX after it.
  have heq : c'.send.una = c'.send.max := by
    apply UScalar.eq_of_val_eq
    have h1 := k.una_gt
    have h2 := k.una_le
    have h3 := congrArg UScalar.val k.max
    have h4 := congrArg UScalar.val hui
    omega
  have hruns' : RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.una.val := by
    change RunsInv (runsLaw laws) c'.sacked c'.send.una.val c'.send.max.val at hsack
    rwa [← heq] at hsack
  exact TcpLayerTopRowSack.RowSackCong.of_empty
    (TcpLayerTopRowsInvPlusClose.runs_len_zero_of_eq hruns') hhist

#print axioms synRecv_go_rowSackCong

/-- **`RowPathCong` of the processed SYN-RECEIVED row** against the record's
new last log (see the module comment). `hnf`, `hprev`, `hui` and `hmax1` are
`synRecv_go_cong_native`'s old-row premises. -/
theorem synRecv_go_rowPathCong
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hnf : c.congestion.recovery ≠ .Fast) (hprev : c.send_cold.prev_loss_end = 0#u64)
    (hui : c.send.una = c.send.iss) (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)} (hes : ∀ e ∈ es, ReactEntry e)
    (old : TcpLayerTopRowPath.RowPathCong c inc) :
    TcpLayerTopRowPath.RowPathCong c' (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun hf => by rw [hfin] at hf; cases hf) hverd
    hrfin hnoKept hbytes hgo hrun
  rw [hfin] at k
  have hpm := synRecv_go_path_mss state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin
    hverd hrfin hnoKept hbytes hgo hrun
  have cg := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native state wf hlo hwnd hruns
    hroom hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun hnf hprev hui hmax1
  have hv : TcpLayerTopRowPath.rowIpVersion c' = TcpLayerTopRowPath.rowIpVersion c := by
    unfold TcpLayerTopRowPath.rowIpVersion
    rw [k.ends]
  have hopt : TcpLayerTopRowPath.rowOptions c' = TcpLayerTopRowPath.rowOptions c := by
    unfold TcpLayerTopRowPath.rowOptions
    rw [k.agreed]
  -- The arrival and its reaction entries log no path-MTU event.
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  have q1 : ∀ e ∈ proj es, ∀ t n, e ≠ .pathMtuReduced t n ∧ e ≠ .pathMtuConfirmed t n := by
    intro e he t n
    obtain ⟨t', rfl⟩ := hws e he
    exact ⟨nofun, nofun⟩
  have q2 : ∀ e ∈ [Event.received x], ∀ t n,
      e ≠ .pathMtuReduced t n ∧ e ≠ .pathMtuConfirmed t n := by
    intro e he t n
    rw [List.mem_singleton] at he
    subst he
    exact ⟨nofun, nofun⟩
  have hp : ∀ rb key v, TcpLayerTopRowPath.cfgPath rb key v
      (procInc inc (.received x m :: es)).proto = TcpLayerTopRowPath.cfgPath rb key v inc.proto := by
    intro rb key v
    unfold TcpLayerTopRowPath.cfgPath
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc x m es,
      TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ q1,
      TcpLayerTopRowPath.pathLimit_append_quiet _ _ _ q2]
  refine ⟨fun _ _ rb key => ?_, fun _ _ hfar => ?_, fun _ _ => ?_⟩
  · rw [hpm, hv, hp]
    exact old.path_sync hft hntw rb key
  · rw [cg.mss, hopt, hpm]
    exact old.mss_path hft hntw (by rw [← hpm]; exact hfar)
  · rw [hpm]
    exact old.path_floor hft hntw

#print axioms synRecv_go_rowPathCong

/-- **Four `RowReads` clauses of the processed SYN-RECEIVED row** against the
record's new last log: keep-alive probes (`synRecv_go_keep`, `synRecv_go_tail_rows`:
the probe count kept, or cleared when the idle machinery is on), the challenge
window and count (the challenge state kept, the log only grows:
`challengeCountSince_le_append`), the send shift (the agreement kept) and the
SYN acknowledged (SND.UNA past ISS). -/
theorem synRecv_go_reads_kept
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (hui : c.send.una = c.send.iss)
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (old : TcpLayerTopRowReads.RowReads c inc) :
    let inc' := procInc inc (.received x m :: es)
    (HasFourTuple c'.state → c'.keep_alive_ms = seq.FAR → c'.probes_unanswered = 0#u8) ∧
    (HasFourTuple c'.state → c'.challenge.window_ms.val ≤ c'.now.val ∧
      ∀ (rb : Usize) (key : Std.Array U8 32#usize), c'.challenge.count.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc'.agreed
          (entries inc'.log) c'.challenge.window_ms.val) ∧
    TcpLayerTopRowReads.ShiftOff c' ∧
    (c'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen c') := by
  intro inc'
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hnss : c.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack (fun hf => by rw [hfin] at hf; cases hf) hverd
    hrfin hnoKept hbytes hgo hrun
  rw [hfin] at k
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hch, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    hidleOff, hidleOn, -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
      hnoKept hbytes hgo hrun
  refine ⟨fun _ hka => ?_, fun _ => ?_, fun _ _ off => ?_, fun _ => ?_⟩
  · -- keep-alive probes
    have hka' : c.keep_alive_ms = seq.FAR := by rw [← k.keep_alive_ms]; exact hka
    cases hi : c.idle with
    | Off => rw [hidleOff hi]; exact old.ka_off_probes hft hka'
    | On => exact (hidleOn hi).1
  · -- the challenge window and count
    obtain ⟨hw, hcount⟩ := old.challenge_sync hft
    refine ⟨?_, fun rb key => ?_⟩
    · rw [hch, k.now]; exact hw
    · rw [hch]
      refine Nat.le_trans (hcount rb key) ?_
      show TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
          (entries inc.log) c.challenge.window_ms.val ≤
        TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb key) inc.agreed
          (entries (procInc inc (.received x m :: es)).log) c.challenge.window_ms.val
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries]
      exact TcpLayerTopDataRfcRx.challengeCountSince_le_append _ _ _ _ _
  · -- the send shift
    rw [k.agreed] at off ⊢
    exact old.shift_off hft hnss off
  · -- the SYN acknowledged
    refine TcpLayerTopRowSynUnacked.unseen_of_iss_lt_una ?_
    have h1 := k.una_gt
    have h2 := congrArg UScalar.val k.iss
    have h3 := congrArg UScalar.val hui
    omega

#print axioms synRecv_go_reads_kept

/-- **The processed SYN-RECEIVED row holds no FIN** (a segment without <FIN> on
a receive side without one: the ACK stage and the steps before the text stage
keep the receiving side, `open_tail_shape`; the text stage keeps RCV's FIN flag,
`ArriveTextOpenPost`), so `RowReads.fin_ack_owed` holds of it
(`finAckOwed_of_not_fin`). -/
theorem synRecv_go_recv_fin
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (hrst : seg.header.flags.rst = false) (hsyn : seg.header.flags.syn = false)
    (hack : seg.header.flags.ack = true) (hfin : seg.header.flags.fin = false)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    c'.recv.fin = false := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  obtain ⟨-, -, hstFin, h3Fin, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hverd hrfin hnoKept hbytes hgo hrun
  have hst' := hstFin hfin
  have h3 := h3Fin hfin
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -⟩ := synRecv_go_ack_send state wf hgo
  have wf0 := wf
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf0
  obtain ⟨recvRing, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hConnected⟩ := wf0
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := hConnected hft
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rw [← hst']; exact h3
  obtain ⟨-, c3, c4, c5, c6, -, -, -, -, -, -, h5recv, -, -, -, -, post, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  have post' := post
  dsimp only [ArriveTextOpenPost] at post'
  obtain ⟨heq, -⟩ := post'
  have hfin6 : c6.recv.fin = c5.recv.fin := by rw [heq]
  rw [hc']
  show c6.recv.fin = false
  rw [hfin6, h5recv]
  exact hrfin

#print axioms synRecv_go_recv_fin

end TcpLayerTopHandshakeSynRecvGoRecords
