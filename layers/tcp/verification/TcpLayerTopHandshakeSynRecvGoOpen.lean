import TcpLayerTopHandshakeSynRecvGoRtt
import TcpLayerTopHandshakeSynRecvGoCong
import TcpLayerTopHandshakeSynRecvGoStep
import TcpLayerTopDataGeneralGoRttInputs
import TcpLayerTopDataGeneralGoReactInputs
import TcpLayerTopDataGeneralGoAdvEcn
import TcpLayerTopRowPath

/-! # The open fields and the receive's reactions of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoOpen`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The ACK that establishes the connection covers everything sent: SND.UNA =
ISS and SND.MAX <= ISS + 1 before it (`RowReads.synrecv_max`).

* `synRecv_go_owed_sync`: `RowMatchesInc.owed_sync` of the processed row. The
  arrival enters ESTABLISHED, so a <SYN,ACK> still owed is owed as the ACK of
  the peer's SYN at RCV.NXT (`settleOwed`, `Reply.settled`); the old row owes
  that ACK (`RowReads.synack_ack`: our SYN,ACK has gone, SND.MAX = ISS + 1),
  and the run keeps an owed ACK (`synRecv_go_ack_armed`).
* `synRecv_go_ecn_native` and `synRecv_go_ecn_sync`: the ECN state of the ACK
  stage (`accept_ack` on `synAckedRow`, `accept_ack_ecn_walk`: RFC 3168
  section 6.1.2, at most one reduction per window) and the receive tail
  (`tailEcnCe`, RFC 3168 section 6.1.3), and `RowMatchesInc.ecn_sync` of the
  processed row by `adv_ecn_sync_row`, the old log having no congestion
  record.
* `synRecv_go_ecn_hold_clock`: `EcnHoldClock` of the processed row (a held
  deadline at `seq.FAR` was held so on the old row or allocated saturated).
* `synRecv_go_open_fields`: the fields `SynRecvGoOpenFields` names, against
  the log with `cwndReduced` exactly on a `handle_ece` cut.
* `synRecv_smss_le_cap`: SMSS is within the spec's cap on the SYN-RECEIVED log
  (RFC 5681 section 2), the congestion SMSS being the send MSS
  (`SynRecvCong.mss_eq`) that `agreed_sync` bounds.
* `synRecv_adv_reaction_none`: `AdvReactionOk` of the receive's own reactions
  without a window cut, by `adv_reaction_ok_initial` (RFC 5681 section 3.1:
  the first congestion record, at most the initial window, one segment after
  a lost SYN or SYN,ACK).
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
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataProcText (ArriveTextOpenPost)
open TcpLayerTopHandshakeSynRecvGoMatch

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoOpen

open TcpLayerTopDataGeneralGoSameAckFields (eceBlock eceGuard eceCut tailEcnCe tailEcnCe_cwr ece_bit)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoAdvCong (headEs)
open TcpLayerTopDataProcBurst (optCwnd optEntry)

/-! ## `owed_sync` -/

section Owed

variable {M B E Rw Ow : Type}

/-- **`owed_sync` of the processed SYN-RECEIVED row.** The arrival
enters ESTABLISHED (`synRecv_go_established`), so the replies owed after it are
the old ones settled, and for a segment outside the window the ACK it demands,
which the run owes (`synRecv_go_outside_owes`) (`settleOwed`, RFC 9293 section 3.10.7.3: a <SYN,ACK>
still owed becomes the ACK of the peer's SYN at RCV.NXT), and the reaction
entries owe nothing (`owedReplies_cwnd`). An owed ACK stays owed through the
run (`hkeep`, `synRecv_go_ack_armed`) and RCV.NXT moves up to at most the
kept edge (`synRecv_go_tail_rows`). The old row owes the ACK an owed <SYN,ACK>
turns into: our SYN,ACK has gone (SND.MAX = ISS + 1 > SND.UNA = ISS), so
`RowReads.synack_ack` gives `ack_owed`. -/
theorem synRecv_go_owed_sync
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (reads : TcpLayerTopRowReads.RowReads c inc)
    (hph : phase inc.agreed inc.proto = .synReceived)
    (hui : c.send.una = c.send.iss)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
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
    -- the record's new last log
    {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val)
    (hes : ∀ e ∈ es, ReactEntry e)
    (hkeep : c.ack_owed = true → c'.ack_owed = true) :
    Fld.owed_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c' (procInc inc (.received x m :: es)) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hmono, hcap, hedge', -⟩ :=
    synRecv_go_tail_rows state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
      hnoKept hbytes hgo hrun
  have hcap' : c'.recv.next.val ≤ c.recv.edge.val := by rw [← hedge']; exact hcap
  have hsynx : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hsnd' := synRecv_go_snd_sync (l' := l') (nm' := nm') (m := m) (es := es) state wf hm hui
    hshift hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun
    hxseg hact hes
  have hest := synRecv_go_established k hph hui hsynx hes hsnd'
  have hws := TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes
  -- the arrival settles what is owed
  -- A segment outside the window (the zero-window allowance) also demands an ACK at RCV.NXT
  -- (RFC 9293 section 3.8.6.1), which the run owes (`synRecv_go_outside_owes`).
  have hz := fun hout => (synRecv_go_outside_owes state wf hlo hwnd hruns hroom hnot hseg hrst hsyn
    hack hfin hverd hrfin hnoKept hbytes hgo hrun hout).1
  have howed1 : owedReplies inc.agreed (inc.proto ++ [.received x]) =
        settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ∨
      (owedReplies inc.agreed (inc.proto ++ [.received x]) =
        settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) ++
          [Reply.ack x.d.rcvNxt] ∧ c'.ack_owed = true) := by
    have e : owedReplies inc.agreed (inc.proto ++ [.received x]) =
        TcpProtoSpec.owedStep inc.agreed (owedReplies inc.agreed inc.proto)
          (inc.proto, .received x) := by
      unfold owedReplies
      rw [TcpLayerTopDataRfcRx.withPrefix_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [e]
    unfold TcpProtoSpec.owedStep demandedReply
    rcases hverd with h0 | ⟨h0, -, -⟩
    · left; simp [hact, hph, hacc, h0]
    · right
      have hmiss : rxMissing c seg = false := by
        cases h1 : rxMissing c seg
        · rfl
        · simp [rxVerd, h1] at h0
      have hrej : rxPawsRej c seg = false := by
        cases h1 : rxPawsRej c seg
        · rfl
        · simp [rxVerd, hmiss, h1] at h0
      have hout : rxInWin c seg = false := by
        cases h1 : rxInWin c seg
        · rfl
        · simp [rxVerd, hmiss, hrej, h1] at h0
      exact ⟨by simp [hact, hph, hacc, h0], hz hout⟩
  have hset : settleOwed inc.agreed inc.proto x (owedReplies inc.agreed inc.proto) =
      (owedReplies inc.agreed inc.proto).map (Reply.settled x.d.rcvNxt) := by
    simp [settleOwed, entersEstablished, hph, hest]
  -- our SYN,ACK has gone: SND.MAX is past ISS
  have hmaxne : c.send.max ≠ c.send.iss := by
    intro h
    have h1 := congrArg UScalar.val h
    have h2 := congrArg UScalar.val hui
    have h3 := congrArg UScalar.val k.max
    have := k.una_gt
    have := k.una_le
    omega
  dsimp only [Fld.holds]
  intro _ r hr
  have hagrI : (procInc inc (Entry.received x m :: es)).agreed = inc.agreed := rfl
  rw [hagrI, TcpLayerTopDataGeneralGoAckObs.proto_procInc,
    TcpLayerTopDataGeneralGoAdvRow.owedReplies_cwnd _ _ _ hws] at hr
  have hr' : r ∈ (owedReplies inc.agreed inc.proto).map (Reply.settled x.d.rcvNxt) ∨
      (r = Reply.ack x.d.rcvNxt ∧ c'.ack_owed = true) := by
    rcases howed1 with e | ⟨e, hz'⟩
    · rw [e, hset] at hr; exact Or.inl hr
    · rw [e, hset] at hr
      rcases List.mem_append.mp hr with hr | hr
      · exact Or.inl hr
      · exact Or.inr ⟨List.mem_singleton.mp hr, hz'⟩
  rcases hr' with hr | ⟨rfl, hz'⟩
  swap
  · -- the ACK a segment outside the window demands: owed, at RCV.NXT within the window
    have hw0 := TcpLayerTopInv.owedWindow_self c.recv.next.val c.recv.edge.val hwnd
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopInv.owedWindow_after_receive (UInt32.ofNat c.recv.next.val) hw0 hmono hcap'
    refine Or.inl ⟨x.d.rcvNxt, rfl, hz', ?_, ?_⟩
    · rw [hnxt]; exact h1
    · rw [hnxt, hedge']; exact h2
  obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hr
  rcases hm.owed_sync hft r0 hr0 with ⟨n, rfl, ha, -, hw⟩ | ⟨rfl, ha⟩ | ⟨rfl, -⟩
  · obtain ⟨h1, h2⟩ := TcpLayerTopInv.owedWindow_after_receive n hw hmono hcap'
    exact Or.inl ⟨n, rfl, hkeep ha, h1, by rw [hedge']; exact h2⟩
  · exact Or.inr (Or.inl ⟨rfl, hkeep ha⟩)
  · have hown : c.ack_owed = true := by
      rcases reads.synack_ack (Or.inl hst) hui hr0 with h | h
      · exact absurd h hmaxne
      · exact h
    have hw0 := TcpLayerTopInv.owedWindow_self c.recv.next.val c.recv.edge.val hwnd
    obtain ⟨h1, h2⟩ :=
      TcpLayerTopInv.owedWindow_after_receive (UInt32.ofNat c.recv.next.val) hw0 hmono hcap'
    refine Or.inl ⟨x.d.rcvNxt, rfl, hkeep hown, ?_, ?_⟩
    · rw [hnxt]; exact h1
    · rw [hnxt, hedge']; exact h2

#print axioms synRecv_go_owed_sync

end Owed

/-! ## `ecn_sync` -/

section Ecn

variable {M B E Rw Ow : Type}

/-- The SACK entry's marker (`TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark`) on the
processed SYN-RECEIVED row: with ECN on, CWR owed and `reduced_until` at SND.MAX, which
needs data in flight past the ACK (RFC 6675 section 5), so SND.MAX is above SND.UNA + 1. -/
def SynRecvEntryMark {B E : Type} (c c' : conn.Conn B E) : Prop :=
  c.agreed.ecn = .On ∧ c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = c.send.max ∧
    c.send.una.val + 1 < c.send.max.val

/-- **The ECN state and the retransmission timer the run leaves on the
processed SYN-RECEIVED row.** The ACK stage is `accept_ack` on `synAckedRow`
(`arrive_ack_syn_received_stage`), which keeps the old row's ECN state,
timers, SND.UNA, SND.MAX and agreement, so `accept_ack_ecn_walk` reads it
against the old row: `ece_owed` kept; a `handle_ece` cut (`eceCut`, RFC 3168
section 6.1.2) owes CWR and sets `reduced_until` to SND.MAX, else both kept,
unless the SACK entry leaves its marker (`SynRecvEntryMark`);
the hold is kept, and set by a cut at one segment of window; under the hold
the retransmission timer moved only later and is at least now plus the RTO,
and a held deadline at `seq.FAR` was held at `seq.FAR` on the old row or
allocated saturated (`AckHoldSource`, `accept_ack_sync_hold_source_any`).
The receive tail takes the CE mark and `<CWR>` into `ece_owed`
(`tailEcnCe`) and keeps the rest, the retransmission timer and the RTT state.
The receive premises are `open_tail_shape`'s. -/
theorem synRecv_go_ecn_native
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    c'.ecn.ece_owed =
      (if (rxInWin c seg && ce && ecnOn c) = true then true
       else if (TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn &&
           (TcpProtoSpec.Flags.ofNat sg.flags.val).cwr) = true then false
       else c.ecn.ece_owed) ∧
    (eceCut c sg →
      (c'.ecn.cwr_owed = true ∧ c'.ecn.reduced_until = TcpLayerTier1.eceDataEnd c.send) ∨
        SynRecvEntryMark c c') ∧
    (¬ eceCut c sg →
      (c'.ecn.cwr_owed = c.ecn.cwr_owed ∧ c'.ecn.reduced_until = c.ecn.reduced_until) ∨
        SynRecvEntryMark c c') ∧
    (c.ecn.timer_hold = true → c'.ecn.timer_hold = true) ∧
    (eceCut c sg → c.congestion.cwnd.val ≤ c.congestion.mss.val → c'.ecn.timer_hold = true) ∧
    (c'.ecn.timer_hold = true →
      ((c.timers.retransmit ≠ seq.FAR ∨ c.ecn.timer_hold = true) →
        c.timers.retransmit.val ≤ c'.timers.retransmit.val) ∧
      (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val ≤
        c'.timers.retransmit.val) ∧
    TcpLayerTopCloseArriveAckSpec.AckHoldSource c c' := by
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
  -- The ACK check: `accept_ack` on the row `synAckedRow` makes.
  obtain ⟨ack0, lifted, hout, hle0, hadv0⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg sack sack_len state (by rw [limit] at unaLimit; exact unaLimit)
      (by rw [limit] at recvLimit; exact recvLimit) shift
  have hin1 : c.incarnation.send.una.val - c.incarnation.send.max_window.val ≤ ack0.val := by
    by_contra h
    have := hout (Or.inl (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have hin2 : ack0.val ≤ c.incarnation.send.max.val := by
    by_contra h
    have := hout (Or.inr (by omega))
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  have advancing : c.incarnation.send.una.val < ack0.val := by
    by_contra h
    have := hle0 hin1 hin2 (by omega)
    rw [hgo] at this
    cases (Prod.mk.inj (TcpLayerArrive.ok_inj this)).1
  obtain ⟨echo, cut, quiet, holds, small, timer⟩ :=
    TcpLayerTopDataGeneralGoAdvEcn.adv_ecn_walk (bufLaw laws) (runsLaw laws)
      (fun hs => (hs state).elim) sendRing board issCycle maxLimit congestion
      rttConfig rtt span recvLimit shift
      (by change c.incarnation.state ≠ .TimeWait; rw [state]; intro no; cases no) issUna hgo lifted advancing hin2
  -- Where a saturated held deadline of `c2` was allocated (`accept_ack` on `synAckedRow`).
  obtain ⟨w, mw, wl1, cm, -, -, -, -, mask, hacc⟩ := hadv0 hin1 hin2 advancing
  have hgo' := hgo
  rw [hacc] at hgo'
  let opened := synAckedRow c w mw wl1 ack0 cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack0 cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply span.trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack0.val ∧
      ack0.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), hin2⟩
  obtain ⟨stepH, c2H, runH, holdH⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_hold_source_any
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened sg sack sack_len ack0 inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameH⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo'.symm.trans runH))
  subst sameH
  -- `c2`: its state, receive side and agreement
  obtain ⟨-, -, hst', h3, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send state wf hlo hwnd hruns hroom hnot hseg
      hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2recv, -, -, -, h2agr, -⟩ :=
    synRecv_go_ack_send state wf hgo
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    rw [← hst']; exact h3
  -- The receive tail.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, -, -, -, -, -, -, post, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun h2 h2recv
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -, -, h5rt, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [h2recv]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have post' := post
  dsimp only [ArriveTextOpenPost] at post'
  obtain ⟨shape6, -, -, -, -, -, -, take⟩ := post'
  dsimp only [TcpLayerTopDataProcText.TakeTextBytesPost] at take
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, t_rt, -⟩ := take
  -- `heard` and `note_timestamp` keep the agreement and the ECN state.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have v3 : c3.agreed = c2.agreed ∧ c3.ecn = c2.ecn := by rw [hc3eq]; exact ⟨rfl, rfl⟩
  have v4 : c4.agreed = c3.agreed ∧ c4.ecn = c3.ecn := by
    cases hin : rxInWin c seg
    · rw [hc4b (fun h => by rw [hin] at h; cases h)]; exact ⟨rfl, rfl⟩
    · cases hs : c3.agreed.stamps
      · rw [hc4b (fun _ => hs)]; exact ⟨rfl, rfl⟩
      · obtain ⟨c4', hc4', hform⟩ := TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec
          (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
          (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
          (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
          (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) c3 sg
          (by rw [hc3eq]; show c2.recv.next.val < _; rw [h2recv]; exact recvLimit)
        rw [hc4a hin hs] at hc4'
        obtain rfl := TcpLayerArrive.ok_inj hc4'
        revert hform
        cases sg.stamps with
        | none => intro hform; rw [hform]; exact ⟨rfl, rfl⟩
        | some q0 =>
          rcases q0 with ⟨v, e⟩
          rintro ⟨pos, -, hform⟩
          rw [hform]
          split <;> exact ⟨rfl, rfl⟩
  have h4agr : c4.agreed = c2.agreed := v4.1.trans v3.1
  have h4ecn : c4.ecn = c2.ecn := v4.2.trans v3.2
  have htail4 : TcpLayerTopDataGeneralGo.tailEcn c4 sg = TcpLayerTopDataGeneralGo.tailEcn c2 sg := by
    unfold TcpLayerTopDataGeneralGo.tailEcn; rw [h4agr, h4ecn]
  -- The CE and `<CWR>` steps.
  have v5 : c5.ecn = tailEcnCe c2 sg (rxInWin c seg && ce) := by
    by_cases hce : rxInWin c seg = true ∧ ce = true ∧ c4.agreed.ecn = .On
    · obtain ⟨mask5, hm5, -⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } }
      rw [hc5a hce.1 hce.2.1 hce.2.2] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      have hb : ((rxInWin c seg && ce) && ecnOn c2) = true := by
        have h2e := hce.2.2
        rw [h4agr] at h2e
        simp [ecnOn, hce.1, hce.2.1, h2e]
      unfold tailEcnCe
      simp only [hb, ↓reduceIte, htail4]
    · have hoff : rxInWin c seg = true → ce = true → c4.agreed.ecn = .Off := by
        intro hin hc
        cases he : c4.agreed.ecn
        · rfl
        · exact absurd ⟨hin, hc, he⟩ hce
      rw [hc5b hoff]
      have hb : ((rxInWin c seg && ce) && ecnOn c2) = false := by
        cases hin : rxInWin c seg
        · rfl
        · cases hc : ce
          · rfl
          · have := hoff hin hc
            rw [h4agr] at this
            simp [ecnOn, this]
      unfold tailEcnCe
      simp only [hb, Bool.false_eq_true, ↓reduceIte, htail4]
  obtain ⟨tc1, tc2, tc3, tc4⟩ := tailEcnCe_cwr c2 sg (rxInWin c seg && ce)
  have e_ecn : c'.ecn = tailEcnCe c2 sg (rxInWin c seg && ce) := by
    have e : c'.ecn = c5.ecn := by rw [hc', shape6]
    rw [e, v5]
  have e_rt : c'.timers.retransmit = c2.timers.retransmit := by
    have e : c'.timers.retransmit = c6.timers.retransmit := by rw [hc']
    rw [e, t_rt, h5rt]
  have e_rtt : c'.rtt = c2.rtt := by rw [hc', shape6, hc5s]
  have echo' : c2.ecn.ece_owed = c.ecn.ece_owed := echo
  have entry_mark : TcpLayerTopDataGeneralGoAdvEcn.SackEntryMark c c2 ack0 →
      SynRecvEntryMark c c' := by
    intro hm
    have h1 : c.send.una.val < ack0.val := advancing
    have h2 : ack0.val < c.send.max.val := hm.2.1
    refine ⟨hm.2.2.1, ?_, ?_, by omega⟩
    · rw [e_ecn, tc1]; exact hm.2.2.2.1
    · rw [e_ecn, tc2]; exact hm.2.2.2.2
  have hon : ecnOn c2 = ecnOn c := by unfold ecnOn; rw [h2agr]
  refine ⟨?_, fun hc => ?_, fun hc => ?_, fun h => ?_, fun hc hcw => ?_, fun hh => ?_,
    fun hh hfar => ?_⟩
  · rw [e_ecn, tc4, echo', hon, h2agr]
  · rcases cut hc with ⟨a1, a2⟩ | hm
    · left
      rw [e_ecn]
      exact ⟨tc1.trans a1, tc2.trans a2⟩
    · right
      exact entry_mark hm
  · rcases quiet hc with ⟨a1, a2⟩ | hm
    · left
      rw [e_ecn]
      exact ⟨tc1.trans a1, tc2.trans a2⟩
    · right
      exact entry_mark hm
  · rw [e_ecn]
    exact tc3.trans (holds h)
  · rw [e_ecn]
    exact tc3.trans (small hc hcw)
  · have h2nt : c2.state ≠ .TimeWait := by
      rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
    have hh2 : c2.ecn.timer_hold = true := by
      rw [e_ecn] at hh
      rw [← tc3]
      exact hh
    have hrto : TcpLayerTopCloseSpec.connRtoU64 c' = TcpLayerTopCloseSpec.connRtoU64 c2 := by
      unfold TcpLayerTopCloseSpec.connRtoU64; rw [e_rtt]
    obtain ⟨m1, m2⟩ := timer h2nt hh2
    rw [e_rt, hrto]
    exact ⟨m1, m2⟩
  · have h2nt : c2.state ≠ .TimeWait := by
      rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
    have h2nc : c2.state ≠ .Closed := by
      rcases h2 with e | e | e <;> rw [e] <;> intro h <;> cases h
    have hh2 : c2.ecn.timer_hold = true := by
      rw [e_ecn] at hh
      rw [← tc3]
      exact hh
    have e_now : c'.now = c2.now := by rw [hc', shape6, hc5s]
    rw [e_rt] at hfar
    rcases holdH h2nc h2nt hh2 hfar with src | alloc
    · exact Or.inl src
    · right
      rw [e_now, e_rtt]
      exact alloc

#print axioms synRecv_go_ecn_native

/-- **`EcnHoldClock` of the processed SYN-RECEIVED row** (the `ecn_hold_clock`
clause of `ProcRowOk`): a held, saturated retransmission deadline of the
processed row was held and saturated on the old row `c`, or allocated
saturated (`synRecv_go_ecn_native`'s hold source); either way the host clock
is in the upper half of its range (`TcpLayerTopDataGeneralGo.ack_hold_source_at_host`:
the old row's `EcnHoldClock` at the old clock, or an RTO of at most 60 s).
`prior` is the old row's clause at the old clock `clk`, `hrto` and `hrto'`
the old and the processed row's RTO bounds, `hclk` and `hnow` the clocks. -/
theorem synRecv_go_ecn_hold_clock
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {clk clk' : U64}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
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
    (prior : EcnHoldClock c clk)
    (hrto : c.rtt.rto.val ≤ 60000) (hrto' : c'.rtt.rto.val ≤ 60000)
    (hclk : clk.val ≤ clk'.val) (hnow : c.now.val ≤ clk'.val) :
    EcnHoldClock c' clk' := by
  have hst : c.state = .SynReceived := state
  have src := (synRecv_go_ecn_native state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin
    hverd hrfin hnoKept hbytes hgo hrun).2.2.2.2.2.2
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
    hnoKept hbytes hgo hrun
  exact TcpLayerTopDataGeneralGo.ack_hold_source_at_host src prior (by rw [hst]; trivial)
    (by rw [hst]; intro h; cases h) hrto hrto' hclk hnow (by rw [k.now]; exact hnow)

#print axioms synRecv_go_ecn_hold_clock

set_option warningAsError false in
/-- **SCAFFOLD (sorry):** a SYN-RECEIVED row whose SYN,ACK has gone out (ISS < SND.MAX ≤ ISS + 1)
has sent no FIN (a FIN takes the sequence number after the SYN, so SND.MAX would be ISS + 2), so
its data end (`TcpLayerTier1.eceDataEnd`) is SND.MAX = ISS + 1. -/
theorem synRecv_go_iss_lt_dataEnd {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)} {c : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hlt : c.send.iss.val < c.send.max.val)
    (hmax1 : c.send.max.val ≤ c.send.iss.val + 1) :
    c.send.iss.val + 1 ≤ (TcpLayerTier1.eceDataEnd c.send).val := by
  sorry

open TcpLayerTopDataGeneralGoAdvEcnRow (adv_ecn_sync_row headEs_advQuiet) in
/-- **`ecn_sync` of the processed SYN-RECEIVED row**, for the record's new log
`inc.log ++ .received x m :: (headEs t optRtt optUrg ++ [.congestion t cv] ++
optCwnd (decide (eceCut c sg)) t)`: the receive, its RTT sample and urgent
report, the first congestion record, and `cwndReduced` exactly on a
`handle_ece` cut (RFC 3168 section 6.1.2). `adv_ecn_sync_row` on the run's
ECN facts (`synRecv_go_ecn_native`); the old log holds no congestion record
(`congestionNow_none_of_not_established`: it is not established). Premises
beyond the run's: `hcex` the CE mark the decision honors, `hoff` a row with
ECN off owes no ECN-Echo, `hmay` a cut answers an ECN-Echo on a connection
that may mark (RFC 3168 section 6.1.1), `hrto'` the processed row's
`rto_sync`. -/
theorem synRecv_go_ecn_sync
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hmax1 : c.send.max.val ≤ c.send.iss.val + 1)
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
    {x : Rx} {m : RecvMore} {t : Nat} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hxt : x.t = c.now.val)
    (hcex : x.d.ceHonored = (rxInWin c seg && ce && ecnOn c))
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false)
    (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))).rto ≤
        (c'.rtt.rto.val : Rat)) :
    Fld.ecn_sync.holds (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv] ++ optCwnd (decide (eceCut c sg)) t))) := by
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hntw : c.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
    hnoKept hbytes hgo hrun
  obtain ⟨n1, n2, n3, n4, n5, n6, -⟩ :=
    synRecv_go_ecn_native state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
      hnoKept hbytes hgo hrun
  have hsynx : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  have hfl : x.seg.header.flags = Flags.ofNat sg.flags.val := by rw [hxseg]; exact hseg.flags
  -- the old log has no congestion record: it is not established (SND.UNA = ISS)
  have hui := env.una_iss
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := k.una_gt; have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established
      htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest (entries inc.log).length
    rwa [List.take_length] at h
  have hb : TcpLayerTopDataGeneralGo.ecnB c.agreed.ecn = ecnOn c := by
    unfold TcpLayerTopDataGeneralGo.ecnB ecnOn; rfl
  have hsat : (core.num.U64.saturating_add c.now (TcpLayerTopCloseSpec.connRtoU64 c')).val =
      min (c.now.val + c'.rtt.rto.val) seq.FAR.val := by
    rw [TcpLayerTopHandshakeConnSpecs.sat_add_u64_val_far,
      TcpLayerTopDataGeneralGo.connRtoU64_val_far]
    by_cases fits : c'.rtt.rto.val ≤ seq.FAR.val
    · rw [Nat.min_eq_left fits]
    · rw [Nat.min_eq_right (Nat.le_of_lt (Nat.lt_of_not_ge fits)),
        Nat.min_eq_right (Nat.le_add_left _ _), Nat.min_eq_right
          (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_not_ge fits)) (Nat.le_add_left _ _))]
  have hcut_of : x.seg.header.flags.ece = true → c.agreed.ecn = .On →
      ¬ TcpLayerTopDataGeneralGoSameAckFields.eceGuard c →
      eceCut c sg := by
    intro hece hon hng
    refine ⟨?_, hng⟩
    unfold eceBlock ecnOn
    rw [hon, ece_bit, ← hfl]
    simp [hece]
  have hsig : eceCut c sg → congestionSignal inc.agreed
      (entries inc.log ++ Entry.received x m :: (headEs t optRtt optUrg ++
        [Entry.congestion t cv])) = true := fun hc =>
    TcpLayerTopDataGeneralGoAdvEcn.ece_cut_signal hfl hact (headEs_advQuiet t optRtt optUrg cv) hc
      (hmay hc)
  refine adv_ecn_sync_row hm hft hntw (Or.inr hnoCong) hact hsynx env.snd_una huna' hxt
    (headEs_advQuiet t optRtt optUrg cv) k.agreed (Nat.le_of_lt k.una_gt) ?_ k.max k.fin
    ?_ hoff ?_ ?_ ?_ hrto' ?_ k.iss
    (by rcases k.state with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1)
    (fun _ => synRecv_go_iss_lt_dataEnd state wf hiss_max hmax1)
    (fun hr hece hon => by
      by_contra hng
      exact absurd (hcut_of hece hon hng) (of_decide_eq_false hr))
  · -- SND.UNA moves by the SYN alone
    have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  · -- ECN-Echo owed
    rw [n1, hcex, hfl, hb]
  · -- CWR owed and the reduction window: no SACK entry, as SND.MAX ≤ ISS + 1 = SND.UNA + 1
    have noMark : ¬ SynRecvEntryMark c c' := by
      intro hm
      have := hm.2.2.2
      have := congrArg UScalar.val hui
      omega
    by_cases hc : eceCut c sg
    · right
      obtain ⟨a1, a2⟩ := (n2 hc).resolve_right noMark
      exact ⟨decide_eq_true hc, a1, a2, hsig hc⟩
    · left
      obtain ⟨a1, a2⟩ := (n3 hc).resolve_right noMark
      exact ⟨decide_eq_false hc, a1, a2⟩
  · -- the hold kept
    exact n4
  · -- the timer under the hold moved only later
    intro _ h
    exact (n6 (n4 h)).1 (Or.inr h)
  · -- an ECN-Echo at one segment of window sets the hold and resets the timer
    intro _ hece hon hng hcw
    have hh2 := n5 (hcut_of hece hon hng) hcw
    refine ⟨hh2, ?_⟩
    have hr := (n6 hh2).2
    rw [hsat] at hr
    exact_mod_cast hr

#print axioms synRecv_go_ecn_sync

end Ecn

/-! ## The receive's own reactions -/

section React

variable {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

/-- A received segment without <SYN> is no lost SYN or SYN,ACK (RFC 5681
section 3.1, `synLost`): it is neither an initial SYN nor a SYN,ACK, and it
is not one of ours. -/
theorem synLost_snoc_nonsyn (p : List Event) (x : Rx) (hsyn : x.seg.header.flags.syn = false) :
    synLost (p ++ [.received x]) = synLost p := by
  have hinit : x.seg.isInitialSyn = false := by simp [Segment.isInitialSyn, hsyn]
  have hsa : x.seg.isSynAck = false := by simp [Segment.isSynAck, hsyn]
  unfold synLost
  rw [TcpLayerTopDataRfcRx.ourSyns_snoc_received, TcpLayerTopDataRfcRx.rxs_snoc_received,
    List.filter_append, List.filter_append]
  simp [hinit, hsa]

#print axioms synLost_snoc_nonsyn

/-- **SMSS within the spec's cap on the SYN-RECEIVED log** (RFC 5681 section
2: SMSS "is the size of the largest segment that the sender can transmit"):
`RowPathCong.smss_le_smssCap_of_cap` with the congestion SMSS the send MSS
(`SynRecvCong.mss_eq`, `RowReads.syn_recv_fresh`), which `agreed_sync` bounds
by SendMSS and the opening MMS_S less the options in use; the peer's SYN is
in the log (`phase` is SYN-RECEIVED). -/
theorem synRecv_smss_le_cap {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (rmi : RowMatchesInc lwB lwE l nm row inc) (hp : TcpLayerTopRowPath.RowPathCong row inc)
    (hroute : returnRoutes (entries inc.log) = [] ∧ userRoute (entries inc.log) = none)
    (hst : row.state = .SynReceived) (hph : phase inc.agreed inc.proto = .synReceived)
    (fresh : TcpLayerTopRowReads.SynRecvCong row)
    (rb : Usize) (key : Std.Array U8 32#usize) (net : Network) (hnet : network inc.pair = some net) :
    row.congestion.mss.val ≤ smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) := by
  have four : HasFourTuple row.state := by rw [hst]; trivial
  have hss : row.state ≠ .SynSent := by rw [hst]; intro h; cases h
  have live : row.state ≠ .TimeWait := by rw [hst]; intro h; cases h
  exact TcpLayerTopRowPath.RowPathCong.smss_le_smssCap_of_cap rmi hp hroute four live hss
    (TcpLayerTopHandshakeSynRecvClassifyRfc.peerSyn_of_sr _ _ hph)
    (by rw [fresh.mss_eq]; exact (rmi.agreed_sync four hss).1) rb key net hnet

#print axioms synRecv_smss_le_cap

/-- **`AdvReactionOk` of the ACK that establishes the connection from
SYN-RECEIVED, without a window cut** (`adv_reaction_ok_initial`). The old log
is not established, so it holds no congestion record and no loss
(`noLoss_before_establishment`), and the ACK repairs nothing. The congestion
record `cv` is the first one (RFC 5681 section 3.1): the log is established
after the arrival (`hest'`), `cv` within the initial window of its SMSS
(`hiw`) and at one SMSS after a lost SYN or SYN,ACK (`hlost`; the arrival
itself is no SYN, `synLost_snoc_nonsyn`), and its SMSS within the cap
(`hcap`; the arrival and its RTT sample and urgent report keep the cap,
`smssCap_snoc_received`, `smssCap_append_headEs`). `rttWitness` and
`rttObligation` are `TcpLayerTopDataGeneralGoRttInputs.synRecv_rtt_inputs` and
`honce_open`. -/
theorem synRecv_adv_reaction_none (rb : Usize) (key : Std.Array U8 32#usize) (net : Network)
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {c : conn.Conn Bf Rn} {inc : Inc Msg}
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat} {cv : CongestionVars}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf rb) key net 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hnest : established inc.agreed inc.proto = false)
    (hest' : established inc.agreed (inc.proto ++ [.received x]) = true)
    (hsynx : x.seg.header.flags.syn = false) (hroute : x.arrival.returnRoute = none)
    (hcap : cv.smss ≤ smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log))
    (hiw : cv.cwnd ≤ initialWindow cv.smss)
    (hlost : synLost inc.proto = true → cv.cwnd ≤ cv.smss)
    (rttWitness : ∀ r, optRtt = some r → TcpLayerTopDataProcBurst.ReceiveRttWitness inc.agreed (entries inc.log) x r)
    (rttObligation : ∀ i s n, i < (entries inc.log).length → (entries inc.log)[i]? = some (.sent s n) →
      streamSend inc.agreed (proj ((entries inc.log).take i)) s.seg = true →
      sentOnce inc.agreed (entries inc.log) i s →
      (∃ y, occupies s.seg y = true ∧
        outstanding (sndState inc.agreed (proj (entries inc.log))) y = true ∧
        lt32 y (sndState inc.agreed (proj (entries inc.log) ++ [Event.received x])).una = true) →
      RttSamplingPossible inc.agreed (entries inc.log ++ [.received x m]) i (entries inc.log).length →
      (∃ k t r, i < k ∧ k < (entries inc.log).length ∧ (entries inc.log)[k]? = some (.rtt t r)) ∨
        ∃ r, optRtt = some r) :
    TcpLayerTopDataGeneralGoAdvReact.AdvReactionOk (tcpLocalConfigOf rb key) net inc.agreed
      (entries inc.log) x m optRtt optUrg (some cv) false := by
  have records := htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment records hnest
    hm.no_pending_obl
  have hnoCong : congestionNow (entries inc.log) = none := by
    have h := TcpLayerTopHandshakeTickTrace.congestionNow_none_of_not_established records hnest
      (entries inc.log).length
    rwa [List.take_length] at h
  have hprojH : proj (headEs x.t optRtt optUrg : List (Entry Msg)) = [] := by
    unfold proj
    apply List.filterMap_eq_nil_iff.mpr
    intro e he
    rcases (TcpLayerTopDataGeneralGoAdvCong.headEs_quiet3 x.t optRtt optUrg e he).1 with
      ⟨t, r, rfl⟩ | ⟨t, rep, rfl⟩ | ⟨t, c, rfl⟩ <;> rfl
  have hsplit : entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg =
      (entries inc.log ++ [Entry.received x m]) ++ headEs x.t optRtt optUrg := by simp
  have hproj3 : proj (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) =
      inc.proto ++ [.received x] := by
    rw [hsplit, TcpLayerTopDataRfc.proj_append, hprojH, List.append_nil,
      TcpLayerTopDataRfc.proj_append]
    rfl
  have hcong3 : congestionNow (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) =
      none := by
    rw [TcpLayerTopDataGeneralGoAdvCong.congestionNow_head, hnoCong]
  have hcap3 : smssCap (tcpLocalConfigOf rb key) net inc.agreed
      (entries inc.log ++ Entry.received x m :: headEs x.t optRtt optUrg) =
      smssCap (tcpLocalConfigOf rb key) net inc.agreed (entries inc.log) := by
    rw [hsplit, TcpLayerTopDataGeneralGoReactInputs.smssCap_append_headEs,
      TcpLayerTopDataGeneralGoReactInputs.smssCap_snoc_received _ _ _ _ _ _ hsynx hroute]
  refine TcpLayerTopDataGeneralGoReactInputs.adv_reaction_ok_initial (tcpLocalConfigOf rb key) net
    records hnest ?_ ?_ rttWitness rttObligation
  · refine ⟨?_, by rw [hcap3]; exact hcap, fun pc h => by rw [hcong3] at h; cases h⟩
    rw [hcong3]
    show established inc.agreed (proj _) = true ∧ cv.cwnd ≤ initialWindow cv.smss ∧
      (synLost (proj _) = true → cv.cwnd ≤ cv.smss)
    rw [hproj3, synLost_snoc_nonsyn _ _ hsynx]
    exact ⟨hest', hiw, hlost⟩
  · simp [repairs, TcpLayerTopHandshakeSynSentEstFields.lossEpisode_none_none _ _ noLoss]

#print axioms synRecv_adv_reaction_none

/-- **The first congestion record's window** (`synRecv_adv_reaction_none`'s `hiw`
and `hlost`, RFC 5681 section 3.1), for the record `cv` of the processed row
`c'`: the ACK stage does not grow cwnd and keeps SMSS (`SynRecvGoCongNative`),
and the old row's window is within the initial window
(`RowReads.syn_recv_fresh`, `SynRecvCong.iw_cap`) and at one SMSS after a lost
SYN or SYN,ACK (`RowReads.syn_recv_lost`). -/
theorem synRecv_first_window {c c' : conn.Conn Bf Rn} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads c inc) (hst : c.state = .SynReceived)
    (nat : TcpLayerTopHandshakeSynRecvGoCong.SynRecvGoCongNative c c') :
    c'.congestion.cwnd.val ≤ initialWindow c'.congestion.mss.val ∧
      (synLost inc.proto = true → c'.congestion.cwnd.val ≤ c'.congestion.mss.val) := by
  have fresh := reads.syn_recv_fresh hst
  have hm : c'.congestion.mss.val = c.congestion.mss.val := congrArg UScalar.val nat.mss
  refine ⟨?_, fun hl => ?_⟩
  · rw [hm]; exact Nat.le_trans nat.cwnd_le fresh.iw_cap
  · have h := (reads.syn_recv_lost hst).2 (Or.inl hl)
    rw [hm]; exact Nat.le_trans nat.cwnd_le h

#print axioms synRecv_first_window

end React

/-! ## `SynRecvGoOpenFields` -/

section Fields

variable {M B E Rw Ow : Type}

/-- The receive's own entries, in the order the log step writes them
(`burstEs`), are its RTT sample and urgent report, the congestion record, and
`cwndReduced` on a window cut. -/
theorem burstEs_cv (t : Nat) (optRtt optUrg : Option Nat) (cv : CongestionVars) (b : Bool) :
    TcpLayerTopDataGeneralGoAdvReact.burstEs t optRtt optUrg (some cv) b ++ [] =
      headEs t optRtt optUrg ++ [Entry.congestion t cv] ++ optCwnd b t := by
  simp [TcpLayerTopDataGeneralGoAdvReact.burstEs, headEs, optEntry, optCwnd]

open TcpLayerTopDataGeneralGoAdvEcnRow (headEs_advQuiet) in
/-- **The named fields of the processed SYN-RECEIVED row** (`SynRecvGoOpenFields`)
against the record's new log with the receive, its RTT sample, urgent report,
first congestion record `cv` (the processed row's congestion state) and
`cwndReduced` exactly on a `handle_ece` cut (RFC 3168 section 6.1.2):
`owed_sync` (`synRecv_go_owed_sync`),
`rto_sync` (`TcpLayerTopHandshakeSynRecvGoRtt.synRecv_go_rto_sync`),
`cong_sync` (`TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync`, with the
old log's no-loss fact `noLoss_before_establishment` and the ACK stage's
`SynRecvGoCongNative`) and `ecn_sync` (`synRecv_go_ecn_sync`, its RTO bound the
new `rto_sync`; a cut answers an ECN-Echo on a connection that may mark,
`RowReads.ecn_may_mark`, our SYN,ACK having gone). -/
theorem synRecv_go_open_fields
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize} {net : Network}
    {nm nm' : Nat} {l l' : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E} {inc : Inc Msg} {rs : ReceiveState}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (hm : RowMatchesInc (bufLaw laws) (runsLaw laws) l nm c inc)
    (reads : TcpLayerTopRowReads.RowReads c inc)
    (hrec : TcpLayerTopRowRecovery.RowRecovery c inc)
    (env : TcpLayerTopHandshakeSynRecvClassifyEnv.SynRecvEnv (bufLaw laws) (runsLaw laws) c
      inc.agreed inc.proto rs)
    (hshift : sndShiftNow inc.agreed inc.proto = c.agreed.send_shift.val)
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
    {x : Rx} {m : RecvMore} {optRtt optUrg : Option Nat}
    (hxseg : x.seg = seg) (hact : x.d.action = .process) (hacc : x.d.verdict = rxVerd c seg)
    (hnxt : x.d.rcvNxt = UInt32.ofNat c.recv.next.val) (hxt : x.t = c.now.val)
    (hcex : x.d.ceHonored = (rxInWin c seg && ce && ecnOn c))
    (hnew : acksNew inc.agreed inc.proto x = true)
    (huna' : (sndState inc.agreed (inc.proto ++ [.received x])).una =
      UInt32.ofNat c'.send.una.val)
    (w_rtt_native : ∀ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack →
      c.send.una.val < ack.val → ∀ tv : U32,
      conn.Conn.tx_tsval mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c = ok tv →
      optRtt = (TcpLayerTopCloseArriveAckSpec.ackRttSample c sg.stamps ack tv).map
        fun sample => sample.acknowledged_at.val - sample.sent_at.val)
    (rttConfig : c.rtt_config =
      { granularity := 1#u64, initial_rto := 1000#u64, minimum := 1000#u64,
        maximum := some 60000#u64 })
    (contained : RttSpec.Precision.ContainsEstimate (RttProofs.tcp c.rtt).estimate
      (rtoAfter tcpEndpointConfig.rto inc.agreed (entries inc.log)).estimate)
    (hkeep : c.ack_owed = true → c'.ack_owed = true)
    (hoff : c.agreed.ecn = .Off → c.ecn.ece_owed = false) :
    let cv : CongestionVars := ⟨c'.congestion.cwnd.val, c'.congestion.ssthresh.val,
      c'.congestion.mss.val⟩
    SynRecvGoOpenFields (bufLaw laws) (runsLaw laws) l' nm' c'
      (procInc inc (.received x m :: (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++
        optCwnd (decide (eceCut c sg)) x.t))) := by
  intro cv
  have hst : c.state = .SynReceived := state
  have hft : HasFourTuple c.state := by rw [hst]; trivial
  have hui := env.una_iss
  have hph := env.phase
  have hmax1 := reads.synrecv_max hst
  have fresh := reads.syn_recv_fresh hst
  have k := synRecv_go_keep state wf hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin
    hnoKept hbytes hgo hrun
  have hft' : HasFourTuple c'.state := by rcases k.state with h | h | h <;> rw [h] <;> trivial
  have hsynx : x.seg.header.flags.syn = false := by rw [hxseg]; exact hsyn
  set ws : List (Entry Msg) := optCwnd (decide (eceCut c sg)) x.t with hws
  have hwsR : ∀ e ∈ ws, ReactEntry e := by
    intro e he
    by_cases hc : eceCut c sg
    · rw [hws, decide_eq_true hc, TcpLayerTopDataProcBurst.optCwnd_true,
        List.mem_singleton] at he
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x.t, he⟩)))
    · rw [hws, decide_eq_false hc, TcpLayerTopDataProcBurst.optCwnd_false] at he
      cases he
  have hwsT : ∀ e ∈ ws, e.isRtt = false := by
    intro e he
    by_cases hc : eceCut c sg
    · rw [hws, decide_eq_true hc, TcpLayerTopDataProcBurst.optCwnd_true,
        List.mem_singleton] at he
      rw [he]; rfl
    · rw [hws, decide_eq_false hc, TcpLayerTopDataProcBurst.optCwnd_false] at he
      cases he
  have hes : ∀ e ∈ (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++ ws : List (Entry Msg)),
      ReactEntry e := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (headEs_advQuiet x.t optRtt optUrg cv e he).react
    · exact hwsR e he
  -- `rto_sync`: the log is the RTT sample, then the rest
  have hsplit : (headEs x.t optRtt optUrg ++ [Entry.congestion x.t cv] ++ ws : List (Entry Msg)) =
      optEntry optRtt (Entry.rtt x.t) ++
        (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ [Entry.congestion x.t cv] ++
          ws) := by
    simp [headEs, List.append_assoc]
  have hes2 : ∀ e ∈ (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.congestion x.t cv] ++ ws : List (Entry Msg)), ReactEntry e := by
    intro e he
    exact hes e (by rw [hsplit]; exact List.mem_append_right _ he)
  have hes2_rtt : ∀ e ∈ (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++
      [Entry.congestion x.t cv] ++ ws : List (Entry Msg)), e.isRtt = false := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · rcases List.mem_append.mp he with he | he
      · cases optUrg with
        | none => simp [optEntry] at he
        | some n => simp only [optEntry, List.mem_singleton] at he; rw [he]; rfl
      · rw [List.mem_singleton] at he; rw [he]; rfl
    · exact hwsT e he
  have hsnd' := synRecv_go_snd_sync (l' := l') (nm' := nm') (m := m)
    (es := optEntry optRtt (Entry.rtt x.t) ++
      (optEntry optUrg (fun n => Entry.report x.t (.urgent n)) ++ [Entry.congestion x.t cv] ++ ws))
    state wf hm hui hshift hlo hwnd hruns hroom hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept
    hbytes hgo hrun hxseg hact (by rw [← hsplit]; exact hes)
  obtain ⟨hrto, -⟩ := TcpLayerTopHandshakeSynRecvGoRtt.synRecv_go_rto_sync (l' := l') (nm' := nm')
    (m := m) (t := x.t) (optRtt := optRtt) state wf hm hph hui hlo hwnd hruns hroom hnot hseg hrst
    hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun hsynx hes2 hes2_rtt w_rtt_native rttConfig
    contained hsnd'
  rw [← hsplit] at hrto
  -- `cong_sync`
  have nat := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_native state wf hlo hwnd hruns
    hroom hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun fresh.not_fast
    fresh.prev_loss_zero hui hmax1
  have hiss_max : c.send.iss.val < c.send.max.val := by
    have := k.una_gt; have := k.una_le; have := congrArg UScalar.val k.max
    have := congrArg UScalar.val hui
    omega
  have hnest : established inc.agreed inc.proto = false := by
    have hsa := (hm.snd_sync hft hiss_max).2.2.2.1
    unfold established
    rw [hsa, hui]
    simp
  have noLoss := TcpLayerTopDataGeneralGoReactInputs.noLoss_before_establishment
    htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 hnest hm.no_pending_obl
  have hw_lt : sg.window.val < 65536 := by have := sg.window.hBounds; simpa using this
  have hxwin : x.seg.header.window.toNat = sg.window.val := by
    rw [hxseg, hseg.window]
    simp only [UInt16.toNat_ofNat']
    have h2 : (2 : Nat) ^ 16 = 65536 := by decide
    rw [h2]
    exact Nat.mod_eq_of_lt hw_lt
  have hcong := TcpLayerTopHandshakeSynRecvGoCong.synRecv_go_cong_sync (l' := l') (nm' := nm')
    (m := m) (t := x.t) (optRtt := optRtt) (optUrg := optUrg) (b := decide (eceCut c sg)) hm hrec
    hst fresh noLoss hui hmax1
    hact (by rw [hxseg]; exact hack) hnew huna' k.una_gt k.una_le k.max k.agreed k.ends nat
    k.has_rx_ack_window (by rw [k.last_rx_ack_window, hxwin])
  -- `ecn_sync`: a cut answers an ECN-Echo on a connection that may mark (our SYN,ACK has gone)
  have hmay : eceCut c sg → ecnMayMark inc.proto = true := by
    intro hc
    have hon : c.agreed.ecn = .On := by
      have hb := hc.1
      unfold eceBlock at hb
      cases he : c.agreed.ecn with
      | On => rfl
      | Off => simp [ecnOn, he] at hb
    exact reads.ecn_may_mark hft (by rw [hst]; intro h; cases h) (fun _ => hiss_max) hon
  have hecn := synRecv_go_ecn_sync (l' := l') (nm' := nm') (m := m) (t := x.t)
    (optRtt := optRtt) (optUrg := optUrg) (cv := cv) htr state wf hm env hmax1 hlo hwnd hruns
    hroom hnot hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun hxseg hact hxt hcex
    huna' hoff hmay
    (by
      have h0 := hrto
      dsimp only [Fld.holds] at h0
      have h := (h0 hft').1
      rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at h
      exact h)
  exact
    { owed_sync := synRecv_go_owed_sync state wf hm reads hph hui hshift hlo hwnd hruns hroom hnot
        hseg hrst hsyn hack hfin hverd hrfin hnoKept hbytes hgo hrun hxseg hact hacc hnxt hes hkeep
      rto_sync := hrto
      cong_sync := hcong
      ecn_sync := hecn }

#print axioms synRecv_go_open_fields

end Fields

/-- **M9, the kept FIN**: a SYN-RECEIVED row keeps no FIN ahead of RCV.NXT
(`RowReads.syn_recv_fresh`, `SynRecvCong.early_far`: `early_fin` is FAR, past every
receive edge). -/
theorem synRecv_noKept {B E : Type} {c : conn.Conn B E} {inc : Inc Msg}
    (reads : TcpLayerTopRowReads.RowReads c inc) (hst : c.state = .SynReceived) :
    ¬ TcpLayerArrive.KeptFin c := by
  rintro ⟨-, hi⟩
  have hfar : seq.FAR.val = 18446744073709551615 := by
    simp only [seq.FAR, core.num.U64.MAX, UScalar.val]; decide
  have hb : c.incarnation.recv.edge.val < 18446744073709551616 := c.incarnation.recv.edge.hBounds
  have he : c.incarnation.recv_cold.early_fin = seq.FAR := (reads.syn_recv_fresh hst).early_far
  rw [he, hfar] at hi
  omega

#print axioms synRecv_noKept

end TcpLayerTopHandshakeSynRecvGoOpen
