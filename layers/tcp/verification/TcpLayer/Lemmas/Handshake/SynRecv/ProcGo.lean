import TcpLayer.Lemmas.Handshake.SynRecv.Dispatch.Proc
import TcpLayer.Lemmas.Handshake.SynRecv.Arm.Other.Rx
import TcpLayer.Lemmas.Data.General.Go.Ack.Arm
import TcpLayer.Lemmas.Handshake.SynRecv.Total
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Listen.Slot
/-! # The process arm of the SYN-RECEIVED arrival, split at the ACK stage (`TcpLayerTopHandshakeSynRecvProcGo`)

`synRecvProcArm_of_go`: `SynRecvProcArm` from its `Go` half. The `Step`
that `accept_ack` answers on the row that entered ESTABLISHED (or
FIN-WAIT-1) (RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED: "If
SND.UNA < SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue
processing") is always `Go` (`accept_ack_synAcked_go`):

* `Go` (`SynRecvGoStep`): the row-level half only. The run answers no reply,
  the host writes the row back (`synRecv_take_none`), and the processed row
  meets `ProcOut` against the host the take leaves. The host step then is
  `TcpLayerTopDataGeneralGo.arrive_process_step_rel_of_out`, proved here.
* any other `Step` cannot occur: `accept_ack` answers `Drop` only for
  LAST-ACK's acknowledged FIN.

`SynRecvGoStep` carries the run as the classifier read it (`arrive_open_general_with`
with its own SACK blocks and CE bit), so a producer can follow the actual run.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopAssembly TcpLayerTopHandshakeArriveBase
open TcpLayerTopHandshakeSynRecvFront TcpLayerTopHandshakeSynRecvClassifyEnv
open TcpLayerTopDataGeneralRx TcpLayerTopHandshakeSynRecvClassifyRfc
open TcpLayerTopHandshakeSynRecvDispatchProc TcpLayerTopDataGeneralGo
open TcpLayerTopHandshakeSynRecvArmOtherRx

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvProcGo

/-- The `Go` half of `SynRecvProcArm`, row-level: with `accept_ack` answering
`Go` and the run answering no reply, the processed row meets `ProcOut` against
the host the take leaves (the row written back, its report flag noted). -/
def SynRecvGoStep : Prop :=
  ∀ {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {proto : U8} {dg : fictionet_interface_datagrams.Datagram (Slice U8)}
    {srcA dstA : fictionet_core.addresses.Address}
    {net : fictionet_proto_tcp.segment.Network} {bytes : Slice U8} {syns : Syns} {ce : Bool}
    {segIn : TcpProtoSpec.SegmentIn} {decoded : fictionet_proto_tcp.segment.Decoded}
    {seg : TcpProtoSpec.Segment} {at_ : Usize} {row : conn.Conn Bf Rn}
    {eff : U64} {s0 s2 : Tcp M Bf Rn Rw Ow} {back2 : Option (conn.Conn Bf Rn) → Rw}
    {sg : arrive.Seg} {ends : conn.Ends}
    {cs : Nat → List (Inc Msg)} {init : List (Inc Msg)} {inc : Inc Msg}
    {rs : ReceiveState} {reply : arrive.Reply} {c' : conn.Conn Bf Rn}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce' : Bool},
    SynRecvFront mem laws config key s l now srcA dstA net bytes syns ce segIn decoded seg at_ row
      eff s0 s2 back2 sg ends →
    TcpTopRel mem laws config key s l h →
    HostReads (tcpLocalConfigOf config.receive_bytes) key 0 tcpEndpointConfig (toHostLog l) cs →
    TcpLayerTopRowsInvPlus.RowsInvPlus mem laws config key s cs l →
    NotBeforeInv mem laws s cs l →
    DueInv mem laws s cs l →
    SlotSome mem s at_ row →
    row.state = .SynReceived →
    cs (slotRecordId at_ row) = init ++ [inc] →
    RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc →
    segIn.ip.localAddress = tcpToAddr dstA →
    segIn.facts.returnRoute = none →
    segIn.facts.ce = ce →
    tcpReading.below (downs h) (.record (.Upward (.Transport proto dg))) =
      .host (.segment (tcpToAddr srcA) (tcpToAddr dstA) segIn) →
    (∀ sp dp : UInt16,
      HostForm.network ⟨⟨tcpToAddr dstA, dp⟩, ⟨tcpToAddr srcA, sp⟩⟩ = some (netSwap (netOf net))) →
    (∀ (r : Arrived) (s' : Tcp M Bf Rn Rw Ow),
      (if ce then Tcp.take_with_ce mem s net bytes syns true now
       else Tcp.take mem s net bytes syns now) = ok (r, s') →
      (tcpTakes mem).arrive s now (.Upward (.Transport proto dg)) = ok (.Done, s')) →
    ∀ wr : Bool,
    (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) →
      Tcp.row_would_owe_reset mem s2 at_ sg = ok wr) →
    ¬ (s2.owed_len = Slice.len ((owedLaw laws).view s2.owed) ∧ wr = true) →
    SynRecvEnv (bufLaw laws) (runsLaw laws) { row with now := eff } inc.agreed inc.proto rs →
    (∀ y : Rx, y.arrival = (arrOf srcA dstA segIn seg).arrival → crossingSynAck inc.proto y = false) →
    arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } decoded sg bytes ends ce eff =
        ok (reply, c') →
    -- The run as the classifier read it: `arrive_open_general_with` with the decoded SACK
    -- blocks and the CE bit it honors (`arrive_open_with_synReceived_spec`).
    (ce' = true → ce = true) →
    (row.incarnation.agreed.ecn = .On → ce' = ce) →
    arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst { row with now := eff } sg bytes sack sack_len ce' =
        ok (reply, c') →
    -- `Outcome.process` on the row after its clock step.
    (rxVerd { row with now := eff } seg ≠ .rejectSendAck ∧
      rxVerd { row with now := eff } seg ≠ .dropMissingTs) →
    (seg.header.flags.rst = false ∧ seg.header.flags.ack = true) →
    (∀ ceHon q samp,
      ActionOk (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp)) →
    (∃ (ack w mw wl1 : U64) (cm : U8) (step : arrive.Step) (c2 : conn.Conn Bf Rn),
      seq.lift_seq row.send.una sg.ack = ok ack ∧
      row.send.una.val < ack.val ∧ ack.val ≤ row.send.max.val ∧
      row.send.una.val - row.send.max_window.val ≤ ack.val ∧
      w.val = sg.window.val * 2 ^ row.agreed.send_shift.val ∧
      mw.val = max row.send.max_window.val w.val ∧
      seq.lift_seq row.recv.next sg.seq = ok wl1 ∧
      (cm.val &&& conn.COLD_DEFERRED.val) = (row.cold_mask.val &&& conn.COLD_DEFERRED.val) ∧
      ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm) ∧
      arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst
        (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow { row with now := eff } w mw wl1 ack cm)
        sg sack sack_len ack = ok (step, c2) ∧
      step = .Go) →
    reply = .None →
    -- the segment as the row reads it
    TcpLayerTopDataGeneralRxBridge.SegRel sg seg →
    ∃ (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (rest : List (CallsEv Msg))
      (inc' : Inc Msg) (urg : Option Nat),
      ProcOut mem laws config key
        ({ ({ s2 with rows := back2 (some c') } : Tcp M Bf Rn Rw Ow) with
          reports_owed := c'.reports.pending || s2.reports_owed })
        cs l ((tcpHostForm config.receive_bytes key).clock l now) at_ row c' init inc
        (openRx { row with now := eff } eff.val segIn.bytes (arrOf srcA dstA segIn seg).arrival
          .process ceHon q samp) segIn.ip rest inc' urg

/-- On the row that entered ESTABLISHED (or FIN-WAIT-1) from SYN-RECEIVED,
`accept_ack` always answers `Go`: its only other answer, `Drop`, is LAST-ACK's
acknowledged FIN (`after_ack`). -/
theorem accept_ack_synAcked_go {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (w mw wl1 ack : U64) (cm : U8)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (mask : ColdMaskSound (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm))
    {step : arrive.Step} {next : conn.Conn B E}
    (run : arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm) seg sack sackLen ack =
        ok (step, next)) :
    step = .Go := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  let opened := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> decide
  have inRange : opened.send.una.val - opened.send.max_window.val ≤ ack.val ∧
      ack.val ≤ opened.send.max.val :=
    ⟨le_trans (Nat.sub_le _ _) (Nat.le_of_lt advancing), ackMax⟩
  obtain ⟨step', next', run', core, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.accept_ack_sync_retransmit_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      (bufLaw laws) (runsLaw laws) opened seg sack sackLen ack inRange
      (by rcases openedState with e | f
          · exact Or.inl e
          · exact Or.inr (Or.inl f))
      mask sendRing board issCycle (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨sameStep, -⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans run'))
  subst sameStep
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterAck⟩ := core
  dsimp only at afterAck
  cases done : (match opened.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) with
  | false => exact (afterAck.1 done).1
  | true =>
    rcases openedState with established | waiting
    · exact ((afterAck.2 done).2.2.2 (by rw [established]; nofun) (by rw [established]; nofun)
        (by rw [established]; nofun)).1
    · exact ((afterAck.2 done).1 waiting).1

/-- `SynRecvProcArm` from its `Go` half (see the module comment). -/
theorem synRecvProcArm_of_go (go : SynRecvGoStep) : SynRecvProcArm := by
  unfold SynRecvProcArm
  intro M Bf Rn Rw Ow mem laws config key s l h now proto dg srcA dstA net bytes syns ce segIn
    decoded seg at_ row eff s0 s2 back2 sg ends cs init inc rs reply c' sack sack_len ce'
    F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr
    wr hrw hnot env hnc hopen hce' hceOn hgen hverd hflags hact hstep hseg
  have hRows := hRowsPlus.rows
  obtain ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hng, hg⟩ := hstep
  by_cases hgoS : step = .Go
  · obtain rfl := hg hgoS
    obtain ⟨ceHon, q, samp, rest, inc', urg, hout⟩ := go F hRel hR hRowsPlus hNB hDue hslot hsr hcs_nm
      hm hloc_eq hret hce_eq hbelow_eq hnet_pair htake_arr wr hrw hnot env hnc hopen hce' hceOn hgen hverd
      hflags hact ⟨ack, w, mw, wl1, cm, step, c2, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hgoS⟩ rfl
      hseg
    have hft : HasFourTuple row.state := by rw [hsr]; trivial
    -- The take writes the processed row back.
    have harr := htake_arr _ _ (synRecv_take_none F hsr wr hrw hnot hopen hout.not_listen)
    obtain ⟨_, hb, _, _, _, _⟩ := synRecv_rx_facts (h := h) (proto := proto) (dg := dg) F hR hRows hft
      hm hloc_eq hret hbelow_eq hnet_pair .process ceHon q samp
    obtain ⟨hR1, hAt, hOT⟩ := arrive_process_step_rel_of_out (b := .Upward (.Transport proto dg))
      (hss := Or.inl (by rw [hsr]; intro h0; cases h0))
      hRel hR hRows hNB hDue hslot hft hcs_nm hm hb hout
      (by show s2.clock.val = max (callTime now) s.clock.val; rw [F.clock2]; exact F.eff_eq)
      F.owed F.owed_start F.owed_len F.key_eq F.turn
      (by
        show (c'.reports.pending || s2.reports_owed) =
          (s.reports_owed || row.reports.pending || c'.reports.pending)
        rw [F.reports_owed]
        cases hp : row.reports.pending with
        | false => cases c'.reports.pending <;> cases s.reports_owed <;> rfl
        | true =>
          cases hro : s.reports_owed with
          | true => cases c'.reports.pending <;> rfl
          | false =>
            have := hRel.host_queue.reports_owed_sound hro at_ row hslot
            rw [hp] at this; cases this)
      F.advice_owed F.deferred_mask F.deferred_at (F.back_count _) (F.back_other _) (F.back_at _)
    refine ⟨.Done, _, harr, trivial, Or.inl ⟨_, hR1, hAt, hOT, ?_, ?_⟩⟩
    · intro h0; cases h0
    · intro _ h0; cases h0
  · -- `accept_ack` on the row that left SYN-RECEIVED answers `Go`.
    have hn : row.now.val ≤ eff.val := by
      rw [F.eff_eq]; exact Nat.le_trans (hRel.clock_inv.row_now_le at_ row hslot) (Nat.le_max_right _ _)
    have timedSlot := TcpLayerTopHandshakeSynRecvEndNextListenSlot.slotWf_now_bump
      (TcpLayerTopHandshakeSynRecvEndNextDefs.slotWf_of_rowsInv hRows hslot) hn
    exact absurd (accept_ack_synAcked_go (mem := mem) { row with now := eff } hsr timedSlot sg sack
      sack_len w mw wl1 ack cm h2 h3 h9 h10) hgoS

#print axioms synRecvProcArm_of_go

end TcpLayerTopHandshakeSynRecvProcGo
