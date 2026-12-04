import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import AddressOctets
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Reads
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Proc.Evs
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinWait1FinUnackedOfGo
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard

/-! # Send side and log clauses of the processed SYN-RECEIVED row (`TcpLayerTopHandshakeSynRecvGoFields`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The native run: `arrive_ack_with` on the SYN-RECEIVED row is `accept_ack` on
the row `synAckedRow` makes
(`TcpLayerTopHandshakeSynRecvOpen.arrive_ack_syn_received_stage`), and the
receive tail runs on its result
(`TcpLayerTopHandshakeSynRecvGoTail.open_tail_shape`).

* `synRecv_go_send`: the processed row `c'` has the ACK stage's send fields
  and state, the old row's generation, ISS and SND.MAX, and SND.UNA the
  advancing SEG.ACK, at most SND.MAX.
* `synRecv_go_gen_mono`: `ProcRowOk.gen_mono` of `c'`
  (`TcpLayerTopCloseArriveClosingGoFields.gen_mono_proc`).

`pending_report_pullable` and the SND.UNA < SND.MAX half of
`unacked_rto_armed` are state-free:
`TcpLayerTopCloseArriveClosingGoFields.pending_report_pullable_of_clear` and
`TcpLayerTopCloseArriveClosingGoFields.una_lt_max_of_earliest` (with
`synRecv_go_send`'s bounds).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralProcEvs
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoFields

/-- The receive tail preserves the ACK stage send record and row generation,
including when the segment carries a FIN. The final stage also raises
the send-ready flag for our FIN and owes an ACK outside the receive window. -/
theorem synRecv_go_send {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    -- the receive premises of the open tail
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
    (hack : seg.header.flags.ack = true)
    (hverd : TcpLayerTopHandshakeSynRecvGoTail.GoVerdict c seg)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c')) :
    ∃ ack : U64,
      c'.send = c2.send ∧ (seg.header.flags.fin = false → c'.state = c2.state) ∧
      (seg.header.flags.fin = false →
        c'.state = .Established ∨ c'.state = .FinWait1 ∨ c'.state = .FinWait2) ∧
      c'.generation = c.generation ∧
      c'.send.iss = c.send.iss ∧ c'.send.max = c.send.max ∧ c'.send.una = ack ∧
      c.send.una.val < ack.val ∧ ack.val ≤ c.send.max.val ∧
      ((c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2) ∧ ColdMaskSound c2) ∧
      (seg.header.flags.fin = false → c'.recv.fin = c.recv.fin) ∧
      (c2.state ≠ .FinWait2 →
        (c'.send.fin = .None ∨ c'.send.fin = .Queued) →
        (c'.state = c2.state ∧ c'.recv.fin = c.recv.fin) ∨
          (((c2.state = .Established ∧ c'.state = .CloseWait) ∨
            (c2.state = .FinWait1 ∧ c'.state = .Closing)) ∧ c'.recv.fin = true)) ∧
      (c'.send.fin ≠ .None → c'.owes = true) ∧
      (rxInWin c seg = false → c'.ack_owed = true ∧ c'.owes = true) ∧
      c'.send_buffer = c2.send_buffer := by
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
  -- The ACK check: an advancing ACK, through `synAckedRow`.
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
  rw [hacc] at hgo
  -- `accept_ack` on the opened row.
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply (span_of_room span).trans_lt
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
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have afterAck := core
  have hcms2 : ColdMaskSound c2 := by rw [sameNext]; exact core.1
  obtain ⟨-, -, -, -, -, -, -, -, -, hiss2, huna2, hmax2, -, -, hrecv2, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hgen2, -⟩ := core
  -- `c2` is `next'`: its state.
  have h2 : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, aa⟩ :=
      afterAck
    dsimp only at aa
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, -⟩ := aa.1 done
      rw [hs]
      rcases openedState with e | f
      · exact Or.inl e
      · exact Or.inr (Or.inl f)
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, -⟩ := (aa.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        rw [hs]; exact Or.inl established
      · obtain ⟨-, hs, -⟩ := (aa.2 done).1 waiting
        rw [hs]; exact Or.inr (Or.inr rfl)
  have k2 : c2.send.iss = c.send.iss ∧ c2.send.una = ack ∧ c2.send.max = c.send.max ∧
      c2.recv = c.recv ∧ c2.generation = c.generation := by
    rw [sameNext]
    refine ⟨hiss2, ?_, hmax2, hrecv2, hgen2⟩
    rw [huna2]
    simp only [show opened.send.una.val < ack.val from advancing, ↓reduceIte]
  -- The receive tail.
  obtain ⟨-, c3, c4, c5, c6, hc3, hc4a, hc4b, hc5a, hc5b, h5state, h5recv, -, -, -, -,
    frame, -, -, h6state, h6fin, -, hfinal⟩ :=
    TcpLayerTopHandshakeSynRecvGoTail.open_tail_frame (bufLaw laws) (runsLaw laws)
      hlo recvLimit hwnd recvRing hruns hroom nxtEdge
      edge hnot hseg hrst hsyn hack hverd hrfin hnoKept hbytes
      (by rw [hacc]; exact hgo) hrun h2 k2.2.2.2.1 (fun _ => hcms2)
  have hc' : c' = { c6 with incarnation.ack_owed := c'.incarnation.ack_owed, owes := c'.owes } := by
    rcases hfinal with ⟨_, ⟨_, _, received⟩⟩ | ⟨_, outside⟩
    · rw [received]
    · rw [outside]
  obtain ⟨hc5s, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (by rw [k2.2.2.2.1]; exact recvLimit) hc3 hc4a hc4b hc5a hc5b
  have k' : c'.send = c2.send ∧ c'.generation = c2.generation ∧
      c'.send_buffer = c2.send_buffer := by
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at frame
    rw [hc', frame, hc5s]; exact ⟨rfl, rfl, rfl⟩
  have afterOwes := congrArg (fun row : conn.Conn B E => row.state) hc'
  change c'.state = c6.state at afterOwes
  have hstate (hfin : seg.header.flags.fin = false) : c'.state = c2.state :=
    afterOwes.trans ((h6state hfin).1.trans h5state)
  have recvFin := congrArg (fun row : conn.Conn B E => row.recv.fin) hc'
  change c'.recv.fin = c6.recv.fin at recvFin
  have recvBefore := congrArg (fun row : conn.Receiving => row.fin) h5recv
  refine ⟨ack, k'.1, hstate, (fun hfin => by rw [hstate hfin]; exact h2),
    k'.2.1.trans k2.2.2.2.2,
    by rw [k'.1]; exact k2.1, by rw [k'.1]; exact k2.2.2.1, by rw [k'.1]; exact k2.2.1,
    advancing, hin2, ⟨h2, hcms2⟩, (fun hfin => recvFin.trans ((h6state hfin).2.trans recvBefore)),
    ?_, ?_, ?_, k'.2.2⟩
  · intro notWait2 unsent
    have beforeFin : c5.state = .Established ∨ c5.state = .FinWait1 := by
      rw [h5state]
      rcases h2 with est | wait1 | wait2
      · exact Or.inl est
      · exact Or.inr wait1
      · exact absurd wait2 notWait2
    have send := congrArg (fun row : conn.Conn B E => row.send) hc'
    change c'.send = c6.send at send
    rw [afterOwes, recvFin, ← h5state, ← h5recv]
    exact h6fin beforeFin (by rw [← send]; exact unsent)
  · intro fin
    have fin6 : c6.send.fin ≠ .None := by rw [hc'] at fin; exact fin
    rcases hfinal with ⟨-, u, -, ready⟩ | ⟨-, outside⟩
    · rw [ready]
      show (c6.owes || TcpLayerTopDataGeneralGo.tailOwes c6 u) = true
      unfold TcpLayerTopDataGeneralGo.tailOwes
      cases hf : c6.send.fin
      · exact absurd hf fin6
      · simp
      · simp
    · subst outside
      rfl
  · intro outside
    rcases hfinal with ⟨inside, -⟩ | ⟨-, ready⟩
    · rw [outside] at inside
      cases inside
    · rw [ready]
      exact ⟨rfl, rfl⟩

#print axioms synRecv_go_send

/-- **`ProcRowOk.gen_mono` of the processed SYN-RECEIVED row**: the row keeps
its generation (`synRecv_go_send`), and the call log grows by the arrival's
host event and its reaction's, all of the old row's record. -/
theorem synRecv_go_gen_mono {Bf Rn : Type} {l rest : List (CallsEv Msg)} {at_ : Usize}
    {c c' : conn.Conn Bf Rn} {p : Lookup.Pair Address} {x : Rx} {m : RecvMore}
    {es : List (Entry Msg)}
    (hold : ∀ g, tcpNameId { row := at_, generation := g } ∈ names (toHostLog l) →
      g.val ≤ c.generation.val)
    (hgen : c'.generation = c.generation)
    (hrest : toHostLog rest =
      es.map fun e => HostEv.conn (slotRecordId at_ c) (TcpLayerTopDataGeneralGoReads.reactTag e)) :
    ∀ g, tcpNameId { row := at_, generation := g } ∈
        names (toHostLog (l ++ procEv (slotRecordId at_ c) p x m :: rest)) →
      g.val ≤ c'.generation.val :=
  TcpLayerTopCloseArriveClosingGoFields.gen_mono_proc hold hgen hrest

#print axioms synRecv_go_gen_mono

end TcpLayerTopHandshakeSynRecvGoFields
