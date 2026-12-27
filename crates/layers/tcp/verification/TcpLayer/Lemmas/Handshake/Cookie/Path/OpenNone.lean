import TcpLayer.Lemmas.Handshake.Cookie.Path.AckGo
import TcpLayer.Lemmas.Handshake.Cookie.Path.ShutText
import TcpLayer.Lemmas.Handshake.SynRecv.Open
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Row.SynRecvGoTailOut
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Match.SynRecvGoProcRowOk.AckSend
import TcpLayer.Effect.Output.StartWait
import TcpLayer.Lemmas.Close.Arrive.Walk
import TcpLayer.Lemmas.Data.Arrive.Text.ArriveTextReturnsWithHeldFin
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Effect.Conn.SendColdEmpty

/-!
# The seated row takes the confirmation: no reply, ESTABLISHED

The row a cookie confirmation seats (`TcpLayerCookieSeated.seated_row`) takes
the confirmation in the same call as SYN-RECEIVED takes an ACK (RFC 9293
§3.10.7.4). The ACK check enters ESTABLISHED (`seated_ack_go`); the window is
shut (the cookie <SYN,ACK> offered window 0), so the text stage takes no text
and no FIN ("special allowance should be made to accept valid ACKs"), and
the arrival answers no reply.

* `seated_crossing`: the seated row awaits no crossing <SYN,ACK>, so its
  `arrive_open_with` is `arrive_open_general_with`.
* `seated_open`: the arrival answers `.None` and leaves the row ESTABLISHED.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

set_option autoImplicit false

namespace TcpLayerCookieSeatedAck

variable {M Bf Rn Rw Ow : Type}

/-- The seated row awaits no crossing <SYN,ACK>: `accept_syn` starts it with
the empty cold send state, and the seat keeps it. -/
theorem seated_crossing {mem : memory.Memory M Bf Rn Rw Ow} (laws : TcpStorageLaws mem)
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow) :
    (TcpEffect.cookieSynAckSent seatedRow sent now).incarnation.send_cold.crossing = .Settled := by
  obtain ⟨a1, ⟨run1, -⟩, -, cold, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu
  obtain rfl := Library.ok_inj (run1.symm.trans acceptSyn)
  have empty : a1.incarnation.send_cold.crossing = .Settled := by
    have h := congrArg conn.SendCold.crossing cold
    rw [conn.SendCold.EMPTY_eq] at h
    exact h
  cases (TcpEffect.seat_iss_effect mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst _ _ _).mp seatIss with
  | quiet _ _ => exact empty
  | urgent _ _ _ => exact empty

/-- **The seated row takes the confirmation.** For the row `c` that
`open_cookie_listener` seats for the confirmation `sg` (mtu 0), well formed
in its slot (`hc` names it), the arrival of `sg` is `arrive_open_general_with` with the
decoded SACK blocks and CE bit `arrive_open_with` reads; it answers no
reply and leaves the row ESTABLISHED, with nothing to send that waits. -/
theorem seated_open
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config}
    {listener accepted seatedRow : conn.Conn Bf Rn} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {peerIsn : U32} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (TcpEffect.rebuiltSynSeg sg peerIsn) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (TcpEffect.cookieAnnounced accepted (TcpEffect.cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent)
    (acked : peerIsn = core.num.U32.wrapping_sub sg.seq 1#u32)
    {c : conn.Conn Bf Rn} (hc : c = TcpEffect.cookieSynAckSent seatedRow sent now)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (bits : TcpEffect.confirmBits sg.flags = arrive.ACK)
    {seg : Segment} (hseg : SegRel sg seg)
    (decoded : fictionet_proto_tcp.segment.Decoded) (bytes : Slice U8)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (ce twOffers : Bool) :
    ∃ (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8) (ce' : Bool)
      (c' : conn.Conn Bf Rn),
      arrive.Conn.arrive_open_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c decoded sg bytes ce twOffers =
        arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' ∧
      (ce' = true → ce = true) ∧ (c.incarnation.agreed.ecn = .On → ce' = ce) ∧
      arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sackLen ce' = ok (.None, c') ∧
      c'.incarnation.state = .Established ∧ TcpEffect.waitedRow c' = c' := by
  have goes := seated_ack_go listening acceptSyn seatIss synAckEnd acked hc wf bits hseg
  have cross := seated_crossing (sent := sent) laws acceptSyn seatIss
  obtain ⟨st0, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, fin0, -, hirs0, hrnxt0,
      hedge0, rfin0, -, -, -, -, text0, -, early0, -⟩ :=
    TcpLayerCookieSeated.seated_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (bufLaw laws) listening acceptSyn seatIss synAckEnd
  have st : c.incarnation.state = .SynReceived := by rw [hc]; exact st0
  have sfin : c.send.fin = .None := by rw [hc]; exact fin0
  have rfin : c.recv.fin = false := by rw [hc]; exact rfin0
  have hedge : c.recv.edge = c.recv.next := by rw [hc]; exact hedge0
  have hlo : 4294967296 ≤ c.recv.next.val := by
    have e1 : c.recv.next.val = c.recv.irs.val + 1 := by rw [hc]; exact hrnxt0
    have e2 : c.recv.irs.val = seq.CYCLE.val + peerIsn.val := by
      rw [hc]; exact hirs0
    have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
    rw [e1, e2, hcyc]; omega
  have early : c.early.len = 0#usize := by rw [hc]; exact early0
  have text : c.send_buffer.len = 0#usize := by rw [hc]; exact text0
  replace cross : c.incarnation.send_cold.crossing = .Settled := by rw [hc]; exact cross
  clear st0 fin0 rfin0 hedge0 hirs0 hrnxt0 early0 text0 acceptSyn seatIss synAckEnd hc
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from st]; trivial
  have cw := wf.connected connected
  have edgeLim : c.recv.edge.val < seq.LIMIT.val :=
    Nat.lt_of_lt_of_le cw.edge_lt_limit (Nat.sub_le _ _)
  have issLim : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt cw.iss_le_una (Nat.lt_of_le_of_lt cw.una_le_next
      (Nat.lt_of_le_of_lt cw.next_le_max cw.max_lt_limit))
  have nxtLim : c.recv.next.val < seq.LIMIT.val := by rw [← hedge]; exact edgeLim
  have wnd0 : c.recv.edge.val - c.recv.next.val = 0 := by rw [hedge]; simp
  have hruns := wf.early_runs
  have hroom := cw.window_storage
  have hnot : ¬ TcpLayerTopDataRunsMem.inBoard
      (TcpLayerSackInv.boardOf ((runsLaw laws).view c.early.rows) c.early.len) c.recv.next.val := by
    rw [early, TcpLayerTopDataRunsMem.boardOf_zero]
    rintro ⟨_, hr, _⟩; cases hr
  have hnoKept : ¬ TcpLayerArrive.KeptFin c := by
    rintro ⟨lo, hi⟩
    have e : c.incarnation.recv.edge = c.incarnation.recv.next := hedge
    rw [e] at hi; omega
  obtain ⟨sack, sackLen, ce', select, ceIn, ceOn⟩ :=
    TcpLayerTopHandshakeSynRecvOpen.arrive_open_with_synReceived_spec
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c decoded sg bytes ce twOffers st (by rw [cross]; nofun)
  obtain ⟨-, goVerdict, ⟨sRst, sSyn, sAck⟩, _, _, _, _, _, c2, -, -, -, -, -, -, -, -, -, -,
      hgo, -⟩ := goes sack sackLen
  obtain ⟨c2st, -, -, -, -, -, -, -, -, -, -, -, -, c2recv, c2cms⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_ack_row st wf hgo
  obtain ⟨c2buf, c2early⟩ := TcpLayerArrive.arrive_ack_with_go_receive_storage
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst c c2 sg
    sack sackLen hgo
  have textLe : sg.text.val ≤ 65535 := hseg.text_le
  obtain ⟨reply, c', hrun⟩ :=
    TcpLayerTopCloseArriveWalk.arrive_open_general_with_total_of_branches
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      c sg bytes sack sackLen ce' hlo nxtLim (by rw [wnd0]; omega) textLe issLim
      (TcpLayerTopHandshakeSynRecvOpen.arrive_reset_syn_received_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg.seq st (by rw [← hlim]; exact nxtLim))
      (TcpLayerTopHandshakeSynRecvOpen.arrive_open_syn_received_total
        mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
        c sg st (by rw [← hlim]; exact issLim))
      ⟨.Go, c2, hgo, fun _ => ⟨by
          have e : c2.incarnation.recv = c.incarnation.recv := c2recv
          rw [e]; exact nxtLim, c2cms,
        fun row sameState sameRecv sameBuf sameEarly _ _ => by
          have recv : row.incarnation.recv = c.incarnation.recv := sameRecv.trans c2recv
          have buffer : row.recv_buffer = c.recv_buffer := sameBuf.trans c2buf
          have held : row.early = c.early := sameEarly.trans c2early
          apply TcpLayerTopDataArriveText.arrive_text_returns_with_held_fin (bufLaw laws) (runsLaw laws)
            row sg bytes
          · show row.incarnation.state ≠ .SynReceived
            rw [sameState]
            rcases c2st with h | h | h <;> rw [show c2.incarnation.state = _ from h] <;> nofun
          · show row.incarnation.recv.edge.val < seq.LIMIT.val
            rw [recv]; exact edgeLim
          · rw [buffer]; exact wf.recv_ring
          · have rn : row.incarnation.recv.next = c.incarnation.recv.next := by rw [recv]
            rw [rn, buffer, held]
            exact TcpLayerSackInv.runsInv_mono hruns (le_refl _) (Nat.min_le_right _ _)
          · show row.incarnation.recv.next.val ≤ row.incarnation.recv.edge.val
            rw [recv]; exact cw.next_le_edge
          · exact hbytes
          · omega⟩⟩
  obtain ⟨hreply, _, _, _, c5, c6, -, -, -, -, -, -, -, c5recv, -, -, -, -, -, -, taken, -, final⟩ :=
    TcpLayerTopHandshakeSynRecvGoRow.synRecv_go_tail_out st wf hlo (by rw [wnd0]; omega) hruns hroom hnot hseg
      sRst (TcpLayerOldSyn.past_of_no_syn sSyn) sAck (fun _ => Or.inl sfin) goVerdict rfin hnoKept hbytes hgo hrun
  have c5recvI : c5.incarnation.recv = c.incarnation.recv := c5recv
  have keep := TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_keep st wf hlo (by rw [wnd0]; omega) hruns hroom
    hnot hseg sRst (TcpLayerOldSyn.past_of_no_syn sSyn) sAck (fun _ => Or.inl sfin) goVerdict rfin hnoKept hbytes hgo hrun
  obtain ⟨c6fin, -⟩ := arrive_text_shut mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst
    (by rw [c5recvI]; exact hedge) (by rw [c5recvI]; exact rfin) (by rw [c5recvI]; exact nxtLim) taken
  have c'fin : c'.incarnation.recv.fin = false := by
    rw [TcpLayerTopHandshakeSynRecvGoTail.final_row final]; exact c6fin
  have established : c'.incarnation.state = .Established := by
    by_contra notEst
    by_cases cw' : c'.state = .CloseWait
    · have := keep.recv_fin.mpr (Or.inl cw')
      rw [show c'.recv.fin = c'.incarnation.recv.fin from rfl, c'fin] at this
      cases this
    · exact keep.fin_of_close notEst cw' sfin
  -- Nothing is left to send.
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, sameText⟩ :=
    TcpLayerTopHandshakeSynRecvGoFields.synRecv_go_send st wf hlo (by rw [wnd0]; omega) hruns hroom hnot hseg
      sRst (TcpLayerOldSyn.past_of_no_syn sSyn) sAck goVerdict rfin hnoKept hbytes hgo hrun
  obtain ⟨_, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, len2, -⟩ :=
    TcpLayerTopHandshakeSynRecvGoMatch.synRecv_go_ack_send st wf hgo
  have empty : c'.send_buffer.len = 0#usize := UScalar.eq_of_val_eq (by
    rw [sameText, len2, text]
    exact Nat.zero_sub _)
  exact ⟨sack, sackLen, ce', c', select, ceIn, ceOn, by rw [hrun, hreply], established,
    TcpEffect.waitedRow_idle empty (TcpEffect.finUnsent_none c' (keep.fin.trans sfin))⟩

end TcpLayerCookieSeatedAck
