import TcpLayerTopCloseArriveClosingGoTail
import TcpLayerTopHandshakeSynRecvProcGo

/-! # The receive tail of a SYN-RECEIVED arrival past the ACK check (`TcpLayerTopHandshakeSynRecvGoTail`)

RFC 9293 section 3.10.7.4, fifth check, SYN-RECEIVED STATE: "If SND.UNA <
SEG.ACK =< SND.NXT, then enter ESTABLISHED state and continue processing".
The native ACK check (`arrive_ack_with`, `ack_of_syn`) moves the row to
ESTABLISHED, or to FIN-WAIT-1 when a CLOSE queued a FIN (section 3.10.4), and
runs `accept_ack` there; the rest of `arrive_open_general_with` (the sixth to
eighth checks) then runs on that row as on ESTABLISHED: the text is taken
(seventh check, ESTABLISHED, FIN-WAIT-1 and FIN-WAIT-2 STATES: "Once in the
ESTABLISHED state, it is possible to deliver segment data to user RECEIVE
buffers").

* `open_tail_shape`: the receive tail after an ACK check that answered `Go`
  with a row `c2` in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 whose receiving
  side is the old row's, for an acceptable segment without <RST>, <SYN> or
  <FIN> on a receive side open and without a held FIN: the pre-text steps
  (`TcpLayerTopCloseArriveClosingGoTail.pre_text_shape` reads them), the
  text stage with its post-condition (`TcpLayerTopDataProcText.ArriveTextOpenPost`),
  and the final `owes`. It does not read the old row's state, so it serves
  SYN-RECEIVED, where `TcpLayerTopDataGeneralGoAdvTail.go_tail_keep`
  (ESTABLISHED) does not apply.
* `synRecv_ack_row`: on a SYN-RECEIVED row, `accept_ack` on the row
  `synAckedRow` makes keeps the receiving side and leaves ESTABLISHED,
  FIN-WAIT-1 or FIN-WAIT-2: the two facts about `c2` that `open_tail_shape`
  takes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralGo (tailOwes aogw_go_tail)
open TcpLayerTopDataGeneralOpenBranch (pawsRejects missingStamp ChecksPass)
open TcpLayerTopDataProcText (ArriveTextOpenPost arrive_text_nofin_open_bytes_spec)
open TcpLayerSackInv (boardOf RunsInv)
open TcpLayerTopDataRunsMem (inBoard)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoTail

section Tail

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- **The receive tail after an ACK check that opened the row** (RFC 9293
section 3.10.7.4, sixth to eighth checks). The old row `c` has its receive
bounds, ring, runs and room; its receive side is open, holds no FIN, and its
early runs do not start at RCV.NXT. A segment without <RST>, <SYN> or <FIN>,
with <ACK>, that the receive test accepts, whose ACK check answered `Go` with
a row `c2` in ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2 with `c`'s receiving
side: no reply, and the run's steps from `c2`: `heard` (`c3`), the Timestamps
step (`c4`), the ECN steps (`c5`), the text stage (`c6`, with
`ArriveTextOpenPost`), and the final row `c'`, `c6` with `owes` raised by
`tailOwes`. -/
theorem open_tail_shape (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 c' : conn.Conn B E}
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hnot : ¬ inBoard (boardOf (lwE.view c.early.rows) c.early.len) c.recv.next.val)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {s : Segment} {reply : arrive.Reply} (hseg : SegRel sg s)
    (hrst : s.header.flags.rst = false) (hsyn : s.header.flags.syn = false)
    (hack : s.header.flags.ack = true) (hfin : s.header.flags.fin = false)
    (hverd : rxVerd c s = .accept)
    (hrfin : c.recv.fin = false) (hnoKept : ¬ TcpLayerArrive.KeptFin c)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (h2st : c2.state = .Established ∨ c2.state = .FinWait1 ∨ c2.state = .FinWait2)
    (h2recv : c2.recv = c.recv) :
    reply = .None ∧
    ∃ (c3 c4 c5 c6 : conn.Conn B E) (u : U64),
      alive.Conn.heard iR iM eR eM c2 c2.now = ok c3 ∧
      (c3.agreed.stamps = .On → arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) ∧
      (c3.agreed.stamps = .Off → c4 = c3) ∧
      (ce = true → c4.agreed.ecn = .On →
        conn.Conn.refresh_cold_mask iR iM eR eM
          { c4 with incarnation.ecn := { TcpLayerTopDataGeneralGo.tailEcn c4 sg with ece_owed := true } } =
            ok c5) ∧
      ((ce = true → c4.agreed.ecn = .Off) →
        c5 = { c4 with incarnation.ecn := TcpLayerTopDataGeneralGo.tailEcn c4 sg }) ∧
      c5.state = c2.state ∧ c5.recv = c.recv ∧ c5.recv_buffer = c.recv_buffer ∧
      c5.early = c.early ∧ c5.recv_cold.early_fin = c.recv_cold.early_fin ∧
      arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6 ∧
      ArriveTextOpenPost lwB lwE c5 c6 sg bytes ∧
      conn.Conn.unsent iR iM eR eM c6 = ok u ∧
      c' = { c6 with owes := c6.owes || tailOwes c6 u } := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    rw [show seq.LIMIT.val = 2 ^ 62 by unfold seq.LIMIT; decide] at hlim
    exact hlim
  have hfl : s.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  have hmiss : rxMissing c s = false := by
    cases h0 : rxMissing c s
    · rfl
    · simp [rxVerd, h0] at hverd
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · simp [rxVerd, hmiss, h0] at hverd
  have hin : rxInWin c s = true := by
    cases h0 : rxInWin c s
    · simp [rxVerd, hmiss, hrej, h0] at hverd
    · rfl
  have hm' : missingStamp c sg = false := by rw [missingStamp_eq c hseg hrst]; exact hmiss
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  have hacc_true : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = true := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    rw [acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc]
    exact hin
  have hpass : ChecksPass iR iM eR eM c sg :=
    ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl (hacc_true L W isAcc hL hW hacc)⟩
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail⟩ :=
    aogw_go_tail iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hm' hpass hsyn'
      hack' hgo
  have hA : isAcc = true := hacc_true L W isAcc hL hW hacc
  -- The receive storage the ACK check keeps.
  have storage := TcpLayerArrive.arrive_ack_with_go_receive_storage iR iM eR eM c c2 sg sack sack_len hgo
  have finKept := TcpLayerArrive.arrive_ack_with_go_early_fin iR iM eR eM c c2 sg sack sack_len hgo
  -- The pre-text steps.
  obtain ⟨hc5s, hcold5, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTail.pre_text_shape (iR := iR) (iM := iM) (eR := eR) (eM := eM)
      (c2 := c2) hA (by rw [h2recv]; exact hlim) hc3 hc4a hc4b hc5a hc5b
  have h5st : c5.state = c2.state := by rw [hc5s]
  have h5recv : c5.recv = c.recv := by
    have e : c5.recv = c2.recv := by rw [hc5s]
    exact e.trans h2recv
  have h5buf : c5.recv_buffer = c.recv_buffer := by
    have e : c5.recv_buffer = c2.recv_buffer := by rw [hc5s]
    exact e.trans storage.1
  have h5early : c5.early = c.early := by
    have e : c5.early = c2.early := by rw [hc5s]
    exact e.trans storage.2
  have h5fin : c5.recv_cold.early_fin = c.recv_cold.early_fin := by
    have e : c5.recv_cold.early_fin = c2.recv_cold.early_fin := by rw [hcold5]
    exact e.trans finKept
  -- The text stage.
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 : (sg.flags &&& arrive.FIN) = 0#u8 :=
    TcpLayerTopDataGeneralGoTextSpec.and_zero_of_flag (TcpLayerArrive.has_fin sg.flags)
      (by rw [← hfl]; exact hfin)
  have keptIff : TcpLayerArrive.KeptFin c5 ↔ TcpLayerArrive.KeptFin c := by
    change (c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val) ↔
      (c.recv.next.val ≤ c.recv_cold.early_fin.val ∧ c.recv_cold.early_fin.val < c.recv.edge.val)
    rw [h5recv, h5fin]
  have hst5 : c5.state = .Established ∨ c5.state = .FinWait1 ∨ c5.state = .FinWait2 := by
    rw [h5st]; exact h2st
  obtain ⟨actual, run, post⟩ := arrive_text_nofin_open_bytes_spec lwB lwE c5 sg bytes
    hst5 (by rw [h5recv]; exact hrfin) hsyn0 hfin0
    (by rw [h5buf]; exact hwf) (by rw [h5early, h5recv]; exact hruns)
    (by rw [h5buf, h5recv]; exact hroom)
    (by rw [h5recv]; exact hle) (by rw [h5recv]; exact hedge)
    (by rw [h5early, h5recv]; exact hnot) hbytes (fun h => hnoKept (keptIff.mp h))
  rw [hc6] at run
  obtain rfl := TcpLayerArrive.ok_inj run
  have hst6 : c6.state = c5.state := by
    have post' := post
    dsimp only [ArriveTextOpenPost] at post'
    obtain ⟨shape, -⟩ := post'
    rw [shape]
  have hnc6 : c6.state ≠ .Closed := by
    rw [hst6, h5st]; rcases h2st with h | h | h <;> rw [h] <;> intro h' <;> cases h'
  obtain ⟨hreply, -, hfinal⟩ := htail hA
  obtain ⟨u, hu, hc'⟩ := hfinal hnc6
  exact ⟨hreply, c3, c4, c5, c6, u, hc3, hc4a hA, fun hs => hc4b (fun _ => hs), hc5a hA, hc5b,
    h5st, h5recv, h5buf, h5early, h5fin, hc6, post, hu, hc'⟩

#print axioms open_tail_shape

end Tail

/-! ## The ACK check of a SYN-RECEIVED row -/

section SynRecv

open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)

/-- On a SYN-RECEIVED row (`SlotWf`), an ACK with SND.UNA < SEG.ACK =< SND.NXT
(RFC 9293 section 3.10.7.4, SYN-RECEIVED STATE): `accept_ack` on the row
`synAckedRow` makes (ESTABLISHED, or FIN-WAIT-1 after a CLOSE) keeps the
receiving side and leaves ESTABLISHED, FIN-WAIT-1 or FIN-WAIT-2. -/
theorem synRecv_ack_row {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {nm : Nat} {l : List (CallsEv Msg)}
    {last : Option (TcpProtoSpec.HostForm.Inc Msg)}
    (c : conn.Conn B E) (state : c.incarnation.state = .SynReceived)
    (wf : TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf laws config last l nm c)
    (seg : arrive.Seg) (sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize) (sackLen : U8)
    (w mw wl1 ack : U64) (cm : U8)
    (advancing : c.send.una.val < ack.val) (ackMax : ack.val ≤ c.send.max.val)
    (mask : ColdMaskSound (synAckedRow c w mw wl1 ack cm))
    {step : arrive.Step} {next : conn.Conn B E}
    (run : arrive.Conn.accept_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst
      (synAckedRow c w mw wl1 ack cm) seg sack sackLen ack = ok (step, next)) :
    next.recv = c.recv ∧
      (next.state = .Established ∨ next.state = .FinWait1 ∨ next.state = .FinWait2) := by
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  unfold TcpLayerTopHandshakeSynRecvEndNextDefs.SlotWf at wf
  obtain ⟨_, sendRing, _, _, _, _, board, _, _, _, _, _, _, _, _, hConnected⟩ := wf
  obtain ⟨issCycle, issUna, unaNxt, nxtMax, maxLimit, span, _, _, shift, _, _, _,
    nxtEdge, _, _, edgeLimit, rttConfig, rtt, _, _, _, _, _, _, _, congestion, _⟩ :=
    hConnected connected
  have edge : c.recv.edge.val < seq.LIMIT.val := by omega
  have recvLimit := nxtEdge.trans_lt edge
  have unaLimit := unaNxt.trans_lt (nxtMax.trans_lt maxLimit)
  let opened := synAckedRow c w mw wl1 ack cm
  have openedState := TcpLayerTopHandshakeSynRecvClassifyAck.synAckedRow_state c w mw wl1 ack cm
  have flight : opened.send.max.val - opened.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    change c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits
    apply span.trans_lt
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
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (run.symm.trans run'))
  rw [sameNext]
  have hrecv : next'.recv = opened.recv := core.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, afterAck⟩ := core
  dsimp only at afterAck
  refine ⟨hrecv, ?_⟩
  cases done : (match opened.send.fin with
      | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
      | _ => false) with
  | false =>
    rw [(afterAck.1 done).2.1]
    rcases openedState with e | f
    · exact Or.inl e
    · exact Or.inr (Or.inl f)
  | true =>
    rcases openedState with established | waiting
    · rw [((afterAck.2 done).2.2.2 (by rw [established]; nofun) (by rw [established]; nofun)
        (by rw [established]; nofun)).2.1]
      exact Or.inl established
    · exact Or.inr (Or.inr ((afterAck.2 done).1 waiting).2.1)

#print axioms synRecv_ack_row

end SynRecv

end TcpLayerTopHandshakeSynRecvGoTail
