import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Retransmit
import TcpLayer.Lemmas.Data.General.Go.Reply
import TcpLayer.Lemmas.Handshake.SynRecv.Classify.Ack
import TcpLayer.Lemmas.Handshake.SynRecv.Go.OldSyn.Defs
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.Handshake.SynRecv.Open

/-! # What the ACK check of a SYN-RECEIVED row keeps for the reply

`synRecv_go_ack_kept` states `AckKept` of the row an accepted ACK leaves: its
receive side, its clock, the time of the last paced reply and the ACK owed. With
it the reply to a segment outside the window is read as on an open row
(`answered_outside`), and `final_row` is the row after the last arm of the
receive tail, whichever it was. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec
open TcpLayerTopInv TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge
open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)
open TcpLayerTopHandshakeSynRecvClassifyAck (synAckedRow)
open TcpLayerGoReply TcpLayerGoReplyOpen
open TcpProtoSpec.HostCalls (RowPlaces)

set_option autoImplicit false

namespace TcpLayerTopHandshakeSynRecvGoTail

theorem synRecv_go_ack_kept {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces}
    {c c2 : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2)) :
    AckKept c c2 := by
  have hst : c.state = .SynReceived := state
  have connected : HasFourTuple c.state := by rw [hst]; trivial
  have wf0 := wf
  have sendRing := wf0.send_wf (LetGo.not_of_state state)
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
  have go := hgo
  rw [hacc] at hgo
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
      mask sendRing (TcpLayerTopInv.FlightSlotWf.planning (row := opened) wf0.flight) board issCycle
      (issUna.trans_lt unaLimit) issUna (unaNxt.trans nxtMax)
      (Nat.le_of_lt maxLimit) unaLimit recvLimit shift congestion rttConfig rtt flight
  obtain ⟨-, sameNext⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (hgo.symm.trans run'))
  have afterAck := core.fin_transition
  dsimp only at afterAck
  have synced : ∀ {s : conn.State}, (s = .Established ∨ s = .FinWait1 ∨ s = .FinWait2) →
      TcpLayerTopCloseArrivePeerFinGoRow.Synced s = true := by
    rintro _ (rfl | rfl | rfl) <;> rfl
  have both : c2.ack_owed = opened.ack_owed ∧
      TcpLayerTopCloseArrivePeerFinGoRow.Synced c2.state = true := by
    rw [sameNext]
    cases done : (match opened.send.fin with
        | .Sent at' => decide ((if opened.send.una.val < ack.val then ack.val else opened.send.una.val) > at'.val)
        | _ => false) with
    | false =>
      obtain ⟨-, hs, owed, -⟩ := afterAck.1 done
      exact ⟨owed, synced (by rw [hs]; exact openedState.imp_right Or.inl)⟩
    | true =>
      rcases openedState with established | waiting
      · obtain ⟨-, hs, owed, -⟩ := (afterAck.2 done).2.2.2 (by rw [established]; nofun)
          (by rw [established]; nofun) (by rw [established]; nofun)
        exact ⟨owed, synced (by rw [hs]; exact Or.inl established)⟩
      · obtain ⟨-, hs, -, owed, -⟩ := (afterAck.2 done).1 waiting
        exact ⟨owed, synced (by rw [hs]; exact Or.inr (Or.inr rfl))⟩
  have ring := (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sack_len go).1
  have recv : c2.recv = c.recv := by rw [sameNext]; exact core.recv_kept
  exact
    { recv := recv
      bare := ⟨both.1, by rw [show c2.incarnation.recv = c.incarnation.recv from recv], ring, by rw [sameNext]; exact core.agreed_kept⟩
      recv_cold := by rw [sameNext]; exact core.recv_cold_kept
      clock := by rw [sameNext]; exact core.clock_kept
      synced := both.2 }

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The first checks let a segment with `GoVerdict` through, and the native window
test is `rxInWin`. -/
theorem go_passed {c : conn.Conn B E} {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (hsyn : rxInWin c s = false → s.header.flags.syn = false) (hverd : GoVerdict c s)
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824) :
    TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg ∧
      ∀ L W isAcc, arrive.segment_length sg = ok L →
        conn.Conn.receive_window iR iM eR eM c = ok W →
        arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = rxInWin c s := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hlim
    exact hlim
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases hverd with hv | ⟨hv, -⟩ <;> simp [rxVerd, h0] at hv
  have accepts : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = rxInWin c s := by
    intro L W isAcc hL hW hacc
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact acceptable_eq c hseg hlo hB2 hwnd L W isAcc hL hWv hacc
  refine ⟨⟨by rw [pawsRejects_eq c hseg]; exact hrej, fun L W isAcc ls hL hW hacc hls => ?_⟩, accepts⟩
  rcases hverd with h0 | ⟨outside, hw0, hseq⟩
  · left
    rw [accepts L W isAcc hL hW hacc]
    cases h1 : rxInWin c s
    · simp [rxVerd, hrej, h1] at h0
    · rfl
  · right
    obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
    rw [hW] at hW'
    obtain rfl := TcpLayerArrive.ok_inj hW'
    exact (zeroWindowAllow_iff c hseg hlo hB2 W ls hWv hls).mpr ⟨hw0, hsyn (by
      cases h1 : rxInWin c s
      · rfl
      · simp [rxVerd, hrej, h1] at outside), hseq⟩

/-- A segment with `GoVerdict`, without SYN or an old SYN, goes past the first four checks. -/
theorem go_past {c : conn.Conn B E} {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (past : TcpLayerOldSyn.PastSyn c sg s) (hverd : GoVerdict c s)
    (hlo : 4294967296 ≤ c.recv.next.val) (hlim : c.recv.next.val < seq.LIMIT.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824) :
    ∀ r, TcpEffect.OpenChecks iR iM eR eM c sg r →
      r.rejected c.incarnation.recv.next = false ∧ r.synEnds c = false := by
  intro r checks
  refine ⟨TcpLayerTopDataGeneralOpenBranch.checks_accepted checks
    (go_passed hseg past.no_syn hverd hlo hlim hwnd).1, ?_⟩
  have read := TcpLayerTopDataGeneralOpenBranch.checks_syn checks
  rw [← hseg.flags] at read
  cases syn : s.header.flags.syn
  · exact TcpEffect.OpenReads.synEnds_of_no_syn c (read.trans syn)
  · have old := past syn
    refine (TcpEffect.OpenReads.synEnds_false_iff (read.trans syn)).mpr ⟨?_, old.state, old.passive⟩
    have limit : c.recv.next.val < 2 ^ 62 := by
      rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at hlim
      exact hlim
    have value : r.lifted.val = _ := TcpLayerOldSyn.lift_seq_ok limit checks.liftSeq
    rw [value]
    exact old.old

/-- The reply of a SYN-RECEIVED row to a processed arrival: the time of the last
paced reply, and what a withheld reply leaves. -/
theorem synRecv_go_reply {M B E Rw Ow : Type}
    {mem : memory.Memory M B E Rw Ow} {laws : TcpStorageLaws mem}
    {config : RowPlaces} {c c2 c' : conn.Conn B E}
    (state : c.incarnation.state = .SynReceived)
    {matched : Prop} (wf : TcpLayerTopInv.RowSlotWfWith laws config matched c)
    (hlo : 4294967296 ≤ c.recv.next.val)
    (hwnd : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {seg : Segment} {reply : arrive.Reply} (hseg : SegRel sg seg)
    (hrst : seg.header.flags.rst = false) (past : TcpLayerOldSyn.PastSyn c sg seg)
    (hack : seg.header.flags.ack = true) (hverd : GoVerdict c seg)
    (hgo : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce = ok (reply, c'))
    (live : c'.state ≠ .Closed) (notListen : c'.state ≠ .Listen) :
    c'.incarnation.recv_cold.invalid_ack_at = goReplyStamp c seg ∧
      (goReplyPaced c seg = true → BareKept c c') := by
  have ackKept := synRecv_go_ack_kept state wf hgo
  have connected : HasFourTuple c.state := by rw [show c.state = .SynReceived from state]; trivial
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, nxtEdge, _, _, edgeLimit, _⟩ := wf.connected connected
  have limit : c.recv.next.val < seq.LIMIT.val := by omega
  obtain ⟨-, accepts⟩ := go_passed (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
    (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst)
    (eR := mem.coreconvertAsRefSelf_RunsSliceRunInst)
    (eM := mem.coreconvertAsMutSelf_RunsSliceRunInst) hseg past.no_syn hverd hlo limit hwnd
  obtain ⟨stamp, -, withheld⟩ := go_reply _ _ _ _ hrun (by rw [← hseg.flags]; exact hrst)
    (go_past hseg past hverd hlo limit hwnd)
    (fun outside => by rw [← hseg.flags]; exact past.no_syn outside) (by rw [← hseg.flags]; exact hack) hgo hseg accepts
    (by rw [ackKept.recv_cold]) ackKept.clock (by
      rw [ackKept.recv]; exact limit) ackKept.synced live notListen
  exact ⟨stamp, fun paced => ackKept.bare.trans (withheld paced)⟩

/-- The log withheld the reply to `x` exactly when the row's pacing did. -/
theorem withheld_eq {c : conn.Conn B E} {x : Rx} {s : Segment} (seg : x.seg = s)
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c s)
    (throttled : x.d.throttled = rxReplyPaced c s .process) (passed : GoVerdict c s) :
    x.replyWithheld = goReplyPaced c s := by
  have paws : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases passed with hv | ⟨hv, -⟩ <;> simp [rxVerd, h0] at hv
  unfold Rx.replyWithheld zeroWindowEmptyAck
  rw [processed, verdict, throttled, rxReplyPaced_process paws, rxVerd_outside paws, seg]
  unfold goReplyPaced emptyOutside
  cases rxInWin c s <;> cases s.data.isEmpty <;> cases s.header.flags.fin <;> simp

/-- The processed arrival is an empty segment outside the window, for the log and for
the row alike. -/
theorem empty_eq {c : conn.Conn B E} {x : Rx} {s : Segment} (seg : x.seg = s)
    (processed : x.d.action = .process) (verdict : x.d.verdict = rxVerd c s)
    (passed : GoVerdict c s) : zeroWindowEmptyAck x = emptyOutside c s := by
  have paws : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · rcases passed with hv | ⟨hv, -⟩ <;> simp [rxVerd, h0] at hv
  unfold zeroWindowEmptyAck emptyOutside
  rw [processed, verdict, rxVerd_outside paws, seg]
  simp [Bool.and_assoc]

/-- The row a processed arrival outside the window leaves, from the shape
`aogw_go_tail_shape` gives it and what the ACK check kept. -/
theorem answered_outside {c c2 c6 c' : conn.Conn B E}
    {sg : arrive.Seg} {s : Segment} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply} {at_ : U64} (ackKept : AckKept c c2) (seg : SegRel sg s)
    (noRst : (Flags.ofNat sg.flags.val).rst = false) (noSyn : (Flags.ofNat sg.flags.val).syn = false)
    (ack : (Flags.ofNat sg.flags.val).ack = true)
    (passed : TcpLayerTopDataGeneralOpenBranch.ChecksPass iR iM eR eM c sg)
    (accepts : ∀ L W isAcc, arrive.segment_length sg = ok L →
      conn.Conn.receive_window iR iM eR eM c = ok W →
      arrive.acceptable c.recv.next W sg.seq L = ok isAcc → isAcc = rxInWin c s)
    (bounded : c.recv.next.val < seq.LIMIT.val)
    (go : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (run : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    (live : c6.state ≠ .Closed) (notListen : c6.state ≠ .Listen)
    (outside : rxInWin c s = false)
    (row : c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := at_
      owes := c'.owes })
    (kept : c6.incarnation.ack_owed = true → c'.incarnation.ack_owed = true ∧ c'.owes = true)
    (finOwes : c6.send.fin ≠ .None → c'.owes = true)
    (unsentOwes : (c6.owes = true ∨
      c6.send.next.val - c6.send.una.val < c6.send_buffer.len.val) → c'.owes = true) :
    AnsweredOutside c s c6 c' := by
  have state : c'.state = c6.state := by rw [row]
  obtain ⟨stamp, raised, withheld⟩ := go_reply iR iM eR eM run noRst
    (TcpLayerTopDataGeneralOpenBranch.passed_of_no_syn passed noSyn) (fun _ => noSyn) ack go seg accepts
    (by rw [ackKept.recv_cold]) ackKept.clock (by
      rw [ackKept.recv]; exact bounded) ackKept.synced
    (by rw [state]; exact live) (by rw [state]; exact notListen)
  have stampRead : c'.incarnation.recv_cold.invalid_ack_at = at_ := by rw [row]
  obtain rfl := stampRead.symm.trans stamp
  obtain ⟨-, _, _, tail⟩ := TcpLayerTopDataGeneralOpenBranch.aogw_go_run iR iM eR eM c sg bytes sack
    sack_len ce reply c' c2 run noRst passed noSyn ack go
  refine ⟨row, fun h => (kept h).1, fun h => (raised outside h).1,
    fun h => ackKept.bare.trans (withheld h), fun owed => ?_, fun h => unsentOwes (Or.inl h),
    finOwes, fun h => unsentOwes (Or.inr h)⟩
  match tail with
  | .run (owes := owes) .. =>
    exact TcpLayerTopDataGeneralGo.go_owes_owed owes
      (by rw [show c'.incarnation.state = c6.state from state]; exact live) owed

/-- The final row differs from the text stage's row only in the ACK owed, the time
of the last paced reply and `owes`. -/
theorem final_row {c c6 c' : conn.Conn B E} {s : Segment} {more : U64 → Bool}
    (final : (rxInWin c s = true ∧ ∃ u : U64, conn.Conn.unsent iR iM eR eM c6 = ok u ∧
        c' = { c6 with owes := c6.owes || more u }) ∨
      (rxInWin c s = false ∧ AnsweredOutside c s c6 c')) :
    c' = { c6 with
      incarnation.ack_owed := c'.incarnation.ack_owed
      incarnation.recv_cold.invalid_ack_at := c'.incarnation.recv_cold.invalid_ack_at
      owes := c'.owes } := by
  rcases final with ⟨_, _, _, received⟩ | ⟨_, outside⟩
  · rw [received]
  · have row := outside.row
    have stamp : c'.incarnation.recv_cold.invalid_ack_at = goReplyStamp c s := by rw [row]
    rw [stamp]; exact row

#print axioms synRecv_go_ack_kept
#print axioms answered_outside
#print axioms synRecv_go_reply

end TcpLayerTopHandshakeSynRecvGoTail
