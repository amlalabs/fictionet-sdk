import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.SendStream
import TcpProtoSpec.Cubic
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowCongestionHistory
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Keep
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.ArriveTextClosingAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Text.Steps
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvAvoidQuiet
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Proc.Snd.ConnectionLiveSnocProcessOpen
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Data.Rfc.Rx.ValidTraceUntimedSnocReceived
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Tail.FinTailAck
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.OpenGo.Reads.ReadsFinAckOwedClose
import TcpLayer.Lemmas.OpenGo.RowRecords.AckIwCountNonadvancing
import TcpLayer.Lemmas.OpenGo.RowRecords.AckRoundStage
import TcpLayer.Lemmas.OpenGo.RowRecords.AckStageAfter
import TcpLayer.Lemmas.OpenGo.RowRecords.DeferredRtoOriginProbeTime
import TcpLayer.Lemmas.OpenGo.RowRecords.GoRtoArmed
import TcpLayer.Lemmas.OpenGo.RowRecords.NoLoss
import TcpLayer.Lemmas.OpenGo.Tail
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.FinAckOwedOfMono
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Ack.AdvEnterSyncs
import TcpLayer.Lemmas.Row.Recovery.Ack.SameAckSackEntryLog
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.Sack.Merge.SackIsLostOfHistory
import TcpLayer.Lemmas.Row.Sack.Native.IngestSackBlocksHist
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv TcpLayerTopAssembly
open TcpLayerTopRowRecovery TcpLayerTopRowReads TcpLayerTopRowPath TcpLayerTopRowSack
open TcpLayerTopRowsInvPlus TcpLayerTopRowsInvPlusSteps
open TcpLayerTopRowsInvPlusClose
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxAction TcpLayerTopDataGeneralRxRecv
open TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralOpenBranch TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralGo (ProcOut UrgentSet)
open TcpLayerTopCloseArriveDuePlus
open TcpLayerTopRowRecoveryAck TcpLayerTopOpenGoFacts
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopOpenGoRowRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Go

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc inc' : Inc Msg} {rs0 : ReceiveState}
  {bts : Bytes} {arv : Arrival} {m : RecvMore}
  {sg : arrive.Seg} {bytes : Slice U8}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ceHon : Bool} {q : List UInt32} {samp : Option UInt32}
  {rest : List (CallsEv Msg)} {urg : Option Nat}

variable
  (hrel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
  (hR : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig (toHostLog l) cs (tcpCookieTags cookieKey))
  (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l) (hNB : NotBeforeInv deviceMtu mem laws s cs l)
  (hDue : DueInv deviceMtu mem laws s cs l)
  (hslot : SlotSome mem s at_ c) (hst : IsCloseOrOpenState c.state)
  (hcs : cs (slotRecordId at_ c) = init ++ [inc])
  (hm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l (slotRecordId at_ c) c inc)
  (hrec : RowRecords deviceMtu (runsLaw laws) c inc)
  (henv : OpenEnv deviceMtu (bufLaw laws) (runsLaw laws) c inc.agreed inc.proto rs0)
  (hack : arrive.Conn.arrive_ack_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg sack sack_len = ok (.Go, c2))
  (hrun : arrive.Conn.arrive_open_general_with mem.coreconvertAsRefSelf_BufferSliceU8Inst
    mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
    mem.coreconvertAsMutSelf_RunsSliceRunInst c sg bytes sack sack_len ce =
      ok (arrive.Reply.None, c'))
  (hout : ProcOut mem laws config key cookieKey deviceMtu s' cs l
    ((tcpHostForm config.receive_bytes deviceMtu key (tcpCookieTags cookieKey)).clock l now) at_ c c' init inc
    (openRx c c.now.val bts arv .process ceHon q samp) m rest inc' urg)
  (x : Rx) (hx : x = openRx c c.now.val bts arv .process ceHon q samp)
  (es : List (Entry Msg)) (hlog : entries inc'.log = entries inc.log ++ .received x m :: es)
  (hes : ∀ e ∈ es, ReactEntry e)

include hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- **The receive tail keeps what the records of `c2` read** (`tail_out`):
`close_tail_facts` on CLOSE-WAIT / CLOSING / LAST-ACK rows, `open_tail_facts`
on ESTABLISHED / FIN-WAIT rows. -/
theorem tail {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    TailKeep c2 c' ∧ c'.sacked = c2.sacked ∧ HasFourTuple c2.state ∧
      (∀ i : Inc Msg, RowRecovery c2 i → RowRecovery c' i) ∧
      HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived ∧
      (c'.state ≠ .TimeWait →
        c'.timers.retransmit = c2.timers.retransmit ∧ c2.state ≠ .TimeWait) ∧
      (c'.state = .FinWait2 → c2.state = .FinWait2 ∧ c'.orphaned = c2.orphaned ∧
        c'.settings = c2.settings ∧ c'.timers.time_wait = c2.timers.time_wait ∧
        c'.tw_at_far = c2.tw_at_far) := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · exact TcpLayerTopOpenGoTail.close_tail_facts (bufLaw laws) (runsLaw laws) henv hcl hrfin hseg
      hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
  · exact TcpLayerTopOpenGoTail.open_tail_facts (bufLaw laws) (runsLaw laws) (bytes := bytes)
      (ce := ce) (s := arv.segment) henv hack h2st' out

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- The receive tail keeps the ECN reduction marker: both tails write the ECN state only as
`{ c2.ecn with ece_owed := _ }` (`close_tail_any`, `pre_text_shape_any`), and the text stage
and the final row keep it. -/
theorem tail_reduced {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.ecn.reduced_until = c2.ecn.reduced_until := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hecn, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv hcl
        hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    rw [hecn]
  · obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
    obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact henv.next_lim
    obtain ⟨-, -, e5, -⟩ := TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (isAcc := rxInWin c arv.segment) hlim2 a1 a2 a3 a4 a5
    have f6 := step.frame
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at f6
    have e6 : c6.ecn = c5.ecn := by rw [f6]
    have e' : c'.ecn = c6.ecn := by
      rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e]
    rw [e', e6, e5]

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- The receive tail keeps the resend owed: both tails leave `resend` as the ACK stage set it
(`close_tail_any`, `pre_text_shape_any`, `TailFrame`, the final row). -/
theorem tail_resend {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    c'.incarnation.resend = c2.incarnation.resend := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
  · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv hcl
        hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    rw [hshape]
  · obtain ⟨-, h2recv, -⟩ := TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
    obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact henv.next_lim
    have e5 := (TcpLayerTopCloseArriveClosingGoTailAny.pre_text_shape_any (c2 := c2)
      (isAcc := rxInWin c arv.segment) hlim2 a1 a2 a3 a4 a5).1
    have f6 := step.frame
    unfold TcpLayerTopCloseArriveTextSpec.TailFrame at f6
    have r6 : c6.incarnation.resend = c5.incarnation.resend := by rw [f6]
    have r5 : c5.incarnation.resend = c2.incarnation.resend := by rw [e5]
    have r' : c'.incarnation.resend = c6.incarnation.resend := by
      rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e]
    rw [r', r6, r5]

omit hrel hNB hDue hrun in
/-- The timer-resent record after the ACK stage. The arrival drops the marks of what it
acknowledges and keeps the rest (`timerResentPosition_snoc_received`), the reactions keep
the marks; the native end, ISS and SND.MAX are kept (`arrive_ack_with_go_sender_kept`,
`ack_snd_after`), and every position still outstanding was outstanding before
(`outstanding_pos_of_row`). The timeout bit: an ACK of new data clears it and ends timeout
recovery (`ack_adv_recovery`). Otherwise the bit is kept by the arrival; a row in fast
recovery after it has a loss detection among the reactions whenever the old row was in
timeout recovery (`lossDetected_of_fast_after_receive`; at SND.UNA = ISS the recovery state is
kept, `iss_recovery_kept`), which clears the bit; a row not in fast recovery has no loss
detection (`noEp_of_cong`) and kept its recovery state (`nonadvancing_recovery`). -/
theorem ack_resent (k : TailKeep c2 c')
    (segment : SegRel sg arv.segment) (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    ResentSync c2 inc' := by
  intro _
  have react : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have hagreed := go_agreed henv hout
  obtain ⟨range, bound, unsent, bit, flight⟩ := hrec.1.resent_sync hst.four
  obtain ⟨-, -, -, iss, smax⟩ :=
    ack_snd_after hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  obtain ⟨-, tre, -, -, -⟩ :=
    TcpLayerArrive.arrive_ack_with_go_sender_kept _ _ _ _ c c2 sg sack sack_len hack
  obtain ⟨-, mono⟩ := ack_karn hR hRows hslot hst hcs hm henv hack x hx segment ackFlag
  have hlog' : entries inc'.log = (entries inc.log ++ [.received x m]) ++ es := by
    rw [hlog]; simp
  have mark : ∀ y, (timerResentPosition inc'.agreed (entries inc'.log) y).2 =
      ((timerResentPosition inc.agreed (entries inc.log) y).2 &&
        outstanding (sndState inc.agreed (proj (entries inc.log) ++ [.received x])) y) := by
    intro y
    rw [hagreed, hlog', timerResentPosition_mark_append_reaction _ _ _ _ react,
      TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  have snd : sndState inc'.agreed inc'.proto =
      sndState inc.agreed (proj (entries inc.log) ++ [.received x]) := by
    show sndState inc'.agreed (proj (entries inc'.log)) = _
    rw [hagreed, hlog', sndState_append_reaction _ _ _ react,
      TcpLayerTopRowRecovery.proj_snoc_received]
  have b1 : (timerResentPosition inc.agreed (entries inc.log ++ [.received x m]) 0).1 =
      ((timerResentPosition inc.agreed (entries inc.log) 0).1 &&
        !acksNew inc.agreed (proj (entries inc.log)) x) := by
    rw [TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_received]
  have bitAfter : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 =
      (timerResentPosition inc.agreed ((entries inc.log ++ [.received x m]) ++ es) 0).1 := by
    rw [hagreed, hlog']
  refine ⟨fun pos start finish live => ?_, ⟨by rw [tre]; exact bound.1.trans (Nat.succ_le_succ mono), by rw [tre, smax]; exact bound.2⟩,
    by rw [tre, smax, iss]; exact unsent, ?_⟩
  · rw [snd] at live
    have finish0 : pos < c.send.max.val := by rw [smax] at finish; exact finish
    have before := TcpLayerTopTimersTickRtoOk.outstanding_pos_of_row hm hst.four henv.iss_le_una
      henv.flight_le (mono.trans start) finish0
    rw [mark, live, Bool.and_true, tre]
    exact range pos (mono.trans start) finish0 before
  have hcase : (acksNew inc.agreed (proj (entries inc.log)) x = true ∧
        c.send.una.val < c2.send.una.val) ∨
      (acksNew inc.agreed (proj (entries inc.log)) x = false ∧ c2.send.una = c.send.una) := by
    rcases ack_cases hR hRows hslot hst hcs hm hrec henv hack hout x hx es hlog
        hes k.cong segment notSyn ackFlag with
      ⟨newAck, adv, -⟩ | ⟨oldAck, -, una2, -⟩ | ⟨newAck, adv, -⟩ | ⟨oldAck, -, una2, -⟩
    · exact Or.inl ⟨newAck, adv⟩
    · exact Or.inr ⟨oldAck, una2⟩
    · exact Or.inl ⟨newAck, adv⟩
    · exact Or.inr ⟨oldAck, una2⟩
  rcases hcase with ⟨newAck, adv⟩ | ⟨oldAck, una2⟩
  · -- an ACK of new data: no timeout bit, no timeout recovery
    have off : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 = false := by
      rw [bitAfter]
      exact timerResentPosition_bit_append_reaction _ _ _ _ react (by rw [b1, newAck]; simp)
    have notT := (ack_adv_recovery hR hRows hslot hst hcs hm hrec henv hack adv).1
    exact ⟨⟨fun h => (by rw [off] at h; cases h), fun t => absurd t notT⟩, fun t => absurd t notT⟩
  · -- no new data: an entry (fast recovery) or the recovery state kept
    obtain ⟨ack, -, -, -, r, stage, -, una, -, cong, -⟩ :=
      ack_stage henv hack
    have nadv : ¬ c.send.una.val < ack.val := by
      intro a
      have e : c2.send.una = ack := by simpa only [a, ↓reduceIte] using una
      rw [una2] at e
      rw [← e] at a
      exact Nat.lt_irrefl _ a
    have positive : 0 < c.send.una.val := by
      have cycle := henv.iss_lo
      have ordered := henv.iss_le_una
      have limit : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      omega
    have recCase : c2.congestion.recovery = .Fast ∨
        c2.congestion.recovery = c.congestion.recovery := by
      rcases TcpLayerTopCloseArriveAckSyncSpec.AckSackStage.nonadvancing_recovery _ _ _ _ stage nadv
          positive with ⟨_, f, _⟩ | ⟨_, ⟨_, kept⟩ | ⟨_, _, _, _, f, _⟩⟩
      · left; rw [cong]; exact f
      · right; rw [cong]; exact kept
      · left; rw [cong]; exact f
    by_cases f2 : c2.congestion.recovery = .Fast
    · have off : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 = false := by
        cases hB : (timerResentPosition inc.agreed (entries inc.log) 0).1
        · rw [bitAfter]
          exact timerResentPosition_bit_append_reaction _ _ _ _ react (by rw [b1, hB]; rfl)
        · -- the old row was in timeout recovery: the entry logged a loss detection
          have cnf : c.congestion.recovery ≠ .Fast := by
            rw [bit.mp hB]; intro h; cases h
          have acked : c.send.iss.val < c.send.una.val := by
            refine Nat.lt_of_le_of_ne henv.iss_le_una fun e => ?_
            have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq e.symm
            rw [iss_recovery_kept hRows hslot hst hm hrec henv hack una2 same] at f2
            exact cnf f2
          have est : established inc.agreed inc.proto = true := by
            have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
            unfold established
            rw [henv.peer_syn, hs, decide_eq_true acked]
            rfl
          obtain ⟨_, _, _, _, _, sent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
          have noSyn' : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
          have isAck' : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
          have processed' : x.d.action = .process := by rw [hx]; rfl
          have estEq : established inc'.agreed inc'.proto =
              (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
            show established inc'.agreed (proj (entries inc'.log)) = _
            rw [hagreed, hlog', established_append_reaction _ _ _ react,
              TcpLayerTopDataRfc.proj_append]
            exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
              sent noSyn' isAck' processed'
          have estAfter : established inc'.agreed inc'.proto = true := by
            rw [estEq, est, Bool.true_or]
          obtain ⟨net, records⟩ :=
            congestionRecords_of_hostReads (inc := inc) hR hm.in_names (by rw [hcs]; simp)
          have ep0 := noEp_of_cong hm hst.four records (fun _ => cnf)
          have ep1 := TcpLayerTopDataGeneralGoAdvCongCc.lossEpisode_fst_snoc_received_none _ _ x m ep0
          obtain ⟨l', nm', hm'⟩ := go_matched hout
          have lost := lossDetected_of_fast_after_receive hm' (go_four hout) estAfter
            (by rw [k.cong]; exact f2) hagreed hlog ep1
          rw [bitAfter]
          exact timerResentPosition_bit_append_loss _ _ _ _ react lost
      exact ⟨⟨fun h => (by rw [off] at h; cases h), fun t => (by rw [f2] at t; cases t)⟩,
        fun t => (by rw [f2] at t; cases t)⟩
    · have kept : c2.congestion.recovery = c.congestion.recovery := recCase.resolve_left f2
      have noLoss := go_no_loss hout (by rw [← hx]; exact hlog) hes (by rw [k.cong]; exact f2)
      have same : (timerResentPosition inc'.agreed (entries inc'.log) 0).1 =
          (timerResentPosition inc.agreed (entries inc.log) 0).1 := by
        rw [bitAfter, timerResentPosition_bit_append_noLoss _ _ _ _ react noLoss, b1, oldAck,
          Bool.not_false, Bool.and_true]
      refine ⟨by rw [same, kept]; exact bit, fun t => ?_⟩
      rw [kept] at t
      rw [una2, smax]
      exact flight t

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- A SYN-unacknowledged state after the step (FIN-WAIT-1 or CLOSING) was FIN-WAIT-1 or CLOSING
before it: the receive tail keeps the state of a CLOSE-WAIT / CLOSING / LAST-ACK row
(`close_tail_any`) and leaves FIN-WAIT-1 only from FIN-WAIT-1 (`open_tail_synUnacked`), and the
ACK stage enters neither (`ack_go_facts`). -/
theorem go_synUnackedBefore {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    SynUnackedState c'.state → c.state = .FinWait1 ∨ c.state = .Closing := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  intro hsu
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · obtain ⟨-, -, hs', -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
        hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    rw [hs'] at hsu
    rcases h2st with e | ⟨e1, -⟩ | ⟨e1, -⟩
    · rw [e] at hsu
      rcases hsu with g | g | g
      · rcases hcl with f | f | f <;> rw [f] at g <;> cases g
      · exact Or.inl g
      · exact Or.inr g
    · exact Or.inl e1
    · exact Or.inr e1
  · have f2 := TcpLayerTopOpenGoReads.open_tail_synUnacked (bufLaw laws) (runsLaw laws) henv
      hack h2st' out hsu
    rcases h2st with e | ⟨e1, -⟩ | ⟨e1, -⟩
    · exact Or.inl (e.symm.trans f2)
    · exact Or.inl e1
    · exact Or.inr e1

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- CLOSING with SND.UNA = ISS: the old row was CLOSING (its `ClosingNoText`) or
FIN-WAIT-1 at SND.UNA = ISS (`syn_unacked_no_text`); the buffer is kept
(`reads_closingNoText`, `close_tail_buffer`, `open_tail_buffer`, by `tail_out`). -/
theorem go_closingNoText {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    ClosingNoText c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · obtain ⟨hbuf, hsend, hcs'⟩ := TcpLayerTopOpenGoReads.close_tail_buffer (bufLaw laws)
      (runsLaw laws) henv hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    exact TcpLayerTopOpenGoReads.reads_closingNoText (bufLaw laws) (runsLaw laws) henv hm hack
      hbuf hsend hcs' hrec.2.1.closing_no_text
  · obtain ⟨hbuf, hfw⟩ := TcpLayerTopOpenGoReads.open_tail_buffer (bufLaw laws) (runsLaw laws)
      henv hack h2st' out
    refine TcpLayerTopOpenGoReads.reads_closingNoText (bufLaw laws) (runsLaw laws) henv hm hack
      hbuf k.send (fun cl => Or.inl ?_) hrec.2.1.closing_no_text
    have e2 := hfw cl
    rcases h2st with e | ⟨-, e⟩ | ⟨-, e⟩
    · rw [← e]; exact e2
    · rw [e] at e2; cases e2
    · rw [e] at e2; cases e2

omit hrel hR hNB hDue hcs hx in
/-- SYN-unacknowledged FIN-WAIT-1 / CLOSING rows owe the <SYN,ACK> with an ACK
owed: such a row was FIN-WAIT-1 or CLOSING before the step with SND.UNA = ISS
(the ACK stage moves SND.UNA up only; `open_tail_synUnacked`, `close_tail_any`),
the arrival and its reactions owe no new <SYN,ACK> after the peer's SYN
(`go_owedSynAck`), SND.MAX and ISS are kept (`ack_go_facts`, the tail keeps
`send`), and an owed ACK stays owed (`ack_ackOwed`, `open_tail_ackOwed`,
`close_tail_any`). -/
theorem go_synackAck {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) (k : TailKeep c2 c') :
    SynAckAckOwed c' inc' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, -, -, -, -, -, hiss2, hmax2, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  -- The owed ACK across the receive tail.
  have tailAck : c2.ack_owed = true → c'.ack_owed = true := by
    rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨-, -, out⟩
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, howed, -⟩ :=
        TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
          hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
      exact howed
    · exact TcpLayerTopOpenGoReads.open_tail_ackOwed (bufLaw laws) (runsLaw laws) henv hack out
  intro hsu hu
  have hc := go_synUnackedBefore hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact
    hbytes hsu
  obtain ⟨first, -⟩ := hrec.2.1.synack_ack
    (hc.elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e))) (go_unaIss henv hack k hu)
  -- the final row is not in SYN-RECEIVED (`tail`); the ACK stage and the tail keep the mark
  obtain ⟨-, -, -, -, -, -, notSr, -⟩ :=
    tail hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
  have fsa : c'.send_cold.first_syn_ack = c.send_cold.first_syn_ack := by
    rw [k.cold]
    exact TcpLayerArrive.arrive_ack_with_go_first_syn_ack _ _ _ _ c c2 sg sack sack_len hack
  refine ⟨fun hm' owed => ?_, fun _ _ sr => absurd sr notSr⟩
  rcases first (go_owedSynAck henv hout x es hlog hes hm') (fsa.symm.trans owed) with h | h
  · exact Or.inl (by rw [k.send, hmax2, hiss2]; exact h)
  · exact Or.inr (tailAck
      ((TcpLayerTopOpenGoReads.ack_ackOwed (bufLaw laws) (runsLaw laws) henv hack hc).trans h))

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- CLOSE-WAIT only by `arrive_fin` (sets `recv.fin`); FIN-WAIT-1 left on the
peer's FIN (`close_tail_recvFinState`, `open_tail_fin`, by `tail_out`). -/
theorem go_recvFinState {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) : RecvFinState c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with ⟨hcl, hrfin⟩ | ⟨h2st', hrfin, out⟩
  · exact TcpLayerTopOpenGoReads.close_tail_recvFinState (bufLaw laws) (runsLaw laws) henv hcl
      hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
  · exact TcpLayerTopOpenGoReads.reads_recvFinState_open h2st'
      (TcpLayerTopOpenGoReads.open_tail_fin (bufLaw laws) (runsLaw laws) henv hack hrfin out)

omit hrel hR hNB hDue hcs hout hx in
/-- `first_syn_ack` of the final row: the ACK stage (`arrive_ack_with_go_first_syn_ack`) and the
tail (`TailKeep`) keep it and the send sequence's ISS and SND.MAX; a SYN-unacknowledged final row
was FIN-WAIT-1 or CLOSING at SND.UNA = ISS before the step (`go_synUnackedBefore`,
`go_unaIss`), and the arrival and its reactions owe no new <SYN,ACK> and send no SYN. -/
theorem go_firstSynAck {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (st' : HasFourTuple c'.state ∧ c'.state ≠ .SynSent ∧ c'.state ≠ .SynReceived)
    (k : TailKeep c2 c') : FirstSynAckOwed c' inc' := by
  obtain ⟨-, -, -, -, -, -, hiss2, hmax2, -⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have fsa : c'.send_cold.first_syn_ack = c.send_cold.first_syn_ack := by
    rw [k.cold]
    exact TcpLayerArrive.arrive_ack_with_go_first_syn_ack _ _ _ _ c c2 sg sack sack_len hack
  have before : SynUnackedState c'.state → SynUnackedState c.state := fun hsu =>
    (go_synUnackedBefore hRows hslot hst hm hrec henv hack hrun hseg hflags hverd hact hbytes
      hsu).elim (fun e => Or.inr (Or.inl e)) (fun e => Or.inr (Or.inr e))
  intro _
  obtain ⟨owedOld, goneOld⟩ := hrec.2.1.first_syn_ack hst.four
  refine ⟨fun hsu hu hlt => ?_, fun ho => ⟨st'.2.1, fun hsu hu => ?_⟩⟩
  · rw [fsa, go_ourSyns x es hlog hes]
    exact owedOld (before hsu) (go_unaIss henv hack k hu)
      (by rw [k.send, hiss2, hmax2] at hlt; exact hlt)
  · rw [go_ourSyns x es hlog hes]
    exact (goneOld (fsa.symm.trans ho)).2 (before hsu) (go_unaIss henv hack k hu)

omit hrel hR hNB hDue hcs hout x hx es hlog hes in
/-- `closing_tw_early` of the final row: a CLOSING or TIME-WAIT row held no runs before the step;
the ACK stage keeps the runs (`arrive_ack_with_go_receive_storage`) and enters TIME-WAIT only from
CLOSING (`ack_go_facts`); the tail of a CLOSE-WAIT / CLOSING / LAST-ACK row keeps them
(`close_tail_any`), and the tail of an ESTABLISHED / FIN-WAIT row reaches CLOSING or TIME-WAIT
only by taking the peer's FIN, which empties them (`OpenTextStep.cleared`). -/
theorem go_closingTwEarly {net : TcpProtoSpec.Network}
    (hseg : SegRel sg arv.segment)
    (hflags : arv.segment.header.flags.rst = false ∧ arv.segment.header.flags.syn = false ∧
      arv.segment.header.flags.ack = true)
    (hverd : rxVerd c arv.segment ≠ .rejectSendAck ∧ rxVerd c arv.segment ≠ .dropMissingTs)
    (hact : ∀ ceHon q samp, ActionOk net (tcpLocalConfigOf config.receive_bytes deviceMtu key) inc.agreed
      inc.proto (openRx c c.now.val bts arv .process ceHon q samp))
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length) :
    ClosingTwEarly c' := by
  have gv := TcpLayerTopOpenGoTail.goVerdict_of config.receive_bytes key henv hflags.1
    hflags.2.1 hflags.2.2 hverd hact
  obtain ⟨-, h2recv, -, -, -, -, -, -, h2st⟩ :=
    TcpLayerTopOpenGoTail.ack_go_facts (bufLaw laws) (runsLaw laws) henv hack
  have early2 : c2.early = c.early :=
    (TcpLayerArrive.arrive_ack_with_go_receive_storage _ _ _ _ c c2 sg sack sack_len hack).2
  have old2 : c2.state = .Closing ∨ c2.state = .TimeWait → c2.early.len = 0#usize := by
    intro h
    rw [early2]
    apply hrec.2.1.closing_tw_early
    rcases h2st with e | ⟨-, e⟩ | ⟨e, -⟩
    · rw [← e]; exact h
    · rcases h with h | h <;> rw [e] at h <;> cases h
    · exact Or.inl e
  intro hct
  rcases tail_out hRows hslot hst.four hm hrec henv hack hrun hseg hflags hverd hact hbytes with
    ⟨hcl, hrfin⟩ | ⟨h2st', -, out⟩
  · obtain ⟨-, -, hs', -, -, -, -, -, -, -, -, -, -, -, -, -, -, hc', -⟩ :=
      TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) henv
        hcl hrfin hseg hflags.1 hflags.2.1 hflags.2.2 gv hack hrun
    have e' : c'.early = c2.early := by rw [hc']
    rw [e']
    exact old2 (by rw [← hs']; exact hct)
  · obtain ⟨c3, c4, c5, c6, a1, a2, a3, a4, a5, -, step, a15⟩ := out
    have e6 : c'.early = c6.early ∧ c'.state = c6.state := by
      rcases a15 with ⟨-, _, -, e⟩ | ⟨-, ⟨e, -⟩⟩ <;> rw [e] <;> exact ⟨rfl, rfl⟩
    have hlim2 : c2.recv.next.val < seq.LIMIT.val := by rw [h2recv]; exact henv.next_lim
    have g := TcpLayerTopCloseArriveClosingGoStep.pre_text_keep _ _ _ _ hlim2 a1 a2 a3 a4 a5
    have left : c6.state ≠ c5.state := by
      rw [g.state, ← e6.2]
      intro same
      rw [same] at hct
      rcases h2st' with e | e | e <;> rw [e] at hct <;> rcases hct with h | h <;> cases h
    rw [e6.1]
    exact step.cleared left

end Go
end TcpLayerTopOpenGoRowRecords
