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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Arrive.ArriveAckWithGoSenderKept
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Challenge.Count
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Observation
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.StageDetail
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.DuePlus.SelectedTickPlusReceipt
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Data.Cong.EpisodeSpanOfSavedFlight
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Ack.Snd.Row.GoEarliestOutstanding
import TcpLayer.Lemmas.Data.General.Go.Adv.Row.AckAllowanceSyncReact
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.SameAckRoundCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Observers
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.RetransObs.RetransObsSnocReceived
import TcpLayer.Lemmas.Data.Rfc.RecReadsSnocLastDataUser
import TcpLayer.Lemmas.Handshake.SynRecv.EndNext.Resumed
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.AcceptAckOpenedCong
import TcpLayer.Lemmas.Handshake.SynRecv.Go.Cong.Fw1IssMaxLe
import TcpLayer.Lemmas.OpenGo.Facts
import TcpLayer.Lemmas.OpenGo.Reads.OpenTailFin
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynUnseenOfSame
import TcpLayer.Lemmas.Row.Recovery.Base.DeferredOriginRowInv
import TcpLayer.Lemmas.Row.Recovery.Base.DupAcksSnocLtQuiet
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.Received
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.Row.SynUnacked.MemAppendSynced
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Seq.Min64
import TcpLayer.Effect.Seq.Max64
import TcpLayer.Effect.Congestion.CubicUpdateEst
import TcpLayer.Effect.Congestion.OpenAck
import TcpLayer.Effect.Congestion.CubicNewAck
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

/-! # `OpenGoRowRecords`: the row records of a processed open row (`TcpLayerTopOpenGoRowRecords`)

The row records (`RowRecords`) of an open row after a processed ACK segment, against the
log after it, from the row's records before it (`openGoRowRecords`).

The step: `arrive_ack_with c sg = ok (.Go, c2)` (the ACK stage), then the receive
tail to `c'` (`arrive_open_general_with`). The log: `entries inc'.log =
entries inc.log ++ .received x m :: es` (`ProcOut.burst`), the tail adds nothing.

* `RowRecovery c2 inc'`: the four NewReno / Limited Transmit / RTO origin /
  RecoveryPoint clauses from the ACK arms (`ack_syncs`: `adv_syncs`, `dup_syncs`,
  `enter_syncs`, `adv_enter_syncs`; native arm facts `ack_cases`), the other ten
  fields one lemma each (`ack_handoff` .. `ack_resent`).
* `RowRecovery c' inc'`: the receive tail (`tail`): `close_tail_facts` on
  CLOSE-WAIT / CLOSING / LAST-ACK rows, `open_tail_facts` on ESTABLISHED /
  FIN-WAIT rows from `openTailOut` (with or without a held FIN).
* `RowReads c' inc'`: `go_rowReads`.
* `RowPathCong c' inc'`: `RowPathCong.of_append` (`go_path_keep`, `burst_no_path`).
* `RowSackCong c' inc'`: the ACK stage (`ack_sack`), then `RowSackCong.of_same_hist`
  (`tail`).
-/

/-- The arrival and its reactions are no sends. -/
theorem burst_entries_no_sent {x : Rx} {m : RecvMore} {es : List (Entry Msg)}
    (hes : ∀ e ∈ es, ReactEntry e) :
    ∀ e ∈ (Entry.received x m :: es), ∀ z mm, e ≠ .sent z mm := by
  intro e he z mm
  rcases List.mem_cons.mp he with rfl | he
  · intro h; cases h
  · rcases hes e he with ⟨t, r, rfl⟩ | ⟨t, n, rfl⟩ | ⟨t, c, rfl⟩ | ⟨t, rfl⟩ | ⟨t, y, rfl⟩ <;>
      intro h <;> cases h

/-- Reaction entries do not move `established`. -/
theorem established_append_reaction (a : Agreed) :
    ∀ (tr es : List (Entry Msg)), (∀ e ∈ es, Reaction e) →
      established a (proj (tr ++ es)) = established a (proj tr)
  | tr, [], _ => by rw [List.append_nil]
  | tr, e :: es, q => by
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      established_append_reaction a (tr ++ [e]) es (fun y hy => q y (List.mem_cons_of_mem e hy)),
      established_snoc_reaction a tr e (q e (by simp))]

/-- Reaction entries keep the timer-resent marks: a quiet entry keeps the whole
observer, a loss detection only the timeout bit's partner. -/
theorem timerResentPosition_mark_append_reaction (a : Agreed) (y : UInt32)
    (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e) :
    (timerResentPosition a (tr ++ es) y).2 = (timerResentPosition a tr y).2 :=
  append_reaction_of_snoc (fun tr => (timerResentPosition a tr y).2) (fun tr e r => by
    rcases r with h | ⟨t, z, rfl⟩
    · exact congrArg Prod.snd (timerResentPosition_snoc_quiet a tr e h y)
    · exact TcpLayerTopDataProcRetransObs.timerResentPosition_snoc_mark_unchanged a tr _ y trivial)
    tr es q

/-- Reaction entries with no loss detection are quiet: they keep the timeout bit. -/
theorem timerResentPosition_bit_append_noLoss (a : Agreed) (y : UInt32)
    (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e)
    (nl : ∀ e ∈ es, ∀ t z, e ≠ .lossDetected t z) :
    (timerResentPosition a (tr ++ es) y).1 = (timerResentPosition a tr y).1 := by
  have qe : ∀ e ∈ es, TcpLayerTopRowRecovery.Quiet e := by
    intro e he
    rcases q e he with h | ⟨t, z, rfl⟩
    · exact h
    · exact absurd rfl (nl _ he t z)
  rw [timerResentPosition_append_quiet a tr es qe]

/-- A loss detection among reaction entries clears the timeout bit, and the
entries after it keep it clear. -/
theorem timerResentPosition_bit_append_loss (a : Agreed) (y : UInt32)
    (tr es : List (Entry Msg)) (q : ∀ e ∈ es, Reaction e)
    (hmem : ∃ t z, Entry.lossDetected t z ∈ es) :
    (timerResentPosition a (tr ++ es) y).1 = false := by
  obtain ⟨t, z, hm⟩ := hmem
  obtain ⟨es1, es2, rfl⟩ := List.append_of_mem hm
  rw [show tr ++ (es1 ++ Entry.lossDetected t z :: es2) =
    (tr ++ es1 ++ [Entry.lossDetected t z]) ++ es2 by simp]
  refine timerResentPosition_bit_append_reaction a y _ es2 (fun e he => q e (by simp [he])) ?_
  unfold timerResentPosition
  rw [TcpLayerUser.prefixes_snoc, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- Reaction entries keep the retransmission timeout count at the position the
RTO tracks. -/
theorem retransmissionTimeouts_append_reaction (a : Agreed) (y : UInt32) :
    ∀ (tr es : List (Entry Msg)), (∀ e ∈ es, Reaction e) →
      earliestRtoPosition a tr = some y →
      retransmissionTimeouts a (tr ++ es) y = retransmissionTimeouts a tr y
  | tr, [], _, _ => by rw [List.append_nil]
  | tr, e :: es, q, h => by
    have qe : Reaction e := q e (by simp)
    rw [show tr ++ e :: es = (tr ++ [e]) ++ es by simp,
      retransmissionTimeouts_append_reaction a y (tr ++ [e]) es
        (fun z hz => q z (List.mem_cons_of_mem e hz))
        (by rw [earliestRtoPosition_snoc_reaction a tr e qe]; exact h),
      retransmissionTimeouts_snoc_reaction a tr e qe y h]

/-! ### Upper bounds of the ACK stage's congestion steps (`RowReads.cwnd_le_largest`) -/

theorem open_ack_le_largest {c c' : congestion.Congestion} {bytes una next : U64}
    (h : congestion.open_ack c bytes una next = ok c') (hcw : c.cwnd.val ≤ 1073725440) :
    c'.cwnd.val ≤ 1073725440 := by
  rw [TcpEffect.Congestion.open_ack_eq] at h
  obtain rfl := TcpLayerArrive.ok_inj h
  have grownVal := TcpEffect.Congestion.grown_val c
  unfold TcpEffect.Congestion.openAcked
  split
  · exact hcw
  · split
    · show (TcpEffect.Congestion.grown c _).val ≤ _
      rw [grownVal]; omega
    · split
      · exact hcw
      · show (TcpEffect.Congestion.grown c _).val ≤ _
        rw [grownVal]; omega

/-- CUBIC's `W_est` update ends with `min64 .. LARGEST_WINDOW` whenever cwnd is not zero. -/
theorem cubic_update_est_le_largest {cb cb' : congestion.Cubic} {cwnd mss acked : U64}
    (h : congestion.cubic_update_est cb cwnd mss acked = ok cb') (hpos : cwnd ≠ 0#u64) :
    cb'.w_est.val ≤ 1073725440 := by
  cases (TcpEffect.Congestion.cubic_update_est_effect _ _ _ _ _).mp h with
  | zeroCwnd isZero => exact absurd isZero hpos
  | @updated w_est' _ _ capped =>
    rw [TcpEffect.min64_val capped]
    exact Nat.min_le_right _ _

/-- CUBIC's new ACK outside fast recovery keeps cwnd within the largest window: slow start
and the CUBIC increase end with `min64 .. LARGEST_WINDOW`, the Reno-friendly branch takes
`max(cwnd, W_est)` with `W_est` capped (`cubic_update_est_le_largest`; cwnd > ssthresh there,
so not zero), and the other branches keep cwnd. -/
theorem cubic_new_ack_bounds {c c' : congestion.Congestion} {cb cb' : congestion.Cubic}
    {acked ack rtt now : U64} {app : Bool}
    (h : congestion.cubic_new_ack c cb acked ack rtt now app = ok (c', cb'))
    (hnf : c.recovery ≠ .Fast) (hcw : c.cwnd.val ≤ 1073725440) :
    c.cwnd.val ≤ c'.cwnd.val ∧ c'.cwnd.val ≤ 1073725440 := by
  have grow : ∀ step : U64, c.cwnd.val ≤ (TcpEffect.Congestion.grown c step).val ∧
      (TcpEffect.Congestion.grown c step).val ≤ 1073725440 := by
    intro step
    rw [TcpEffect.Congestion.grown_val]
    omega
  cases (TcpEffect.Congestion.cubic_new_ack_effect c cb acked ack rtt now app (c', cb')).mp h with
  | fast inFast => exact absurd inFast hnf
  | nothing => exact ⟨le_rfl, hcw⟩
  | appLimited => exact ⟨le_rfl, hcw⟩
  | slow => exact grow _
  | @friendly _ _ _ _ _ _ _ avoid _ _ hcb' =>
    have hpos : c.cwnd ≠ 0#u64 := by
      intro z
      have : c.ssthresh.val < c.cwnd.val := avoid
      rw [z] at this
      exact Nat.not_lt_zero _ this
    have hest := cubic_update_est_le_largest hcb' hpos
    show _ ≤ (TcpEffect.greater c.cwnd cb'.w_est).val ∧
      (TcpEffect.greater c.cwnd cb'.w_est).val ≤ _
    rw [TcpEffect.greater_val]
    omega
  | concave => exact grow _
  | flat => exact ⟨le_rfl, hcw⟩

/-- ssthresh after a loss with at most SND.MAX − SND.UNA ≤ 1073741826 octets in flight and
SMSS ≤ 65535 (`lossThresholdFor`: half or seven tenths of the flight, at least 2 SMSS). -/
theorem lossThresholdFor_le (b : Bool) (f m : Nat) (hf : f ≤ 1073741826) (hm : m ≤ 65535) :
    lossThresholdFor b f m ≤ 751619279 := by
  unfold lossThresholdFor lossThreshold
  split <;> omega

/-- A duplicate the ACK check takes into fast recovery, read on the row before the ECN-Echo
step (`cg`): that step keeps `recover`, the recovery state and the duplicate count. -/
theorem dupEntry_of_guard {Bf Rn : Type} {c : conn.Conn Bf Rn} {sg : arrive.Seg} {ack : U64}
    {cg : congestion.Congestion}
    (frame : TcpLayerTopCloseArriveAckSpec.EceAckFrame c.congestion cg)
    (ha : ack = c.send.una) (acked : c.send.iss.val < c.send.una.val)
    (ht : sg.text = 0#usize) (hf : ((sg.flags &&& arrive.FIN) != 0#u8) = false)
    (hl : c.send.una.val < c.send.max.val) (hh : c.has_rx_ack_window = true)
    (hw : c.last_rx_ack_window = sg.window)
    (hg : TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) :
    TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack := by
  have frec := frame.recover_kept
  have frecov := frame.recovery_kept
  have fdup := frame.duplicate_acks_kept
  obtain ⟨g1, g2, g3⟩ := hg
  refine ⟨?_, hh, hw, ?_⟩
  · have hl' : c.send.una < c.send.max := hl
    have acked' : c.send.iss < c.send.una := acked
    simp [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, ha, ht, hf, hl', acked']
  · have r2 := congrArg UScalar.val frec
    have d2 := congrArg UScalar.val fdup
    exact ⟨fun e => g1 (frecov.trans e), d2.symm.trans g2, by
      show c.congestion.recover.val < c.send.una.val - 1
      omega⟩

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

omit hrel hNB hDue hrec hrun hout es hlog hes in
/-- The ACK stage agrees with the received ACK in the log and keeps the
initial send sequence and the send ceiling. -/
theorem ack_snd_after
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).una =
      UInt32.ofNat c2.send.una.val ∧
    (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).iss.isSome = true ∧
    (sndState inc.agreed ((proj (entries inc.log)) ++ [.received x])).nxt =
      UInt32.ofNat c.send.max.val ∧
    c2.send.iss = c.send.iss ∧ c2.send.max = c.send.max := by
  obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨una, iss, nxt, nativeIss, nativeMax, _⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  exact ⟨una, iss, nxt, nativeIss, nativeMax⟩

omit hrel hNB hDue hrec hrun hout es hlog hes in
/-- The Karn marker after the ACK stage is the old one while it is active, and SND.UNA
does not go down (`arrive_ack_with_advancing_karn_spec`,
`arrive_ack_with_nonadvancing_karn_spec`). -/
theorem ack_karn
    (segment : SegRel sg arv.segment) (ackFlag : arv.segment.header.flags.ack = true) :
    (c2.karn.active = true → c2.karn = c.karn) ∧ c.send.una.val ≤ c2.send.una.val := by
  obtain ⟨_, _, _, _, _, synSent⟩ := ack_snd_before hR hRows hslot hst hcs hm henv
  obtain ⟨_, _, _, _, _, _, ack, lifted, una, -, -, -⟩ :=
    TcpLayerTopDataGeneralGoAckSndRow.go_ack_sender_log (x := x) (bufLaw laws) (runsLaw laws)
      henv hm synSent (by rw [hx]; exact segment) (by rw [hx]; rfl)
      (by rw [hx]; exact ackFlag) hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  have mono : c.send.una.val ≤ c2.send.una.val := by
    rw [una]
    split <;> omega
  have inside := TcpEffect.inside_of_go _ _ _ _ hack lifted
  have kept : c2.karn.seq = c.karn.seq ∧ c2.karn.sent_at = c.karn.sent_at ∧
      (c2.karn.active = true → c.karn.active = true) := by
    by_cases adv : c.send.una.val < ack.val
    · obtain ⟨step, final, run, s, t, a⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_advancing_karn_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted inside henv.state
          henv.cold henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una
          henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
          henv.cong henv.rtt_valid henv.rtt_bounded width adv
      rw [hack] at run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      exact ⟨s, t, fun h => (a h).1⟩
    · obtain ⟨step, final, run, kept⟩ :=
        TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_nonadvancing_karn_spec _ _ _ _
          (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted inside henv.state
          henv.cold henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una
          henv.una_le_max (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift
          henv.cong henv.rtt_valid henv.rtt_bounded width adv
      rw [hack] at run
      obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
      exact kept
  obtain ⟨s, t, a⟩ := kept
  refine ⟨fun h => ?_, mono⟩
  show (⟨c2.karn.seq, c2.karn.sent_at, c2.karn.active⟩ : conn.KarnRtt) =
    ⟨c.karn.seq, c.karn.sent_at, c.karn.active⟩
  rw [s, t, h, a h]

/-! ### The ACK stage: the native arms -/

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage, read once: the lifted SEG.ACK inside the acceptable range, the SACK stage
row `r` (`AckSackStage`), the stall facts (`AckStall`), and SND.UNA, SND.MAX and the congestion
state after it (`arrive_ack_with_sack_stage_spec`; an ACK outside the range is a Drop). -/
theorem ack_stage : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
    c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val ∧
    ∃ r, TcpLayerTopCloseArriveAckSyncSpec.AckSackStage mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws) c
        (TcpEffect.ackCongestion c ack).ssthresh r sg ack sack sack_len ∧
      TcpLayerTopCloseArriveAckSyncSpec.AckStall c c2 ack ∧
      c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) ∧
      c2.send.max = c.send.max ∧ c2.congestion = r.congestion ∧ c2.ecn = r.ecn := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, step, result, selected, lifted, out, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_retransmit_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf henv.flight.planning
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at selected
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  have inside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out out (by intro e; cases e)
  obtain ⟨step', c', r, run, -, stage, stall, -, una, smax, cong, ecn2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted inside henv.state henv.cold
      henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at run
  obtain ⟨-, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  exact ⟨ack, lifted, inside.window_low, inside.high, r, stage, stall, una, smax, cong, ecn2⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage keeps our FIN: every `Go` outcome of `arrive_ack_with` leaves `send.fin`
(`arrive_ack_with_sync_total_detail_spec`; only LAST-ACK's FIN-acked arm, a `Drop`, clears it). -/
theorem ack_fin : c2.send.fin = c.send.fin := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, step', c2', hstep', -, hout', hin2, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf henv.flight.planning
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout' (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have a_fa := inRangeFacts.fin_transition
  obtain ⟨hF, hT⟩ := a_fa
  cases hfa : (match c.send.fin with
      | .Sent at' => decide ((if c.send.una.val < ack.val then ack.val else c.send.una.val) > at'.val)
      | _ => false)
  · exact (hF hfa).2.2.2.2.1
  · obtain ⟨hW1, hCl, hLA, hO⟩ := hT hfa
    by_cases s1 : c.state = .FinWait1
    · exact (hW1 s1).2.2.2.2.2.1
    by_cases s2 : c.state = .Closing
    · exact (hCl s2).2.2.2.2.2.1
    by_cases s3 : c.state = .LastAck
    · exact absurd (hLA s3).1 (by intro h; cases h)
    exact (hO s1 s2 s3).2.2.2.2.1

omit hrel hR hRows hNB hDue hslot hst hcs hm henv hack hrun hout x hx es hlog hes in
/-- A CLOSING row whose SYN is unacknowledged is not in fast recovery
(`Fw1SynCong`, FIN-WAIT-1 or CLOSING: `SynUnackedCong.not_fast`). -/
theorem closing_iss_not_fast : c.state = .Closing → c.send.una = c.send.iss →
    c.congestion.recovery ≠ .Fast :=
  fun hcl hu => (hrec.2.1.fw1_syn_cong (Or.inr hcl) hu).1.not_fast

omit hrel hR hNB hDue hcs hack hrun hout x hx es hlog hes in
/-- A row in fast recovery is established: from ISS < SND.UNA (`snd_sync`, the peer's SYN);
at SND.UNA = ISS the row is FIN-WAIT-1 or CLOSING (`syn_una_iss_sync`), neither in fast
recovery (`Fw1SynCong`, `closing_iss_not_fast`). -/
theorem fast_established (fast : c.congestion.recovery = .Fast) :
    established inc.agreed inc.proto = true := by
  by_cases acked : c.send.iss.val < c.send.una.val
  · have hs := (hm.snd_sync hst.four (Nat.lt_of_lt_of_le acked henv.una_le_max)).2.2.2.1
    unfold established
    rw [henv.peer_syn, hs, decide_eq_true acked]
    rfl
  · exfalso
    have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := henv.iss_le_una
      omega)
    rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
    · exact (hrec.2.1.fw1_syn_cong (Or.inl e) same).1.not_fast fast
    · exact closing_iss_not_fast hrec e same fast

omit hrel hR hNB hDue hcs hrun hout x hx es hlog hes in
/-- **Limited Transmit's octets across an ACK that neither advances nor enters fast
recovery.** On the ACK path only `clear_limited_transmit` writes `limited_sent`: on
`duplicate`'s fast retransmit (`DuplicateAckEntry`, excluded by `noDup`) and on the SACK loss
entry (which moves the row from no recovery to fast recovery, excluded by `recovery`). So the
ACK keeps it: past SND.UNA = ISS by `same_ack_quiet_cong`'s `ColdFrame`; at SND.UNA = ISS
(FIN-WAIT-1 or CLOSING, where no duplicate is counted) by `fw1_iss_dup_cong`. Witness:
the native test `ack_limited_nonadv` (`ack_stage_records.rs`). -/
theorem ack_limited_nonadv {ack : U64} (lifted : seq.lift_seq c.send.una sg.ack = ok ack)
    (lo : c.send.una.val - c.send.max_window.val ≤ ack.val) (nadv : ack.val ≤ c.send.una.val)
    (noDup : ¬ TcpLayerTopCloseArriveAckSyncSpec.DuplicateAckEntry c sg ack)
    (recovery : c2.congestion.recovery = c.congestion.recovery) :
    c.send_cold.limited_sent.val ≤ c2.send_cold.limited_sent.val := by
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  by_cases acked : c.send.iss.val < c.send.una.val
  · obtain ⟨cg, hframe, -, -, -, hcold⟩ :=
      TcpLayerTopDataGeneralGoSameAckCong.same_ack_quiet_cong
        (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
        (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) henv.sacked unaLimit
        henv.cong henv.cold (Nat.le_trans henv.iss_lo henv.iss_le_una)
        (Nat.le_of_lt henv.max_lim) henv.state hack lifted nadv recovery
    have quiet : ¬ (ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window ∧
        TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg c.send.una) := by
      rintro ⟨ha, ht, hf, hl, hh, hw, hg⟩
      exact noDup (dupEntry_of_guard hframe ha acked ht hf hl hh hw hg)
    have kept := (hcold quiet).2.2.2.2.2.2
    exact Nat.le_of_eq (congrArg UScalar.val kept).symm
  · have same : c.send.una = c.send.iss := UScalar.eq_of_val_eq (by
      have := henv.iss_le_una
      omega)
    have closeRow : c.state = .FinWait1 ∨ c.state = .Closing := by
      rcases (hRows.syn_una_iss_sync at_ c hslot hst.four).2 same with e | e | e | e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · rcases henv.state with s | s | s | s | s | s <;> rw [s] at e <;> cases e
      · exact Or.inl e
      · exact Or.inr e
    have max2 : c.send.max.val ≤ c.send.iss.val + 2 := by
      rcases closeRow with e | e
      · exact TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_max_le hRows hslot hm e same
      · exact TcpLayerTopHandshakeSynRecvGoCong.iss_max_le_of_no_text hRows hslot hst.four
          (hrec.2.1.closing_no_text e same) same
    have hsd : c.send_cold.sack_dups.val < 3 := by
      by_cases hlt : c.send.iss.val < c.send.max.val
      · have hnsyn : (sndState inc.agreed (proj (entries inc.log))).synAcked = false := by
          change (sndState inc.agreed inc.proto).synAcked = false
          rw [(hm.snd_sync hst.four hlt).2.2.2.1, same]; simp
        have hle := (hrec.2.2.2.sack_dups hst.four).le
        rw [TcpLayerTopHandshakeSynRecvGoCong.sackDupAcks_zero_of_not_synAcked _ _ hnsyn] at hle
        omega
      · have h0 := hrec.2.2.2.sack_dups_idle hst.four (by rw [same]; omega)
        rw [h0]; decide
    obtain ⟨-, -, -, -, kept, -⟩ := TcpLayerTopHandshakeSynRecvGoCong.fw1_iss_dup_cong (runsLaw laws)
      hack closeRow same henv.sacked henv.cong henv.max_lim henv.una_le_max max2 lifted lo nadv hsd
    exact Nat.le_of_eq (congrArg UScalar.val kept).symm

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun x hx es hlog hes in
/-- The RTO estimate after the ACK stage: the processed row's (`ProcOut.rto_est`, the run's
own sample), which the receive tail keeps (`TailKeep.rtt`). -/
theorem ack_rtoEst (k : TailKeep c2 c') : RtoEst c2 inc' := by
  intro _
  rw [← k.rtt]
  exact hout.rto_est (go_four hout)

/-! ### Whole-step reads and path -/

/-! ### `RowReads c' inc'`: one lemma per field the step can change

The fields that read only SYN-SENT / SYN-RECEIVED rows hold because the final
row is past SYN-RECEIVED (`tail`); `shift_off` from the agreement kept. Witness
for every field: the
labelled groups `go_<field>` in `every_open_state_every_arrival`. -/

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout hx hes in
/-- The log after the step: the arrival, then the burst's `cwndReduced`
reactions (`hlog`). -/
theorem go_proto : inc'.proto = inc.proto ++ [.received x] ++ proj es := by
  show proj (entries inc'.log) = proj (entries inc.log) ++ _ ++ _
  rw [hlog, TcpLayerTopDataRfc.proj_append, List.append_assoc]
  rfl

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout hx in
/-- The arrival and its `cwndReduced` reactions send no segment: our SYNs in the log are kept. -/
theorem go_ourSyns : ourSyns inc'.proto = ourSyns inc.proto := by
  rw [go_proto x es hlog, TcpLayerTopDataGeneralGoAdvRow.ourSyns_cwnd _ _
    (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)]
  unfold ourSyns
  rw [TcpLayerTopDataGeneralGoSameAckFields.txs_snoc_rx]

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hack hrun hx in
/-- The arrival and its reactions owe no new <SYN,ACK>: the peer's SYN is in the log
before them (`mem_snoc_received_synced`, `owedReplies_cwnd`). -/
theorem go_owedSynAck : Reply.synAck ∈ owedReplies inc'.agreed inc'.proto →
    Reply.synAck ∈ owedReplies inc.agreed inc.proto := by
  intro hm'
  rw [go_agreed henv hout, go_proto x es hlog,
    TcpLayerTopRowSynUnacked.owedReplies_cwnd _ _ _
      (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)] at hm'
  exact TcpLayerTopRowSynUnacked.mem_snoc_received_synced
    (TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ henv.phase)
    (fun _ => by simp [passiveSynRetry, relistens, henv.phase]) hm'

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hack hrun hout x hx es hlog hes in
/-- The old row is not in TIME-WAIT (an open row). -/
theorem go_old_ntw : c.state ≠ .TimeWait := by
  rcases henv.state with e | e | e | e | e | e <;> rw [e] <;> exact fun h => by cases h

omit hrel hR hNB hDue hcs hm henv hack hrun hout x hx es hlog hes in
/-- No keep-alive counted unanswered after the step (`reads_probes_zero`; with
the idle machinery off, keep-alives are off: the slot's idle clause). -/
theorem go_probesZero (gk : TcpLayerTopOpenGoReads.GoKeeps c c') : c'.probes_unanswered = 0#u8 :=
  TcpLayerTopOpenGoReads.reads_probes_zero gk hst.four hrec.2.1
    (fun hid => ((hRows.slot_wf at_ c hslot).idle_off_iff.mp hid).1)

omit hrel hR hNB hDue hcs hm henv hack hrun hout x hx es hlog hes in
/-- Keep-alive off: no probe unanswered (`go_probesZero`). -/
theorem go_kaOffProbes (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    HasFourTuple c'.state → c'.keep_alive_ms = seq.FAR → c'.probes_unanswered = 0#u8 :=
  fun _ _ => go_probesZero hRows hslot hst hrec gk

omit hrel hR hNB hDue hcs hm henv hack hrun hout x hx es hlog hes in
/-- TIME-WAIT: no probe unanswered (`go_probesZero`). -/
theorem go_twProbesZero (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    c'.state = .TimeWait → c'.probes_unanswered = 0#u8 :=
  fun _ => go_probesZero hRows hslot hst hrec gk

omit hrel hR hRows hNB hDue hslot hcs hm henv hack hrun hout x hx es hlog hes in
/-- ECN off: no ECN-Echo owed (`reads_ecnOffQuiet`: `tailEcn` sets it only with ECN on). -/
theorem go_ecnOffQuiet (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    HasFourTuple c'.state → c'.agreed.ecn = conn.Ecn.Off → c'.ecn.ece_owed = false :=
  TcpLayerTopOpenGoReads.reads_ecnOffQuiet gk hst.four hrec.2.1

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec henv hack hrun hout x hx es hlog hes in
/-- TIME-WAIT: no hand-off pending (`reads_twNoHandoff`, the final row's recovery record). -/
theorem go_twNoHandoff (hrc : RowRecovery c' inc') :
    c'.state = .TimeWait → c'.retrans.first_handoff = conn.FirstHandoff.None :=
  TcpLayerTopOpenGoReads.reads_twNoHandoff hrc

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hx hes in
/-- The challenge budget kept, the clock kept, the log appended (`reads_challengeSync`). -/
theorem go_challengeSync (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    HasFourTuple c'.state → c'.challenge.window_ms.val ≤ c'.now.val ∧
    ∀ (rb : Usize) (key : Std.Array U8 32#usize), c'.challenge.count.val ≤
      TcpLayerTopDataRfcRx.challengeCountSince (tcpLocalConfigOf rb deviceMtu key) inc'.agreed
        (entries inc'.log) c'.challenge.window_ms.val :=
  TcpLayerTopOpenGoReads.reads_challengeSync gk hst.four hrec.2.1 (go_agreed henv hout) hlog

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hx in
/-- The probe mark kept, no segment sent by the step (`reads_probeSync`, `eff_received_cwnd`). -/
theorem go_probeSync (gk : TcpLayerTopOpenGoReads.GoKeeps c c') : HasFourTuple c'.state →
    (c'.retrans.probe_seen = true ↔
      ((withPrefix inc'.proto).any fun pe => match pe.2 with
        | .sent x => isEffProbe inc'.agreed pe.1 x.seg | _ => false) = true) ∧
    (c'.probe_answered = conn.Answered.Yes → c'.retrans.probe_seen = true) :=
  TcpLayerTopOpenGoReads.reads_probeSync gk hst.four hrec.2.1
    (by rw [go_agreed henv hout, go_proto x es hlog ]
        exact TcpLayerTopOpenGoReads.eff_received_cwnd
          (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes))

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hout x hx es hlog hes in
/-- SND.UNA only rises past ISS, ISS and the probe mark kept (`reads_synUnseen`). -/
theorem go_synUnseen (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    c'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynUnackedUnseen c' :=
  TcpLayerTopOpenGoReads.reads_synUnseen gk hst.four
    (go_old_ntw henv  ) hrec.2.1 henv.iss_le_una

omit hrel hR hRows hNB hDue hslot hcs hm hack hrun hx in
/-- The old log's owed head, appended past the peer's SYN (`reads_synackHead`). -/
theorem go_synackHead :
    HasFourTuple c'.state → c'.state ≠ .TimeWait → TcpLayerTopRowSynUnacked.SynAckOwedHead inc' :=
  TcpLayerTopOpenGoReads.reads_synackHead hst.four (go_old_ntw henv  ) hrec.2.1
    (go_agreed henv hout) (x := x) (ws := proj es)
    (by rw [go_proto x es hlog])
    (TcpLayerTopHandshakeSynRecvEndNextResumed.peerSyn_isSome_of_synchronized _ _ henv.phase)
    (fun _ => by simp [passiveSynRetry, relistens, henv.phase])
    (TcpLayerTopDataGeneralGoAckObs.cwndOnly_proj hes)

omit hrel hR hRows hNB hDue hslot hcs hm henv hrun hout x hx es hlog hes in
/-- An open-state arrival keeps the probe marker while SND.UNA can advance. -/
theorem go_probe_order (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    c'.retrans.probe_at = seq.FAR ∨
      c'.send.iss.val < c'.send.una.val ∧ c'.retrans.probe_at.val ≤ c'.send.una.val := by
  have probe : c'.retrans.probe_at = c.retrans.probe_at := by
    rw [k.retrans]
    exact TcpLayerArrive.arrive_ack_with_go_probe_at _ _ _ _ c c2 sg sack sack_len hack
  exact probeOrd_of_una_up (hrec.2.1.cwnd_floor hst.four).2.2 gk.iss probe gk.una_le

omit hrel hR hRows hNB hDue hslot hcs hm hrun hout x hx es hlog hes in
/-- `RowReads.fin_past_iss` of the final row: the ACK stage keeps our FIN (`ack_fin`) and SND.MAX
(`ack_stage`), the step keeps ISS (`GoKeeps.iss`) and the tail the send state (`TailKeep`). -/
theorem go_finPastIss (k : TailKeep c2 c') (gk : TcpLayerTopOpenGoReads.GoKeeps c c') :
    FinPastIss c' := by
  obtain ⟨-, -, -, -, -, -, -, -, smax, -⟩ := ack_stage henv hack
  exact TcpLayerTopRowReads.finPastIss_of_same hrec.2.1.fin_past_iss (fun _ => hst.four)
    (by rw [k.send]; exact ack_fin henv hack) gk.iss (by rw [k.send]; exact smax)

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage keeps SMSS (`TcpLayerTopOpenGoReads.ack_mss`: `open_ack`,
`duplicate`, `enter_sack_recovery`, `handle_ece` write cwnd / ssthresh /
recover, not `mss`). -/
theorem ack_mss : c2.congestion.mss = c.congestion.mss :=
  TcpLayerTopOpenGoReads.ack_mss (bufLaw laws) (runsLaw laws) henv hack

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK stage with its `after_ack` run (`arrive_ack_with_sack_stage_spec`). -/
theorem ack_stage_after : ∃ ack : U64, seq.lift_seq c.send.una sg.ack = ok ack ∧
    ack.val ≤ c.send.max.val ∧
    ∃ r, TcpLayerTopCloseArriveAckSyncSpec.AckSackStage mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst (runsLaw laws) c
        (TcpEffect.ackCongestion c ack).ssthresh r sg ack sack sack_len ∧
      arrive.Conn.after_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst r = ok (.Go, c2) ∧
      c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) := by
  obtain ⟨ack, lifted, -, hi, -⟩ := ack_stage henv hack
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨step', c', r, run, after, stage, -, -, una, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sack_stage_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len ack lifted
      (TcpEffect.inside_of_go _ _ _ _ hack lifted) henv.state henv.cold
      henv.send_buf henv.flight.planning henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  rw [hack] at run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj run)
  exact ⟨ack, lifted, hi, r, stage, after, una⟩

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- SND.NXT across the ACK stage (`arrive_ack_with_sync_total_spec`): it never goes down, and it
goes up only to an advancing ACK, which moves SND.UNA with it. -/
theorem ack_next :
    c.send.next.val ≤ c2.send.next.val ∧
      (c2.send.next.val ≤ c.send.next.val ∨ c2.send.next.val ≤ c2.send.una.val) := by
  have width : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := henv.flight_le
    rcases System.Platform.numBits_eq with h | h <;> rw [h] <;> omega
  have unaLimit : c.send.una.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.una_le_max henv.max_lim
  have issLimit : c.send.iss.val < seq.LIMIT.val :=
    Nat.lt_of_le_of_lt henv.iss_le_una unaLimit
  obtain ⟨ack, lifted, -, -, -, -, -, una, -, -⟩ := ack_stage henv hack
  obtain ⟨ack', step', c2', hstep', lifted', -, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len henv.state henv.cold henv.send_buf henv.flight.planning
      henv.sacked henv.iss_lo issLimit henv.iss_le_una henv.una_le_max
      (Nat.le_of_lt henv.max_lim) unaLimit henv.next_lim henv.send_shift henv.cong
      henv.rtt_valid henv.rtt_bounded width
  have e1 : ack' = ack := TcpLayerArrive.ok_inj (lifted'.symm.trans lifted)
  subst e1
  rw [hack] at hstep'
  obtain ⟨-, e2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst e2
  have hnext := (hin (TcpEffect.inside_of_go _ _ _ _ hack lifted)).next_after
  rw [hnext, una]
  split_ifs with h1 h2 <;> simp only [UScalar.lt_equiv] at * <;> omega

omit hrel hR hRows hNB hDue hslot hst hcs hm hrec hrun hout x hx es hlog hes in
/-- The ACK transaction keeps ownership, the release setting and the FIN. -/
theorem ack_go_release_frame :
    c2.orphaned = c.orphaned ∧ c2.settings = c.settings ∧ c2.send.fin = c.send.fin := by
  obtain ⟨_, _, _, input, stage, run, _⟩ := ack_stage_after henv hack
  obtain ⟨_, _, _, _, facts⟩ := stage
  obtain ⟨_, _, _, _, _, _, settings, owner, fin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.after_ack_congestion_frame _ _ _ _ input run
  exact ⟨owner.trans facts.row_owner, settings.trans facts.row_settings, (fin rfl).trans facts.row_fin⟩

omit hrel hNB hDue hrec hack hrun in
/-- The processed ACK can establish the connection by advancing SND.UNA. -/
theorem ack_established (notSyn : arv.segment.header.flags.syn = false)
    (ackFlag : arv.segment.header.flags.ack = true) :
    established inc'.agreed inc'.proto =
      (established inc.agreed inc.proto || acksNew inc.agreed inc.proto x) := by
  have reactions : ∀ e ∈ es, Reaction e := fun e he => reaction_of_react (hes e he)
  have agreed := go_agreed henv hout
  have logAfter : entries inc'.log = (entries inc.log ++ [Entry.received x m]) ++ es := by
    rw [hlog]; simp
  have noSyn : x.seg.header.flags.syn = false := by rw [hx]; exact notSyn
  have isAck : x.seg.header.flags.ack = true := by rw [hx]; exact ackFlag
  have processed : x.d.action = .process := by rw [hx]; rfl
  have sent := (ack_snd_before hR hRows hslot hst hcs hm henv).2.2.2.2.2
  change established inc'.agreed (proj (entries inc'.log)) = _
  rw [agreed, logAfter, established_append_reaction _ _ _ reactions, TcpLayerTopDataRfc.proj_append]
  exact TcpLayerTopDataGeneralGoAckSndRow.established_after_processed_ack henv hm hst.four
    sent noSyn isAck processed

end Go
end TcpLayerTopOpenGoRowRecords
