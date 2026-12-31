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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Assembly.Phase3Close
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.HandleEceRearmHeld
import TcpLayer.Lemmas.Close.Arrive.Ack.Spec.IngestSackBlocksTotalSpec
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Deadlines
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Stages.AckStall
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.CcSpec.CubicKMsTotalSpec
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Classes.NonadvFinKept
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Fields.GenMonoProc
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.TailAny.CloseTailAny
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTimingFields
import TcpLayer.Lemmas.Close.Arrive.Closing.Go.Timing.CloseGoTsSync
import TcpLayer.Lemmas.Close.Arrive.Open.FinRfc.StalledSinceSnocReceived
import TcpLayer.Lemmas.Close.Arrive.PeerFin.Residual.Ecn.PeerFinEntryEcnSync
import TcpLayer.Lemmas.Close.Arrive.Spec.ArriveOpenWithReopenZeroMss
import TcpLayer.Lemmas.Close.Arrive.Spec.StampBytes
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.DupCaps.ClearLimitedTransmitTotal
import TcpLayer.Lemmas.Close.Arrive.Una.Spec.Inner.AdvanceUnaTimers
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Quiet.Inputs.EstAdvCubicSync
import TcpLayer.Lemmas.Data.Arrive.Quiet.Residual.TailAckKeepOfGeometry
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Env.Trace
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.AfterAckEst
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncOfAckViewCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Cc.AdvCongSyncSliceCc
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Entry.SameAckEntryFacts
import TcpLayer.Lemmas.Data.General.Go.Adv.Cong.Recovery.AdvCongSyncSliceFast
import TcpLayer.Lemmas.Data.General.Go.Adv.React.AdvSettle
import TcpLayer.Lemmas.Data.General.Go.Adv.React.ProcOutOfAdv
import TcpLayer.Lemmas.Data.General.Go.Idle
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Out
import TcpLayer.Lemmas.Data.General.Go.React.Cong.AckCong
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Iff
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Dup.Quiet
import TcpLayer.Lemmas.Data.General.Go.React.Cong.Frames
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SackEntry
import TcpLayer.Lemmas.Data.General.Go.React.Cong.SameAck.Congestion
import TcpLayer.Lemmas.Data.General.Go.React.SameAckTailKarn
import TcpLayer.Lemmas.Data.General.Go.RttInputs.RttInputsCore
import TcpLayer.Lemmas.Data.General.Go.SameAck.Cong.RefreshColdMaskCold
import TcpLayer.Lemmas.Data.General.Go.SameAck.Entry
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Cut
import TcpLayer.Lemmas.Data.General.Go.SameAck.Fields.Tail
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.Recv.RxPayloadProcInc
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.Proc.Burst.DuplicateLossObservations
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Row.Path
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Sack
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.Closed.Rx
import TcpLayer.Lemmas.Timers.Tick.Rto.Ok.RetransmitsOfPlan
import TcpLayer.Effect.Arrive.Has
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataHostBurst
open TcpLayerTopDataGeneralOpenBranch
open TcpLayerTopDataGeneralProcEvs TcpLayerTopDataGeneralProcRow
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
open TcpLayerTopDataGeneralGoLog (procInc)
open TcpLayerTopDataGeneralGoTextRecv (ecnOn)
open TcpLayerTopDataGeneralGoReact (Reaction ReactionStep)
open TcpLayerTopDataGeneralGoAdvReact (AdvReactionOk burstEs advRest)
open TcpLayerTopDataGeneralGoRttInputs (sampOf rttOf)
open TcpLayerTopDataGeneralGoSameAckFields (eceCut)
open TcpLayerTopFrame (Fld)
open TcpLayerTopDataGeneralGoAckObs (ReactEntry)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopCloseArriveClosingGoClasses

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Classes

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)}
  {h : List LayerEv} {now : U64} {at_ : Usize} {c c2 c' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg} {rs : ReceiveState}
  {net : Network} {bts : Bytes} {arv : Arrival} {m : RecvMore} {sg : arrive.Seg} {bytes : Slice U8}
  {netR : fictionet_proto_tcp.segment.Network} {decoded : fictionet_proto_tcp.segment.Decoded}
  {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
  {ack : U64} {tv : U32}

set_option hygiene false in
local notation "CTX" => Ctx mem laws config key cookieKey deviceMtu s s' cs l h now at_ c c2 c' init inc rs net bts arv
  m sg bytes netR decoded sack sack_len ce ack tv

set_option hygiene false in
local notation "OUT" => Out mem laws (config.places (slotRecordId at_ c)) key cookieKey deviceMtu s' l at_ c c' inc net bts arv m sg ack tv

set_option hygiene false in
local notation "X" => xOf (runsLaw laws) c bts arv sg ack tv

set_option hygiene false in
local notation "NM" => slotRecordId at_ c

/-- **The third duplicate ACK enters fast recovery** on a CLOSING or LAST-ACK row with ISS <
SND.UNA: the ACK stage's duplicate outcome (`close_go_stage`, `AckDuplicateOutcome`) under
`DuplicateFirstGuard`, which the ACK check's row keeps. -/
theorem close_go_third_fast (H : CTX) (hiu : c.send.iss.val < c.send.una.val) {ack0 : U64}
    (hl0 : seq.lift_seq c.send.una sg.ack = ok ack0)
    (hthird : ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
      c.send.una.val < c.send.max.val ∧
      TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) :
    c2.congestion.recovery = .Fast := by
  obtain ⟨atUna, empty, noFin, flight, guard⟩ := hthird
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  obtain ⟨ack1, r, hl1, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hdup⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      (H.st) (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hl0] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  obtain ⟨before, bu, bm, bi, -, hg, hout, hc2, -⟩ := hdup (by rw [atUna]; exact Nat.lt_irrefl _)
  rw [hc2]
  refine (hout.2.2.2.1 ?_ (hg.mpr guard)).2.2.2.2.1
  simp only [TcpLayerTopCloseArriveAckSyncSpec.duplicateAckTest, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨by rw [bu]; exact atUna, empty⟩, by simp [noFin]⟩, ?_⟩, ?_⟩
  · rw [bm, bu]; exact flight
  · rw [bu, bi]; exact hiu

/-- **The Karn marker an advancing ACK clears is covered** (`w_karn_covered` of
`close_go_timing_fields` on a CLOSING or LAST-ACK row; the ESTABLISHED twin is
`TcpLayerTopDataGeneralGoRttInputs.karn_covered_open`). -/
theorem close_go_karn_covered (H : CTX) (hiu : c.send.iss.val < c.send.una.val) :
    ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 → c.send.una.val < ack0.val →
      c'.agreed.stamps = .Off → c'.karn.active = false → c.karn.active = true →
      c.karn.seq.val ≤ ack0.val := by
  intro ack0 hl0 hadv off cleared wasActive
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hcwfin : c.state = .CloseWait → ∀ at' : U64, c.send.fin ≠ .Sent at' := by
    exact ctx_cw_fin H
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨ack1, r, hl1, hack_le, -, -, -, -, -, -, hagreed, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTiming.close_go_stage (bufLaw laws) (runsLaw laws) H.env
      hst3 (ctx_recv_fin H) hcwfin hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  rw [hl0] at hl1
  obtain rfl := TcpLayerArrive.ok_inj hl1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hkarn : c'.karn = c2.karn := by rw [hshape]
  have offBefore : c.agreed.stamps = .Off := by rw [← hagreed]; exact off
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  have hst6 : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have kept := TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_karn_kept _ _ _ _
    (bufLaw laws) (runsLaw laws) c sg sack sack_len ack0 H.env.cold H.env.send_buf H.env.flight.planning H.env.sacked
    H.env.iss_lo
    (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
    H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
    (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
    H.env.cong H.env.rtt_valid H.env.rtt_bounded hflight c2 hst6 hiu hadv hack_le hl0 H.go
  by_contra covered
  have active := kept offBefore wasActive (Nat.lt_of_not_le covered)
  rw [← hkarn, cleared] at active
  cases active

/-- Outside fast recovery after the ACK check the arrival is no third duplicate ACK
(`close_go_third_fast`), so no loss reaction follows the receive's own. -/
theorem no_third (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (optCong : Option CongestionVars) (emit : Bool) :
    ∀ ack0 : U64, seq.lift_seq c.send.una sg.ack = ok ack0 → ¬ c.send.una.val < ack0.val →
      (ack0 = c.send.una ∧ sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧
        TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window) →
      ∃ (optUrg : Option Nat) (reduced : Bool),
        es2Of (X).t optCong emit [] = TcpLayerTopDataProcBurst.optEntry optUrg
          (fun n => Entry.report c.now.val (.urgent n)) ++
          TcpLayerTopDataGeneralGoReact.lossSuffix c c2 c.now.val reduced :=
  fun _ hl0 _ h3 => absurd (close_go_third_fast H hiu hl0 h3) hnf2

/-! ### Class A: an advancing ACK outside fast recovery, no SACK entry, no ECN-Echo cut -/

open TcpLayerTopDataGeneralGoSameAckCong (ColdKeep) in
/-- **The ACK check and receive tail of class A**: the receive tail keeps the ACK check's
congestion state, send side, ends, agreed options, cold loss fields and ACK-window fields
(`close_tail_any`), and the processed receive moves the native and the spec's SND.UNA to the
lifted ACK (`close_go_snd_sync`). -/
theorem adv_tail (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) :
    c'.congestion = c2.congestion ∧
      (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val ∧
      ack.val ≤ c.send.max.val ∧ c'.ends = c2.ends ∧
      c'.has_rx_ack_window = c2.has_rx_ack_window ∧
      c'.last_rx_ack_window = c2.last_rx_ack_window ∧ c'.send = c2.send ∧
      c'.agreed = c2.agreed ∧ ColdKeep c2 c' ∧ c'.send.una = ack := by
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  have hrfin := ctx_recv_fin H
  have hverd := ctx_verd H
  -- the receive tail keeps the ACK check's row's state, send side and congestion state
  obtain ⟨-, hst2, hst', -, -, -, -, -, hsend', hagr', -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      hrfin hseg H.rst H.syn H.ackf hverd H.go H.run
  have hkeep : c'.congestion = c2.congestion := by rw [hshape]
  -- the ACK check's send side
  have hfl : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨a0, st0, r0, hs0, hl0, ho0, hi0, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec _ _ _ _
      (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold H.env.send_buf H.env.flight.planning
      H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded hfl
  rw [H.go] at hs0
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hs0)
  rw [H.lift] at hl0
  obtain rfl := TcpLayerArrive.ok_inj hl0
  have hrngInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out ho0 (by intro h; cases h)
  have hrng : c.send.una.val - c.send.max_window.val ≤ ack.val ∧ ack.val ≤ c.send.max.val :=
    hrngInside.window_range
  have iss2 : c2.send.iss = c.send.iss := (hi0 hrngInside).iss_kept
  have una2 : c2.send.una = (if c.send.una.val < ack.val then ack else c.send.una) :=
    (hi0 hrngInside).una_after
  have max2 : c2.send.max = c.send.max := (hi0 hrngInside).max_kept
  have hc'una : c'.send.una = ack := by rw [hsend', una2]; simp [hadv]
  have hc'im : c'.send.iss.val < c'.send.max.val := by
    rw [hsend', iss2, max2]; exact Nat.lt_of_lt_of_le hiu H.env.una_le_max
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  -- the receive acknowledges new data
  have hshift := TcpLayerTopDataGeneralEnvTrace.snd_shift_of_slot H.reads
    (by rcases H.st with h0 | h0 | h0 <;> simp [h0]) hlast H.match0 hiu H.env.una_le_max
  have hsnd := TcpLayerTopCloseArriveClosingGoFields.close_go_snd_sync (bufLaw laws) (runsLaw laws)
    (l' := l) (nm' := NM) (m := m) (x := X) (es := []) H.env H.match0 hst3 hrfin (Or.inl hiu)
    hshift hseg H.rst H.syn H.ackf hverd rfl rfl H.go H.run (fun _ h0 => nomatch h0)
  dsimp only [Fld.holds] at hsnd
  have hunaq : (sndState inc.agreed (inc.proto ++ [.received X])).una = UInt32.ofNat ack.val := by
    have h1 := (hsnd hft' hc'im).2.1
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc inc X m [],
      show proj ([] : List (Entry Msg)) = [] from rfl, List.append_nil, hc'una] at h1
    exact h1
  exact ⟨hkeep, hunaq, hrng.2, by rw [hshape], by rw [hshape], by rw [hshape], hsend', hagr',
    ColdKeep.of_eq (by rw [hshape]), hc'una⟩

#print axioms adv_tail

/-- `AdvReactionOk` of class A: `adv_open_reaction_ok_any` with the receive tail of `adv_tail`
(`close_tail_any`). -/
theorem classA_reaction (H : CTX) (hA : ClassA c c2 sg ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) X m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none (some (congOf c')) false (inc.own.any Ev.isRebuilt) := by
  obtain ⟨hiu, hnf, hnf2, hncut, hadv⟩ := hA
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨hkeep, -, -, -, -, -, hsend, -⟩ := adv_tail H hiu hadv
  exact TcpLayerTopDataArriveQuietResidual.adv_open_reaction_ok_any none H.rel H.reads H.rows H.slot H.cs_nm H.match0 H.recs H.env
    H.now_eq hseg H.syn H.ackf H.net_eq H.dst H.src H.ret H.go hkeep hsend hiu H.lift hadv
    H.tsval hnf (fun h0 => hnf2 h0.1) hncut

/-- `cong_sync` of the processed row, class A. -/
theorem classA_cong (H : CTX) (hA : ClassA c c2 sg ack) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) := by
  obtain ⟨hiu, hnf, hnf2, hncut, hadv⟩ := hA
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨hkeep, hunaq, -, hends, hhas, hlastw, hsend, hagr, hcold, -⟩ :=
    adv_tail H hiu hadv
  have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')])) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [heq]
  by_cases hece : c.agreed.ecn = .On ∧ (X).seg.header.flags.ece = true
  · exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_ece (bufLaw laws)
      (runsLaw laws) H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
      hhas hlastw hiu rfl H.lift hadv hunaq hnf hece.1 hece.2 hnf2
  · have hnoece : c.agreed.ecn = .Off ∨ (X).seg.header.flags.ece = false := by
      cases h1 : c.agreed.ecn
      · exact Or.inl rfl
      · cases h2 : (X).seg.header.flags.ece
        · exact Or.inr rfl
        · exact (hece ⟨h1, h2⟩).elim
    exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_cc (bufLaw laws)
      (runsLaw laws) H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
      hhas hlastw hiu rfl H.lift hadv hunaq hnf hnoece hnf2

/-- `ecn_sync` of the processed row, class A: `peerFin_adv_ecn_sync` (CLOSING and LAST-ACK, the ACK
of our FIN in CLOSING included), the record `optCwnd (decide (eceCut c sg))` after it. The closing tail's
ECN state is `tailEcnCe c2 sg (rxInWin && ce)` (`close_tail_any`); the RTO bound is the processed
row's `rto_sync` (`close_go_timing_fields`, passed in by `out_of_parts`). With an ECN-Echo cut
(`emitCwndRed = decide (eceCut c sg)`) the connection may mark (`hmay`). -/
theorem adv_ecn_cut (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hmay : eceCut c sg → ecnMayMark inc.proto = true)
    (hrto : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [])) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) []) := by
  have hrec : TcpLayerTopRowsInvPlus.LiveRecords deviceMtu (runsLaw laws) c inc :=
    H.recs
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  obtain ⟨-, hst2, hst', -, hrtt', -, -, -, -, -, -, -, -, -, -, htimers, -, hshape, -, hecnS, hece', -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  obtain ⟨-, hunaq, -, -, -, -, hsend, hagr, -⟩ := adv_tail H hiu hadv
  -- the reduction marker's facts (clause 11): the row stays out of SYN-SENT, our FIN (if sent)
  -- lies past ISS and below SND.MAX, and the tail keeps the ACK check's cwnd
  have hsynS : c'.state ≠ .SynSent := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hfinmax : ∀ at' : U64, c.send.fin = conn.Fin.Sent at' → at'.val < c.send.max.val := by
    intro at' hs
    rcases H.st with h0 | h0 | h0
    · exact absurd hs (ctx_cw_fin H h0 at')
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inl h0) at' hs).2
      omega
    · have := (TcpLayerTopDataGeneralGoTakesText.close_fin_flight H.reads H.rows H.slot H.cs_nm
        H.match0 (Or.inr (Or.inl h0)) at' hs).2
      omega
  have hkeepC : c'.congestion = c2.congestion := by rw [hshape]
  have hrb := TcpLayerTopDataArriveQuietInputs.open_go_records_bundle (now := c.now) (bts := bts)
    (arv := arv) (m := m) (sg := sg) H.rel H.reads H.rows H.slot (H.st.imp_left fun hcw => by rw [hcw]; trivial) H.cs_nm
    H.match0 hrec H.net_eq H.syn
  -- the closing tail's ECN state is the CE and `<CWR>` steps on the ACK check's
  have hecn' : c'.ecn = TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe c2 sg
      (rxInWin c arv.segment && ce) := by
    have htl : ∃ b, TcpLayerTopDataGeneralGo.tailEcn c2 sg = { c2.ecn with ece_owed := b } := by
      unfold TcpLayerTopDataGeneralGo.tailEcn
      split
      · exact ⟨false, rfl⟩
      · exact ⟨c2.ecn.ece_owed, rfl⟩
    obtain ⟨b, hb2⟩ := htl
    have hb : TcpLayerTopDataGeneralGo.ecnB c2.agreed.ecn = ecnOn c2 := by
      unfold TcpLayerTopDataGeneralGo.ecnB ecnOn
      cases c2.agreed.ecn <;> rfl
    rw [hecnS, hece']
    unfold TcpLayerTopDataGeneralGoSameAckFields.tailEcnCe
    rw [hb, hb2]
    cases h1 : (rxInWin c arv.segment && ce && ecnOn c2)
    · simp only [Bool.false_eq_true, ↓reduceIte]
    · simp only [↓reduceIte]
  -- the CE mark honored: in the window, with ECN on
  have hcex : (X).d.ceHonored = ((rxInWin c arv.segment && ce) && ecnOn c) := by
    show (arv.ce && rxInWin c arv.segment && ecnOn c) = _
    unfold ecnOn
    cases hE : c.agreed.ecn with
    | Off => cases arv.ce <;> cases rxInWin c arv.segment <;> cases ce <;> rfl
    | On =>
      have hce : ce = arv.ce :=
        Bool.eq_iff_iff.mpr ⟨fun h0 => H.ce_arv h0, fun h0 => H.ce_back h0 hE⟩
      rw [hce]
      cases arv.ce <;> cases rxInWin c arv.segment <;> rfl
  have hrt' : c'.state ≠ .TimeWait → c'.timers.retransmit = c2.timers.retransmit := by
    intro hn
    rcases htimers with h0 | h0
    · exact h0.1
    · exact absurd (hst'.trans h0.1) hn
  have hft' : HasFourTuple c'.state := by
    rw [hst']; rcases hst2 with h0 | h0 | h0 | h0 <;> rw [h0] <;> trivial
  have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) (decide (eceCut c sg)) [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t)) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [heq] at hrto ⊢
  dsimp only [Fld.holds] at hrto
  have hrto' : (rtoAfter tcpEndpointConfig.rto inc.agreed
      (entries (procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')] ++
          TcpLayerTopDataProcBurst.optCwnd (decide (eceCut c sg)) (X).t))).log)).rto ≤
        (c'.rtt.rto.val : Rat) := (hrto hft').1
  rw [TcpLayerTopDataGeneralGoLog.procInc_entries] at hrto'
  exact TcpLayerTopCloseArrivePeerFinResidual.peerFin_adv_ecn_sync (nm' := NM) (x := X) (m := m)
    (ce := rxInWin c arv.segment && ce) (t := (X).t) (optRtt := rttOf (runsLaw laws) c sg.stamps ack tv)
    (optUrg := none) (cv := congOf c') H.env H.match0 (Or.inr (Or.inr (Or.inr (H.st))))
    hseg H.syn H.go (fun hn h2 => hn (hst'.trans h2)) hagr hsend hrtt' hecn' hrt' (Or.inl hiu) rfl
    hcex rfl H.lift hadv hunaq hrb.ecn_off_quiet hmay hrto' hno_ent
    hsynS hrec.records.2.1.fin_past_iss hfinmax
    (by show c'.congestion.cwnd.val = _; rw [hkeepC])

/-- `adv_ecn_cut` without an ECN-Echo cut (`optCwnd false = []`). -/
theorem adv_ecn (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) (hncut : ¬ eceCut c sg)
    (hrto : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false [])) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) := by
  have hd : decide (eceCut c sg) = false := decide_eq_false hncut
  have h := adv_ecn_cut H hiu hadv hno_ent (fun h0 => absurd h0 hncut) (by rw [hd]; exact hrto)
  rw [hd] at h
  exact h

/-- `ecn_sync` of the processed row, class A (`adv_ecn`). -/
theorem classA_ecn (H : CTX) (hA : ClassA c c2 sg ack)
    (hrto : Fld.rto_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false [])) :
    Fld.ecn_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) :=
  adv_ecn H hA.1 hA.2.2.2.2 (fun h0 => hA.2.2.1 h0.1) hA.2.2.2.1 hrto

/-- An advancing ACK outside fast recovery that neither enters it nor cuts on ECN-Echo does not
lower cwnd (`TcpLayerTopStreamClosedRx.adv_noCut_cwnd_ge`). -/
theorem adv_noCut_le (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hadv : c.send.una.val < ack.val) (hnf : c.congestion.recovery ≠ .Fast)
    (hnf2 : c2.congestion.recovery ≠ .Fast) (hncut : ¬ eceCut c sg) :
    ∀ pc, congestionNow (entries inc.log) = some pc → pc.cwnd ≤ (congOf c').cwnd := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hne : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  obtain ⟨⟨pc0, hpc0, hpcw, -, -⟩, -⟩ := H.match0.cong_sync hft hestL
  obtain ⟨hkeep, -, hhi, -⟩ := adv_tail H hiu hadv
  intro pc hpc
  rw [hpc0] at hpc
  cases hpc
  rw [hpcw]
  show c.congestion.cwnd.val ≤ c'.congestion.cwnd.val
  rw [hkeep]
  exact TcpLayerTopStreamClosedRx.adv_noCut_cwnd_ge (runsLaw laws) H.env.iss_le_una H.env.sacked
    (Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim) H.env.cong hnsr hne H.env.next_lim
    H.env.send_shift H.go H.lift hadv hhi hnf hnf2 H.env.cold hncut
    (H.recs.records.2.1.cwnd_le_largest hft).1

/-- The congestion record of an advancing ACK in fast recovery is the recovery's deflation
(`TcpLayerTopStreamClosedRx.deflation_of_recovery`). -/
theorem adv_deflation (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val) :
    isRecoveryDeflation inc.agreed (entries inc.log ++ Entry.received X m ::
      TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none) = true := by
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hestL := TcpLayerTopCloseArriveClosingGoTiming.established_of_synAcked H.env H.match0 hft hiu
  obtain ⟨-, -, -, -, -, hfast, -⟩ := H.match0.cong_sync hft hestL
  obtain ⟨-, huna', hhi, -⟩ := adv_tail H hiu hadv
  have hnew : acksNew inc.agreed inc.proto X = true := by
    unfold acksNew
    rw [H.env.snd_una, huna', ← TcpProtoSpec.SerialEquivalence.lt32_eq]
    simp only [TcpProtoSpec.Before.lt32,
      TcpLayerTopDataProcPos.ofNat32_sub_toNat (Nat.le_of_lt hadv)
        (by have := H.env.flight_le; omega),
      Bool.and_eq_true, decide_eq_true_eq]
    have := H.env.flight_le
    constructor <;> omega
  exact TcpLayerTopStreamClosedRx.deflation_of_recovery
    (TcpLayerTopStreamClosedRx.headEs_noCong _ _ _) hnew (hfast.mp hf)

/-- **The ACK check keeps the recovery state** on an ACK of nothing new (SEG.ACK ≤ SND.UNA) whose
ACK check's row is outside fast recovery: `same_ack_congestion`'s entry split (a first duplicate
would put the row in fast recovery, `close_go_third_fast`). -/
theorem nonadv_recovery_kept (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hle : ack.val ≤ c.send.una.val) (hnf2 : c2.congestion.recovery ≠ .Fast) :
    c2.congestion.recovery = c.congestion.recovery := by
  have hopen : c.state = .Established ∨ c.state = .FinWait1 ∨ c.state = .FinWait2 ∨
      c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := by
    rcases H.st with h0 | h0 | h0 <;> simp [h0]
  have hlim : c.send.una.val < seq.LIMIT.val := Nat.lt_of_le_of_lt H.env.una_le_max H.env.max_lim
  have hquiet : ack = c.send.una → sg.text = 0#usize → ((sg.flags &&& arrive.FIN) != 0#u8) = false →
      c.send.una.val < c.send.max.val →
      ¬ TcpLayerTopCloseArriveUnaSpec.DuplicateFirstGuard c sg.window :=
    fun ha ht hf hfl g => hnf2 (close_go_third_fast H hiu H.lift ⟨ha, ht, hf, hfl, g⟩)
  -- the ACK check: the recovery state kept, the round's send count read
  obtain ⟨cg0, c30, hframe0, -, hdupq0, hnodup0, hentry0, -, -⟩ :=
    TcpLayerTopDataGeneralGoReactCong.same_ack_congestion
      (iR := mem.coreconvertAsRefSelf_BufferSliceU8Inst)
      (iM := mem.coreconvertAsMutSelf_BufferSliceU8Inst) (runsLaw laws) H.env.sacked hlim H.env.cong
      H.env.cold (Nat.le_trans H.env.iss_lo H.env.iss_le_una) (Nat.le_of_lt H.env.max_lim) hopen
      H.go H.lift hle
  obtain ⟨-, f0rec, f0recov, f0dup, -, -, -⟩ := hframe0
  rcases hentry0 with ⟨same, -⟩ | ⟨r3, -, -, entered, -⟩
  · rw [same]
    by_cases hA : ack = c.send.una ∧ sg.text = 0#usize ∧
        ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧ c.send.una.val < c.send.max.val ∧
        c.has_rx_ack_window = true ∧ c.last_rx_ack_window = sg.window
    · have hng : ¬ TcpLayerTopCloseArriveCcSpec.DupFirstGuard cg0 c.send.una := by
        rintro ⟨g1, g2, g3⟩
        exact hquiet hA.1 hA.2.1 hA.2.2.1 hA.2.2.2.1 ⟨hA.2.2.2.2.1, hA.2.2.2.2.2,
          by rw [← f0recov]; exact g1, by rw [← f0dup]; exact g2, by rw [← f0rec]; exact g3⟩
      have e := congrArg congestion.Congestion.recovery (hdupq0 hA.1 hiu hA.2 hng).1
      exact e.trans f0recov
    · have e := congrArg congestion.Congestion.recovery
        (hnodup0 (fun ha _ t => hA ⟨ha, t⟩)).1
      exact e.trans f0recov
  · exact absurd (show c2.congestion.recovery = .Fast from entered.2.2.2.2.1) hnf2

/-! ### Class B: in fast recovery -/

/-- `AdvReactionOk` of an advancing ACK in fast recovery that takes no SACK entry: the record of
the row the ACK leaves meets `CongestionStepOk`'s loss-episode branch
(`adv_reaction_ok_fast`, any four-tuple state but SYN-SENT and TIME-WAIT), from the ACK check's
partial or full ACK (`adv_fast_congestion`; a partial ACK is below SND.MAX, so the native octet
count is `ack - SND.UNA`, `ackedText_eq_before_max`), as `adv_fast_reaction_ok_any`. The receive
tail keeps the ACK check's congestion state (`adv_tail`): `adv_fast_reaction_ok_any`. -/
theorem classB_adv_reaction (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    AdvReactionOk (tcpLocalConfigOf (config.receive_bytes (slotRecordId at_ c)) deviceMtu key) net inc.agreed (entries inc.log) X m
      (rttOf (runsLaw laws) c sg.stamps ack tv) none (some (congOf c')) false (inc.own.any Ev.isRebuilt) := by
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  obtain ⟨hkeep, -, -, -, -, -, hsend, -⟩ := adv_tail H hiu hadv
  exact TcpLayerTopDataArriveQuietResidual.adv_fast_reaction_ok_any H.rel H.reads H.rows H.slot H.cs_nm H.match0 H.recs H.env
    H.now_eq hseg H.syn H.ackf H.net_eq H.dst H.src H.ret H.go hkeep hsend hiu H.lift hadv
    H.tsval hf hno_ent

/-- `cong_sync` of the processed row on an advancing ACK in fast recovery that takes no SACK
entry: `adv_cong_sync_of_ack_view_fast` (a partial ACK keeps fast recovery, a full one ends it)
with the fields the closing receive tail keeps (`adv_tail`, `close_tail_any`) and the saved loss
flight's bound read from the log (`saved_flight_from_log`). -/
theorem classB_adv_cong (H : CTX) (hiu : c.send.iss.val < c.send.una.val)
    (hf : c.congestion.recovery = .Fast) (hadv : c.send.una.val < ack.val)
    (hno_ent : ¬ TcpLayerTopDataGeneralGoAdvCongCc.advEntered c c2 ack) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false []) := by
  have hlast : (cs (slotRecordId at_ c)).getLast? = some inc := by rw [H.cs_nm]; simp
  have hmem : inc ∈ cs (slotRecordId at_ c) := List.mem_of_getLast? hlast
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hnsr : c.state ≠ .SynReceived := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hntw : c.state ≠ .TimeWait := by
    rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> intro h1 <;> cases h1
  have hss0 := H.match0.snd_sync hft (Nat.lt_of_lt_of_le hiu H.env.una_le_max)
  have hestL : established inc.agreed inc.proto = true := by
    unfold established
    rw [H.env.peer_syn, hss0.2.2.2.1, decide_eq_true hiu]; rfl
  obtain ⟨hkeep, hunaq, -, hends, hhas, hlastw, hsend, hagr, -⟩ := adv_tail H hiu hadv
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env
      (H.st) (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have hcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have hvalid := (H.reads.1 (slotRecordId at_ c) H.match0.in_names).2.2.2.2.2.2.2.2 inc hmem
  have hsaved := TcpLayerTopTimersTickRtoOk.saved_flight_from_log H.match0 hvalid hft hestL hf
  have hquiet : c2.congestion.recovery = .Fast → ack.val ≤ c.congestion.recover.val := by
    intro hF2
    by_contra hgt
    exact hno_ent ⟨hF2, fun h0 => hgt h0.2⟩
  have heq : incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) (some (congOf c')) false [] =
      procInc inc (Entry.received X m ::
        (TcpLayerTopDataGeneralGoAdvCong.headEs (X).t (rttOf (runsLaw laws) c sg.stamps ack tv) none ++
          [Entry.congestion (X).t (congOf c')])) := by
    simp [incOf, burstEs, TcpLayerTopDataGeneralGoAdvCong.headEs,
      TcpLayerTopDataProcBurst.optEntry, TcpLayerTopDataProcBurst.optCwnd]
  rw [heq]
  exact TcpLayerTopDataGeneralGoAdvCongCc.adv_cong_sync_of_ack_view_fast (bufLaw laws)
    (runsLaw laws) H.env H.match0 hseg H.ackf H.go hft hnsr hntw hsend hkeep hends hcold hagr
    hhas hlastw hiu rfl H.lift hadv hunaq hf hquiet hsaved

open TcpLayerTopDataGeneralGoReact (lossSuffix) in
/-- **`cong_sync` of the processed row after a SACK entry on an ACK of nothing new** (no third
duplicate ACK): `TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync`, with the row
facts of the receive tail (`close_tail_any`) and the ACK check
(`arrive_ack_with_sync_total_detail_spec`); a duplicate-shaped arrival counts one more duplicate
on both sides (`same_ack_dup_iff`). -/
theorem classE3_sack_cong (H : CTX) (hE3 : ClassE3 c c2 sg ack) (hT : ¬ Third c sg ack) :
    Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws)
      (logOf l NM inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) NM c'
      (incOf inc X m (rttOf (runsLaw laws) c sg.stamps ack tv) none false
        (lossSuffix c c2 c.now.val (ecnOn c))) := by
  have hak0 := classE3_ack_una H hE3
  obtain ⟨hiu, hnf, hf2, -⟩ := hE3
  have hak := ack_wire_una H hak0
  obtain ⟨hseg, -, -, -⟩ := TcpLayerTopDataGeneralGo.segRel_of_take H.dec H.seg_of
    (by rw [← H.bts_eq]; exact H.recv) H.rep
  have hnadv : ¬ c.send.una.val < ack.val := by rw [hak0]; exact Nat.lt_irrefl _
  have hr : rttOf (runsLaw laws) c sg.stamps ack tv = none := by
    unfold TcpLayerTopDataGeneralGoRttInputs.rttOf; simp [hnadv]
  rw [hr]
  have hft : HasFourTuple c.state := by rcases H.st with h0 | h0 | h0 <;> rw [h0] <;> trivial
  have hst3 : c.state = .CloseWait ∨ c.state = .Closing ∨ c.state = .LastAck := H.st
  -- the receive tail keeps the ACK check's row
  obtain ⟨-, -, -, -, -, -, -, -, vsend, vagr, -, -, -, -, -, -, -, hshape, -⟩ :=
    TcpLayerTopCloseArriveClosingGoTailAny.close_tail_any (bufLaw laws) (runsLaw laws) H.env hst3
      (ctx_recv_fin H) hseg H.rst H.syn H.ackf (ctx_verd H) H.go H.run
  have vcong : c'.congestion = c2.congestion := by rw [hshape]
  have vends : c'.ends = c2.ends := by rw [hshape]
  have vcold : c'.send_cold = c2.send_cold := by rw [hshape]
  have vhas : c'.has_rx_ack_window = c2.has_rx_ack_window := by rw [hshape]
  have vlast : c'.last_rx_ack_window = c2.last_rx_ack_window := by rw [hshape]
  -- the ACK check's row
  have hlift : seq.lift_seq c.send.una sg.ack = ok c.send.una := by
    have h := H.lift; rw [hak0] at h; exact h
  have flight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := H.env.flight_le
    rcases System.Platform.numBits_eq with width | width <;> rw [width] <;> omega
  obtain ⟨ack', step, actual, selected, liftAck, outside, inside, -⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_detail_spec
      _ _ _ _ (bufLaw laws) (runsLaw laws) c sg sack sack_len H.env.state H.env.cold
      H.env.send_buf H.env.flight.planning H.env.sacked H.env.iss_lo
      (by have := H.env.iss_le_una; have := H.env.una_le_max; have := H.env.max_lim; omega)
      H.env.iss_le_una H.env.una_le_max (le_of_lt H.env.max_lim)
      (by have := H.env.una_le_max; have := H.env.max_lim; omega) H.env.next_lim H.env.send_shift
      H.env.cong H.env.rtt_valid H.env.rtt_bounded flight
  rw [H.go] at selected
  obtain ⟨sameStep, sameRow⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj selected)
  subst sameStep sameRow
  rw [hlift] at liftAck
  have hack' : c.send.una = ack' := TcpLayerArrive.ok_inj liftAck
  rw [← hack'] at inside
  have inRangeFacts := inside (TcpEffect.AckInside.of_una_le hiu (le_refl _) H.env.una_le_max)
  have una2 := inRangeFacts.una_after
  have max2 := inRangeFacts.max_kept
  have ends2 := inRangeFacts.ends_kept
  have agr2 := inRangeFacts.agreed_kept
  have has2 := inRangeFacts.has_rx_ack_window
  have last2 := inRangeFacts.last_rx_ack_window
  simp only [lt_self_iff_false, ↓reduceIte] at una2
  -- a duplicate ACK of RFC 5681 exactly when duplicate-shaped
  have hdupiff : isDuplicateAck inc.agreed inc.proto X = true ↔
      (sg.text = 0#usize ∧ ((sg.flags &&& arrive.FIN) != 0#u8) = false ∧
        c.send.una.val < c.send.max.val ∧ c.has_rx_ack_window = true ∧
        c.last_rx_ack_window = sg.window) := by
    cases hfx : arv.segment.header.flags.fin with
    | false =>
      exact TcpLayerTopDataGeneralGoReactCong.same_ack_dup_iff (bufLaw laws) (runsLaw laws) H.env
        H.match0 hft hseg hiu rfl H.ackf H.syn hak
    | true =>
      have hfinB : ((sg.flags &&& arrive.FIN) != 0#u8) = true := by
        have h1 := TcpLayerArrive.has_fin sg.flags
        rw [TcpLayerHas.has_eq] at h1
        exact (TcpLayerArrive.ok_inj h1).trans (by rw [← hseg.flags]; exact hfx)
      refine iff_of_false ?_ (fun h => by rw [hfinB] at h; exact Bool.noConfusion h.2.1)
      rw [TcpLayerTopCloseArriveOpenFinRfc.isDuplicateAck_fin_false inc.agreed inc.proto X hfx]
      decide
  have hls : lossSuffix c c2 c.now.val (ecnOn c) = lossSuffix c c' (X).t (ecnOn c) := by
    rw [show (X).t = c.now.val from rfl]
    unfold lossSuffix
    rw [vcong]
  show Fld.cong_sync.holds deviceMtu (bufLaw laws) (runsLaw laws) _ NM c'
    (procInc inc (Entry.received X m :: ([] ++ lossSuffix c c2 c.now.val (ecnOn c))))
  rw [hls]
  refine TcpLayerTopDataGeneralGoSameAckEntry.same_ack_entry_cong_sync (bufLaw laws) (runsLaw laws)
    (ur := []) H.env H.match0 H.recs.records.1 hiu H.go hseg rfl H.ackf hak
    (fun h => hT ⟨hak0, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩) hdupiff
    (fun h => hnf (h.symm.trans hf2)) (by rw [vsend, una2]) (by rw [vsend, max2])
    (by rw [vagr, agr2]) (by rw [vends, ends2]) vcong vcold (by rw [vhas, has2]) ?_ (Or.inl rfl)
  show c'.last_rx_ack_window.val = arv.segment.header.window.toNat
  rw [vlast, last2, hseg.window, UInt16.toNat_ofNat']
  have hb : sg.window.val < 65536 := sg.window.hBounds
  exact (Nat.mod_eq_of_lt hb).symm

#print axioms classE3_sack_cong

end Classes
end TcpLayerTopCloseArriveClosingGoClasses
