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
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Calls.MatchesRowOk
import TcpLayer.Lemmas.Close.Arrive.AckSyncSpec.Sync
import TcpLayer.Lemmas.Close.Arrive.PeerFin.KeptJoin
import TcpLayer.Lemmas.Close.Arrive.SyncSpec.ArriveOpenGeneralWithSyncSpec
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Backed.Fin.TakeTextReachesBackedFinWithBytes
import TcpLayer.Lemmas.Close.Arrive.TextSpec.Open.Frame
import TcpLayer.Lemmas.Close.Spec.HostAbortSpec
import TcpLayer.Lemmas.Data.Arrive.Ack.ArriveResetCheckSyncSpec
import TcpLayer.Lemmas.Data.Arrive.RfcCore.NonProcess
import TcpLayer.Lemmas.Data.General.Classify
import TcpLayer.Lemmas.Data.General.Go.Ack.Obs
import TcpLayer.Lemmas.Data.General.Go.Log
import TcpLayer.Lemmas.Data.General.Go.Stage
import TcpLayer.Lemmas.Data.General.Go.TakesText.FinWait2UnaEqMax
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageAny
import TcpLayer.Lemmas.Data.General.Go.Text.GoTextStageFinUntaken
import TcpLayer.Lemmas.Data.General.Go.Text.Open.ReceiveFromPendingFinPrefix
import TcpLayer.Lemmas.Data.General.Go.Text.Spec.NeZeroOfFlag
import TcpLayer.Lemmas.Data.General.Go.Ts.Frame
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwAck
import TcpLayer.Lemmas.Data.General.OpenBranch.AogwGoTailShapeFull
import TcpLayer.Lemmas.Data.General.OpenBranch.TimestampTimerFrame
import TcpLayer.Lemmas.Data.General.Rx
import TcpLayer.Lemmas.Data.General.Rx.Bridge
import TcpLayer.Lemmas.Data.Proc.RecvOk.RttmOkOpen
import TcpLayer.Lemmas.Data.Proc.Text.TakeTextNofinEarlyNonemptySpec
import TcpLayer.Lemmas.Data.Runs.Mem.AssembleRunsReachesStoredFin
import TcpLayer.Lemmas.Frame.Fields
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Seq.Constants

/-! # TcpLayerTopDataGeneralGo: ts_sync on the slice -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify
set_option autoImplicit false

namespace TcpLayerTopDataGeneralGo

section SliceTs

open TcpProtoSpec

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge

variable {B E : Type}
    {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
    {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- On an acceptable segment (with `las ≤ next` and `next + w - las ≤ 2^30`),
`lift_seq next seg.seq ≤ last_ack_sent` is `le32 seg.header.seq las`, the
comparison RFC 7323 section 4.3 makes (as
`TcpLayerTopCloseArriveTwSpec.lift_seq_le_lastAckSent_iff_le32`, whose module
is outside this one's imports). -/
theorem lift_le_lastAckSent_iff_le32 {seg : Segment} {next las pos : U64} {sg_seq : U32} {w : Nat}
    (hB : 4294967296 ≤ next.val) (hB2 : next.val < seq.LIMIT.val)
    (hW : w ≤ 1073741824) (hL : seg.segLen ≤ 65537)
    (hLas1 : las.val ≤ next.val) (hLas2 : next.val + w - las.val ≤ 1073741824)
    (hAcc : acceptable (UInt32.ofNat next.val) w seg = true)
    (hseq : seg.header.seq.toNat = sg_seq.val)
    (hlift : seq.lift_seq next sg_seq = ok pos) :
    decide (pos.val ≤ las.val) = le32 seg.header.seq (UInt32.ofNat las.val) := by
  have hlim : seq.LIMIT.val = 4611686018427387904 := seq.LIMIT_val
  obtain ⟨l', hl', hlv⟩ := TcpLayerAcceptable.ok_of_spec
    (TcpLayerAcceptable.lift_seq_spec next sg_seq (by omega))
  rw [hlift] at hl'; obtain rfl := Result.ok_injective hl'
  have hsg_lt : sg_seq.val < 4294967296 := by scalar_tac
  have hlayer := TcpLayerAcceptable.layerOk_eq next.val w sg_seq.val seg.segLen
    hB hsg_lt hW (by omega) seg hseq rfl
  rw [hAcc] at hlayer
  have hpos_bounds : next.val - 65537 ≤ pos.val ∧ pos.val ≤ next.val + w := by
    rw [hlv]
    unfold TcpLayerAcceptable.layerOk at hlayer
    by_cases hL0 : seg.segLen = 0
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
      · simp only [hW0, ↓reduceIte, decide_eq_true_eq] at hlayer; omega
    · simp only [hL0, ↓reduceIte] at hlayer
      by_cases hW0 : w = 0
      · simp [hW0] at hlayer
      · simp only [hW0, ↓reduceIte, Bool.or_eq_true, decide_eq_true_eq] at hlayer
        rcases hlayer with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  have hpos_mod : pos.val % 4294967296 = sg_seq.val := by
    rw [hlv]; unfold TcpLayerAcceptable.lifted TcpLayerAcceptable.dist
    split <;> omega
  rw [TcpLayerArrive.le32_nat, hseq, show (UInt32.ofNat las.val).toNat = las.val % 4294967296 by simp]
  by_cases hle : pos.val ≤ las.val
  · rw [decide_eq_true hle]; symm; simp only [decide_eq_true_eq]; omega
  · rw [decide_eq_false hle]; symm; simp only [decide_eq_false_iff_not, Nat.not_lt]; omega

/-- RFC 7323 section 4.3 on the accepted text path: the timestamp state after
a processed, acceptable, non-SYN, non-RST <ACK> segment matches the row
`note_timestamp` leaves. The row `c3` `note_timestamp` runs on has `c`'s
timestamp fields, clock and RCV.NXT (the ACK check and `heard` keep them).
TS.Recent takes the segment's TSval exactly when the log's R3 records it:
SEG.SEQ ≤ Last.ACK.sent (the lifted position against `last_ack_sent`,
`lift_seq_le_lastAckSent_iff_le32`) and TSval ≥ TS.Recent or TS.Recent past
the idle limit. -/
theorem tsSync_snoc_open_take (a : Agreed) (p : List Event) {c c3 c4 : conn.Conn B E}
    {sg : arrive.Seg} {x : Rx} {tc : TsConn}
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hon : rxTsOn c = true) (hts_now : tsOkNow a p = true)
    (htc : tsState a p = some tc) (hsync : TsSync c tc)
    (hseg : SegRel sg x.seg)
    (hsyn : x.seg.header.flags.syn = false) (hack : x.seg.header.flags.ack = true)
    (hrst : x.seg.header.flags.rst = false)
    (hact : x.d.action = .process) (htsv : x.d.tsVal = rxTsVal c x.seg)
    (hinv : x.d.invalidate = rxInv c x.seg) (hinw : x.d.inWindow = rxInWin c x.seg)
    (hacc : rxInWin c x.seg = true)
    (ht : x.t = c.now.val)
    (hB : 4294967296 ≤ c.recv.next.val) (hB2 : c.recv.next.val < seq.LIMIT.val)
    (hW : c.recv.edge.val - c.recv.next.val ≤ 1073741824)
    (hL : x.seg.segLen ≤ 65537) (hle : c.recv.next.val ≤ c.recv.edge.val)
    (hlas1 : c.last_ack_sent.val ≤ c.recv.next.val)
    (hlas2 : c.recv.edge.val - c.last_ack_sent.val ≤ 1073741824)
    (h3rec : c3.ts_recent = c.ts_recent) (h3las : c3.last_ack_sent = c.last_ack_sent)
    (h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at) (h3now : c3.now = c.now)
    (h3nxt : c3.recv.next = c.recv.next)
    (hrun : arrive.Conn.note_timestamp iR iM eR eM c3 sg = ok c4) :
    ∃ tc', tsState a (p ++ [.received x]) = some tc' ∧ TsSync c4 tc' ∧
      c4.last_ack_sent = c.last_ack_sent ∧ c4.now = c.now := by
  obtain ⟨hr, hl, hlr, hv⟩ := hsync
  cases hst : sg.stamps with
  | none =>
    have hnil : x.seg.tsValues = [] := hseg.tsValues_nil_iff.mpr hst
    have htv' : x.d.tsVal = none := by rw [htsv]; simp [rxTsVal, hon, hnil]
    have hinv' : x.d.invalidate = false := by rw [hinv]; simp [rxInv, hnil]
    obtain ⟨c4', hc4', hform⟩ :=
      TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        c3 sg (by rw [h3nxt]; exact hB2)
    rw [hrun] at hc4'
    obtain rfl := TcpLayerArrive.ok_inj hc4'
    rw [hst] at hform
    subst hform
    have hnone : (peerSyn p).isNone = false := by cases h : peerSyn p <;> simp_all
    refine ⟨{ st := tc.st, lastSegmentMs := x.t, lastRecordMs := tc.lastRecordMs }, ?_,
      ⟨by rw [h3rec]; exact hr, by rw [h3las]; exact hl, by rw [h3at]; exact hlr,
        fun h0 => by rw [h3now, h3at]; exact hv h0⟩, h3las, h3now⟩
    rw [tsState_snoc_received, htc]
    unfold rxEffect
    rw [hnone, hts_now]
    simp only [hinv', Bool.false_eq_true, ↓reduceIte, htv', pawsRecords, Bool.and_false]
  | some q =>
    obtain ⟨val, echo⟩ := q
    have hne : x.seg.tsValues ≠ [] := fun h0 => by
      have := (hseg.tsValues_nil_iff).mp h0; rw [hst] at this; cases this
    have htv' : x.d.tsVal = some (UInt32.ofNat val.val) := by
      rw [htsv]; simp [rxTsVal, hon, hseg.tsVal_head, hst]
    have hinv' : x.d.invalidate = decide (tsIdleLimitMs < x.t - tc.lastRecordMs) := by
      rw [hinv, ht, hlr]; simp [rxInv, rxIdle, hon, hrst, hne]
    have hvalid_imp : tc.st.tsRecentValid = false → tsIdleLimitMs < x.t - tc.lastRecordMs := by
      intro h0; rw [ht, hlr]; exact hv h0
    obtain ⟨-, tc', htc', hlas', hseg', hrec_t, hrec_f⟩ :=
      TcpLayerTopDataProcRecvOk.rxEffect_and_tsState_snoc_sync_tsOn a p x tc hps hpaws hts_now htc
        hrst hvalid_imp hinv'
    -- The Rust run.
    obtain ⟨c4', hc4', hform⟩ :=
      TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR) (eM := eM)
        c3 sg (by rw [h3nxt]; exact hB2)
    rw [hrun] at hc4'
    obtain rfl := TcpLayerArrive.ok_inj hc4'
    rw [hst] at hform
    obtain ⟨pos, hpos, hform⟩ := hform
    rw [h3nxt] at hpos
    have hbridge : decide (pos.val ≤ c.last_ack_sent.val) =
        le32 x.seg.header.seq (UInt32.ofNat c.last_ack_sent.val) :=
      lift_le_lastAckSent_iff_le32 hB hB2 hW hL hlas1
        (by omega) hacc hseg.seq_toNat hpos
    -- The two updates agree.
    have hupd : (decide (pos.val ≤ c3.last_ack_sent.val) &&
        (le32 (UInt32.ofNat c3.ts_recent.val) (UInt32.ofNat val.val) ||
          decide (tsIdleLimitMs < c3.now.val - c3.recv_cold.ts_recent_at.val))) =
        (x.d.action == .process && !x.seg.header.flags.syn && x.seg.header.flags.ack &&
          match x.d.tsVal with
          | none => false
          | some v =>
            (decide (tsIdleLimitMs < x.t - tc.lastRecordMs) || le32 tc.st.tsRecent v) &&
            x.d.inWindow && le32 x.seg.header.seq tc.st.lastAckSent) := by
      rw [htv', hact, hsyn, hack, hinw, hacc, h3las, h3rec, h3now, h3at, hbridge, hl, hr, ht, hlr]
      simp only [beq_self_eq_true, Bool.not_false, Bool.and_true, Bool.true_and]
      generalize le32 x.seg.header.seq (UInt32.ofNat c.last_ack_sent.val) = b1
      generalize le32 (UInt32.ofNat c.ts_recent.val) (UInt32.ofNat val.val) = b2
      generalize decide (tsIdleLimitMs < c.now.val - c.recv_cold.ts_recent_at.val) = b3
      cases b1 <;> cases b2 <;> cases b3 <;> rfl
    refine ⟨tc', htc', ?_⟩
    dsimp only at hform hrec_t hrec_f
    cases hu : (decide (pos.val ≤ c3.last_ack_sent.val) &&
        (le32 (UInt32.ofNat c3.ts_recent.val) (UInt32.ofNat val.val) ||
          decide (tsIdleLimitMs < c3.now.val - c3.recv_cold.ts_recent_at.val))) with
    | true =>
      rw [hu] at hform
      simp only [↓reduceIte] at hform
      rw [hu] at hupd
      obtain ⟨v, hv1, hv2, hv3, hv4⟩ := hrec_t hupd.symm
      rw [htv'] at hv1
      obtain rfl := Option.some.inj hv1
      rw [hform]
      refine ⟨⟨hv2, by rw [hlas', hl, h3las], by rw [hv4, ht, h3now], ?_⟩, h3las, h3now⟩
      intro h0; rw [hv3] at h0; cases h0
    | false =>
      rw [hu] at hform
      simp only [Bool.false_eq_true, ↓reduceIte] at hform
      rw [hu] at hupd
      obtain ⟨hf1, hf2, hf3⟩ := hrec_f hupd.symm
      rw [hform]
      refine ⟨⟨by rw [hf1, hr, h3rec], by rw [hlas', hl, h3las], by rw [hf2, hlr, h3at], ?_⟩,
        h3las, h3now⟩
      intro h0
      have := hf3 h0
      rw [hf2, hlr, ht] at this
      rw [h3now, h3at]; exact this

/-- RFC 7323 section 4.3 on a processed segment outside the window (the
zero-window allowance of RFC 9293 section 3.10.7.4: the ACK is processed,
the segment is not taken). `note_timestamp` does not run, and the log's R3
does not record: TS.Recent and its record time stay, Last.ACK.sent stays,
so the row `c3` with `c`'s timestamp fields and clock still matches the new
timestamp state. -/
theorem tsSync_snoc_open_untaken (a : Agreed) (p : List Event) {c c3 : conn.Conn B E}
    {x : Rx} {tc : TsConn}
    (hps : (peerSyn p).isSome = true) (hpaws : a.pawsEnabled = true)
    (hon : rxTsOn c = true) (hts_now : tsOkNow a p = true)
    (htc : tsState a p = some tc) (hsync : TsSync c tc)
    (hrst : x.seg.header.flags.rst = false)
    (hinv : x.d.invalidate = rxInv c x.seg) (hinw : x.d.inWindow = rxInWin c x.seg)
    (hout : rxInWin c x.seg = false)
    (ht : x.t = c.now.val)
    (h3rec : c3.ts_recent = c.ts_recent) (h3las : c3.last_ack_sent = c.last_ack_sent)
    (h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at) (h3now : c3.now = c.now) :
    ∃ tc', tsState a (p ++ [.received x]) = some tc' ∧ TsSync c3 tc' := by
  obtain ⟨hr, hl, hlr, hv⟩ := hsync
  cases hnil : x.seg.tsValues with
  | nil =>
    have hinv' : x.d.invalidate = false := by rw [hinv]; simp [rxInv, hnil]
    have hnone : (peerSyn p).isNone = false := by cases h : peerSyn p <;> simp_all
    refine ⟨{ st := tc.st, lastSegmentMs := x.t, lastRecordMs := tc.lastRecordMs }, ?_,
      ⟨by rw [h3rec]; exact hr, by rw [h3las]; exact hl, by rw [h3at]; exact hlr,
        fun h0 => by rw [h3now, h3at]; exact hv h0⟩⟩
    rw [tsState_snoc_received, htc]
    unfold rxEffect
    rw [hnone, hts_now]
    have hp : pawsRecords tc.st x.seg x.d.tsVal x.d.inWindow = false := by
      rw [hinw, hout]; unfold pawsRecords; cases x.d.tsVal <;> simp
    simp only [hinv', Bool.false_eq_true, ↓reduceIte, hp, Bool.and_false]
  | cons q qs =>
    have hne : x.seg.tsValues ≠ [] := by rw [hnil]; nofun
    have hinv' : x.d.invalidate = decide (tsIdleLimitMs < x.t - tc.lastRecordMs) := by
      rw [hinv, ht, hlr]; simp [rxInv, rxIdle, hon, hrst, hne]
    have hvalid_imp : tc.st.tsRecentValid = false → tsIdleLimitMs < x.t - tc.lastRecordMs := by
      intro h0; rw [ht, hlr]; exact hv h0
    obtain ⟨-, tc', htc', hlas', -, -, hrec_f⟩ :=
      TcpLayerTopDataProcRecvOk.rxEffect_and_tsState_snoc_sync_tsOn a p x tc hps hpaws hts_now htc
        hrst hvalid_imp hinv'
    obtain ⟨hf1, hf2, hf3⟩ := hrec_f (by rw [hinw, hout]; cases x.d.tsVal <;> simp)
    refine ⟨tc', htc', by rw [hf1, hr, h3rec], by rw [hlas', hl, h3las], by rw [hf2, hlr, h3at], ?_⟩
    intro h0
    have := hf3 h0
    rw [hf2, hlr, ht] at this
    rw [h3now, h3at]; exact this

end SliceTs

section SliceTsSync

open Machines Machines.Calls

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

open TcpLayerTopFrame (Fld)

open TcpLayerTopInv

open TcpLayerTopDataGeneralRx TcpLayerTopDataGeneralRxBridge TcpLayerTopDataGeneralClassify

open TcpLayerTopDataProcText TcpLayerTopDataGeneralGoTextSpec

open TcpLayerTopDataGeneralOpenBranch (pawsRejects ChecksPass)

open TcpLayerTopDataGeneralGoLog (procInc)

open TcpLayerSackInv (boardOf RunsInv)

open TcpLayerTopDataRunsMem (inBoard)

variable {B E : Type}
  {iR : core.convert.AsRef B (Slice U8)} {iM : core.convert.AsMut B (Slice U8)}
  {eR : core.convert.AsRef E (Slice assemble.Run)} {eM : core.convert.AsMut E (Slice assemble.Run)}

/-- The ACK check answering `Go` keeps the row's clock. -/
theorem go_ack_now (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c c2 : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs)
    {sg : arrive.Seg} {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize}
    {sack_len : U8}
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2)) :
    c2.now = c.now := by
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have hnow2 := (hin hrangeInside).clock_kept
  exact hnow2

/-- The text stage of the receive tail (`arrive_text` on the row `c5` the
ECN steps left) when the in-order text reaches the backing run of a retained
FIN (`KeptFin`, RFC 9293 section 3.10.7.4, eighth check: the FIN is taken once
the text before it has arrived): the row moves to CLOSE-WAIT with the FIN
taken, RCV.NXT one past the FIN, the early runs cleared, the ACK owed, the
received octets through the FIN in the ring (`BackedFinReceiveBytes`), and
the retransmission timer, the clock, the RTT state, the send side and the
congestion state kept. The text stage
does not read the ACK, so this holds for every ACK class. -/
theorem go_text_stage_joins_retained_fin (lwB : PoolProofs.Lawful iR iM)
    (lwE : PoolProofs.Lawful eR eM)
    {c c5 c6 : conn.Conn B E} {sg : arrive.Seg} {bytes : Slice U8} {position textPosition : U64}
    (h5recv : c5.recv = c.recv) (h5st : c5.state = .Established)
    (stageRing : c5.recv_buffer = c.recv_buffer) (stageRuns : c5.early = c.early)
    (stageFin : c5.recv_cold.early_fin = c.recv_cold.early_fin) (mask : ColdMaskSound c5)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hedge : c.recv.edge.val < seq.LIMIT.val) (hrfin : c.recv.fin = false)
    (kept : TcpLayerArrive.KeptFin c)
    (lifted : seq.lift_seq c.recv.next sg.seq = ok position)
    (textLifted : position + core.convert.num.FromU64Bool.from ((sg.flags &&& arrive.SYN) != 0#u8) =
      ok textPosition)
    (inOrder : textPosition.val ≤ c.recv.next.val)
    (newText : c.recv.next.val - textPosition.val < sg.text.val)
    (finOk : (sg.flags &&& arrive.FIN) = 0#u8 ∨
      TcpLayerTopCloseArrivePeerFinKeptJoin.FinPastKept iR iM lwB c sg textPosition)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (reaches : ∃ held ∈ boardOf (lwE.view c.early.rows) c.early.len,
      held.2 = c.recv_cold.early_fin.val ∧
      held.1 ≤ c.recv.next.val + min
        (min (min (sg.text.val - (c.recv.next.val - textPosition.val))
          (c.recv.edge.val - c.recv.next.val))
          ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))
        (c.recv_cold.early_fin.val - c.recv.next.val))
    (hc6 : arrive.Conn.arrive_text iR iM eR eM c5 sg bytes = ok c6) :
    c6.state = .CloseWait ∧ c6.recv.fin = true ∧
    c6.recv.next.val = c.recv_cold.early_fin.val + 1 ∧
    c6.early.len = 0#usize ∧ c6.recv.edge = c.recv.edge ∧ c6.recv.irs = c.recv.irs ∧
    c6.ack_owed = true ∧
    c6.timers.retransmit = c5.timers.retransmit ∧ c6.now = c5.now ∧ c6.rtt = c5.rtt ∧
    c6.send = c5.send ∧ c6.congestion = c5.congestion ∧
    ∃ beforeFin : conn.Conn B E,
      TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes lwB lwE c beforeFin sg bytes
        textPosition ∧
      c6.recv_buffer = beforeFin.recv_buffer ∧
      ∃ afterFin : conn.Conn B E,
        arrive.Conn.arrive_fin iR iM eR eM beforeFin = ok afterFin ∧
        beforeFin.recv.next = c.recv_cold.early_fin ∧
        (∃ u : conn.Conn B E,
          (if ((sg.flags &&& arrive.URG) != 0#u8) = true then
            arrive.Conn.note_urgent iR iM eR eM c5 sg c5.recv.next else ok c5) = ok u ∧
          u = { c5 with
            incarnation.cold_mask := u.cold_mask,
            incarnation.recv := { c5.recv with urgent := u.recv.urgent },
            reports := u.reports, incarnation.recv_cold := u.recv_cold } ∧
          ((sg.flags &&& arrive.URG) = 0#u8 → u = c5) ∧
          beforeFin = { u with
            incarnation.ack_owed := true
            incarnation.cold_mask := beforeFin.cold_mask
            incarnation.recv := { u.recv with next := beforeFin.recv.next },
            recv_buffer := beforeFin.recv_buffer, early := beforeFin.early } ∧
          (lwE.view beforeFin.early.rows).length = (lwE.view c.early.rows).length) ∧
        ∃ (ao : Bool) (tm : conn.Timers),
          c6 = { afterFin with
            changed := true, incarnation.ack_owed := ao, incarnation.timers := tm,
            incarnation.recv := { afterFin.recv with
              unacknowledged := core.num.U8.saturating_add afterFin.recv.unacknowledged 1#u8 } } ∧
          tm.retransmit = afterFin.timers.retransmit ∧ tm.time_wait = afterFin.timers.time_wait ∧
          tm.persist = afterFin.timers.persist ∧ tm.idle = afterFin.timers.idle ∧
          (tm.wake.val = min tm.retransmit.val
            (min tm.ack.val (min tm.time_wait.val (min tm.persist.val tm.idle.val))) ∨
           tm = afterFin.timers) := by
  have keptC5 : TcpLayerArrive.KeptFin c5 := by
    change c5.recv.next.val ≤ c5.recv_cold.early_fin.val ∧
      c5.recv_cold.early_fin.val < c5.recv.edge.val
    rw [h5recv, stageFin]
    exact kept
  obtain ⟨beforeFin, afterFin, final, arrived, finish, atFin, _, _, _, consumed, next, received,
    sameRing, empty, finalEdge, finalIrs, closes, shapeBefore, shapeFinal⟩ :=
    TcpLayerTopCloseArrivePeerFinKeptJoin.arrive_text_reaches_backed_fin_past iR iM eR eM lwB lwE
      c5 sg bytes position textPosition (Or.inl h5st) mask
      (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv, stageRing]; exact hruns)
      keptC5 (by rw [h5recv]; exact hedge) (by rw [h5recv]; exact hrfin)
      (by rw [h5recv]; exact lifted) textLifted (by rw [h5recv]; exact inOrder)
      (by rw [h5recv]; exact newText)
      (finOk.imp id (fun ⟨f1, f2, f3, f4, f5⟩ => ⟨f1, f2, by rw [stageFin]; exact f3,
        by rw [h5recv, stageRing]; exact f4, f5⟩)) hbytes
      (by rw [stageRuns, h5recv, stageRing, stageFin]; exact reaches)
  rw [hc6] at arrived
  obtain rfl := TcpLayerArrive.ok_inj arrived
  obtain ⟨closed, owed, sent, congested⟩ := closes h5st
  obtain ⟨clock, rtt, _, timer⟩ :=
    TcpLayerTopCloseArriveTextSpec.arrive_text_established_timer_mask_frame iR iM eR eM lwB lwE
      (Or.inl h5st) mask (by rw [stageRing]; exact hwf) (by rw [stageRuns, h5recv, stageRing]; exact hruns)
      (by rw [h5recv]; exact kept.1.trans kept.2.le) (by rw [h5recv]; exact hedge) hbytes hc6
  have survives : c6.timers.retransmit = c5.timers.retransmit := by
    rcases timer with same | ⟨_, reset, _⟩
    · exact same
    · rw [closed] at reset
      cases reset
  refine ⟨closed, consumed, by rw [next, stageFin], empty, by rw [finalEdge, h5recv],
    by rw [finalIrs, h5recv], owed, survives, clock, rtt, sent, congested, beforeFin, ?_, sameRing,
    afterFin, finish, atFin.trans stageFin,
    by
      obtain ⟨u, run, shape, same, before, rows⟩ := shapeBefore
      exact ⟨u, run, shape, same, before, by rw [← stageRuns]; exact rows⟩,
    shapeFinal⟩
  simpa only [TcpLayerTopCloseArriveTextSpec.BackedFinReceiveBytes, h5recv, stageRing, stageRuns,
    stageFin] using received

#print axioms go_stage_mask

/-- An accepted segment (`rxVerd = .accept`) on an open row passes the
first check (`ChecksPass`). -/
theorem accept_checks (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {c : conn.Conn B E} {a : Agreed} {p : List Event} {rs : ReceiveState}
    (env : OpenEnv lwB lwE c a p rs) {sg : arrive.Seg} {s : Segment} (hseg : SegRel sg s)
    (hverd : rxVerd c s = .accept) :
    ChecksPass iR iM eR eM c sg := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hrej : rxPawsRej c s = false := by
    cases h0 : rxPawsRej c s
    · rfl
    · simp [rxVerd, h0] at hverd
  have hin : rxInWin c s = true := by
    cases h0 : rxInWin c s
    · simp [rxVerd, hrej, h0] at hverd
    · rfl
  have hp' : pawsRejects c sg = false := by rw [pawsRejects_eq c hseg]; exact hrej
  refine ⟨hp', fun L W isAcc _ hL hW hacc _ => Or.inl ?_⟩
  obtain ⟨W', hW', hWv⟩ := TcpLayerArrive.receive_window_eq iR iM eR eM c
  rw [hW] at hW'
  obtain rfl := TcpLayerArrive.ok_inj hW'
  rw [acceptable_eq c hseg env.next_lo hB2 env.wnd_le L W isAcc hL hWv hacc]
  exact hin

#print axioms accept_checks

#print axioms go_text_stage

/-- `RowMatchesInc.ts_sync` (`Fld.ts_sync`) for the row `c'` the slice's run
leaves (`go_slice_recv`'s branch) against the record's new last log
`procInc inc [.received x m]`: the processed decision `x` of the arrival
(RFC 7323 sections 4.3 and 5.3 through `tsSync_snoc_open_take`), the
octets sent unchanged by a received segment, and the clock, the agreement,
Last.ACK.sent and the window's right edge kept by every step of the run
(`arrive_ack_with`, `heard`, the ECN steps, `arrive_text` through
`arrive_text_ts_at`, the final `owes`). -/
theorem go_slice_ts_sync (lwB : PoolProofs.Lawful iR iM) (lwE : PoolProofs.Lawful eR eM)
    {l l' : List (CallsEv Msg)} {nm nm' : Nat} {c c2 c' : conn.Conn B E} {inc : Inc Msg}
    {rs : ReceiveState} {bts : Bytes} {arv : Arrival} {sg : arrive.Seg} {bytes : Slice U8}
    {sack : Array fictionet_proto_tcp.segment.SackBlock 4#usize} {sack_len : U8} {ce : Bool}
    {reply : arrive.Reply}
    (env : OpenEnv lwB lwE c inc.agreed inc.proto rs)
    (hm : RowMatchesInc lwB lwE l nm c inc)
    (hwf : RingWf lwB c.recv_buffer)
    (hruns : RunsInv lwE c.early c.recv.next.val
      (min c.recv.edge.val
        (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val))))
    (hroom : c.recv.edge.val - c.recv.next.val ≤
      (lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)
    (hle : c.recv.next.val ≤ c.recv.edge.val) (hedge : c.recv.edge.val < seq.LIMIT.val)
    (hseg : SegRel sg arv.segment)
    (hrst : arv.segment.header.flags.rst = false) (hsyn : arv.segment.header.flags.syn = false)
    (hack : arv.segment.header.flags.ack = true)
    (hgo : arrive.Conn.arrive_ack_with iR iM eR eM c sg sack sack_len = ok (.Go, c2))
    (hrun : arrive.Conn.arrive_open_general_with iR iM eR eM c sg bytes sack sack_len ce =
      ok (reply, c'))
    -- the slice
    (hest : TcpLayerTopDataGeneralGoTakesText.TakesText c.state) (hkf1 : TcpLayerTopDataGeneralGoTakesText.TextAckKept c sg) (hrfin : c.recv.fin = false)
    (hgeometry : TcpLayerTopDataGeneralGo.TailGeometry lwB lwE c sg)
    (hfin : TcpLayerTopDataGeneralGoTakesText.FinUntaken c c' arv.segment) (hverd : TcpLayerTopDataGeneralRx.AcceptOrZeroWindow c arv.segment ce)
    (hbytes : sg.at.val + sg.text.val ≤ bytes.length)
    (ceHon : Bool) (q : List UInt32) (samp : Option UInt32) (m : RecvMore) :
    Fld.holds lwB lwE l' nm' c'
      (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]) .ts_sync := by
  have hB2 : c.recv.next.val < 2 ^ 62 := by
    have := env.next_lim; rw [show seq.LIMIT.val = 2 ^ 62 by rewrite [seq.LIMIT_eq]; decide] at this
    exact this
  have hfl : arv.segment.header.flags = Flags.ofNat sg.flags.val := hseg.flags
  have hr' : (Flags.ofNat sg.flags.val).rst = false := by rw [← hfl]; exact hrst
  have hsyn' : (Flags.ofNat sg.flags.val).syn = false := by rw [← hfl]; exact hsyn
  have hack' : (Flags.ofNat sg.flags.val).ack = true := by rw [← hfl]; exact hack
  obtain ⟨hpass, hAcc⟩ := go_checks_any lwB lwE env hseg hsyn hverd
  obtain ⟨L, W, isAcc, c3, c4, c5, c6, hL, hW, hacc, hc3, hc4a, hc4b, hc5a, hc5b, hc6, htail, htailZ⟩ :=
    aogw_go_tail_any iR iM eR eM c sg bytes sack sack_len ce reply c' c2 hrun hr' hpass hsyn'
      hack' hgo
  have hA : isAcc = rxInWin c arv.segment := hAcc L W isAcc hL hW hacc
  obtain ⟨hkeep, -⟩ := go_stage_rx_any lwB lwE env hest hgo hkf1 hc3
    hc4a hc4b hc5a hc5b
  obtain ⟨h5recv, -, -, h5st, h5agr, -, -, h5now, -, -, -, -, -, -, -, -, -,
    stageRing, stageRuns, stageFin, _⟩ := hkeep
  -- The ACK check keeps the timestamp fields.
  have hflight : c.send.max.val - c.send.una.val < 2 ^ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]
    have := env.flight_le
    rcases System.Platform.numBits_eq with hb | hb <;> rw [hb] <;> omega
  obtain ⟨ack, step', c2', hstep', -, hout, hin2⟩ :=
    TcpLayerTopCloseArriveAckSyncSpec.arrive_ack_with_sync_total_spec iR iM eR eM lwB lwE
      c sg sack sack_len env.state env.cold env.send_buf env.sacked env.iss_lo
      (by have := env.iss_le_una; have := env.una_le_max; have := env.max_lim; omega)
      env.iss_le_una env.una_le_max (le_of_lt env.max_lim)
      (by have := env.una_le_max; have := env.max_lim; omega) env.next_lim env.send_shift
      env.cong env.rtt_valid env.rtt_bounded hflight
  rw [hgo] at hstep'
  obtain ⟨hs1, hs2⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj hstep')
  subst hs1 hs2
  have hrangeInside : TcpEffect.AckInside c ack :=
    TcpEffect.AckInside.of_out hout (by intro h; cases h)
  have inRangeFacts := hin2 hrangeInside
  have h2recv := inRangeFacts.recv_kept
  have h2now := inRangeFacts.clock_kept
  have h2agr := inRangeFacts.agreed_kept
  have h2rec := inRangeFacts.ts_recent_kept
  have h2las := inRangeFacts.last_ack_sent_kept
  have h2rc := inRangeFacts.recv_cold_kept
  have h2tsat := inRangeFacts.ts_bytes_at_kept
  have h2tsb := inRangeFacts.ts_bytes_kept
  -- `heard` keeps them.
  obtain ⟨c3', hc3', hc3eq, -⟩ := TcpLayerTopDataArriveAck.alive_heard_spec iR iM eR eM c2 c2.now
  rw [hc3] at hc3'
  obtain rfl := TcpLayerArrive.ok_inj hc3'
  have h3rec : c3.ts_recent = c.ts_recent := by rw [hc3eq]; exact h2rec
  have h3las : c3.last_ack_sent = c.last_ack_sent := by rw [hc3eq]; exact h2las
  have h3at : c3.recv_cold.ts_recent_at = c.recv_cold.ts_recent_at := by rw [hc3eq, h2rc]
  have h3now : c3.now = c.now := by rw [hc3eq]; exact h2now
  have h3nxt : c3.recv.next = c.recv.next := by rw [hc3eq, h2recv]
  have h3agr : c3.agreed = c.agreed := by rw [hc3eq]; exact h2agr
  have h3tsb : c3.send_cold.ts_bytes = c.send_cold.ts_bytes := by rw [hc3eq]; exact h2tsb
  have h3tsat : c3.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by rw [hc3eq]; exact h2tsat
  -- The ECN steps keep what `note_timestamp` left.
  have h54 : c5.ts_recent = c4.ts_recent ∧ c5.last_ack_sent = c4.last_ack_sent ∧
      c5.recv_cold = c4.recv_cold ∧ c5.send_cold = c4.send_cold := by
    rcases stage_ecn_any hc5a hc5b with ⟨-, hce1, hce2, hc5r⟩ | ⟨hoff, h54e⟩
    · obtain ⟨mask, hm5, hmask⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec iR iM eR eM
        { c4 with incarnation.ecn := { tailEcn c4 sg with ece_owed := true } }
      rw [hc5r] at hm5
      obtain rfl := TcpLayerArrive.ok_inj hm5
      exact ⟨rfl, rfl, rfl, rfl⟩
    · rw [h54e]
      exact ⟨rfl, rfl, rfl, rfl⟩
  -- `note_timestamp` keeps the octets-sent fields.
  have h43 : c4.send_cold = c3.send_cold := by
    rcases stage_ts_any hc4a hc4b with h43e | ⟨hs, -, hc4n⟩
    · rw [h43e]
    · obtain ⟨c4', hc4', hform⟩ :=
        TcpLayerTopCloseArriveSyncSpec.note_timestamp_spec (iR := iR) (iM := iM) (eR := eR)
          (eM := eM) c3 sg (by rw [h3nxt]; exact env.next_lim)
      rw [hc4n] at hc4'
      obtain rfl := TcpLayerArrive.ok_inj hc4'
      revert hform
      cases sg.stamps with
      | none => intro hform; rw [hform]
      | some q0 =>
        rcases q0 with ⟨v, e⟩
        rintro ⟨pos, -, hform⟩
        rw [hform]
        split <;> rfl
  -- The text stage.
  have hft : HasFourTuple c.state := TcpLayerTopDataGeneralGoTakesText.TakesText.hasFourTuple hest
  have hmin : min c.recv.edge.val
      (c.recv.next.val + ((lwB.view c.recv_buffer.storage).length - c.recv_buffer.len.val)) =
      c.recv.edge.val := by omega
  rw [hmin] at hruns
  have hsyn0 : (sg.flags &&& arrive.SYN) = 0#u8 :=
    and_zero_of_flag (TcpLayerArrive.has_syn sg.flags) hsyn'
  have hfin0 := TcpLayerTopDataGeneralGo.fin0_any hseg hfin
    (TcpLayerTopDataGeneralGo.go_tail_recv htail htailZ)
  obtain ⟨heq, hn_ge, -⟩ :=
    TcpLayerTopDataGeneralGo.go_text_stage_any lwB lwE hm hest h5recv (h5st.takesText hest) stageRing stageRuns stageFin
      ((go_stage_rx_any lwB lwE env hest hgo hkf1 hc3 hc4a hc4b hc5a hc5b).2.2.2.2.2.1)
      hwf hruns hroom hle hedge hrfin hsyn0 hfin0 hbytes hgeometry hc6
  have h6st : TcpLayerTopDataGeneralGoTakesText.AckMove c.state c6.state := by rw [heq]; exact h5st
  have h6at : c6.recv_cold.ts_recent_at = c5.recv_cold.ts_recent_at := by
    rcases arrive_text_ts_at iR iM eR eM hc6 with (h | h) | h
    · rcases h6st.takesText hest with e | e | e <;> rw [e] at h <;> cases h
    · rcases h6st.takesText hest with e | e | e <;> rw [e] at h <;> cases h
    · exact h.1
  obtain ⟨ao, ow, rfl⟩ : ∃ ao ow, c' = { c6 with incarnation.ack_owed := ao, owes := ow } := by
    have hcl6 : c6.state ≠ .Closed := by rcases h6st.takesText hest with e | e | e <;> rw [e] <;> intro hh <;> cases hh
    cases hin : rxInWin c arv.segment
    · exact ⟨true, true, ((htailZ (hA.trans hin)).2.1 hcl6)⟩
    · obtain ⟨u, -, hc'⟩ := (htail (hA.trans hin)).2.2 hcl6
      exact ⟨c6.ack_owed, c6.owes || tailOwes c6 u, hc'⟩
  -- The fields of `c'`, against `c`.
  have hcagr : c6.agreed = c.agreed := by rw [heq]; exact h5agr
  have hcnow : c6.now = c.now := by rw [heq]; exact h5now
  have hcedge : c6.recv.edge = c.recv.edge := by rw [heq]; dsimp only; rw [h5recv]
  have hcnext : c.recv.next.val ≤ c6.recv.next.val := hn_ge
  have hctsb : c6.send_cold.ts_bytes = c.send_cold.ts_bytes := by
    rw [heq]
    change c5.send_cold.ts_bytes = c.send_cold.ts_bytes
    rw [h54.2.2.2, h43, h3tsb]
  have hctsat : c6.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at := by
    rw [heq]
    change c5.send_cold.ts_bytes_at = c.send_cold.ts_bytes_at
    rw [h54.2.2.2, h43, h3tsat]
  -- The log.
  have hproto : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).proto =
      inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)] := by
    rw [TcpLayerTopDataGeneralGoAckObs.proto_procInc]; simp [proj]
  have hagr : (procInc inc [.received (openRx c c.now.val bts arv .process ceHon q samp) m]).agreed =
      inc.agreed := rfl
  intro _ hon
  show (_ → _) ∧ _
  rw [hproto, hagr]
  have hon_c : c.agreed.stamps = .On := by rw [← hcagr]; exact hon
  have hon' : rxTsOn c = true := by simp [rxTsOn, hon_c]
  obtain ⟨-, o2, o3, o4, o5, o6, -⟩ := hm.ts_sync hft hon_c
  -- The timestamp state after the arrival.
  have htsSome := env.ts_some hon'
  obtain ⟨tc, htc⟩ : ∃ tc, tsState inc.agreed inc.proto = some tc := by
    cases h0 : tsState inc.agreed inc.proto with
    | none => rw [h0] at htsSome; cases htsSome
    | some tc => exact ⟨tc, rfl⟩
  have hsync := env.ts_sync hon' tc htc
  obtain ⟨-, -, -, -, h7, h8⟩ := (hm.ts_sync hft hon_c).2.2.2.2.2.2 tc htc
  have h3on : c3.agreed.stamps = .On := by rw [h3agr]; exact hon_c
  obtain ⟨tc', htc', hsync', h4las, h4now⟩ :
      ∃ tc', tsState inc.agreed
        (inc.proto ++ [.received (openRx c c.now.val bts arv .process ceHon q samp)]) = some tc' ∧
        TsSync c4 tc' ∧ c4.last_ack_sent = c.last_ack_sent ∧ c4.now = c.now := by
    cases hI : isAcc
    · -- outside the window: no `note_timestamp`
      rw [hc4b (fun h => by rw [hI] at h; cases h)]
      obtain ⟨tc', htc', hsync'⟩ :=
        tsSync_snoc_open_untaken inc.agreed inc.proto env.peer_syn env.paws hon'
          (x := openRx c c.now.val bts arv .process ceHon q samp)
          (by rw [env.ts_now]; exact hon') htc hsync hrst rfl rfl
          (hA.symm.trans hI) rfl h3rec h3las h3at h3now
      exact ⟨tc', htc', hsync', h3las, h3now⟩
    · exact
        tsSync_snoc_open_take inc.agreed inc.proto env.peer_syn env.paws hon'
          (x := openRx c c.now.val bts arv .process ceHon q samp)
          (by rw [env.ts_now]; exact hon') htc hsync hseg hsyn hack hrst rfl rfl rfl rfl
          (hA.symm.trans hI) rfl
          env.next_lo env.next_lim env.wnd_le
          (by
            show arv.segment.segLen ≤ 65537
            have h1 := hseg.text
            have h2 := hseg.text_le
            simp only [Segment.segLen, hsyn, Bool.false_eq_true, ↓reduceIte]
            split <;> omega)
          hle h7 h8 h3rec h3las h3at h3now h3nxt (hc4a hI h3on)
  obtain ⟨s1, s2, s3, s4⟩ := hsync'
  simp only [TcpLayerTopDataArriveRfcCore.bytesSent_snoc_rx]
  refine ⟨fun _ => by rw [htc']; rfl, ?_, ?_, o4, ?_, ?_, ?_⟩
  · show c6.send_cold.ts_bytes.val < _; rw [hctsb]; exact o2
  · show c6.send_cold.ts_bytes_at.val ≤ c6.now.val; rw [hctsat, hcnow]; exact o3
  · show _ ≤ c6.send_cold.ts_bytes.val
    rw [hctsat, hctsb]; exact o5
  · intro t ht
    show bytesSent _ t = _
    rw [hctsat] at ht
    exact o6 t ht
  · intro tc2 htc2
    rw [htc'] at htc2
    obtain rfl := Option.some.inj htc2
    show _ = UInt32.ofNat c6.ts_recent.val ∧ _ = UInt32.ofNat c6.last_ack_sent.val ∧
      _ = c6.recv_cold.ts_recent_at.val ∧ (_ → _ < c6.now.val - c6.recv_cold.ts_recent_at.val) ∧
      c6.last_ack_sent.val ≤ c6.recv.next.val ∧ c6.recv.edge.val - c6.last_ack_sent.val ≤ _
    have e1 : c6.ts_recent = c4.ts_recent := by rw [heq]; exact h54.1
    have e2 : c6.last_ack_sent = c4.last_ack_sent := by rw [heq]; exact h54.2.1
    have e3 : c6.recv_cold.ts_recent_at = c4.recv_cold.ts_recent_at := by
      rw [h6at, h54.2.2.1]
    have e4 : c6.now = c4.now := by rw [hcnow, h4now]
    rw [e1, e2, e3, e4]
    refine ⟨s1, s2, s3, s4, ?_, ?_⟩
    · rw [h4las]; omega
    · rw [h4las, hcedge]; exact h8

end SliceTsSync

end TcpLayerTopDataGeneralGo
