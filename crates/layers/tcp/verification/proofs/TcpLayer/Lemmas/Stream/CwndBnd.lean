import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpProtoSpec.SendStream
import TcpSegment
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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Data.User.Helpers.RetransRtoSnocDataUser
import TcpLayer.Lemmas.Row.Iw.Count
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Stream.Closed.Rx.Cut.EnterSackRecoveryEceLe
import TcpLayer.Lemmas.Stream.CwndBnd.LimitedRoom
import TcpLayer.Lemmas.Stream.CwndBnd.Plan
import TcpLayer.Lemmas.Stream.CwndBnd.Row
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopStreamCwndBnd: a stream send stays within cwnd (`cwndBnd_new`)

RFC 5681 section 2: "a TCP MUST NOT send data with a sequence number higher than the sum of the
highest acknowledged sequence number and the minimum of cwnd and rwnd". `row_cwndBnd_new` gives
`EmitStreamOblResidual.cwndBnd_new` from the row's facts at the emit.

Each payload octet already meets the send window (`DataWindowOk`, from the send's `SendOk`):
within SND.UNA + SND.WND, the zero-window probe octet, or a retransmission of an octet first
sent in window. So each octet needs only its offset from SND.UNA below cwnd
(`octet_of_cwnd`), except:

* a Limited Transmit octet (RFC 3042 section 2), past cwnd by at most two segments, at or past
  SND.MAX (so not sent before), with Limited Transmit allowed (`hlt`);
* the retransmission of the first unacknowledged segment in fast recovery (RFC 6582 section 3.2
  step 3), whose deflated cwnd may be below one segment: the loss episode is open (the row's
  `cong_sync`) and its octets are outstanding (`held`).

The offset below cwnd comes from where the segment was planned (`plan_cwnd_walk` on the row the
plan was made on, `PreparedRowReady.plan_source`, with the same cwnd): new text within the
send window and cwnd, a persist probe of one octet with nothing outstanding (`pos`: cwnd is not
zero then), the segment owed again (`plan_first_room`: within cwnd past SND.UNA; at SND.UNA
outside fast recovery `floor` gives cwnd >= SMSS >= the text), or a lost segment within cwnd
(`plan_lost_room`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersBurstSent (SentCursor PlanNew PlanKind InitialWindowExhausted)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamCwndBnd

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The offset of octet `i` of a segment from `s` past SND.UNA = `u`. -/
theorem off_toNat {u s i : Nat} (hle : u ≤ s) (hlt : s + i - u < 2 ^ 32) :
    (UInt32.ofNat s + UInt32.ofNat i - UInt32.ofNat u).toNat = s + i - u := by
  have hadd : UInt32.ofNat s + UInt32.ofNat i = UInt32.ofNat (s + i) := by
    apply TcpProtoSpec.SendStream.u32_eq_of_toNat_eq
    rw [TcpProtoSpec.SendStream.u32_add_toNat]
    simp only [UInt32.toNat_ofNat']
    omega
  rw [hadd]
  exact TcpProtoSpec.SendStream.u32_ofNat_sub_ofNat (by omega) (by omega)

/-- An octet that meets the send window (`DataWindowOk`'s three cases) and lies below cwnd
from SND.UNA meets `CwndOctetOk`. -/
theorem octet_of_cwnd (a : Agreed) (tr : List (Entry Msg)) (s : Segment) (c : CongestionVars)
    (i : Nat) (ak : UInt32) (w : Nat)
    (hpw : peerAckWindow a (proj tr) = some (ak, w))
    (hak : ak = (sndState a (proj tr)).una)
    (hwin : let y := s.firstDataSeq + UInt32.ofNat i
      let off := (y - ak).toNat
      off < w ∨ (w = 0 ∧ off = 0) ∨
      (sentBefore a (proj tr) y = true ∧ OrigInWindow a (proj tr) y ∧
        (sendCount a (proj tr) y = 1 ∨
          (if off < w then 0 else if lt32 y ak then (ak - y).toNat else off - w + 1) <
            2 ^ sndShiftNow a (proj tr))))
    (hcw : (s.firstDataSeq + UInt32.ofNat i - (sndState a (proj tr)).una).toNat < c.cwnd) :
    CwndOctetOk a tr s c i := by
  subst hak
  unfold CwndOctetOk
  simp only [hpw, Option.map_some, Option.getD_some]
  rcases hwin with h | h | ⟨hb, ho, -⟩
  · exact Or.inl (Nat.lt_min.mpr ⟨hcw, h⟩)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨hb, ho, hcw⟩))

/-- A Limited Transmit octet (RFC 3042 section 2): not sent before, within cwnd plus two
segments, with Limited Transmit allowed and room in the pipe, and meeting the send window. -/
theorem octet_of_limited (a : Agreed) (tr : List (Entry Msg)) (s : Segment) (c : CongestionVars)
    (i : Nat) (ak : UInt32) (w : Nat)
    (hpw : peerAckWindow a (proj tr) = some (ak, w))
    (hak : ak = (sndState a (proj tr)).una)
    (hwin : let y := s.firstDataSeq + UInt32.ofNat i
      let off := (y - ak).toNat
      off < w ∨ (w = 0 ∧ off = 0) ∨
      (sentBefore a (proj tr) y = true ∧ OrigInWindow a (proj tr) y ∧
        (sendCount a (proj tr) y = 1 ∨
          (if off < w then 0 else if lt32 y ak then (ak - y).toNat else off - w + 1) <
            2 ^ sndShiftNow a (proj tr))))
    (hfresh : sentBefore a (proj tr) (s.firstDataSeq + UInt32.ofNat i) = false)
    (hallowed : (limitedTransmitAllowed a tr && limitedTransmitRoom a tr) = true)
    (hroom : (s.firstDataSeq + UInt32.ofNat i - (sndState a (proj tr)).una).toNat <
      c.cwnd + 2 * c.smss) :
    CwndOctetOk a tr s c i := by
  subst hak
  unfold CwndOctetOk
  simp only [hpw, Option.map_some, Option.getD_some]
  rcases hwin with h | h | ⟨hb, -, -⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hallowed, hfresh, hroom, h⟩)))
  · exact Or.inr (Or.inl h)
  · rw [hfresh] at hb; cases hb

/-- The retransmission of the first unacknowledged segment in a loss episode (RFC 6582
section 3.2 step 3): from SND.UNA, an octet sent before, within one SMSS. -/
theorem octet_of_episode (a : Agreed) (tr : List (Entry Msg)) (s : Segment) (c : CongestionVars)
    (i : Nat)
    (hep : (lossEpisode a tr).1.isSome = true)
    (hat : s.firstDataSeq = (sndState a (proj tr)).una)
    (hsent : sentBefore a (proj tr) (s.firstDataSeq + UInt32.ofNat i) = true)
    (hsmss : (s.firstDataSeq + UInt32.ofNat i - (sndState a (proj tr)).una).toNat < c.smss) :
    CwndOctetOk a tr s c i := by
  unfold CwndOctetOk
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hep, hat, hsent, hsmss⟩)))

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {inc : Inc Msg} {built : output.Built} {len : Usize} {end1 : U64}

/-- Apply the native initial-window gate to a prepared emit of fresh text. -/
theorem row_initial_count {nm : Nat} {x : Tx}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (cursor : SentCursor row built.plan row' end1)
    (extent : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (matched : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (recovery : TcpLayerTopRowRecovery.RowRecovery row inc)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (noRst : x.seg.header.flags.rst = false)
    (wire : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (length : x.seg.data.length = built.plan.text.val)
    (syn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (est : established inc.agreed inc.proto = true)
    (cv : CongestionVars) (seen : congestionNow (entries inc.log) = some cv)
    (dataAck : firstDataAcked inc.agreed inc.proto = false)
    (entered : recoveryEntered inc.agreed (entries inc.log) = false)
    (fresh : 0 < newOctets inc.agreed inc.proto x.seg)
    (notLimited : limitedTransmitSend inc.agreed (entries inc.log) x.seg = false) :
    let iwSegs := if synLost inc.proto then 1 else initialWindowSegments cv.smss
    (((prefixes (entries inc.log)).filter fun q => match q.2 with
      | .sent t _ => established inc.agreed (proj q.1) && streamSend inc.agreed (proj q.1) t.seg &&
          0 < newOctets inc.agreed (proj q.1) t.seg && !limitedTransmitSend inc.agreed q.1 t.seg
      | _ => false).length) < iwSegs := by
  have four : HasFourTuple row.state := ready.live
  have acked := TcpLayerTopTimersBurstHost.established_row_una_gt_iss matched four est
    ready.iss_una ready.una_max
  have start : textStart row = row.incarnation.send.una.val := by
    unfold textStart conn.Conn.send at *
    omega
  have planMax := ready.plan_facts.seq_le_max
  have maxSpan : row.incarnation.send.max.val - row.incarnation.send.una.val ≤ 1073741826 := by
    have bounds := (rows.slot_wf at_ row slot).connected four
    exact span_of_room bounds.send_room
  have extentLe : built.plan.seq.val + built.plan.text.val ≤ end1.val := by
    rw [cursor.end_val]
    split <;> split <;> omega
  have newCount : newOctets inc.agreed inc.proto x.seg =
      built.plan.seq.val + built.plan.text.val -
        max row.incarnation.send.max.val built.plan.seq.val := by
    apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore four matched noRst wire length
    · intro withSyn
      by_contra textNotZero
      have positive : 0 < built.plan.text.val := by
        apply Nat.pos_of_ne_zero
        intro zero
        exact textNotZero (UScalar.eq_of_val_eq zero)
      rw [syn, (span positive).2.2] at withSyn
      cases withSyn
    · intro positive
      rw [start]
      exact (span positive).1
    · exact fun _ => planMax
    · intro positive
      rw [start]
      exact (span positive).2.1
    · intro _
      change built.plan.seq.val + built.plan.text.val ≤ row.incarnation.send.una.val + 2147483648
      omega
    · change row.incarnation.send.max.val - row.incarnation.send.una.val < 2147483648
      omega
  have grows : row.incarnation.send.max.val < built.plan.seq.val + built.plan.text.val := by
    rw [newCount] at fresh
    omega
  have positive : 0 < built.plan.text.val := by omega
  have occupied := ready.occupied_not_time_wait (Or.inl positive)
  obtain ⟨⟨observed, recorded, cwnd, _, smss⟩, _, _, _, _, fast, active, _⟩ :=
    matched.cong_sync four est
  have fastEp (mode : row.congestion.recovery = .Fast) :
      (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := by
    rcases fast.mp mode with recovering | episode
    · exact active recovering
    · exact episode
  have smssEq : ∀ c, congestionNow (entries inc.log) = some c →
      c.smss = row.congestion.mss.val := by
    intro c same
    rw [recorded] at same
    exact (congrArg CongestionVars.smss (Option.some.inj same)).symm.trans smss
  have queued : row.send.fin = .None ∨
      row.send.max.val < textStart row + row.send_buffer.len.val := by
    right
    rw [start]
    have inBuffer := (span positive).2.1
    unfold conn.Conn.send
    omega
  refine TcpLayerTopStreamCwndBndRow.hiw_of_row recovery.iw_count four occupied est smssEq
    fastEp (fun _ => queued) ?_ cv seen dataAck entered fresh notLimited
  intro iwBit initial notFast _ _
  by_cases room : row.send_cold.iw_sent.val <
      (if row.congestion.cwnd.val ≤ row.congestion.mss.val ∧ row.congestion.recovery ≠ .Timeout
        then 1 else initialWindowSegments row.congestion.mss.val)
  · exact Or.inr room
  · left
    obtain ⟨source, sourceEq, sourceCwnd, plan⟩ := ready.plan_source (Or.inl positive)
    have send : source.incarnation.send = row.incarnation.send := by
      have projection := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) sourceEq
      exact projection
    have mask : source.incarnation.cold_mask = row.incarnation.cold_mask := by
      have projection := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.cold_mask) sourceEq
      exact projection
    have cold : source.incarnation.send_cold = row.incarnation.send_cold := by
      have projection := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) sourceEq
      exact projection
    have mss : source.incarnation.congestion.mss = row.incarnation.congestion.mss := by
      have projection := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.mss) sourceEq
      exact projection
    have mode : source.incarnation.congestion.recovery = row.incarnation.congestion.recovery := by
      have projection := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.recovery) sourceEq
      exact projection
    have exhausted : InitialWindowExhausted source := by
      unfold InitialWindowExhausted
      rw [send, cold, sourceCwnd, mss, mode]
      exact ⟨notFast, initial, Nat.le_of_not_gt room⟩
    have on : (source.incarnation.cold_mask &&& conn.COLD_IW) ≠ 0#u8 := by
      rw [mask]
      intro zero
      apply iwBit
      have vals := congrArg UScalar.val zero
      rw [UScalar.val_and] at vals
      exact vals
    rcases plan_cwnd_walk _ _ _ _ source built.plan
      (fun _ => by rw [send]; exact ready.iss_una)
      (fun _ => by rw [send]; exact ready.iss_next)
      (fun _ => by rw [send]; exact ready.next_max)
      (fun _ => by rw [send]; exact ready.una_max) plan with
      ⟨_, count⟩ | ⟨_, first⟩ | ⟨lost, rerun⟩ | ⟨_, _, retry⟩
    · rcases count on exhausted with kept | ⟨atNext, limited, pipeRoom⟩
      · rcases kept with bound | idle
        · rw [send] at bound
          omega
        · rw [send] at idle
          exact TcpLayerTopStreamCwndBndRow.iwSends_eq_zero_of_idle matched four idle initial
      · obtain ⟨atMax, credit, _, _, _, _, inWin, inTwoMss, _⟩ := limited
        rw [send] at atMax inWin inTwoMss
        rw [cold] at credit
        rw [sourceCwnd, mss] at inTwoMss
        have atSeq : built.plan.seq = row.incarnation.send.max := by
          rw [atNext, send, atMax]
        have flight := TcpLayerTopStreamClosedRxCut.flightSize_of_row_le
          matched four acked ready.una_max maxSpan
        have sent : row.send.iss.val < row.send.max.val := by
          have unaMax := ready.una_max
          omega
        have sync := matched.snd_sync four sent
        have nxt := sync.2.2.1
        have hsynAcked : (sndState inc.agreed inc.proto).synAcked = true := by
          rw [sync.2.2.2.1]
          simp [acked]
        have hwSome := TcpLayerTopTimersRtoRfc.sndState_wnd_isSome_of_synAcked
          inc.agreed inc.proto hsynAcked
        obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp hwSome
        obtain ⟨_, _, heff⟩ := sync.2.2.2.2.2.1 occupied w.1 w.2.1 w.2.2 hw
        have hEffWnd : ((effectiveWindow inc.agreed inc.proto).map (·.2)).getD 0 =
            row.send.window.val := by
          unfold effectiveWindow
          dsimp only
          rw [hw]
          simpa only [Option.map_some, Option.getD_some] using heff
        have allow := recovery.lt_credit four occupied est credit
        have unaMax := ready.una_max
        have atMaxVal : row.incarnation.send.next.val = row.incarnation.send.max.val :=
          congrArg UScalar.val atMax
        have limited : limitedTransmitSend inc.agreed (entries inc.log) x.seg = true := by
          unfold limitedTransmitSend
          rw [allow, limitedTransmitRoom_of_run rows slot four occupied sackRow matched est sent
            sourceEq sourceCwnd pipeRoom, recorded]
          change (true && true &&
            decide (flightSize inc.agreed inc.proto + x.seg.data.length ≤
              ((effectiveWindow inc.agreed inc.proto).map (·.2)).getD 0) &&
            decide (flightSize inc.agreed inc.proto + x.seg.data.length ≤
              observed.cwnd + 2 * observed.smss) &&
            (x.seg.header.seq == (sndState inc.agreed inc.proto).nxt)) = true
          rw [cwnd, smss, flight, hEffWnd, length, wire, atSeq, nxt]
          simp only [Bool.true_and, Bool.and_eq_true, decide_eq_true_eq, beq_self_eq_true,
            and_true]
          exact ⟨by unfold conn.Conn.send at *; omega, by unfold conn.Conn.send conn.Conn.congestion at *; omega⟩
        rw [notLimited] at limited
        cases limited
    · have bound := (TcpLayerSegmentOut.plan_first_ok _ _ _ _ source built.plan first).2.1
      rw [send] at bound
      omega
    · have resend : source.incarnation.resend = row.incarnation.resend := by
        have projection := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) sourceEq
        exact projection
      have sack : source.sacked = row.sacked := congrArg (·.sacked) sourceEq
      obtain ⟨runs, apart, before⟩ := hlost_of_rowsInv rows slot (resend.symm.trans lost)
      have bound := (TcpLayerSackRecovery.plan_lost_within _ _ _ _ runs source built.plan rerun
        (by rw [sack]; exact apart) (by rw [sack, show source.send = row.send from send]; exact before)).2.1
      change built.plan.seq.val + built.plan.text.val < source.incarnation.send.max.val at bound
      rw [send] at bound
      omega
    · obtain ⟨_, _, _, _, _, withinMax, _⟩ := TcpLayerFlight.plan_path_retry_some_pure retry
      rw [send] at withinMax
      omega

/-- **`EmitStreamOblResidual.cwndBnd_new` at the emit**, from the row's facts: `floor` (a resend
owed outside fast recovery has cwnd >= SMSS), `pos` (cwnd is not zero outside fast recovery or
with nothing outstanding), `hlt` (Limited Transmit credit means Limited Transmit is allowed) and `hiw` (the initial
window's segment count). The octets outstanding within the send queue are held by the log
(`held`, from `RowMatchesInc.sent_before`). -/
theorem row_cwndBnd_new {nm : Nat} {x : Tx}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network} {tol : Nat}
    (rows : RowsInv mem laws config key cookieKey deviceMtu s' cs l) (slot : SlotSome mem s' at_ row)
    (four : HasFourTuple row.state)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (hcur : SentCursor row built.plan row' end1)
    (hend_span : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (hrm : RowMatchesInc deviceMtu (bufLaw laws) (runsLaw laws) l nm row inc)
    (sackRow : TcpLayerTopRowSack.RowSackCong (runsLaw laws) row inc)
    (hvu : ValidTraceUntimed cfgOf secret net tol inc.agreed inc.proto)
    (hdw : DataWindowOk inc.agreed inc.proto x.seg)
    (hseq : x.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (hdlen : x.seg.data.length = built.plan.text.val)
    (hsyn : x.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (floor : row.congestion.recovery ≠ .Fast → row.incarnation.resend ≠ .No →
      row.congestion.mss.val ≤ row.congestion.cwnd.val)
    (pos : row.send.iss.val < row.send.max.val →
      row.congestion.recovery ≠ .Fast ∨ row.send.max = row.send.una →
      0 < row.congestion.cwnd.val)
    (htw_data : row.state = .TimeWait → x.seg.data = [])
    (hlt : row.state ≠ .TimeWait → established inc.agreed inc.proto = true →
      row.send_cold.limited_credit ≠ 0#u8 →
      limitedTransmitAllowed inc.agreed (entries inc.log) = true)
    (hiw : established inc.agreed inc.proto = true → ∀ c, congestionNow (entries inc.log) = some c →
      firstDataAcked inc.agreed inc.proto = false → recoveryEntered inc.agreed (entries inc.log) = false →
      0 < newOctets inc.agreed inc.proto x.seg →
      limitedTransmitSend inc.agreed (entries inc.log) x.seg = false →
      let iwSegs := if synLost inc.proto then 1 else initialWindowSegments c.smss
      (((prefixes (entries inc.log)).filter fun q => match q.2 with
        | .sent t _ => established inc.agreed (proj q.1) && streamSend inc.agreed (proj q.1) t.seg &&
            0 < newOctets inc.agreed (proj q.1) t.seg && !limitedTransmitSend inc.agreed q.1 t.seg
        | _ => false).length) < iwSegs) :
    streamSend inc.agreed inc.proto x.seg = true → x.seg.data ≠ [] →
    established inc.agreed inc.proto = true →
    ∃ c, congestionNow (entries inc.log) = some c ∧ x.seg.data.length ≤ c.smss ∧
      (firstDataAcked inc.agreed inc.proto = false → recoveryEntered inc.agreed (entries inc.log) = false →
        0 < newOctets inc.agreed inc.proto x.seg →
        limitedTransmitSend inc.agreed (entries inc.log) x.seg = false →
        let iwSegs := if synLost inc.proto then 1 else initialWindowSegments c.smss
        (((prefixes (entries inc.log)).filter fun q => match q.2 with
          | .sent t _ => established inc.agreed (proj q.1) && streamSend inc.agreed (proj q.1) t.seg &&
              0 < newOctets inc.agreed (proj q.1) t.seg && !limitedTransmitSend inc.agreed q.1 t.seg
          | _ => false).length) < iwSegs) ∧
      ∀ i < x.seg.data.length, CwndOctetOk inc.agreed (entries inc.log) x.seg c i := by
  intro hs hd hest
  have hproto : proj (entries inc.log) = inc.proto := rfl
  have htext : 0 < built.plan.text.val := by
    rw [← hdlen]; exact List.length_pos_iff.mpr hd
  obtain ⟨hsu, hsb, hnosyn⟩ := hspan htext
  have issUna := ready.iss_una
  have issNext := ready.iss_next
  have nextMax := ready.next_max
  have unaMax := ready.una_max
  have hwf := (rows.slot_wf at_ row slot).connected four
  have unaNext := hwf.una_le_next
  have maxSpan := hwf.send_room
  -- SYN sent: an established log has our SYN acknowledged
  have hissMax : row.send.iss.val < row.send.max.val := by
    by_contra hle
    have hmi : row.send.max.val = row.send.iss.val := by
      dsimp only [conn.Conn.send] at *; omega
    have hnil := (hrm.unsent_syn_no_syns four hmi).1
    have hf := sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto hnil
    unfold established at hest
    rw [hf] at hest
    simp at hest
  obtain ⟨_, huna, hnxt, hsynAcked, _⟩ := hrm.snd_sync four hissMax
  have pos := pos hissMax
  have live : row.state ≠ .TimeWait := fun t => hd (htw_data t)
  have hlt := hlt live hest
  have hiw := hiw hest
  -- the octets outstanding within the send queue are held (`sent_before`)
  have held : ∀ k, row.send.una.val ≤ k → k < row.send.max.val →
      k < row.send.una.val + row.send_buffer.len.val →
      sentBefore inc.agreed inc.proto (UInt32.ofNat k) = true := by
    have hissUna : row.send.iss.val < row.send.una.val := by
      unfold established at hest
      rw [hsynAcked] at hest
      exact (by simpa using hest : _ ∧ _).2
    intro k h1 h2 h3
    have hts : textStart row = row.send.una.val := by
      unfold textStart; dsimp only [conn.Conn.send] at hissUna ⊢; omega
    rw [hrm.sent_before four k (by rw [hts]; exact h1) (by
      rw [hts]; dsimp only [conn.Conn.send] at h2 h3 maxSpan ⊢; omega)]
    simpa using h2
  obtain ⟨⟨c, hc, hcw, _, hsm⟩, hsmss, _, _, _, hfast, hinrec, _⟩ := hrm.cong_sync four hest
  -- one spelling for the row's fields
  simp only [conn.Conn.send, conn.Conn.congestion, conn.Conn.agreed, conn.Conn.send_cold] at floor pos held issUna issNext nextMax unaMax unaNext maxSpan hissMax huna hnxt hcw hsm hsmss hfast hsu hsb hend_span
  -- the row the plan was made on: this row with its cwnd before the restart after idle
  obtain ⟨src, srcEq, srcCwnd, srcPlan⟩ := ready.plan_source (Or.inl htext)
  have esend : src.incarnation.send = row.incarnation.send := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have eresend : src.incarnation.resend = row.incarnation.resend := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) srcEq; exact e
  have ecold : src.incarnation.send_cold = row.incarnation.send_cold := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send_cold) srcEq; exact e
  have esack : src.sacked = row.sacked := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have emss : src.incarnation.congestion.mss = row.incarnation.congestion.mss := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.mss) srcEq; exact e
  have erec : src.incarnation.congestion.recovery = row.incarnation.congestion.recovery := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.congestion.recovery) srcEq; exact e
  have eagreed : src.incarnation.agreed = row.incarnation.agreed := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.agreed) srcEq; exact e
  have roomy := limitedTransmitRoom_of_run (source := src) rows slot four live sackRow hrm hest hissMax
    srcEq srcCwnd
  have lost := TcpLayerTopInv.hlost_of_rowsInv rows slot
  have hpo := TcpLayerSegmentOut.plan_ok _ _ _ _ src built.plan srcPlan
    (fun hl => by rw [eresend] at hl; rw [esack, esend]; exact lost hl)
  unfold TcpLayerSegmentOut.PlanOk TcpLayerSegmentOut.LimitedTransmitPlan at hpo
  rw [esend, eagreed] at hpo
  have hmax64 : UScalar.max .U64 = 2 ^ 64 - 1 := by simp only [UScalar.max, UScalarTy.numBits]
  have hlim : seq.LIMIT.val = 2 ^ 62 := seq.LIMIT_val
  have maxLt := ready.max_lt
  rw [hlim] at maxLt
  have hev := hcur.end_val
  have hend : built.plan.seq.val + built.plan.text.val ≤ end1.val := by
    rw [hev]; omega
  -- the text is at most one SMSS
  have hlen : built.plan.text.val ≤ row.incarnation.agreed.send_mss.val := by
    rcases hpo with ⟨-, h0 | ⟨-, h1⟩ | ⟨h1, -, -, hm⟩ | ⟨-, -, -, -, -, h1, -⟩⟩ | ⟨-, h0⟩ |
        ⟨-, -, h1, -⟩ | ⟨-, h0, -⟩
    all_goals omega
  refine ⟨c, hc, ?_, hiw c hc, ?_⟩
  · rw [hdlen, hsm]
    exact Nat.le_trans hlen hsmss
  intro i hi
  rw [hdlen] at hi
  -- the octet's place: SND.UNA + (seq - SND.UNA) + i
  have hfirst : x.seg.firstDataSeq = UInt32.ofNat built.plan.seq.val := by
    unfold Segment.firstDataSeq; rw [hsyn, hnosyn, hseq]; rfl
  have hoff : (x.seg.firstDataSeq + UInt32.ofNat i - (sndState inc.agreed inc.proto).una).toNat =
      built.plan.seq.val + i - row.send.una.val := by
    rw [hfirst, huna]
    exact off_toNat hsu (by clear * - hi hend hend_span hsu; omega)
  have hy : x.seg.firstDataSeq + UInt32.ofNat i = UInt32.ofNat (built.plan.seq.val + i) := by
    rw [hfirst]
    apply TcpProtoSpec.SendStream.u32_eq_of_toNat_eq
    rw [TcpProtoSpec.SendStream.u32_add_toNat]
    simp only [UInt32.toNat_ofNat']
    omega
  -- the send window (`DataWindowOk`)
  have hka : keepAliveForm (sndState inc.agreed inc.proto) x.seg = false := by
    unfold streamSend at hs; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.2
  have hrst : x.seg.header.flags.rst = false := by
    unfold streamSend at hs; simp only [Bool.and_eq_true, Bool.not_eq_true'] at hs; exact hs.1
  unfold DataWindowOk at hdw
  rw [hka] at hdw
  have hwin := (hdw hrst).1 i (by rw [hdlen]; exact hi)
  cases hpw : peerAckWindow inc.agreed inc.proto with
  | none =>
    rw [hpw] at hwin
    rw [hsyn, hnosyn] at hwin
    cases hwin
  | some aw =>
    obtain ⟨ak, w⟩ := aw
    rw [hpw] at hwin
    have hak : ak = (sndState inc.agreed inc.proto).una := by
      unfold peerAckWindow at hpw
      cases hw' : (sndState inc.agreed inc.proto).wnd with
      | none => rw [hw'] at hpw; cases hpw
      | some v => rw [hw'] at hpw; exact (Prod.mk.inj (Option.some.inj hpw)).1.symm
    have byCwnd := octet_of_cwnd inc.agreed (entries inc.log) x.seg c i ak w hpw hak hwin
    rw [hproto, hoff, hcw] at byCwnd
    have byLimited := octet_of_limited inc.agreed (entries inc.log) x.seg c i ak w hpw hak hwin
    rw [hproto, hoff, hcw, hsm] at byLimited
    have byEpisode := octet_of_episode inc.agreed (entries inc.log) x.seg c i
    rw [hproto, hoff, hsm] at byEpisode
    have span1 := maxSpan.1
    have hfreshAt : ∀ k, row.incarnation.send.max.val ≤ k →
        k < row.incarnation.send.una.val + 2147483648 →
        sentBefore inc.agreed inc.proto (UInt32.ofNat k) = false := fun k h1 h2 =>
      TcpLayerTopDataUserHelpers.sentBefore_false_of_ge_max hvu
        (Or.inr ⟨huna, hnxt, unaMax, by clear * - span1; omega⟩) h1 h2
    obtain hwalk := plan_cwnd_walk _ _ _ _ src built.plan
      (fun _ => by rw [esend]; exact issUna) (fun _ => by rw [esend]; exact issNext)
      (fun _ => by rw [esend]; exact nextMax) (fun _ => by rw [esend]; exact unaMax) srcPlan
    have hFastEp : row.incarnation.congestion.recovery = .Fast →
        (lossEpisode inc.agreed (entries inc.log)).1.isSome = true := fun hF => by
      rcases (hfast.mp hF) with hr | hl
      · exact hinrec hr
      · exact hl
    clear hwin hdw hpw hrm sackRow rows slot hvu hcur hiw srcEq srcPlan lost hspan maxSpan hev hc hfast hinrec
    simp only [conn.Conn.send, conn.Conn.congestion, conn.Conn.agreed, conn.Conn.send_cold] at *
    have ltCase : row.incarnation.send.next = row.incarnation.send.max →
        row.incarnation.send_cold.limited_credit ≠ 0#u8 →
        row.incarnation.send.max.val - row.incarnation.send.una.val + built.plan.text.val ≤
          src.incarnation.congestion.cwnd.val + 2 * row.incarnation.congestion.mss.val →
        built.plan.seq.val = row.incarnation.send.next.val →
        limitedTransmitRoom inc.agreed (entries inc.log) = true →
        CwndOctetOk inc.agreed (entries inc.log) x.seg c i := by
      intro atMax credit twoSeg seqNext pipeRoom
      clear hpo
      have seqMax : built.plan.seq.val = row.incarnation.send.max.val := by rw [seqNext, atMax]
      apply byLimited
      · rw [hy]
        exact hfreshAt _ (by omega) (by omega)
      · rw [hlt credit, pipeRoom]; rfl
      · omega
    rcases hwalk with ⟨hnew, _⟩ | ⟨hres, hfirstP⟩ | ⟨hres, hlostP⟩ | ⟨_, _, hretryP⟩
    · -- new text, a persist probe, or Limited Transmit
      obtain ⟨atNext, kind⟩ := hnew (Or.inl htext)
      have seqNext : built.plan.seq.val = row.incarnation.send.next.val := by
        rw [atNext, esend]
      unfold PlanKind at kind
      rw [esend] at kind
      have cwndRoom : row.incarnation.send.next.val + built.plan.text.val ≤ row.incarnation.send.una.val +
          min (TcpEffect.openWindow row.incarnation.send) src.incarnation.congestion.cwnd.val →
          CwndOctetOk inc.agreed (entries inc.log) x.seg c i := by
        intro room
        clear hpo
        apply byCwnd
        have := Nat.min_le_right (TcpEffect.openWindow row.incarnation.send) src.incarnation.congestion.cwnd.val
        omega
      rcases kind with syn | ⟨-, room⟩ | ⟨ht0, -, -⟩ | ⟨-, hmu, probe | room⟩ | ⟨lim, pipeRoom, -⟩
      · rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, hnosyn] at syn; cases syn
      · exact cwndRoom room
      · rw [ht0] at htext; exact absurd htext (Nat.lt_irrefl 0)
      · -- a persist probe of one octet: nothing outstanding
        have hmuv : row.incarnation.send.max.val = row.incarnation.send.una.val := by rw [hmu]
        have cwPos := pos (Or.inr hmu)
        clear hpo
        apply byCwnd; omega
      · exact cwndRoom room
      · clear hpo
        obtain ⟨atMax, credit, -, -, -, -, -, twoSeg, -⟩ := lim
        rw [esend] at atMax twoSeg
        rw [ecold] at credit
        exact ltCase atMax credit (by rw [← emss]; exact twoSeg) seqNext (roomy pipeRoom)
    · -- the segment owed again (`plan_first`)
      clear hpo
      have room := plan_first_room _ _ _ _ src built.plan hfirstP htext
      obtain ⟨-, textMax, -, -⟩ := TcpLayerSegmentOut.plan_first_ok _ _ _ _ src built.plan hfirstP
      rw [esend, erec, eagreed] at room
      rw [esend] at textMax
      have resendOwed : row.incarnation.resend ≠ .No := by
        rw [← eresend, hres]; intro h; cases h
      rcases room with ⟨-, -, notFast, hseqU, ht1, -⟩ | ⟨hle, -, hmssT, hcwRoom⟩
      · have cwPos := pos (Or.inl notFast)
        have hsv : built.plan.seq.val = row.incarnation.send.una.val := by rw [hseqU]
        apply byCwnd; omega
      · by_cases hgt : row.incarnation.send.una.val < built.plan.seq.val
        · apply byCwnd
          have := hcwRoom hgt
          omega
        · by_cases hF : row.incarnation.congestion.recovery = .Fast
          · apply byEpisode
            · exact hFastEp hF
            · rw [hfirst, huna]; congr 1; omega
            · rw [hy]; exact held _ (by omega) (by omega) (by omega)
            · omega
          · have fl := floor hF resendOwed
            apply byCwnd; omega
    · -- a lost segment (`plan_lost`)
      clear hpo
      obtain ⟨-, hsat, -, -⟩ := plan_lost_room _ _ _ _ src built.plan hlostP
      rw [esend] at hsat
      apply byCwnd
      omega
    · -- an armed path-MTU repair (`plan_path_retry`): within cwnd from SND.UNA
      clear hpo
      have hsat := TcpLayerFlight.plan_path_retry_cwnd_bound hretryP
      rw [esend] at hsat
      apply byCwnd
      omega

end TcpLayerTopStreamCwndBnd

#print axioms TcpLayerTopStreamCwndBnd.row_cwndBnd_new
