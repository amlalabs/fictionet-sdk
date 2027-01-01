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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Stream.SendData
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit from nothing outstanding: the segment is a stream send at SND.UNA

`stream_occupies`: a row emit that puts data outstanding from nothing outstanding (SND.MAX =
SND.UNA before, SND.UNA < SND.MAX after) sends a segment that starts at SND.UNA (the plan starts
at or past SND.UNA, `HeldBelow`, and at or below SND.MAX), has sequence space, and is a stream
send: no RST, and no keep-alive (its sequence number is SND.NXT, not SND.NXT - 1). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitRetransFresh

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- The position a segment starts at is occupied when the segment has length. -/
theorem occupies_own_start {sg : TcpProtoSpec.Segment} {s : Nat}
    (hseq : sg.header.seq = UInt32.ofNat s) (hpos : 0 < sg.segLen) :
    occupies sg (UInt32.ofNat s) = true := by
  unfold occupies
  rw [TcpLayerAcceptable.inRange32_eq, hseq]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  omega

theorem ofNat_ne_sub_one (m : Nat) :
    (UInt32.ofNat m == UInt32.ofNat m - 1) = false := by
  apply beq_eq_false_iff_ne.mpr
  intro h
  have h2 := congrArg UInt32.toNat h
  rw [UInt32.toNat_sub] at h2
  simp only [UInt32.toNat_ofNat'] at h2
  have : (1 : UInt32).toNat = 1 := rfl
  rw [this] at h2
  omega

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- The segment's length is the plan's sequence extent. -/
theorem segLen_end
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    seg.segLen + s'.built.plan.seq.val = end1.val := by
  have e := C.hcur.end_val
  rw [TcpLayerTopTimersRowEmitActive.synMask_testBit,
    TcpLayerTopRowEmitRecords.finMask_testBit'] at e
  rw [e]
  unfold Segment.segLen
  rw [C.hdlen, C.hsyn, C.hfin]
  split_ifs <;> omega

/-- **The segment that puts data outstanding from nothing outstanding** starts at SND.UNA, has
sequence space, and is a stream send. -/
theorem stream_occupies
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hmu : row.send.max.val = row.send.una.val) (hlt' : row'.send.una.val < row'.send.max.val) :
    s'.built.plan.seq.val = row.send.una.val ∧ 0 < seg.segLen ∧
      streamSend inc.agreed inc.proto seg = true ∧
      occupies seg (UInt32.ofNat row.send.una.val) = true := by
  have hu : row'.incarnation.send.una = row.incarnation.send.una := C.hcur.una
  have hmaxv := C.hcur.max_val
  have seqLe : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  have seglen := segLen_end C
  have hm : row.incarnation.send.max.val = row.incarnation.send.una.val := hmu
  have grows : row.incarnation.send.max.val < end1.val := by
    have h : row'.incarnation.send.una.val < row'.incarnation.send.max.val := hlt'
    rw [hu, hmaxv, Nat.max_def] at h
    split at h <;> omega
  have unaNext := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  have nextMax := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).next_le_max
  have occ := C.hcur.end_ne.mp (fun e => by
    have v : end1.val = s'.built.plan.seq.val := by rw [e]
    omega)
  have unaLe : row.incarnation.send.una.val ≤ s'.built.plan.seq.val :=
    C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una unaNext nextMax occ
  have seqU : s'.built.plan.seq.val = row.incarnation.send.una.val := by omega
  have hpos : 0 < seg.segLen := by omega
  have hown : occupies seg (UInt32.ofNat s'.built.plan.seq.val) = true :=
    occupies_own_start C.hseq hpos
  rw [seqU] at hown
  refine ⟨seqU, hpos, ?_, hown⟩
  unfold streamSend
  rw [C.hno_rst]
  have kaf : keepAliveForm (sndState inc.agreed inc.proto) seg = false := by
    unfold keepAliveForm
    cases hs : seg.header.flags.syn
    · cases hf : seg.header.flags.fin
      · have tpos : 0 < s'.built.plan.text.val := by
          unfold Segment.segLen at hpos; rw [hs, hf, C.hdlen] at hpos; simpa using hpos
        have hiu : row.send.iss.val < row.send.una.val :=
          TcpLayerTopTimersRowEmitStreamSendData.text_iss_lt_una C.hff C.hspan C.ready.iss_una
            (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2
            (fun h1 h2 => C.hrm0.syn_unacked_no_text C.hft h2 h1) C.hreads.closing_no_text tpos
        have issLt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
          change row.incarnation.send.iss.val < row.incarnation.send.una.val at hiu
          omega
        obtain ⟨_, _, hnxt0, _⟩ := C.hrm0.snd_sync C.hft issLt
        have hq : (seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1) = false := by
          rw [hnxt0, C.hseq, seqU, ← hm]; exact ofNat_ne_sub_one _
        simp [hq]
      · simp
    · simp
  rw [kaf]; rfl

end TcpLayerTopEmitRetransFresh
