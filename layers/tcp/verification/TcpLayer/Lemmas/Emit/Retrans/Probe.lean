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
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Emit.Retrans.Fresh
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Sent.ProbeNative
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Stream.ProbeRto
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Plan.ZeroWindow.PlanZeroWindowProbe
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Karn
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.Timers.Row.Emit.Stream.SendData
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the zero-window probe clock against the specification's probe count

`probe_since_sent` is `Conn::sent` on the probe clock for the emitted segment
(`TcpLayerTopEmitSentProbeNative.sent_probe_since`, with `COLD_TX` set by `ColdMaskSound`).
`probe_cond_iff` is the specification's test for a counted probe transmission
(`probeTransmissions`: the zero-window regime, no SYN, a stream send occupying SND.UNA) against
the native one (`sent_zwp`: no SYN, SEG.SEQ <= SND.UNA < end), with a zero send window. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitRetransProbe

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

theorem synMask_zero_iff (f : U8) : (f &&& arrive.SYN) = 0#u8 ↔ f.val.testBit 1 = false := by
  have hs : (arrive.SYN : U8).val = 2 ^ 1 := arrive.SYN_val
  have hv : (f &&& arrive.SYN).val = (f.val.testBit 1).toNat * 2 ^ 1 := by
    rw [UScalar.val_and, hs, Nat.and_two_pow]
  have z : (0#u8 : U8).val = 0 := rfl
  constructor
  · intro h
    have h0 := congrArg UScalar.val h
    rw [hv, z] at h0
    cases hb : f.val.testBit 1
    · rfl
    · rw [hb] at h0; exact absurd h0 (by decide)
  · intro hb
    apply UScalar.eq_of_val_eq
    rw [hv, hb, z]; rfl

/-- A position before a segment's start, within one cycle of its end, is not one it occupies. -/
theorem occupies_before {s : Segment} {σ z : Nat} (seq : s.header.seq = UInt32.ofNat σ)
    (h1 : z < σ) (h2 : σ - z + s.segLen ≤ 4294967296) :
    occupies s (UInt32.ofNat z) = false := by
  unfold occupies
  rw [seq, TcpLayerAcceptable.inRange32_eq, decide_eq_false_iff_not]
  simp only [UInt32.toNat_ofNat']
  omega

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

/-- A plan with text carries no SYN (`PlanTextSpan`). -/
theorem text_no_syn
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    0 < s'.built.plan.text.val → (s'.built.plan.flags &&& arrive.SYN) = 0#u8 :=
  fun hpos => (synMask_zero_iff _).mpr (C.hspan hpos).2.2

/-- With a zero send window and no SYN, `COLD_TX` is set: past SYN-SENT a zero window is a cold
transmit condition (`coldTx`), and a SYN-SENT row sends only its SYN (`synSent_only`). -/
theorem cold_tx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    row.incarnation.send.window = 0#u64 → (s'.built.plan.flags &&& arrive.SYN) = 0#u8 →
      (row.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0 := by
  intro hw hsyn
  have hw' : row.send.window = 0#u64 := hw
  have hnss : row.incarnation.state ≠ .SynSent := fun e =>
    absurd (C.hff.synSent_only e).2.2 (by rw [(synMask_zero_iff _).mp hsyn]; decide)
  have hft := C.hft
  apply C.ready.cold_tx_sound
  unfold coldTx
  cases hs : row.state <;> rw [hs] at hft <;>
    first
      | (simp [hw']; done)
      | exact absurd hs hnss
      | (simp [HasFourTuple] at hft)

/-- **`Conn::sent` on the probe clock of the emitting row**: `now` exactly when `sent_zwp`
starts it, else the clock before. -/
theorem probe_since_sent
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    row'.retrans.probe_since =
      (if row.send.window = 0#u64 ∧ (s'.built.plan.flags &&& arrive.SYN) = 0#u8 ∧
          s'.built.plan.seq.val < end1.val ∧ s'.built.plan.seq.val ≤ row.send.una.val ∧
          row.send.una.val < end1.val ∧ row.retrans.probe_since = seq.FAR
        then row.now else row.retrans.probe_since) := by
  have hend : TcpLayerTopEmitSentProbeNative.sentEnd s'.built.plan = end1.val :=
    C.hcur.end_val.symm
  have h := TcpLayerTopEmitSentProbeNative.sent_probe_since _ _ _ _ s'.clock row row' s'.built
    C.hsent (cold_tx C) (text_no_syn C)
  rw [hend, ← C.hnow] at h
  exact h

/-- With a zero send window the planner sends text only as the one octet at SND.UNA
(`plan_zero_window_probe`). -/
theorem zero_window_text_at_una
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hw0 : row.send.window = 0#u64) :
    0 < s'.built.plan.text.val → s'.built.plan.seq.val = row.send.una.val := by
  intro ht
  obtain ⟨source, hsend, hsack, hplan⟩ := C.ready.plan_origin ht
  have hsrc : source.incarnation.send = row.incarnation.send := hsend
  have hlen : source.sacked.len.val ≤ ((runsLaw laws).view source.sacked.rows).length := by
    rw [hsack]
    exact (C.hRows.slot_wf at_ row C.hslot).sack_board.len_le
  have hunx := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  obtain ⟨_, hseqU⟩ := TcpLayerTopTimersPlanZeroWindow.plan_zero_window_probe
    (runsLaw laws) hplan hlen (by rw [hsrc]; exact congrArg UScalar.val hw0)
    (by rw [hsrc]; exact hunx) (by rw [hsrc]; exact C.ready.next_max) s'.built.plan rfl ht
  rw [hsrc] at hseqU
  rw [hseqU]

/-- A segment that occupies sequence space starts at or past SND.UNA (`HeldBelow`). -/
theorem una_le_seq
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hlt : s'.built.plan.seq.val < end1.val) :
    row.send.una.val ≤ s'.built.plan.seq.val := by
  have unaNext := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).una_le_next
  have nextMax := ((C.hRows.slot_wf at_ row C.hslot).connected C.hft).next_le_max
  have occ := C.hcur.end_ne.mp (fun e => by
    have v : end1.val = s'.built.plan.seq.val := by rw [e]
    omega)
  exact C.hplan.2.2.1 (runsLaw laws) C.ready.iss_una unaNext nextMax occ

/-- A segment with no SYN that occupies SND.UNA comes after our SYN was acknowledged: text goes
only past SYN-SENT and SYN-RECEIVED with the SYN acknowledged (`text_iss_lt_una`), and a FIN
alone sits at SND.NXT past the ISS or right after the queued text (`FinOk`, `fin_sent`). -/
theorem iss_lt_una_of_occupies
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hsyn : (s'.built.plan.flags &&& arrive.SYN) = 0#u8) (hlt : s'.built.plan.seq.val < end1.val)
    (hat : s'.built.plan.seq.val = row.send.una.val) :
    row.send.iss.val < row.send.una.val := by
  have hiu := C.ready.iss_una
  by_cases ht : 0 < s'.built.plan.text.val
  · exact TcpLayerTopTimersRowEmitStreamSendData.text_iss_lt_una C.hff C.hspan C.ready.iss_una
      (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2
      (fun h1 h2 => C.hrm0.syn_unacked_no_text C.hft h2 h1) C.hreads.closing_no_text ht
  · have hsynb : s'.built.plan.flags.val.testBit 1 = false := (synMask_zero_iff _).mp hsyn
    have ev := C.hcur.end_val
    rw [TcpLayerTopTimersRowEmitActive.synMask_testBit, TcpLayerTopRowEmitRecords.finMask_testBit',
      hsynb] at ev
    have hfin : s'.built.plan.flags.val.testBit 0 = true := by
      cases hb : s'.built.plan.flags.val.testBit 0
      · rw [hb] at ev; simp at ev; omega
      · rfl
    obtain ⟨hnone, -, -, hlen, -⟩ := C.hfinOk hfin
    have wf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
    have fromNext : s'.built.plan.seq = row.incarnation.send.next →
        row.incarnation.send.next ≠ row.incarnation.send.iss → row.send.iss.val < row.send.una.val := by
      intro e ne
      have v : s'.built.plan.seq.val = row.incarnation.send.next.val := by rw [e]
      have ne' : row.incarnation.send.next.val ≠ row.incarnation.send.iss.val :=
        fun h => ne (UScalar.eq_of_val_eq h)
      change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
      change s'.built.plan.seq.val = row.incarnation.send.una.val at hat
      change row.incarnation.send.iss.val < row.incarnation.send.una.val
      omega
    cases hf : row.incarnation.send.fin with
    | None => exact absurd hf hnone
    | Queued =>
      obtain ⟨e, ne⟩ := C.hff.fin_queued_at_next hfin hf
      exact fromNext e ne
    | Sent at0 =>
      rcases C.hff.fin_sent_fresh hfin at0 hf with e | ⟨e, ne⟩
      · have hz : s'.built.plan.text.val = 0 := by omega
        have hfs : row.incarnation.send.una.val ≤ at0.val →
            at0.val = max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) +
              row.send_buffer.len.val := (wf.fin_sent at0 hf).1
        change s'.built.plan.seq.val = row.incarnation.send.una.val at hat
        change row.incarnation.send.iss.val < row.incarnation.send.una.val
        have := hfs (by omega)
        have hl : row.send_buffer.len.val = 0 := by omega
        omega
      · exact fromNext e ne

/-- **The counted probe transmission is the native probe-clock start**, with a zero send window:
the specification counts a transmission in the zero-window regime with no SYN that is a stream
send occupying SND.UNA; `sent_zwp` starts the clock for a segment with no SYN whose sequence space
covers SND.UNA. -/
theorem probe_cond_iff
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hw0 : row.send.window = 0#u64) :
    (zeroWindowRegime inc.agreed inc.proto && !(emitTx s' row inc hd out' seg).seg.header.flags.syn &&
        streamSend inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg &&
        occupies (emitTx s' row inc hd out' seg).seg (UInt32.ofNat row.send.una.val)) = true ↔
      ((s'.built.plan.flags &&& arrive.SYN) = 0#u8 ∧ s'.built.plan.seq.val < end1.val ∧
        s'.built.plan.seq.val ≤ row.send.una.val ∧ row.send.una.val < end1.val) := by
  show (zeroWindowRegime inc.agreed inc.proto && !seg.header.flags.syn &&
      streamSend inc.agreed inc.proto seg && occupies seg (UInt32.ofNat row.send.una.val)) = true ↔ _
  have seglen := TcpLayerTopEmitRetransFresh.segLen_end C
  have ev := C.hcur.end_val
  have hsynEq : seg.header.flags.syn = false ↔ (s'.built.plan.flags &&& arrive.SYN) = 0#u8 := by
    rw [C.hsyn, synMask_zero_iff]
  have wf := (C.hRows.slot_wf at_ row C.hslot).connected C.hft
  have room := wf.send_room.1
  have seqMax : s'.built.plan.seq.val ≤ row.send.max.val := C.ready.plan_facts.seq_le_max
  have extent : end1.val ≤ s'.built.plan.seq.val + s'.built.plan.text.val + 2 := by
    rw [ev]; split_ifs <;> omega
  constructor
  · intro h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨⟨⟨-, hns⟩, -⟩, hocc⟩ := h
    have hsyn0 := hsynEq.mp hns
    have hpos : 0 < seg.segLen := by
      cases hp : seg.segLen with
      | zero =>
        unfold occupies at hocc
        rw [hp, TcpLayerAcceptable.inRange32_eq] at hocc
        simp at hocc
      | succ _ => omega
    have hlt : s'.built.plan.seq.val < end1.val := by omega
    have hle := una_le_seq C hlt
    have hat : s'.built.plan.seq.val = row.send.una.val := by
      by_contra hne
      have hgt : row.send.una.val < s'.built.plan.seq.val := by omega
      have ht0 : ¬ 0 < s'.built.plan.text.val := fun ht => hne (zero_window_text_at_una C hw0 ht)
      have hfalse := occupies_before C.hseq hgt (by
        change s'.built.plan.seq.val ≤ row.incarnation.send.max.val at seqMax
        change row.incarnation.send.max.val - row.incarnation.send.una.val +
          finRoom row.incarnation.send.fin ≤ 1073741826 at room
        change row.incarnation.send.una.val < s'.built.plan.seq.val at hgt
        change s'.built.plan.seq.val - row.incarnation.send.una.val + seg.segLen ≤ 4294967296
        omega)
      rw [hfalse] at hocc
      exact Bool.false_ne_true hocc
    exact ⟨hsyn0, hlt, by omega, by omega⟩
  · rintro ⟨hsyn0, hlt, hle, -⟩
    have hat : s'.built.plan.seq.val = row.send.una.val := by
      have := una_le_seq C hlt
      omega
    have hiu := iss_lt_una_of_occupies C hsyn0 hlt hat
    have hum := C.ready.una_max
    have hissMax : row.send.iss.val < row.send.max.val := Nat.lt_of_lt_of_le hiu hum
    obtain ⟨-, hsu, hsn, hsa, -⟩ := C.hrm0.snd_sync C.hft hissMax
    have hntw : row.state ≠ .TimeWait := C.ready.occupied_not_time_wait (by
      by_contra hno
      apply Nat.lt_irrefl s'.built.plan.seq.val
      have heq : end1 = s'.built.plan.seq := by
        by_contra hne
        exact hno (C.hcur.end_ne.mp hne)
      rw [heq] at hlt
      exact hlt)
    have hadz := (TcpLayerTopRowEmitRecords.adoptedZero_iff_window C.hrm0 C.hft hntw hiu hum).mpr hw0
    have hzw : zeroWindowRegime inc.agreed inc.proto = true := by
      unfold zeroWindowRegime
      rw [hsa, hadz]
      simp [hiu]
    have hocc : occupies seg (UInt32.ofNat row.send.una.val) = true := by
      have h := TcpLayerTopEmitRetransFresh.occupies_own_start C.hseq (by omega)
      rw [hat] at h
      exact h
    have kaf : keepAliveForm (sndState inc.agreed inc.proto) seg = false := by
      by_cases hm : row.send.max.val = row.send.una.val
      · have hq : (seg.header.seq == (sndState inc.agreed inc.proto).nxt - 1) = false := by
          rw [hsn, C.hseq, hat, ← hm]
          exact TcpLayerTopEmitRetransFresh.ofNat_ne_sub_one _
        unfold keepAliveForm
        simp [hq]
      · have hq : ((sndState inc.agreed inc.proto).una == (sndState inc.agreed inc.proto).nxt) =
            false := by
          rw [hsu, hsn]
          apply beq_eq_false_iff_ne.mpr
          intro e
          have v := congrArg UInt32.toNat e
          simp only [UInt32.toNat_ofNat'] at v
          omega
        unfold keepAliveForm
        simp [hq]
    have hss : streamSend inc.agreed inc.proto seg = true := by
      unfold streamSend
      rw [C.hno_rst, kaf]
      rfl
    rw [hzw, hsynEq.mpr hsyn0, hss, hocc]
    rfl

end TcpLayerTopEmitRetransProbe
