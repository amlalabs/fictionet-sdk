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
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Emit.Send.PlanNoHigh
import TcpLayer.Lemmas.Emit.Send.Urg.Wire
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.OfferRow.SentOctetsNilOfSentNewZero
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the URG clauses of `SendRules`

RFC 9293 section 3.8.5 (MUST-30, MUST-31): the emitted segment carries URG exactly when
`loc.sndUp` is set ahead of it, and its urgent field points at SND.UP, or past the segment's end
when SND.UP is 65536 or more ahead (RFC 7323 Appendix A).

`output.Conn.outgoing` (output.rs) sets URG and the field `min(SND.UP - SEG.SEQ, 65535)` under
the same guard `emitSendLocal` uses for `sndUp`: urgent pending, no SYN, and
`SND.UNA <= SEG.SEQ < SND.UP`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmitInputs (emitSendLocal)
open TcpLayerTopEmitSendUrgWire (write_urgent)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendUrgClause

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem sub_ofNat_toNat {a b : Nat} (hab : b ≤ a) (hd : a - b < 4294967296) :
    (UInt32.ofNat a - UInt32.ofNat b).toNat = a - b := by
  rw [UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have wrap : a % 4294967296 = (b + (a - b)) % 4294967296 := by congr 1; omega
  omega

theorem lt32_ofNat_true {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

/-- The urgent guard of `output.Conn.outgoing` for plan `pl`. -/
def urgGuard {B E : Type} (row : conn.Conn B E) (pl : output.Plan) : Bool :=
  row.incarnation.send_cold.urgent_active && !pl.flags.val.testBit 1 &&
    decide (row.incarnation.send.una.val ≤ pl.seq.val) &&
    decide (pl.seq.val < row.incarnation.send_cold.urgent.val)

/-- The urgent field `write` puts on the wire. -/
theorem urgent_field_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    seg.header.urgent.toNat = if urgGuard row s'.built.plan then
      min (row.incarnation.send_cold.urgent.val - s'.built.plan.seq.val) 65535 else 0 :=
  write_urgent _ _ _ _ row s'.built hd.len out out' seg C.ready C.hspan C.hwr C.hencs

/-- The URG bit `write` puts on the wire is the guard. -/
theorem urg_bit_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    seg.header.flags.urg = urgGuard row s'.built.plan := by
  obtain ⟨b5, b6, b7⟩ := TcpLayerTopEmitSendPlanNoHigh.high_bits C
  obtain ⟨_, _, _, _, _, _, _, hurg⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
    s'.built hd.len out out' seg C.ready C.hspan b5 b6 b7 C.hwr C.hencs
  rw [hurg]; rfl

/-- The emitted text is under 65535 octets: header and text fit the 65535-octet segment, and the
header is at least 20 octets. -/
theorem text_lt_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    s'.built.plan.text.val < 65535 := by
  obtain ⟨_, htot, hmax, hfast, hfull⟩ := TcpLayerTopTimersBurstHost.build_header_and_len _ _ _ _ row
    s'.built.plan s'.built C.ready.cold_tx_sound C.ready.tx_ok C.ready.built_ok
  have hcast : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
    by_cases h0 : s'.built.plan.text.val = 0
    · rw [UScalar.cast_val_eq, h0]; simp
    · have hp := Nat.pos_of_ne_zero h0
      rw [UScalar.cast_val_eq]
      have h1 := (C.hspan hp).1
      have h2 := (C.hspan hp).2.1
      have h3 : row.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := row.send_buffer.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
  rw [hcast] at htot
  have hhdr : 20 ≤ s'.built.header.val := by
    have hnf : output.Conn.needs_full_header mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built.plan =
        ok ((s'.built.plan.flags &&& arrive.SYN != 0#u8) ||
          (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) :=
      TcpEffect.needs_full_header_val _ _ _ _ row s'.built.plan
    cases hb : ((s'.built.plan.flags &&& arrive.SYN != 0#u8) ||
        (row.incarnation.cold_mask &&& conn.COLD_TX != 0#u8)) with
    | false =>
      rw [hb] at hnf
      rw [hfast hnf]
      cases row.incarnation.agreed.stamps <;> simp
    | true =>
      rw [hb] at hnf
      obtain ⟨o, _, hl⟩ := hfull hnf
      simp only [TcpSegmentRfc.HlOut] at hl
      omega
  omega

/-- Under the urgent guard the segment is past ISS: a non-SYN segment at SND.UNA = ISS is not
planned while urgent octets are queued. -/
theorem seq_past_iss_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1)
    (hg : urgGuard row s'.built.plan = true) :
    row.incarnation.send.iss.val + 1 ≤ s'.built.plan.seq.val := by
  have hg' := hg
  unfold urgGuard at hg'
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg'
  obtain ⟨⟨⟨hact, hsyn1⟩, hge⟩, _⟩ := hg'
  by_contra hlt
  have hiu : row.incarnation.send.iss.val ≤ row.incarnation.send.una.val := C.ready.iss_una
  have hin : row.incarnation.send.iss.val ≤ row.incarnation.send.next.val := C.ready.iss_next
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := C.ready.next_max
  have hseq_iss : s'.built.plan.seq.val = row.incarnation.send.iss.val := by omega
  have huna_v : row.incarnation.send.una.val = row.incarnation.send.iss.val := by omega
  have huna : row.send.una = row.send.iss := UScalar.val_eq_imp_iff.mpr huna_v
  -- With no octet queued the urgent end is not past SND.UNA = ISS, so URGENT is not pending.
  have empty : row.send_buffer.len = 0#usize → False := by
    intro hlen
    have hlen0 : row.send_buffer.len.val = 0 := by rw [hlen]; rfl
    have hurg := C.hrm0.urgent_sync C.hft
    have hbuf := (C.hrm0.send_buf_bytes C.hft).1
    cases huo : urgentEndOffset (entries inc.log) with
    | none =>
      rw [huo] at hurg
      have : row.incarnation.send_cold.urgent_active = false := hurg
      rw [hact] at this; cases this
    | some off =>
      rw [huo] at hurg
      have hpos := hurg.2.mp hact
      have hle := TcpLayerTopTimersOfferRow.urgentEndOffset_le_written _ off huo
      unfold written at hle
      rw [hbuf] at hle
      have hts : textStart row = row.send.iss.val + 1 := by
        unfold textStart
        change max row.incarnation.send.una.val (row.incarnation.send.iss.val + 1) =
          row.incarnation.send.iss.val + 1
        omega
      rw [hts, hlen0] at hle
      omega
  have hst := (C.hRows.syn_una_iss_sync at_ row C.hslot C.hft).2 huna
  rcases hst with hss | hsr | hfw | hcl
  · have := (C.hff.synSent_only hss).2.2
    rw [hsyn1] at this; cases this
  · have htext0 : s'.built.plan.text = 0#u64 := C.hff.synRecv_no_text hsr
    have htext0v : s'.built.plan.text.val = 0 := by rw [htext0]; rfl
    have hun : row.incarnation.send.una.val ≤ row.incarnation.send.next.val := by omega
    have place := TcpEffect.emptySeqOf_syn (s := row.incarnation.send) huna_v.le
    have clause := (C.hplan.2.2.2.1 (runsLaw laws) hiu hun hnm).imp_left fun above =>
      show s'.built.plan.seq.val ≥ row.incarnation.send.next.val ∨ 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& arrive.FIN) ≠ 0#u8 from
        above.2.elim .inl fun more => more.elim (.inr ∘ .inl) fun rest => rest.elim (.inr ∘ .inr)
          fun atMax => .inl (by rw [atMax, place]; exact hnm)
    rcases clause with (hnext | htext | hfin) | ⟨h1, h2, _, _⟩
    · have hni : row.incarnation.send.next = row.incarnation.send.iss :=
        UScalar.val_eq_imp_iff.mpr (by omega)
      rcases C.hplan.2.2.2.2.2.2.1 hni with h | hmx
      · rw [hsyn1] at h; cases h
      · have hmi : row.incarnation.send.max = row.incarnation.send.iss := by
          rw [← place, ← hmx]; exact UScalar.val_eq_imp_iff.mpr hseq_iss
        have := C.hplan.2.2.2.2.2.2.2.1 hsr hmi huna hun hnm
        rw [hsyn1] at this; cases this
    · omega
    · have hb0 : s'.built.plan.flags.val.testBit 0 = true := by
        by_contra hb
        apply hfin
        apply UScalar.val_eq_imp_iff.mpr
        rw [UScalar.val_and]
        have h1 : (arrive.FIN : U8).val = 1 := arrive.FIN_val
        rw [h1, Nat.and_one_is_mod]
        simp only [Nat.testBit_zero, decide_eq_true_eq] at hb
        change _ = 0
        omega
      exact empty (C.hff.synRecv_fin_empty hsr hb0)
    · have h2v : row.incarnation.send.max.val = row.incarnation.send.una.val := by rw [h2]
      omega
  · exact empty (C.hrm0.syn_unacked_no_text C.hft huna hfw)
  · exact empty (C.hreads.closing_no_text hcl huna)

/-- `emitSendLocal`'s `sndUp` for the emitted segment. -/
theorem sndUp_eq_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).loc.sndUp =
      if urgGuard row s'.built.plan then
        if row.incarnation.send_cold.urgent.val -
            max s'.built.plan.seq.val (row.incarnation.send.iss.val + 1) < 2 ^ 31 then
          some (UInt32.ofNat row.incarnation.send_cold.urgent.val)
        else some (UInt32.ofNat (s'.built.plan.seq.val + 2 ^ 31 - 1))
      else none := by
  have hs : seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 := C.hsyn
  change (emitSendLocal inc.agreed inc.proto row s'.built.plan.seq seg).sndUp = _
  unfold emitSendLocal urgGuard
  simp only [hs, Bool.and_assoc, Bool.decide_and]

theorem urgFlag_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
      ((emitTx s' row inc hd out' seg).seg.header.flags.urg = true ↔
        ∃ up, (emitTx s' row inc hd out' seg).loc.sndUp = some up ∧
          lt32 (emitTx s' row inc hd out' seg).seg.header.seq up = true) := by
  intro _
  change seg.header.flags.urg = true ↔ ∃ up, (emitTx s' row inc hd out' seg).loc.sndUp = some up ∧
    lt32 seg.header.seq up = true
  rw [urg_bit_of_ctx C, sndUp_eq_of_ctx C, C.hseq]
  cases hg : urgGuard row s'.built.plan with
  | false => simp
  | true =>
    have hp := seq_past_iss_of_ctx C hg
    have hlt : s'.built.plan.seq.val < row.incarnation.send_cold.urgent.val := by
      unfold urgGuard at hg; simp only [Bool.and_eq_true, decide_eq_true_eq] at hg; exact hg.2
    have hmax : max s'.built.plan.seq.val (row.incarnation.send.iss.val + 1) = s'.built.plan.seq.val :=
      max_eq_left hp
    simp only [hmax, ↓reduceIte, true_iff]
    split
    · exact ⟨_, rfl, lt32_ofNat_true hlt (by omega)⟩
    · exact ⟨_, rfl, lt32_ofNat_true (by omega) (by omega)⟩

theorem urgPointer_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    ∀ (up : UInt32),
      (emitTx s' row inc hd out' seg).loc.sndUp = some up →
        lt32 (emitTx s' row inc hd out' seg).seg.header.seq up = true →
          (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
            if (up - (emitTx s' row inc hd out' seg).seg.header.seq).toNat < 65536 then
              (emitTx s' row inc hd out' seg).seg.header.urgent.toNat =
                (up - (emitTx s' row inc hd out' seg).seg.header.seq).toNat
            else
              (List.length (emitTx s' row inc hd out' seg).seg.data +
                  if (emitTx s' row inc hd out' seg).seg.header.flags.syn = true then 1 else 0) <
                (emitTx s' row inc hd out' seg).seg.header.urgent.toNat := by
  intro up hup _ _
  change (if (up - seg.header.seq).toNat < 65536 then seg.header.urgent.toNat = (up - seg.header.seq).toNat
    else (seg.data.length + if seg.header.flags.syn = true then 1 else 0) < seg.header.urgent.toNat)
  rw [sndUp_eq_of_ctx C] at hup
  rw [urgent_field_of_ctx C, C.hseq, C.hdlen, C.hsyn]
  cases hg : urgGuard row s'.built.plan with
  | false => rw [hg] at hup; cases hup
  | true =>
    simp only [hg, ↓reduceIte] at hup
    have hp := seq_past_iss_of_ctx C hg
    have htext := text_lt_of_ctx C
    have hg' := hg
    unfold urgGuard at hg'
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hg'
    obtain ⟨⟨⟨_, hsyn1⟩, _⟩, hlt⟩ := hg'
    have hmax : max s'.built.plan.seq.val (row.incarnation.send.iss.val + 1) = s'.built.plan.seq.val :=
      max_eq_left hp
    simp only [hmax] at hup
    simp only [hsyn1, ↓reduceIte, Bool.false_eq_true, Nat.add_zero]
    split at hup
    · obtain rfl := Option.some.inj hup
      rw [sub_ofNat_toNat hlt.le (by omega)]
      split
      · omega
      · omega
    · obtain rfl := Option.some.inj hup
      rw [sub_ofNat_toNat (by omega) (by omega)]
      split
      · omega
      · omega


end TcpLayerTopEmitSendUrgClause
