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
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Row.Emit.Inputs.RowMatchesIncAfterEmit
import TcpLayer.Lemmas.Timers.Tick.Row.ArmIdleSpec

/-! # TcpLayerTopTimersRowEmitResidual: the urgent pointer of an emitted segment

`emitStep_hurg_active`: with urgent data outstanding (`send_cold.urgent_active`), the local
SND.UP that `emitSendLocal` records for the emitted segment is what `SendUrgentOk` asks
(RFC 9293 section 3.8.5, MUST-30, MUST-31; RFC 7323 Appendix A): SND.UP itself while the
urgent end is less than 2^31 octets past the segment's stream position, an in-front value
otherwise, and nothing once the segment starts at or past the urgent end. The keep-alive
(SEG.SEQ = SND.UNA - 1) is the one segment below SND.UNA, and `SendUrgentOk` exempts it.

`ackedStreamOffset_eq_una`: the log's acknowledged stream offset is SND.UNA - ISS - 1 (0 while
SND.UNA = ISS), our FIN unsent, in flight or acknowledged. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopTimersRowEmitInputs (emitSendLocal)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitResidual

section Urgent

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}

private theorem sub_ofNat_toNat {a b : Nat} (hab : b ≤ a) (hd : a - b < 4294967296) :
    (UInt32.ofNat a - UInt32.ofNat b).toNat = a - b := by
  rw [UInt32.toNat_sub, TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32]
  have wrap : a % 4294967296 = (b + (a - b)) % 4294967296 := by congr 1; omega
  omega

private theorem lt32_ofNat_true {a b : Nat} (h : a < b) (hd : b - a < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_true_eq]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem lt32_ofNat_false {a b : Nat} (hab : b ≤ a) (hd : a - b < 2147483648) :
    lt32 (UInt32.ofNat a) (UInt32.ofNat b) = false := by
  rw [TcpLayerArrive.lt32_nat]
  simp only [UInt32.toNat_ofNat', decide_eq_false_iff_not, not_and, Nat.not_lt]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := by decide
  rw [h32]
  omega

private theorem le32_ofNat_true {a b : Nat} (h : a ≤ b) (hd : b - a < 2147483648) :
    le32 (UInt32.ofNat a) (UInt32.ofNat b) = true := by
  unfold le32
  rcases Nat.eq_or_lt_of_le h with e | lt
  · subst e; simp
  · rw [lt32_ofNat_true lt hd]; simp

private theorem le32_ofNat_succ_false (a : Nat) :
    le32 (UInt32.ofNat (a + 1)) (UInt32.ofNat a) = false := by
  unfold le32
  rw [lt32_ofNat_false (Nat.le_succ a) (by omega)]
  have hne : (UInt32.ofNat (a + 1) == UInt32.ofNat a) = false := by
    rw [beq_eq_false_iff_ne]
    intro e
    have h := congrArg UInt32.toNat e
    rw [TcpLayerArrive.ofNat32, TcpLayerArrive.ofNat32] at h
    omega
  rw [hne]; rfl

/-- **The acknowledged stream offset is SND.UNA - ISS - 1**, or 0 while SND.UNA = ISS
(`TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin`,
`TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent`,
`TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false`). With our FIN acknowledged
the queue is empty, SND.MAX = SND.UNA, and the log has sent ISS + 1 + octets + FIN with all of
it acknowledged (`HasIss`), so the offset counts the octets and the FIN. -/
theorem ackedStreamOffset_eq_una (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss_max : row.send.iss.val < row.send.max.val)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_max : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hsmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0))
    (hfin_past : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.iss.val < at'.val ∧ at'.val < row.send.max.val) :
    ackedStreamOffset inc.agreed inc.proto = row.send.una.val - (row.send.iss.val + 1) := by
  have hss := hm.snd_sync hft hiss_max
  dsimp only at hss
  by_cases hiu : row.send.iss.val < row.send.una.val
  · have hts : textStart row = row.send.una.val := by unfold textStart; omega
    cases hf : row.send.fin with
    | None =>
      have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE htr hm hft (Or.inl hf)
        hiss_una huna_max hdiff (by rw [hf] at hsmb; simpa using hsmb)
      rwa [hts] at h
    | Queued =>
      have h := TcpLayerTopDataSend.ackedStreamOffset_eq_of_noFin lwB lwE htr hm hft (Or.inr hf)
        hiss_una huna_max hdiff (by rw [hf] at hsmb; simpa using hsmb)
      rwa [hts] at h
    | Sent at' =>
      by_cases hua : row.send.una.val ≤ at'.val
      · have hat := (hfinpos at' hf).1 hua
        have hlt := (hfin_past at' hf).2
        rw [hf] at hsmb
        simp only [hua, ↓reduceIte] at hsmb
        exact TcpLayerTopDataSend.ackedStreamOffset_eq_of_finSent lwB lwE htr hm
          hft hf hiu hua hat (by omega) hdiff
      · -- our FIN is acknowledged
        have hlen := (hfinpos at' hf).2 (by omega)
        have hpast := hfin_past at' hf
        rw [hf] at hsmb
        simp only [hua, ↓reduceIte] at hsmb
        have hmax_una : row.send.max.val = row.send.una.val := by omega
        have hofin : ourFinSeq inc.proto = some (UInt32.ofNat at'.val) := (hm.fin_sent_iff hft).1 at' hf
        have hwr := hm.written_eq hft
        rw [hts, hlen, hmax_una, Nat.max_self, Nat.add_zero, Nat.sub_self, Nat.add_zero] at hwr
        have hsb : (sendStream (entries inc.log)).length =
            textStart row - (row.send.iss.val + 1) - 1 + row.send_buffer.len.val := by
          have h0 := (hm.send_buf_bytes hft).1
          rw [hf] at h0
          simpa only [show at'.val < row.send.una.val by omega, ↓reduceIte] using h0
        rw [hts, hlen] at hsb
        have hwr_eq : written (entries inc.log) = (sendStream (entries inc.log)).length := rfl
        have hlp : proj (entries inc.log) = inc.proto := rfl
        rcases TcpLayerTopDataSend.seqState_ackedStreamOffset (entries inc.log)
            htr.1 htr.events_ok with
          ⟨hiss0, -, -, -⟩ | ⟨s, U, -, hi, hU⟩
        · rw [hlp] at hiss0
          have h1 := hss.1
          rw [hiss0] at h1
          cases h1
        · rw [hlp] at hi hU
          have hnxt_eq : (sndState inc.agreed inc.proto).nxt =
              s + UInt32.ofNat (1 + sentNew inc.agreed (entries inc.log) + 1) := by
            have := hi.nxt; rw [hofin] at this; simpa using this
          have huLe : U ≤ 1 + sentNew inc.agreed (entries inc.log) + 1 := by
            have := hi.uLe; rw [hofin] at this; simpa using this
          have hspan := hi.span
          have hdiff_sub : ((sndState inc.agreed inc.proto).nxt -
              (sndState inc.agreed inc.proto).una).toNat =
              1 + sentNew inc.agreed (entries inc.log) + 1 - U := by
            rw [hnxt_eq, hi.una]
            exact TcpProtoSpec.SendStream.sub_pos_le s huLe (by omega)
          have hdiff_row : ((sndState inc.agreed inc.proto).nxt -
              (sndState inc.agreed inc.proto).una).toNat = 0 := by
            rw [hss.2.2.1, hss.2.1, show row.send.max.val = row.send.una.val from hmax_una]
            simp
          have hsyn : (sndState inc.agreed inc.proto).synAcked = true := by
            rw [hss.2.2.2.1]; exact decide_eq_true hiu
          rw [hsyn] at hU
          simp only [↓reduceIte] at hU
          omega
  · have hsa0 : (sndState inc.agreed inc.proto).synAcked = false := by
      rw [hss.2.2.2.1]
      exact decide_eq_false hiu
    have h0 := TcpLayerTopDataSend.ackedStreamOffset_zero_of_synAcked_false (entries inc.log)
      htr.1 htr.events_ok hsa0
    change ackedStreamOffset inc.agreed inc.proto = 0 at h0
    rw [h0]
    omega

/-- **`RowEmitMinimalStep.hurg_active`**: the urgent pointer the row emit records for a
non-SYN, non-RST segment other than the keep-alive while urgent data is outstanding. The
segment starts at or above SND.UNA (`hseq_ge`), or is the keep-alive one octet below it
(`hka_seg`: SND.MAX = SND.UNA, a bare `ACK` with no text, so `keepAliveForm` holds and the
hypothesis excludes it). Its stream position is `planSeq - (ISS + 1)` and the urgent end is
`SND.UP = ISS + 1 + off` (`urgent_sync`), so `emitSendLocal`'s choice is the one asked. -/
theorem emitStep_hurg_active (lwB : PoolProofs.Lawful bR bM) (lwE : PoolProofs.Lawful eR eM)
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {net : Network}
    {planSeq : U64} {seg : Segment}
    (htr : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key net 0 tcpEndpointConfig
      inc.agreed (entries inc.log) inc.start.isReopened)
    (hm : RowMatchesInc lwB lwE l nm row inc) (hft : HasFourTuple row.state)
    (hiss_una : row.send.iss.val ≤ row.send.una.val)
    (huna_max : row.send.una.val ≤ row.send.max.val)
    (hdiff : row.send.max.val - row.send.una.val ≤ 1073741826)
    (hsmb : row.send.max.val ≤ textStart row + row.send_buffer.len.val +
      (match row.send.fin with | .Sent at' => if row.send.una.val ≤ at'.val then 1 else 0 | _ => 0))
    (hfinpos : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      (row.send.una.val ≤ at'.val → at'.val = textStart row + row.send_buffer.len.val) ∧
      (at'.val < row.send.una.val → row.send_buffer.len.val = 0))
    (hfin_past : ∀ at' : U64, row.send.fin = conn.Fin.Sent at' →
      row.send.iss.val < at'.val ∧ at'.val < row.send.max.val)
    (hseq : seg.header.seq = UInt32.ofNat planSeq.val)
    (hseq_le : planSeq.val ≤ row.send.max.val)
    (hseq_ge : row.send.una.val ≤ planSeq.val ∨ planSeq.val + 1 = row.send.una.val)
    (hka_seg : planSeq.val + 1 = row.send.una.val →
      row.send.max.val = row.send.una.val ∧ seg.header.flags.ack = true ∧
      seg.header.flags.fin = false ∧ seg.header.flags.urg = false ∧ seg.data.length = 0) :
    let loc := emitSendLocal inc.agreed inc.proto row planSeq seg
    row.incarnation.send_cold.urgent_active = true →
    seg.header.flags.rst = false → seg.header.flags.syn = false →
    keepAliveForm (sndState inc.agreed inc.proto) seg = false →
    ∀ iss, (sndState inc.agreed inc.proto).iss = some iss →
      match urgentEndOffset (entries inc.log) with
      | none => loc.sndUp = none
      | some off =>
        let segOff := segStreamOffset inc.agreed inc.proto seg.header.seq
        if ackedStreamOffset inc.agreed inc.proto < off ∧ segOff < off then
          if off - segOff < 2 ^ 31 then loc.sndUp = some (iss + 1 + UInt32.ofNat off)
          else
            ∃ up, loc.sndUp = some up ∧
              lt32 seg.header.seq up = true ∧ 65536 ≤ (up - seg.header.seq).toNat
        else loc.sndUp = none := by
  intro loc hact hrst hsyn hka iss hiss
  have hurg := hm.urgent_sync hft
  -- Our SYN has gone: an unsent SYN leaves the log without an ISS.
  have hiss_max : row.send.iss.val < row.send.max.val := by
    by_contra hle
    have hmi : row.send.max.val = row.send.iss.val := by omega
    have hnil := (hm.unsent_syn_no_syns hft hmi).1
    rw [TcpLayerTopTimersTickRow.sndState_iss_none_of_ourSyns_nil _ _ hnil] at hiss
    cases hiss
  have hss := hm.snd_sync hft hiss_max
  dsimp only at hss
  rw [hss.1] at hiss
  obtain rfl := (Option.some.inj hiss).symm
  have hacked := ackedStreamOffset_eq_una lwB lwE htr hm hft hiss_max hiss_una huna_max hdiff hsmb
    hfinpos hfin_past
  cases huo : urgentEndOffset (entries inc.log) with
  | none =>
    rw [huo] at hurg
    rw [hurg] at hact
    cases hact
  | some off =>
    rw [huo] at hurg
    have hup := hurg.1 hact
    have hlt := hurg.2.mp hact
    rw [hacked] at hlt
    dsimp only
    rcases hseq_ge with hge | hka1
    · -- The segment's stream position is planSeq - (ISS + 1).
      have hoff : segStreamOffset inc.agreed inc.proto seg.header.seq =
          planSeq.val - (row.send.iss.val + 1) := by
        unfold segStreamOffset
        dsimp only
        rw [hss.2.2.2.1, hss.2.1, hseq, hacked]
        by_cases hiu : row.send.iss.val < row.send.una.val
        · simp only [decide_eq_true hiu, ↓reduceIte, Nat.cast_zero]
          rw [show UInt32.ofNat row.send.una.val + UInt32.ofNat 0 = UInt32.ofNat row.send.una.val by
            simp]
          rw [le32_ofNat_true hge (by omega)]
          simp only [↓reduceIte]
          rw [sub_ofNat_toNat hge (by omega)]
          omega
        · have hu : row.send.una.val = row.send.iss.val := by omega
          simp only [decide_eq_false hiu, Bool.false_eq_true, ↓reduceIte]
          rw [TcpLayerSegmentFin.ofNat32_add, hu]
          by_cases hp : row.send.iss.val + 1 ≤ planSeq.val
          · rw [le32_ofNat_true hp (by omega)]
            simp only [↓reduceIte]
            rw [sub_ofNat_toNat hp (by omega)]
            omega
          · have hpe : planSeq.val = row.send.iss.val := by omega
            rw [hpe, le32_ofNat_succ_false]
            simp
      rw [hoff]
      have hsel : loc.sndUp =
          if row.send_cold.urgent_active && !seg.header.flags.syn &&
              decide (row.send.una.val ≤ planSeq.val ∧ planSeq.val < row.send_cold.urgent.val) then
            if row.send_cold.urgent.val - max planSeq.val (row.send.iss.val + 1) < 2 ^ 31 then
              some (UInt32.ofNat row.send_cold.urgent.val)
            else some (UInt32.ofNat (planSeq.val + 2 ^ 31 - 1))
          else none := rfl
      have hupv : row.send_cold.urgent.val = row.send.iss.val + 1 + off := hup
      have hact' : row.send_cold.urgent_active = true := hact
      have hlt0 : ackedStreamOffset inc.agreed inc.proto < off := hurg.2.mp hact
      rw [hsel]
      by_cases hin : planSeq.val - (row.send.iss.val + 1) < off
      · have hcond : (row.send_cold.urgent_active && !seg.header.flags.syn &&
            decide (row.send.una.val ≤ planSeq.val ∧ planSeq.val < row.send_cold.urgent.val)) = true := by
          rw [hact', hsyn, hupv]
          simp only [Bool.not_false, Bool.and_true, Bool.true_and, decide_eq_true_eq]
          exact ⟨hge, by omega⟩
        simp only [hcond, hlt0, hin, and_self, ↓reduceIte]
        by_cases hnear : off - (planSeq.val - (row.send.iss.val + 1)) < 2 ^ 31
        · have hd : row.send_cold.urgent.val - max planSeq.val (row.send.iss.val + 1) < 2 ^ 31 := by
            rw [hupv]; omega
          simp only [hnear, hd, ↓reduceIte]
          rw [hupv, ← TcpLayerSegmentFin.ofNat32_add, ← TcpLayerSegmentFin.ofNat32_add]
          rfl
        · have hd : ¬ (row.send_cold.urgent.val - max planSeq.val (row.send.iss.val + 1) < 2 ^ 31) := by
            rw [hupv]; omega
          simp only [hnear, hd, ↓reduceIte]
          refine ⟨_, rfl, ?_, ?_⟩
          · rw [hseq]; exact lt32_ofNat_true (by omega) (by omega)
          · rw [hseq, sub_ofNat_toNat (by omega) (by omega)]; omega
      · have hcond : (row.send_cold.urgent_active && !seg.header.flags.syn &&
            decide (row.send.una.val ≤ planSeq.val ∧ planSeq.val < row.send_cold.urgent.val)) = false := by
          rw [hupv]
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, not_and, Nat.not_lt]
          right; intro _; omega
        simp only [hcond, hin, and_false, Bool.false_eq_true, ↓reduceIte]
    · -- The keep-alive below SND.UNA: `keepAliveForm` holds, against the hypothesis.
      exfalso
      obtain ⟨hmu, hack, hfin, hurg0, hlen⟩ := hka_seg hka1
      have hiu : row.send.iss.val < row.send.una.val := by omega
      have hform : keepAliveForm (sndState inc.agreed inc.proto) seg = true := by
        unfold keepAliveForm
        rw [hss.2.2.2.1, hss.2.1, hss.2.2.1, hmu, hack, hsyn, hfin, hrst, hurg0, hseq, hlen]
        have hnx : UInt32.ofNat row.send.una.val - 1 = UInt32.ofNat planSeq.val := by
          rw [← hka1, ← TcpLayerSegmentFin.ofNat32_add]
          simp
        rw [hnx]
        simp [hiu]
      rw [hform] at hka
      cases hka

end Urgent

end TcpLayerTopTimersRowEmitResidual
