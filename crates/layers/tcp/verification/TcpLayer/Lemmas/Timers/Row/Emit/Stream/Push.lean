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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Rows.TickIfNotDeferredBurstLe
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Inv.TopInv.RowDefs.RowMatchesIncDef

/-! # TcpLayerTopTimersRowEmitStreamPush: PSH on the segment a row writes

`EmitStreamOblResidual.push_new` (RFC 9293 section 3.9.1.2, MUST-61, with the PUSH flag not
under the user's control): a segment with new data that leaves nothing queued carries PSH.
Every plan with text carries PSH (`PlanFlagFacts.psh_of_text`), and the written PSH bit is
the plan's (`write_psh_bit`, from `TcpLayerSegmentOut.write_facts_psh`).

* `write_psh_bit`: the written segment's PSH bit is the plan's.
* `push_of_plan`: a segment with the plan's PSH bit and text length meets `push_new`.
* `emit_push_new`: `push_new` for the segment a prepared row writes.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len)
open TcpLayerTopTimersRowEmit (rowNet)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)

set_option autoImplicit false

namespace TcpLayerTopTimersRowEmitStreamPush

/-- A prepared row plans at most 65535 octets of text. -/
theorem ready_text_le {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan) :
    b.plan.text.val ≤ 65535 := by
  obtain ⟨_, htot_le, hmax_le, _, _⟩ :=
    build_header_and_len iR iM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  by_cases h0 : b.plan.text.val = 0
  · omega
  · have hp := Nat.pos_of_ne_zero h0
    have htv : (UScalar.cast .Usize b.plan.text).val = b.plan.text.val := by
      rw [UScalar.cast_val_eq]
      have h1 := (hspan hp).1
      have h2 := (hspan hp).2.1
      have h3 : c.send_buffer.len.val < 2 ^ UScalarTy.Usize.numBits := c.send_buffer.len.hBounds
      exact Nat.mod_eq_of_lt (by omega)
    rw [htv] at htot_le
    omega

/-- The PSH bit of the segment `write` writes is the plan's. -/
theorem write_psh_bit {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (seg : TcpProtoSpec.Segment)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) seg (tcpOcts out'.val)) :
    seg.header.flags.psh = b.plan.flags.val.testBit 3 := by
  have htxt_le := ready_text_le iR iM eR eM c b len ready hspan
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨_, s0, _, _, hencs0, -, -, -, -, -, hpsh, -, -⟩ :=
    TcpLayerSegmentOut.write_facts_psh iR iM eR eM c b out out'
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega) ready.tx_ok.1 ready.tx_ok.2 hbuf hwr
  have hseg_eq : seg = TcpProtoSpec.WireRoundTrip.sent (rowNet c.ends.network) s0 :=
    Except.ok.inj (hencs.1.symm.trans hencs0.1)
  subst hseg_eq
  simp only [TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
  rw [hpsh]
  rfl

/-- New octets go only in a segment with text. -/
theorem newOctets_le_length (a : Agreed) (p : List Event) (s : Segment) :
    newOctets a p s ≤ s.data.length := by
  unfold newOctets
  split
  · have := List.length_filter_le (fun i => !sentBefore a p (s.firstDataSeq + UInt32.ofNat i))
      (List.range s.data.length)
    rw [List.length_range] at this
    exact this
  · exact Nat.zero_le _

/-- A send of new octets that leaves nothing queued ends at the end of the send buffer: the
octets past SND.MAX are the queue (`written_eq`), and the new octets of the segment are its
octets past SND.MAX (`sent_before`). -/
theorem plan_reaches_end_of_queued {deviceMtu : U32} {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv TcpLayerTopInv.Msg)} {nm : Nat} {c : conn.Conn Bf Rn}
    {inc : Inc TcpLayerTopInv.Msg} {pl : output.Plan} {x : Tx} {m : SendMore}
    (hrm : TcpLayerTopInv.RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : TcpLayerTopInv.HasFourTuple c.state)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c pl)
    (hseq : x.seg.header.seq = UInt32.ofNat pl.seq.val)
    (hlen : x.seg.data.length = pl.text.val)
    (hsyn : x.seg.header.flags.syn = pl.flags.val.testBit 1)
    (hacked : 0 < pl.text.val → c.send.iss.val < c.send.una.val)
    (hmax : pl.seq.val ≤ c.send.max.val)
    (hwin : pl.seq.val + pl.text.val ≤ c.send.una.val + 2147483648)
    (hnew : 0 < newOctets inc.agreed inc.proto x.seg)
    (hq : queued inc.agreed (entries inc.log ++ [Entry.sent x m]) = 0) :
    TcpLayerTopInv.textStart c + c.send_buffer.len.val ≤ pl.seq.val + pl.text.val := by
  have hpos : 0 < pl.text.val := by
    have := newOctets_le_length inc.agreed inc.proto x.seg
    omega
  obtain ⟨huna, hend, hbit⟩ := hspan hpos
  have hiss := hacked hpos
  have hstream : streamSend inc.agreed inc.proto x.seg = true := by
    by_contra hns
    unfold newOctets at hnew
    simp only [Bool.not_eq_true] at hns
    simp [hns] at hnew
  have hfd : x.seg.firstDataSeq = UInt32.ofNat pl.seq.val := by
    unfold Segment.firstDataSeq
    rw [hsyn, hbit, hseq]
    rfl
  have hts : TcpLayerTopInv.textStart c = c.send.una.val := by
    unfold TcpLayerTopInv.textStart
    exact Nat.max_eq_left (by omega)
  have hcount : newOctets inc.agreed inc.proto x.seg = pl.seq.val + pl.text.val - c.send.max.val :=
    TcpLayerSegmentFin.new_octets_from_span inc.agreed inc.proto x.seg
      pl.seq.val c.send.max.val (TcpLayerTopInv.textStart c)
      (min (TcpLayerTopInv.textStart c + c.send_buffer.len.val) (c.send.una.val + 2147483648))
      pl.text.val hstream hfd hlen hmax (by rw [hts]; exact huna)
      (by rw [hts]; dsimp only [conn.Conn.send] at *; omega) (hrm.sent_before hft)
  have hwritten := hrm.written_eq hft
  have hmaxTs : max c.send.max.val (TcpLayerTopInv.textStart c) = c.send.max.val := by
    rw [hts]; exact Nat.max_eq_left (by dsimp only [conn.Conn.send] at *; omega)
  have hw : written (entries inc.log ++ [Entry.sent x m]) = written (entries inc.log) := by
    unfold written sendStream
    simp
  unfold queued at hq
  rw [hw, TcpProtoSpec.SendStream.sentNew_snoc] at hq
  change written (entries inc.log) - (sentNew inc.agreed (entries inc.log) +
    newOctets inc.agreed inc.proto x.seg) = 0 at hq
  rw [hcount, hwritten, hmaxTs] at hq
  rw [hcount] at hnew
  omega

/-- A segment with the plan's PSH bit and text length meets `push_new`, when nothing queued
after it means the plan reaches the end of the send buffer. -/
theorem push_of_plan {B E Message : Type} {c : conn.Conn B E} {pl : output.Plan}
    (hff : PlanFlagFacts c pl) (cfg : EndpointConfig) (a : Agreed) (tr : List (Entry Message))
    (x : Tx) (m : SendMore)
    (hpsh : x.seg.header.flags.psh = pl.flags.val.testBit 3)
    (hlen : x.seg.data.length = pl.text.val)
    (hend : 0 < newOctets a (proj tr) x.seg → queued a (tr ++ [Entry.sent x m]) = 0 →
      TcpLayerTopInv.textStart c + c.send_buffer.len.val ≤ pl.seq.val + pl.text.val) :
    cfg.pushFlags = false →
    0 < newOctets a (proj tr) x.seg →
    queued a (tr ++ [Entry.sent x m]) = 0 →
    x.seg.header.flags.psh = true := by
  intro _ hn hq
  rw [hpsh]
  apply hff.psh_of_text
  · have := newOctets_le_length a (proj tr) x.seg
    omega
  · exact hend hn hq

/-- **`push_new` for the segment a prepared row writes.** -/
theorem emit_push_new {deviceMtu : U32} {B E : Type}
    (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    {lwB : PoolProofs.Lawful iR iM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv TcpLayerTopInv.Msg)} {nm : Nat} {inc : Inc TcpLayerTopInv.Msg}
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out out' : Slice U8)
    (hff : PlanFlagFacts c b.plan)
    (ready : PreparedRowReady iR iM eR eM c b len)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hbuf : ∃ st, iR.as_ref c.send_buffer.storage = ok st)
    (hwr : output.Conn.write iR iM eR eM c b out = ok (true, out'))
    (cfg : EndpointConfig) (x : Tx) (m : SendMore)
    (hencs : TcpProtoSpec.Encodes (rowNet c.ends.network) x.seg (tcpOcts out'.val))
    (hlen : x.seg.data.length = b.plan.text.val)
    (hrm : TcpLayerTopInv.RowMatchesInc deviceMtu lwB lwE l nm c inc)
    (hft : TcpLayerTopInv.HasFourTuple c.state)
    (hseq : x.seg.header.seq = UInt32.ofNat b.plan.seq.val)
    (hsyn : x.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hacked : 0 < b.plan.text.val → c.send.iss.val < c.send.una.val)
    (hwin : b.plan.seq.val + b.plan.text.val ≤ c.send.una.val + 2147483648) :
    cfg.pushFlags = false →
    0 < newOctets inc.agreed (proj (entries inc.log)) x.seg →
    queued inc.agreed (entries inc.log ++ [Entry.sent x m]) = 0 →
    x.seg.header.flags.psh = true :=
  push_of_plan hff cfg inc.agreed (entries inc.log) x m
    (write_psh_bit iR iM eR eM c b len out out' x.seg ready hspan hbuf hwr hencs) hlen
    (fun hn hq => plan_reaches_end_of_queued hrm hft hspan hseq hlen hsyn hacked
      ready.plan_facts.seq_le_max hwin hn hq)

end TcpLayerTopTimersRowEmitStreamPush

#print axioms TcpLayerTopTimersRowEmitStreamPush.write_psh_bit
#print axioms TcpLayerTopTimersRowEmitStreamPush.emit_push_new
