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
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SendRulesWireOptionsAndEcn
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Effect.Conn.TxTos

/-! # Row emit: the option and ECN clauses of `SendRules`

The MSS, window-scale, SACK-permitted, ECN-setup <SYN,ACK>, ECT, CWR and ECE clauses of
`TcpProtoSpec.SendRules` for the segment a row emits. They are the conclusion of
`TcpLayerTopTimersRowEmitActive.sendRules_wire_options_and_ecn`, with the concrete `tx` the
assembly builds (`ect` from `hd.requested.tos`, `tos` from `conn.Conn.tx_tos`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmitResidual (PlanFlagFacts)
open TcpLayerTopTimersRowEmit (rowNet)

namespace TcpLayerTopEmitSendOptionsEcn

theorem ok_inj' {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by
  simp only [ok.injEq] at h; exact h

/-- The TOS byte `conn.Conn.tx_tos` returns is ECT(0) or Not-ECT in its two low bits: the
mask `252` clears them and `2` is the only bit it ever sets. So the low bits are never `1`. -/
theorem tx_tos_mod4 {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (sq text : U64) (flags tos : U8)
    (h : conn.Conn.tx_tos bR bM eR eM row sq text flags = ok tos) :
    tos.val % 4 = 0 ∨ tos.val % 4 = 2 := by
  have m1 : ∀ n, n < 256 → (n &&& 252) % 4 = 0 := by decide +kernel
  have m2 : ∀ n, n < 256 → ((n &&& 252) ||| 2) % 4 = 2 := by decide +kernel
  have mask : ∀ b : U8, (b &&& 252#u8).val % 4 = 0 := by
    intro b
    have hb : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
    rw [UScalar.val_and]
    exact m1 _ hb
  have mask2 : ∀ b : U8, ((b &&& 252#u8) ||| 2#u8).val % 4 = 2 := by
    intro b
    have hb : b.val < 256 := by have := b.hBounds; simpa [UScalarTy.numBits] using this
    rw [UScalar.val_or, UScalar.val_and]
    exact m2 _ hb
  rewrite [conn.Conn.tx_tos_eq] at h
  cases hm : row.incarnation.agreed.ecn with
  | Off =>
    simp only [hm, bind_ok, Bool.false_eq_true, ↓reduceIte] at h
    have e := ok_inj' h
    rw [← e]
    exact Or.inl (mask _)
  | On =>
    simp only [hm, lift, bind_ok, ↓reduceIte] at h
    split at h
    · have e := ok_inj' h
      rw [← e]
      exact Or.inr (mask2 _)
    · have e := ok_inj' h
      rw [← e]
      exact Or.inl (mask _)

/-- The emitted ECT bit is the `tx_tos` codepoint: the assembly sets `ect` from
`hd.requested.tos`, which `prepare` takes from `tx_tos` (`prepare_row_tx_tos`), and that TOS has
low bits `0` or `2` (`tx_tos_mod4`), so the `% 4 == 1` disjunct is never true. -/
theorem ect_def_of_tos {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) (sq text : U64) (flags tos hreq : U8) (ect : Bool)
    (htos : conn.Conn.tx_tos bR bM eR eM row sq text flags = ok tos)
    (hreq_eq : hreq = tos)
    (hect : ect = ((hreq.val % 4 == 2) || (hreq.val % 4 == 1))) :
    ect = decide (tos.val % 4 = 2) := by
  have hm := tx_tos_mod4 bR bM eR eM row sq text flags tos htos
  subst hreq_eq
  rw [hect]
  rcases hm with h | h <;> rw [h] <;> simp

/-- **Option and ECN clauses of `SendRules` for the emitted segment.**

Premises (each names its source in the assembly `rowEmitStepResidual_of_minimal`,
`TcpLayer/Lemmas/Timers/Row/Emit/Residual/Assembly/`):
* `hft`, `hrm0`, `hrr0`, `ready`, `hspan`, `hwr`, `hencs`, `hsyn_bit`, `hack_bit`, `hdlen`:
  the assembly's `hft`, `hrm0` (RowMatchesInc), `hreads` (RowReads), `ready`
  (PreparedRowReady), `hspan`, `hwr`, `hencs`, `hsyn`, `hack`-bit, `hdlen`.
* `hff : PlanFlagFacts row b.plan`: `hff` (`hplanF.1`, `prepare_row_plan_facts`).
* `hect` and `hreq_eq`: `tx.ect` as the assembly defines it, and `hd.requested.tos = tos`
  (`prepare_row_tx_tos`, from `hprep`, `hsel`, `hslot`).
* `htos`: `conn.Conn.tx_tos ... = ok tos` (`prepare_row_tx_tos`).
* `hplan_origin`: the assembly's `ready.plan_origin` does not carry the state equality that
  `sendRules_wire_options_and_ecn` needs; NOT PROVED here, taken as a premise.
* `hno_urg`, `hno_ece`, `hno_cwr`: planner never sets URG/ECE/CWR. Not a general invariant in
  the assembly today (each site derives it case by case); NOT PROVED here, taken as premises.
* `hshift_cfg`, `hsynAck_una_iss`, `hws_synAck_peer`, `hecn_non_synSent`, `hprobe_iff`,
  `hnew_iff`, `hsent_before_new`, `hka_false_of_new`: NOT PROVED here, taken as premises. -/
theorem options_ecn_clauses {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {b : output.Built} {len : Usize} {out out' : Slice U8}
    {tx : Tx} {tos hreq : U8} {rb : Usize} {key : Std.Array U8 32#usize}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hrr0 : RowReads row inc)
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hplan_origin : 0 < b.plan.text.val → ∃ source : conn.Conn Bf Rn,
      source.incarnation.state = row.incarnation.state ∧
      output.Conn.plan bR bM eR eM source = ok (.Segment b.plan))
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hff : PlanFlagFacts row b.plan)
    (hsyn_bit : tx.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : tx.seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hdlen : tx.seg.data.length = b.plan.text.val)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (htos : conn.Conn.tx_tos bR bM eR eM row b.plan.seq b.plan.text b.plan.flags = ok tos)
    (hreq_eq : hreq = tos)
    (hect_raw : tx.ect = ((hreq.val % 4 == 2) || (hreq.val % 4 == 1)))
    (hshift_cfg : row.agreed.receive_shift.val = (tcpLocalConfigOf rb key).rcvShiftWanted ∧
      (tcpLocalConfigOf rb key).rcvShiftWanted ≤ maxShift)
    (hsynAck_una_iss : tx.seg.isSynAck = true → row.send.una = row.send.iss)
    (hws_synAck_peer : tx.seg.isSynAck = true → row.agreed.scaling = .On →
      peerInitialSynHas inc.proto (fun o => !o.wsValues.isEmpty) = true)
    (hecn_non_synSent : row.agreed.ecn = .On → row.state ≠ .SynSent)
    (hprobe_iff : 0 < b.plan.text.val →
      (isProbe inc.agreed inc.proto tx.seg = true ↔ row.send.window = 0#u64))
    (hnew_iff : tx.seg.header.flags.syn = false → 0 < b.plan.text.val →
      (newData inc.agreed inc.proto tx.seg = true ↔
        row.send.max.val < min (b.plan.seq.val + b.plan.text.val) seq.FAR.val))
    (hsent_before_new : tx.seg.header.flags.syn = false → 0 < b.plan.text.val →
      row.send.max.val ≤ b.plan.seq.val →
      ∀ i < tx.seg.data.length, sentBefore inc.agreed inc.proto (tx.seg.firstDataSeq + UInt32.ofNat i) = false)
    (hka_false_of_new : 0 < b.plan.text.val → row.send.max.val ≤ b.plan.seq.val →
      keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false) :
    let s := tx.seg
    let f := s.header.flags
    let cfg := tcpLocalConfigOf rb key
    let st := sndState inc.agreed inc.proto
    let probe := isProbe inc.agreed inc.proto s
    (∀ v ∈ s.mssValues, f.syn = true ∧ v + 20 ≤ cfg.mmsR) ∧
    (∀ c ∈ s.wsValues,
        f.syn = true ∧ (f.ack = true → peerInitialSynHas inc.proto (fun o => !o.wsValues.isEmpty) = true) ∧
        c = cfg.rcvShiftWanted ∧ cfg.rcvShiftWanted ≤ maxShift) ∧
    (s.hasSackPermitted = true → f.syn = true) ∧
    (s.isEcnSetupSynAck = true → (peerSyns inc.proto).any (·.isEcnSetupSyn) = true) ∧
    (tx.ect = true →
        keepAliveForm st s = false ∧ f.syn = false ∧ s.data ≠ [] ∧
        (∀ i < s.data.length, sentBefore inc.agreed inc.proto (s.firstDataSeq + UInt32.ofNat i) = false) ∧
        probe = false ∧ ecnMayMark inc.proto = true) ∧
    (f.cwr = true → probe = false) ∧
    (ectEver inc.proto = true → cwrPending inc.agreed inc.proto = true → f.syn = false →
        newData inc.agreed inc.proto s = true → probe = false → f.cwr = true) ∧
    (ectEver inc.proto = true → f.syn = false → cwrPending inc.agreed inc.proto = false → f.cwr = false) ∧
    (f.syn = false → f.ack = true → f.rst = false →
        (f.ece = true → eceOn inc.proto = true) ∧
        (ecnRequired inc.proto = true → eceOn inc.proto = true → f.ece = true)) := by
  have hect_def : tx.ect = decide (tos.val % 4 = 2) :=
    ect_def_of_tos bR bM eR eM row b.plan.seq b.plan.text b.plan.flags tos hreq tx.ect htos
      hreq_eq hect_raw
  have hsyn_no_text : b.plan.flags.val.testBit 1 = true → b.plan.text = 0#u64 :=
    fun h => (hff.syn_at_iss h).2.1
  have hmss_le_u16 : row.agreed.receive_mss.val < 65536 := by
    have : row.agreed.receive_mss.val + 20 ≤ 1480 := by
      rw [hrm0.receive_mss_ok hft]
      exact TcpEffect.deviceMss_zero_le_1460 _
    omega
  exact TcpLayerTopTimersRowEmitActive.sendRules_wire_options_and_ecn hft hrm0 hrr0 ready
    hplan_origin hspan hsyn_bit hack_bit hdlen hsyn_no_text hno_urg hno_ece hno_cwr hwr hencs
    htos hect_def hshift_cfg hmss_le_u16 hsynAck_una_iss hws_synAck_peer hecn_non_synSent
    hprobe_iff hnew_iff hsent_before_new hka_false_of_new

end TcpLayerTopEmitSendOptionsEcn
