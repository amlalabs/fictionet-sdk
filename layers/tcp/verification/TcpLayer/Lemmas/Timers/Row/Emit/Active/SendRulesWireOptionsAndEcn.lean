import Endpoints
import TcpProtoSpec.Replies
import TcpProtoSpec.Progress
import FictionetLayerTcp
import RfcFormTcpReading
import RfcFormTcpHeldReadings
import StorageLaws
import RttProofs
import TcpSegment
import TcpProtoSpec.Cubic
import TcpProtoSpec.SendStream
import TcpProtoSpec.NewReno
import TcpProtoSpec.SackRecovery
import Pool
import CodecMeaning.Copy
import Sockets.Spec.Core
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Row.Reads.ClosingNoTextOfNotClosing
import TcpLayer.Lemmas.Row.Reads.OpenedPassiveOfListen
import TcpLayer.Lemmas.Row.Reads.SynRecvMax.SynRecvMaxLeAfterSent
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Row.Emit.Active.OurSynsWsAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame
open TcpLayerTopTimersRowEmit
open TcpLayerTopTimersRowEmitInputs
open TcpLayerTopTimersEmitRow
open TcpLayerTopTimersEmitSent
open TcpLayerTopTimersBurstSent
open TcpLayerTopRowReads
open TcpLayerTopRowsInvPlus
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmitActive

section OwedCongSendRulesAndRowReads

/-- **Wire-level `SendRules` option & ECN core discharges** from `write_wire_facts`, `tx_tos_ect_iff`,
`RowMatchesInc`, and `RowReads`:
discharges `mssValues`, `wsValues`, `hasSackPermitted`, `isEcnSetupSynAck`, `x.ect`, `f.cwr`,
and `f.ece` clauses of `TcpProtoSpec.SendRules` directly from native `write` + `tx_tos`! -/
theorem sendRules_wire_options_and_ecn {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn}
    {inc : Inc Msg} {b : output.Built} {len : Usize} {out out' : Slice U8}
    {tx : Tx} {tos : U8} {rb : Usize} {key : Std.Array U8 32#usize}
    (hft : HasFourTuple row.state)
    (hrm0 : RowMatchesInc lwB lwE l nm row inc)
    (hrr0 : RowReads row inc)
    (ready : PreparedRowReady bR bM eR eM row b len)
    (hplan_origin : 0 < b.plan.text.val → ∃ source : conn.Conn Bf Rn,
      source.incarnation.state = row.incarnation.state ∧
      output.Conn.plan bR bM eR eM source = ok (.Segment b.plan))
    (hspan : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (hsyn_bit : tx.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (hack_bit : tx.seg.header.flags.ack = b.plan.flags.val.testBit 4)
    (hdlen : tx.seg.data.length = b.plan.text.val)
    (hsyn_no_text : b.plan.flags.val.testBit 1 = true → b.plan.text = 0#u64)
    (hno_urg : b.plan.flags.val.testBit 5 = false)
    (hno_ece : b.plan.flags.val.testBit 6 = false)
    (hno_cwr : b.plan.flags.val.testBit 7 = false)
    (hwr : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (hencs : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (htos : conn.Conn.tx_tos bR bM eR eM row b.plan.seq b.plan.text b.plan.flags = ok tos)
    (hect_def : tx.ect = decide (tos.val % 4 = 2))
    (hshift_cfg : row.agreed.receive_shift.val = (tcpLocalConfigOf rb key).rcvShiftWanted ∧
      (tcpLocalConfigOf rb key).rcvShiftWanted ≤ maxShift)
    (hmss_le_u16 : row.agreed.receive_mss.val < 65536)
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
  have hwf := write_wire_facts bR bM eR eM row b len out out' tx.seg ready hspan
    hno_urg hno_ece hno_cwr hwr hencs
  obtain ⟨hmss, hws, hsp, _, _, hece, hcwr, _⟩ := hwf
  have hect_iff := tx_tos_ect_iff bR bM eR eM row b.plan.seq b.plan.text b.plan.flags tos htos
  obtain ⟨hect0, _, _, hece0, hcwr1, hcwr2, _⟩ := hrm0.ecn_sync hft
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- mssValues
    intro v hv
    rw [hmss] at hv
    cases hs : b.plan.flags.val.testBit 1 with
    | false => rw [hs] at hv; simp at hv
    | true =>
      rw [hs] at hv; simp only [↓reduceIte, List.mem_singleton] at hv; subst hv
      refine ⟨hsyn_bit.trans hs, ?_⟩
      have hcast : (UScalar.cast UScalarTy.U16 row.incarnation.agreed.receive_mss).val =
          row.agreed.receive_mss.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa [UScalarTy.numBits] using hmss_le_u16)
      rw [hcast, hrm0.receive_mss_ok hft]
      exact TcpEffect.deviceMss_zero_le_1460 _
  · -- wsValues
    intro c hc
    rw [hws] at hc
    cases hcond : (b.plan.flags.val.testBit 1 && (!b.plan.flags.val.testBit 4 || scalingIsOn row.incarnation.agreed.scaling)) with
    | false => rw [hcond] at hc; simp at hc
    | true =>
      rw [hcond] at hc; simp only [↓reduceIte, List.mem_singleton] at hc; subst hc
      obtain ⟨hs, hrest⟩ := Bool.and_eq_true _ _ |>.mp hcond
      refine ⟨hsyn_bit.trans hs, fun ha => ?_, hshift_cfg.1, hshift_cfg.2⟩
      have ha_bit : b.plan.flags.val.testBit 4 = true := hack_bit.symm.trans ha
      rw [ha_bit] at hrest; simp only [Bool.not_true, Bool.false_or] at hrest
      have hsc_on : row.agreed.scaling = .On := by
        change row.incarnation.agreed.scaling = .On
        cases hs_c : row.incarnation.agreed.scaling with
        | On => rfl
        | Off => rw [hs_c] at hrest; simp at hrest
      have hsa : tx.seg.isSynAck = true := by
        unfold Segment.isSynAck; simp [hsyn_bit, hs, ha]
      exact hws_synAck_peer hsa hsc_on
  · -- hasSackPermitted
    intro h
    rw [hsp] at h
    have hs := (Bool.and_eq_true _ _ |>.mp h).1
    exact hsyn_bit.trans hs
  · -- isEcnSetupSynAck
    intro hesa
    unfold Segment.isEcnSetupSynAck at hesa
    simp only [Bool.and_eq_true] at hesa
    obtain ⟨⟨hsa, hece_t⟩, _⟩ := hesa
    have hs_t : b.plan.flags.val.testBit 1 = true := by
      unfold Segment.isSynAck at hsa
      have := (Bool.and_eq_true _ _ |>.mp hsa).1
      rwa [hsyn_bit] at this
    have ha_t : b.plan.flags.val.testBit 4 = true := by
      unfold Segment.isSynAck at hsa
      have := (Bool.and_eq_true _ _ |>.mp hsa).2
      rwa [hack_bit] at this
    rw [hece, hs_t, ha_t] at hece_t
    simp only [↓reduceIte, Bool.not_true, Bool.false_and, Bool.true_and] at hece_t
    have hecn_on : row.agreed.ecn = .On := by
      change row.incarnation.agreed.ecn = .On
      cases he : row.incarnation.agreed.ecn with
      | On => rfl
      | Off => rw [he] at hece_t; simp at hece_t
    exact hrm0.ecn_setup_syn_ack hft hecn_on (hsynAck_una_iss hsa)
  · -- tx.ect = true
    intro hect
    rw [hect_def, decide_eq_true_eq] at hect
    obtain ⟨hecn_on, hno_sr, ht_pos, hseq_ge, hwin_pos⟩ := hect_iff.mp hect
    have hsyn_f : b.plan.flags.val.testBit 1 = false := by
      have hv := congrArg UScalar.val hno_sr
      rw [UScalar.val_and, UScalar.val_or] at hv
      have hsr : (arrive.SYN : U8).val ||| (arrive.RST : U8).val = 6 := by simp [arrive.SYN_eq, arrive.RST_eq]
      have h0v : (0#u8 : U8).val = 0 := rfl
      rw [hsr, h0v] at hv
      have htb := congrArg (fun n => Nat.testBit n 1) hv
      simp only [Nat.testBit_and] at htb
      have h6 : (6 : Nat).testBit 1 = true := by decide
      have h0 : (0 : Nat).testBit 1 = false := by decide
      rw [h6, Bool.and_true, h0] at htb
      exact htb
    have htx_syn_f : tx.seg.header.flags.syn = false := hsyn_bit.trans hsyn_f
    have hd_ne : tx.seg.data ≠ [] := by
      intro he; have := congrArg List.length he; rw [hdlen, List.length_nil] at this; omega
    have hka_f : keepAliveForm (sndState inc.agreed inc.proto) tx.seg = false :=
      hka_false_of_new ht_pos hseq_ge
    have hpr_f : isProbe inc.agreed inc.proto tx.seg = false := by
      apply Bool.eq_false_iff.mpr; intro hp
      have h0w := (hprobe_iff ht_pos).mp hp
      change row.incarnation.send.window = 0#u64 at h0w
      rw [h0w] at hwin_pos
      have h0v : (0#u64 : U64).val = 0 := rfl
      rw [h0v] at hwin_pos; omega
    have hnot_synRecv : row.state ≠ .SynReceived := by
      intro hsr
      obtain ⟨source, hstate, hplan⟩ := hplan_origin ht_pos
      have hsource : source.incarnation.state = .SynReceived := hstate.trans hsr
      have htext := (TcpLayerTopRowReadsSynRecvMax.plan_synRecv_shape bR bM eR eM hsource hplan).1
      rw [htext] at ht_pos
      exact Nat.lt_irrefl 0 ht_pos
    exact ⟨hka_f, htx_syn_f, hd_ne,
      hsent_before_new htx_syn_f ht_pos hseq_ge, hpr_f,
      hrr0.ecn_may_mark hft (hecn_non_synSent hecn_on)
        (ecnMayMarkReady_of_not_synRecv hnot_synRecv) hecn_on⟩
  · -- f.cwr = true → probe = false
    intro hcwr_t
    rw [hcwr] at hcwr_t
    cases hs : b.plan.flags.val.testBit 1 with
    | true =>
      have ht0 : b.plan.text.val = 0 := by rw [hsyn_no_text hs]; rfl
      unfold isProbe
      have hnil : tx.seg.data = [] := List.eq_nil_of_length_eq_zero (hdlen.trans ht0)
      simp [hnil]
    | false =>
      rw [hs] at hcwr_t
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hcwr_t
      have ht_pos := hcwr_t.1.1.2
      have hwin_pos := hcwr_t.2
      apply Bool.eq_false_iff.mpr; intro hp
      have h0w := (hprobe_iff ht_pos).mp hp
      change row.incarnation.send.window = 0#u64 at h0w
      rw [h0w] at hwin_pos
      have h0v : (0#u64 : U64).val = 0 := rfl
      rw [h0v] at hwin_pos; omega
  · -- ectEver → cwrPending → !syn → newData → !probe → f.cwr = true
    intro hect_ev hcwr_p hnsyn hnew hnp
    have hon : row.agreed.ecn = .On := hect0 hect_ev
    have hcwr_ow : row.ecn.cwr_owed = true := hcwr1 hcwr_p
    have ht_pos : 0 < b.plan.text.val := by
      by_contra h0
      have hd0 : tx.seg.data.length = 0 := by rw [hdlen]; omega
      unfold newData at hnew; rw [hd0] at hnew; simp at hnew
    have hwin_pos : 0 < row.send.window.val := by
      by_contra h0
      have hw0 : row.send.window = 0#u64 := UScalar.eq_of_val_eq (by
        change row.send.window.val = 0; omega)
      have hp := (hprobe_iff ht_pos).mpr hw0
      rw [hp] at hnp; cases hnp
    have hgt_max := (hnew_iff hnsyn ht_pos).mp hnew
    have hsyn_f : b.plan.flags.val.testBit 1 = false := hsyn_bit.symm.trans hnsyn
    rw [hcwr, hsyn_f]
    simp [hon, hcwr_ow, ht_pos, hgt_max, hwin_pos]
  · -- ectEver → !syn → !cwrPending → f.cwr = false
    intro hect_ev hnsyn hncwr
    have hcwr_f : row.ecn.cwr_owed = false := by
      by_contra h
      have ht := Bool.eq_true_of_not_eq_false h
      rw [hcwr2 ht hect_ev] at hncwr; cases hncwr
    have hsyn_f : b.plan.flags.val.testBit 1 = false := hsyn_bit.symm.trans hnsyn
    rw [hcwr, hsyn_f, hcwr_f]; simp
  · -- !syn → ack → !rst → ece rules
    intro hnsyn hack _
    have hsyn_f : b.plan.flags.val.testBit 1 = false := hsyn_bit.symm.trans hnsyn
    have hack_t : b.plan.flags.val.testBit 4 = true := hack_bit.symm.trans hack
    rw [hece, hsyn_f, hack_t]
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_true]
    refine ⟨fun h => hece0.mpr (Bool.and_eq_true _ _ |>.mp h).2, fun _ hece_on => ?_⟩
    have owed := hece0.mp hece_on
    have enabled : row.agreed.ecn = .On := by
      cases agreed : row.agreed.ecn with
      | Off => rw [hrr0.ecn_off_quiet hft agreed] at owed; cases owed
      | On => rfl
    simp [enabled, owed]

end OwedCongSendRulesAndRowReads

#print axioms sendRules_wire_options_and_ecn
end TcpLayerTopTimersRowEmitActive
