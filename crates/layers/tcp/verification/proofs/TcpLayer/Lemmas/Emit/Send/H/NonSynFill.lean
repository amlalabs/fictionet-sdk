import TcpLayer.Lemmas.Stream.EmptySeqSync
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
import TcpLayer.Lemmas.Data.Proc.Pos
import TcpLayer.Lemmas.Emit.Send.Ctx
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RowReadsAfterEmitOfCore
import TcpLayer.Lemmas.Timers.Row.Emit.Active.SentBeforeSnocSentIff
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.PlanFlags.PlanAckFlagFacts
import TcpLayer.Lemmas.User.SetTimestampsPreservesUnsettledSynOffer
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # Row emit: the non-SYN clause of `SendRules`

`nonSyn_of_ctx`: a non-SYN, non-RST segment the row emits goes out synchronized (RFC 9293
section 3.10.7.4), with ACK set, at or below SND.NXT, at `emptySeq` unless it occupies sequence
space or is the keep-alive (section 3.8.4), and acknowledges RCV.NXT (section 3.1).

The plan has no SYN, so the row is past SYN-SENT (`PlanFlagFacts.synSent_only`) and the
phase is SYN-RECEIVED or synchronized (`phase_eq`). ACK comes from `ack_unless_syn`. The
plan's start lies in `[SND.UNA - 1, SND.MAX]` (`PlanFacts.seq_le_max`, `HeldBelow`), within
2^30 + 2 of SND.MAX (`slot_wf`), and the spec's SND.NXT is SND.MAX (`snd_sync`). A plan with
no text, SYN or FIN is the owed ACK at `empty_seq` or the keep-alive (`HeldBelow`), and the
keep-alive is `keepAliveForm`. RCV.NXT is `rcv_sync`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopEmitSendCtx
open TcpLayerTopTimersRowEmit (rowNet)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopEmitSendHNonSynFill

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- A flag byte without bits 0 and 1 has neither SYN nor FIN. -/
private theorem syn_fin_zero_of_bits (flags : U8) (b0 : flags.val.testBit 0 = false)
    (b1 : flags.val.testBit 1 = false) : (flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.val_and, UScalar.val_or]
  have hs : arrive.SYN.val = 2 := arrive.SYN_val
  have hf : arrive.FIN.val = 1 := arrive.FIN_val
  rw [hs, hf]
  show flags.val &&& (2 ||| 1) = 0
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.zero_testBit]
  rcases i with _ | _ | i
  · simp [b0]
  · simp [b1]
  · have h3 : Nat.testBit 3 (i + 1 + 1) = false :=
      Nat.testBit_eq_false_of_lt (by
        calc 3 < 2 ^ 2 := by decide
          _ ≤ 2 ^ (i + 1 + 1) := Nat.pow_le_pow_right (by decide) (by omega))
    have h21 : (2 ||| 1 : Nat) = 3 := by decide
    simp [h21, h3]

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {end1 : U64}

theorem nonSyn_of_ctx
    (C : EmitSendCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg end1) :
    (emitTx s' row inc hd out' seg).seg.header.flags.syn = false →
    (emitTx s' row inc hd out' seg).seg.header.flags.rst = false →
      synced inc.agreed inc.proto = true ∧
        (emitTx s' row inc hd out' seg).seg.header.flags.ack = true ∧
          le32 (emitTx s' row inc hd out' seg).seg.header.seq (sndState inc.agreed inc.proto).nxt = true ∧
            ((emitTx s' row inc hd out' seg).seg.segLen = 0 →
                keepAliveForm (sndState inc.agreed inc.proto) (emitTx s' row inc hd out' seg).seg = false →
                  (emitTx s' row inc hd out' seg).seg.header.seq = emptySeq inc.agreed inc.proto) ∧
              RcvNxtOk inc.agreed inc.proto (emitTx s' row inc hd out' seg).seg.header.ack := by
  intro hS _
  change seg.header.flags.syn = false at hS
  change synced inc.agreed inc.proto = true ∧ seg.header.flags.ack = true ∧
    le32 seg.header.seq (sndState inc.agreed inc.proto).nxt = true ∧
    (seg.segLen = 0 → keepAliveForm (sndState inc.agreed inc.proto) seg = false →
      seg.header.seq = emptySeq inc.agreed inc.proto) ∧
    RcvNxtOk inc.agreed inc.proto seg.header.ack
  have hft : HasFourTuple row.state := C.hft
  have hff := C.hff
  have hheld := C.hplan.2
  have hrm := C.hrm0
  have hb1 : s'.built.plan.flags.val.testBit 1 = false := by rw [← C.hsyn]; exact hS
  have hnss : row.state ≠ .SynSent := fun hss => by
    have := (hff.synSent_only hss).2.2; rw [hb1] at this; cases this
  have hA : seg.header.flags.ack = true := by rw [C.hack_bit]; exact hff.ack_unless_syn hb1
  -- The send-space bounds of the connected row (`slot_wf`).
  have hiu := ((C.hRows.slot_wf at_ row C.hslot).connected hft).iss_le_una
  have hun := ((C.hRows.slot_wf at_ row C.hslot).connected hft).una_le_next
  have hnm := ((C.hRows.slot_wf at_ row C.hslot).connected hft).next_le_max
  obtain ⟨hspan, -⟩ := ((C.hRows.slot_wf at_ row C.hslot).connected hft).send_room
  change row.incarnation.send.iss.val ≤ row.incarnation.send.una.val at hiu
  change row.incarnation.send.una.val ≤ row.incarnation.send.next.val at hun
  change row.incarnation.send.next.val ≤ row.incarnation.send.max.val at hnm
  change row.incarnation.send.max.val - row.incarnation.send.una.val + finRoom row.incarnation.send.fin
    ≤ 1073741826 at hspan
  -- SND.MAX is past the ISS: the row has sent its SYN.
  have hmax_gt : row.incarnation.send.iss.val < row.incarnation.send.max.val := by
    apply Nat.lt_of_not_le
    intro hle
    have hmax : row.incarnation.send.max = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hnext : row.incarnation.send.next = row.incarnation.send.iss :=
      UScalar.eq_of_val_eq (by omega)
    have hntw : row.incarnation.state ≠ .TimeWait := by
      intro htw
      have huna : row.send.una = row.send.iss :=
        UScalar.eq_of_val_eq (by change row.incarnation.send.una.val = row.incarnation.send.iss.val; omega)
      rcases (C.hRows.syn_una_iss_sync at_ row C.hslot hft).2 huna with h | h | h | h <;>
        (change row.incarnation.state = _ at h; rw [htw] at h; cases h)
    have := C.ready.unsent_syn hnext hmax hntw
    rw [hb1] at this; cases this
  obtain ⟨_, hsu, hsn, hsack, _⟩ := hrm.snd_sync hft hmax_gt
  refine ⟨?_, hA, ?_, ?_, ?_⟩
  · -- Synchronized: past SYN-SENT the phase is SYN-RECEIVED or synchronized.
    unfold synced
    rw [hrm.phase_eq]
    unfold rowPhase
    revert hft hnss
    cases row.state <;> simp [HasFourTuple]
  · -- SEG.SEQ =< SND.NXT.
    rw [C.hseq, hsn]
    have hle := C.ready.plan_facts.seq_le_max
    change s'.built.plan.seq.val ≤ row.incarnation.send.max.val at hle
    have hlo : row.incarnation.send.max.val ≤ s'.built.plan.seq.val + 1073741827 := by
      by_cases hocc : 0 < s'.built.plan.text.val ∨
          (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8
      · have := hheld.2.1 (runsLaw laws) hiu hun hnm hocc
        omega
      · have ht0 : s'.built.plan.text.val = 0 := by omega
        have hsf : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
          by_contra h; exact hocc (Or.inr h)
        rcases hheld.2.2.2.2.2.2 (runsLaw laws) hiu hun hnm ht0 hsf with ⟨hsm, -⟩ | ⟨hka1, -⟩
        · have := TcpEffect.una_le_emptySeqOf (hun.trans hnm)
          rw [hsm]; omega
        · omega
    exact TcpLayerTopDataProcPos.le32_ofNat_true hle
      (by change row.incarnation.send.max.val - s'.built.plan.seq.val < 2147483648; omega)
  · -- A segment with no sequence space that is no keep-alive goes out at `emptySeq`.
    intro hlen hnka
    have hF : seg.header.flags.fin = false := by
      cases h : seg.header.flags.fin
      · rfl
      · unfold Segment.segLen at hlen; rw [h] at hlen; simp at hlen
    have hnil : seg.data = [] := by
      apply List.eq_nil_of_length_eq_zero
      unfold Segment.segLen at hlen; omega
    have hb0 : s'.built.plan.flags.val.testBit 0 = false := by rw [← C.hfin]; exact hF
    have ht0 : s'.built.plan.text.val = 0 := by rw [← C.hdlen, hnil]; rfl
    have hsf := syn_fin_zero_of_bits s'.built.plan.flags hb0 hb1
    rcases hheld.2.2.2.2.2.2 (runsLaw laws) hiu hun hnm ht0 hsf with ⟨hsm, -⟩ | ⟨hka1, hka2⟩
    · rw [C.hseq, hsm]
      exact (TcpLayerTopEmptySeq.emptySeq_eq_row hrm hft hmax_gt (hun.trans hnm)).symm
    · exfalso
      have hmu : row.incarnation.send.max.val = row.incarnation.send.una.val :=
        congrArg UScalar.val hka2
      have hfl : s'.built.plan.flags = arrive.ACK := by
        rcases hheld.2.2.1 (runsLaw laws) hiu hun hnm with h | ⟨_, _, _, h⟩
        · exfalso; have := h.1; omega
        · exact h
      have hb5 : s'.built.plan.flags.val.testBit 5 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
      have hb6 : s'.built.plan.flags.val.testBit 6 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
      have hb7 : s'.built.plan.flags.val.testBit 7 = false := by rw [hfl]; rewrite [arrive.ACK_eq]; decide
      obtain ⟨_, _, _, _, _, _, _, hurgw⟩ := TcpLayerTopTimersRowEmitActive.write_wire_facts _ _ _ _ row
        s'.built hd.len out out' seg C.ready C.hspan hb5 hb6 hb7 C.hwr C.hencs
      have hurg : seg.header.flags.urg = false := by
        rw [hurgw]
        have hnot : ¬ row.incarnation.send.una.val ≤ s'.built.plan.seq.val := by
          omega
        simp [hnot]
      have hseq' : seg.header.seq = UInt32.ofNat row.send.max.val - 1 := by
        rw [C.hseq]
        change UInt32.ofNat s'.built.plan.seq.val = UInt32.ofNat row.incarnation.send.max.val - 1
        have hnmx : row.incarnation.send.next.val = row.incarnation.send.max.val := by
          omega
        rw [← hnmx, ← hka1]
        grind
      have hR : seg.header.flags.rst = false := C.hno_rst
      have hka : keepAliveForm (sndState inc.agreed inc.proto) seg = true := by
        unfold keepAliveForm
        rw [hsack, hsu, hsn, hA, hS, hF, hR, hurg, hseq', hnil]
        have hum : row.send.una.val = row.send.max.val := hmu.symm
        have hmg : row.send.iss.val < row.send.max.val := hmax_gt
        simp [hmg, hum]
      rw [hka] at hnka; cases hnka
  · -- The ACK field is RCV.NXT.
    obtain ⟨rs, hrs, hnext, _⟩ := hrm.rcv_sync hft hnss
    unfold RcvNxtOk
    rw [hrs, C.hack hA]
    exact hnext.symm

end TcpLayerTopEmitSendHNonSynFill
