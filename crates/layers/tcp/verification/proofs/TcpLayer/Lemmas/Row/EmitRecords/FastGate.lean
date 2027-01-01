import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.Kept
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
import TcpLayer.Inv.TopInv.SynTakenFindSnocOfProjNil
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.AckStage.Gate.AdvanceUnaInnerGate
import TcpLayer.Lemmas.AckStage.Gate.OfRecoveryAcked
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Frame.Reads.KeptTo
import TcpLayer.Lemmas.Handshake.Conn.Specs.OpenPassiveSpec
import TcpLayer.Lemmas.Row.EmitRecords.Ctx.EmitRecCtx
import TcpLayer.Lemmas.Row.EmitRecords.Recovery.A.EmitDupIdle
import TcpLayer.Lemmas.Row.Recovery.Base.RtoStrict
import TcpLayer.Lemmas.Row.Recovery.FastGate
import TcpLayer.Lemmas.RowsInvPlus.RecordsStepOfTuple
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.CursorSteps.SentIdleFacts
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cold.Keep
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Walk.Prefix
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.AfterTupleCong
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Sent.SentCong
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentPostSpec
import TcpLayer.Lemmas.Timers.Send.Rfc
import TcpLayer.Lemmas.Timers.Tick.Calm.Mask
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Lemmas.Cookie.Tag

/-! # TcpLayerTopRowEmitRecordsFastGate: `RowRecovery.fast_gate` across a row emit

`Conn::sent` (`output.rs`) keeps the congestion state, the agreement, the round budget and the
partial-ACK mark, never raises the Limited Transmit credit, counts a send that occupies
sequence space in fast recovery (`ep_seg_sent + 1`), and keeps a pending resend only for an
empty ACK, or a `Lost` resend while the round has room for one more segment
(`Conn::resent`: `ep_seg_sent + 1 < ep_seg_budget`). SND.NXT and SND.MAX both move to the end
of a send past SND.MAX. The log gains one `.sent` entry, which keeps `established` and the loss
episode's opening. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerTopFrame (Inc.appendOwn appendOwn_log appendOwn_entries appendOwn_proto)
open TcpLayerTopRowRecovery (RowRecovery FastGate SeenAck)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopRowEmitRecords

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-! ## `Conn::sent`, the Limited Transmit credit and the partial-ACK mark -/

/-- The credit does not rise and the partial-ACK mark is kept. -/
def CreditKeep (sc sc' : conn.SendCold) : Prop :=
  sc'.limited_credit.val ≤ sc.limited_credit.val ∧ sc'.ep_partial = sc.ep_partial

section CreditNative

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {B E : Type}
  (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- **`Conn::sent` keeps the Limited Transmit credit from rising and the partial-ACK mark.** -/
theorem sent_credit (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    CreditKeep old.incarnation.send_cold sent.incarnation.send_cold := by
  have keep := TcpLayerTopTimersBurstSent.sent_keep iR iM eR eM now old sent built run
  exact ⟨keep.credit, keep.ep_partial⟩

/-! ## `Conn::sent` and the `COLD_LIMITED` bit -/

open TcpLayerTopAckStageGate (limBit)

/-- **`Conn::sent` keeps the `COLD_LIMITED` bit.** -/
theorem sent_limBit (now : U64) (old sent : conn.Conn B E) (built : output.Built)
    (run : output.Conn.sent iR iM eR eM old built now = ok sent) :
    limBit sent = limBit old := by
  have kept := congrArg UScalar.val
    (TcpLayerTopTimersBurstSent.sent_keep iR iM eR eM now old sent built run).mask
  rw [UScalar.val_and, UScalar.val_and] at kept
  have limited : TcpLayerTopTimersBurstSent.keptMask.val &&& conn.COLD_LIMITED.val =
      conn.COLD_LIMITED.val := by
    unfold TcpLayerTopTimersBurstSent.keptMask
    rewrite [conn.COLD_DEFERRED_eq, conn.COLD_IW_eq, conn.COLD_LIMITED_eq]; decide
  change sent.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val =
    old.incarnation.cold_mask.val &&& conn.COLD_LIMITED.val
  rw [← limited, ← Nat.and_assoc, ← Nat.and_assoc, kept]

end CreditNative

/-! ## The log side -/

/-- A `.sent` entry keeps the loss episode's opening. -/
theorem lossEpisodeStart_snoc_sent (a : Agreed) (tr : List (Entry Msg)) (x : Tx) (m : SendMore) :
    lossEpisodeStart a (tr ++ [.sent x m]) = lossEpisodeStart a tr := by
  cases h0 : (lossEpisode a tr).1 with
  | some ep =>
    refine TcpLayerTopRowRecovery.lossEpisodeStart_snoc_of_eq a tr _ ?_ (fun t y => by
      intro he; cases he)
    rw [TcpLayerTopTimersRowEmitResidual.lossEpisode_snoc_sent]
    simp only [h0]
  | none =>
    have h1 : (lossEpisode a (tr ++ [.sent x m])).1 = none := by
      rw [TcpLayerTopTimersRowEmitResidual.lossEpisode_snoc_sent]
      rw [h0]
      split <;> (try split) <;> (try split) <;> simp_all
    unfold lossEpisodeStart
    rw [h0, h1]
    rfl

/-! ## The clauses across the emit -/

section EmitGate

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}
  {s' s'' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)}
  {l : List (CallsEv Msg)} {at_ : Usize} {row row' : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {inc : Inc Msg}
  {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
  {out out' : Slice U8} {seg : TcpProtoSpec.Segment} {tx : Tx} {more : SendMore} {end1 : U64}

private theorem u64_max_val'' : UScalar.max .U64 = 18446744073709551615 := by
  rw [UScalar.max_def]
  simp [UScalarTy.numBits]

private theorem sat_add_one_val' (a : U64) :
    (core.num.U64.saturating_add a 1#u64).val = min 18446744073709551615 (a.val + 1) := by
  rw [core.num.U64.saturating_add_val_eq, u64_max_val'']
  rfl

/-- **`RowRecovery.fast_gate` across the emit.** -/
theorem emit_fast_gate (C : EmitRecCtx mem laws config key cookieKey deviceMtu s' s'' cs l at_ row row' init inc hd out out' seg tx more end1)
    (h : RowRecovery row inc) :
    FastGate row' (Inc.appendOwn inc [.entry (.sent tx more)]) := by
  intro _
  obtain ⟨n0, s0, lm0, fa0⟩ := h.fast_gate C.hfour
  have sound := C.hRowsP.1.cold_mask_sound at_ row C.hslot
  obtain ⟨e1, he1, -, -, hbud, -, -, hcnt, hkp⟩ :=
    TcpLayerTopTimersRowEmitResidual.sent_cong _ _ _ _ s'.clock row row' s'.built C.hsent sound
  have hcur := C.hcur
  have he : e1 = end1 := UScalar.eq_of_val_eq (by rw [he1, hcur.end_val])
  subst he
  have hag : row'.incarnation.agreed = row.incarnation.agreed := C.hcore.agreed_eq
  have hcred := sent_credit _ _ _ _ s'.clock row row' s'.built C.hsent
  have hseq_le : s'.built.plan.seq.val ≤ row.incarnation.send.max.val :=
    C.ready.plan_facts.seq_le_max
  obtain ⟨-, -, hnm0, -, -⟩ := emit_send_wf C
  have hnm : row.incarnation.send.next.val ≤ row.incarnation.send.max.val := hnm0
  have hend_ge : s'.built.plan.seq.val ≤ e1.val := by rw [hcur.end_val]; omega
  have hmax' := hcur.max_val
  -- SND.NXT = SND.MAX before gives SND.NXT = SND.MAX after.
  have eqKeep : row.incarnation.send.next = row.incarnation.send.max →
      row'.incarnation.send.next = row'.incarnation.send.max := by
    intro heq
    have hv : row.incarnation.send.next.val = row.incarnation.send.max.val := by rw [heq]
    apply UScalar.eq_of_val_eq
    have from_ := hcur.next_sent.from_
    have within := hcur.next_sent.within
    have past := hcur.next_sent.past
    rw [hmax']
    by_cases hes : e1 = s'.built.plan.seq
    · have : e1.val = s'.built.plan.seq.val := congrArg UScalar.val hes
      omega
    · have := past hes
      omega
  have hstate : row'.incarnation.state = .SynSent ↔ row.incarnation.state = .SynSent := by
    rw [C.hpost.state_eq]
    split
    · cases row.incarnation.state <;> simp
    · exact Iff.rfl
  refine ⟨fun hne => ?_, fun hs ho => ?_, fun hc => ?_, fun hfa => ?_⟩
  · -- SND.NXT below SND.MAX after: it was below before, and the send stayed at or below SND.MAX.
    have hne0 : row.send.next ≠ row.send.max := fun heq => hne (eqKeep heq)
    have hrec := n0 hne0
    change row'.incarnation.congestion.recover.val + 1 = row'.incarnation.send.max.val
    change row.incarnation.congestion.recover.val + 1 = row.incarnation.send.max.val at hrec
    rw [C.hpost.recover_eq, hmax']
    by_cases hgt : row.incarnation.send.max.val < e1.val
    · exfalso
      apply hne
      apply UScalar.eq_of_val_eq
      change row'.incarnation.send.next.val = row'.incarnation.send.max.val
      rw [hmax']
      have hne1 : ¬ e1 = s'.built.plan.seq := fun hes => by
        have : e1.val = s'.built.plan.seq.val := by rw [hes]
        omega
      have past := hcur.next_sent.past hne1
      have within := hcur.next_sent.within
      omega
    · omega
  · change row'.incarnation.congestion.repair = .Sack
    rw [C.hpost.repair_eq]
    exact s0 (fun e => hs (hstate.mpr e)) (by
      change row'.incarnation.agreed.sack = .On at ho
      rw [hag] at ho; exact ho)
  · -- credit left after the send was left before; the send keeps the bit
    have hbit := sent_limBit _ _ _ _ s'.clock row row' s'.built C.hsent
    change TcpLayerTopAckStageGate.limBit row' ≠ 0
    rw [hbit]
    apply lm0
    intro h0
    apply hc
    apply UScalar.eq_of_val_eq
    have h0' : row.incarnation.send_cold.limited_credit = 0#u8 := h0
    have := hcred.1
    rw [h0'] at this
    have hz : (0#u8 : U8).val = 0 := rfl
    change row'.incarnation.send_cold.limited_credit.val = (0#u8 : U8).val
    omega
  · change row'.incarnation.congestion.recovery = .Fast at hfa
    rw [C.hpost.recovery_eq] at hfa
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := fa0 hfa
    -- the count after the send
    have hsent : row'.incarnation.send_cold.ep_seg_sent.val = row.incarnation.send_cold.ep_seg_sent.val ∨
        row'.incarnation.send_cold.ep_seg_sent.val = min 18446744073709551615
          (row.incarnation.send_cold.ep_seg_sent.val + 1) := by
      by_cases hc : row.incarnation.congestion.recovery = .Fast ∧ s'.built.plan.seq.val < e1.val
      · right; rw [(hcnt hc).1, sat_add_one_val']
      · left; rw [(hkp hc).1]
    -- an empty ACK occupies nothing: the count is kept
    have hackKeep : s'.built.plan.flags = arrive.ACK → s'.built.plan.text = 0#u64 →
        row'.incarnation.send_cold.ep_seg_sent = row.incarnation.send_cold.ep_seg_sent := by
      intro hf ht
      have hz : (s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := by
        rw [hf]; rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; rfl
      have hocc : ¬ s'.built.plan.seq.val < e1.val := by
        have hne : ¬ e1 ≠ s'.built.plan.seq := fun hne => by
          rcases hcur.end_ne.mp hne with h1 | h1
          · rw [ht] at h1; exact absurd h1 (by simp)
          · exact h1 hz
        have : e1 = s'.built.plan.seq := Classical.not_not.mp hne
        rw [this]; exact Nat.lt_irrefl _
      exact (hkp (fun c => hocc c.2)).1
    have hbudv : row'.incarnation.send_cold.ep_seg_budget = row.incarnation.send_cold.ep_seg_budget :=
      hbud
    refine ⟨eqKeep f1, ?_, ?_, fun hl => ?_, fun hf => ?_, fun hp he => ?_⟩
    · change row'.incarnation.send_cold.limited_credit = 0#u8
      change row.incarnation.send_cold.limited_credit = 0#u8 at f2
      apply UScalar.eq_of_val_eq
      have := hcred.1
      rw [f2] at this
      have h0 : (0#u8 : U8).val = 0 := rfl
      omega
    · change 0 < row'.incarnation.send_cold.ep_seg_budget.val
      rw [hbudv]; exact f3
    · change row'.incarnation.resend = .Lost at hl
      obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [hl]; intro c; cases c)
      change row'.incarnation.send_cold.ep_seg_sent.val < row'.incarnation.send_cold.ep_seg_budget.val
      rw [hbudv]
      rcases hcase with ⟨hf, ht⟩ | ⟨-, hb, -⟩
      · rw [hackKeep hf ht]
        exact f4 (by rw [← hres, hl])
      · rcases hsent with h1 | h1 <;> omega
    · change row'.incarnation.resend = .First at hf
      obtain ⟨hres, hcase⟩ := hcur.resend_kept (by rw [hf]; intro c; cases c)
      rcases hcase with ⟨hfl, ht⟩ | ⟨hl, -⟩
      · change row'.incarnation.send_cold.ep_seg_sent.val < row'.incarnation.send_cold.ep_seg_budget.val ∨
          (row'.incarnation.congestion.repair = .Partial ∧ row'.incarnation.send_cold.ep_partial = .Seen)
        rw [hbudv, hackKeep hfl ht, C.hpost.repair_eq, hcred.2]
        exact f5 (by rw [← hres, hf])
      · rw [← hres, hf] at hl; cases hl
    · change row'.incarnation.send_cold.ep_partial = .Seen at hp
      rw [hcred.2] at hp
      have hest : established inc.agreed inc.proto = true := by
        have he' := he
        change established inc.agreed (Inc.appendOwn inc [.entry (.sent tx more)]).proto = true at he'
        rw [appendOwn_proto] at he'
        change established inc.agreed (inc.proto ++ [.sent tx]) = true at he'
        rw [TcpLayerTopTimersSendRfc.established_snoc_sent] at he'
        exact he'
      have hs := f6 hp hest
      change SeenAck inc.agreed (entries (Inc.appendOwn inc [.entry (.sent tx more)]).log)
      rw [appendOwn_entries]
      exact hs.append (lossEpisodeStart_snoc_sent _ _ _ _)

#print axioms emit_fast_gate

end EmitGate

end TcpLayerTopRowEmitRecords
