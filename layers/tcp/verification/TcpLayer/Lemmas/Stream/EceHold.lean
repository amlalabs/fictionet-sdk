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
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Congestion.LoweredBeforeDataSpec
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Sack.Recovery
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Segment.Out.PlanOk
import TcpLayer.Lemmas.Tier1.SynSentSynWouldOweResetSpec
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Sent.ColdTail
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.Facts
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Cursor
import TcpLayer.Lemmas.Timers.Plan.PlanNeNothingOfUnsentPos
import TcpLayer.Lemmas.Timers.Row.Emit.Active.RetransSyncAfterEmit
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Bits
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Cong.Gate.Plan
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Row.Ecn.EcnHoldClockAfterEmit

/-! # TcpLayerTopStreamEceHold: no new data under the ECN timer hold, and `eceTim_new`

RFC 3168 section 6.1.2: after an ECN-Echo at cwnd <= SMSS the sender "will then be able to send a
new packet only when the retransmit timer expires". The native row holds new data with
`ecn.timer_hold` (output.rs `plan_new_tx` -> `plan_ecn_hold`), and `RowMatchesInc.ecn_sync` reads
an unanswered reaction back as that hold.

* `plan_hold_within`: on a row with the hold and the `COLD_TX` bit, every segment
  `output.Conn.plan` gives ends at or before SND.MAX, or has no text. The hot planner does not
  run (`COLD_TX`); Limited Transmit refuses under the hold; `plan_new_tx` goes to
  `plan_ecn_hold`, whose text is at most SND.MAX - SND.NXT from SND.NXT; resends end by SND.MAX
  (`plan_first_ok`, `plan_lost_within`); SYN, FIN-only, keep-alive and ACK plans carry no text.
* `emit_hold_no_new`: a prepared row emit under the hold sends no new octet.
* `emit_eceTim_new`: the `eceTim_new` field of `EmitStreamOblResidual` (expiry read as
  `Entry.ecnHoldExpiry?`, as `EceTimerOk` reads it): after such a reaction a send with new
  octets comes only after an expiry, and the first expiry is one RTO after the reaction
  (`EceTimerOk`, second conjunct).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpProtoSpec.Lookup
open TcpLayerTopInv
open TcpLayerScoreboard (ok_inj bind_ok_inv ok_of_spec)
open TcpLayerTopTimersRowEmitResidual (PlanQuiet planQuiet_of_ack)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamEceHold

section HoldPlan
variable {B E : Type} (iR : core.convert.AsRef B (Slice U8)) (iM : core.convert.AsMut B (Slice U8))
  (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))

/-- A plan with no octet past SND.MAX: no text, or text ending at or before SND.MAX. -/
def WithinMax (c : conn.Conn B E) (pl : output.Plan) : Prop :=
  pl.text.val = 0 ∨ pl.seq.val + pl.text.val ≤ c.incarnation.send.max.val

theorem withinMax_of_quiet (c : conn.Conn B E) (pl : output.Plan) (h : PlanQuiet pl) :
    WithinMax c pl := Or.inl (by rw [h.1]; rfl)

/-- The ECN timer hold's planner: text only from SND.NXT up to SND.MAX, otherwise no text. -/
theorem ecn_hold_within (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (h : output.Conn.plan_ecn_hold iR iM eR eM c u = ok (.Segment pl)) : WithinMax c pl := by
  rw [TcpLayerTopTimersPlan.plan_ecn_hold_eq] at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨room, hroom, h⟩ := bind_ok_inv h
  obtain ⟨r0, hr0, hv⟩ := ok_of_spec
    (TcpLayerAcceptable.sub0_spec c.incarnation.send.max c.incarnation.send.next)
  have hroomv : room.val = c.incarnation.send.max.val - c.incarnation.send.next.val := by
    rw [ok_inj (hroom.symm.trans hr0), hv]
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_inv h
    obtain ⟨i1, hi1, h⟩ := bind_ok_inv h
    obtain ⟨text, htext, h⟩ := bind_ok_inv h
    have hi1v := TcpLayerCongestion.min64_val hi1
    have htv := TcpLayerCongestion.min64_val htext
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      have within : WithinMax c { seq := c.incarnation.send.next, text := text, flags := 0#u8 } := by
        unfold WithinMax
        rcases Nat.eq_zero_or_pos text.val with h0 | _
        · exact Or.inl h0
        · right
          change c.incarnation.send.next.val + text.val ≤ c.incarnation.send.max.val
          have h1 : i1.val ≤ room.val := by rw [hi1v]; exact Nat.min_le_right _ _
          have h2 : text.val ≤ i1.val := by rw [htv]; exact Nat.min_le_left _ _
          omega
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact within
      · obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact within
    ·
      obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl rfl
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inl rfl
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          cases o with
          | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
          | some p =>
            obtain rfl := output.Planned.Segment.inj (ok_inj h)
            exact withinMax_of_quiet c p (planQuiet_of_ack iR iM eR eM c p ho)
  ·
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact Or.inl rfl
    · obtain ⟨_, -, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := bind_ok_inv h
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl rfl
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        cases o with
        | none => by_cases hu : u > 0#u64 <;> simp only [hu, ↓reduceIte] at h <;> cases ok_inj h
        | some p =>
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact withinMax_of_quiet c p (planQuiet_of_ack iR iM eR eM c p ho)

/-- `plan_new_tx` under the hold runs the hold's planner. -/
theorem new_tx_within (c : conn.Conn B E) (u : U64) (counted : Bool) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (h : output.Conn.plan_new_tx iR iM eR eM c u counted = ok (.Segment pl)) :
    WithinMax c pl := by
  unfold output.Conn.plan_new_tx at h
  split at h
  · exact ecn_hold_within iR iM eR eM c u pl h
  · rename_i hn
    exact absurd hold hn

/-- The cold planner of new text under the hold: Limited Transmit refuses, the rest is
`plan_new_tx`. -/
theorem new_cold_within (c : conn.Conn B E) (u : U64) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan_new_cold iR iM eR eM c u = ok (.Segment pl)) :
    WithinMax c pl := by
  unfold output.Conn.plan_new_cold at h
  obtain ⟨limited, limitedRun, h⟩ := bind_ok_inv h
  cases limited with
  | some selected =>
    exfalso
    obtain ⟨⟨_, _, unheld, _⟩, _, _⟩ :=
      TcpLayerSegmentOut.plan_limited_transmit_bounds iR iM eR eM c u selected limitedRun
    rw [hold] at unheld
    cases unheld
  | none =>
    simp only [lift, bind_ok] at h
    split at h
    · unfold output.Conn.plan_new_initial at h
      simp only [lift, bind_ok] at h
      split at h
      · exact new_tx_within iR iM eR eM c u true pl hold h
      · rename_i hiw htx
        exfalso
        have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
        exact tail.2 ⟨bne_iff_ne.mp hiw, by by_contra hne; exact htx (bne_iff_ne.mpr hne)⟩
    · exact new_tx_within iR iM eR eM c u false pl hold h

/-- `plan_new` under the hold: `COLD_TX` is set, so the cold planner runs. -/
theorem new_within (c : conn.Conn B E) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (h : output.Conn.plan_new iR iM eR eM c = ok (.Segment pl)) :
    WithinMax c pl := by
  unfold output.Conn.plan_new at h
  obtain ⟨u, _, h⟩ := bind_ok_inv h
  have tail := TcpLayerTopTimersBurstSent.textColdTail_of_tx c.incarnation.cold_mask cold
  have hbody : ∀ c' : conn.Conn B E, c' = c →
      (do
        let i ← lift (conn.COLD_TX ||| conn.COLD_IW)
        let i1 ← lift (i ||| conn.COLD_LIMITED)
        let i2 ← lift (c'.incarnation.cold_mask &&& i1)
        if i2 != 0#u8 then output.Conn.plan_new_cold iR iM eR eM c' u
        else do
          let (a, text) ← if u > 0#u64 then do
              let text1 ← output.Conn.sendable_unsent iR iM eR eM c' u c'.incarnation.agreed.send_mss
              ok (c'.incarnation.agreed, text1)
            else ok (c'.incarnation.agreed, 0#u64)
          output.Conn.plan_new_text iR iM eR eM { c' with incarnation.agreed := a } u text) =
        ok (.Segment pl) →
      WithinMax c pl := by
    intro c' hc' hb; subst c'
    simp only [lift, bind_ok] at hb
    split at hb
    · exact new_cold_within iR iM eR eM c u pl hold cold hb
    · rename_i hcold
      exact absurd tail.1 hcold
  split at h
  · obtain ⟨⟨f, b⟩, hfb, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have hf_eq : f = c.incarnation.send.fin := by
      cases hf : c.incarnation.send.fin <;> rw [hf] at hfb <;> exact (Prod.mk.inj (ok_inj hfb)).1.symm
    obtain ⟨⟨owed, b1⟩, hob, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    have ho_eq : owed = c.incarnation.keep_alive_owed := by
      cases ho : c.incarnation.keep_alive_owed <;> rw [ho] at hob <;>
        exact (Prod.mk.inj (ok_inj hob)).1.symm
    split at h
    · obtain ⟨o, ho, h⟩ := bind_ok_inv h
      rw [ho_eq, hf_eq] at ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases (ok_inj h)
      | some p =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact withinMax_of_quiet c p (planQuiet_of_ack iR iM eR eM c p ho)
    · rw [ho_eq, hf_eq] at h
      exact hbody c rfl h
  · exact hbody c rfl h

/-- `plan_owed` under the hold: a resend ends by SND.MAX, the rest is `plan_new` or an ACK. -/
theorem owed_within (c : conn.Conn B E) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len,
          r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan_owed iR iM eR eM c = ok (.Segment pl)) :
    WithinMax c pl := by
  unfold output.Conn.plan_owed at h
  obtain ⟨o, ho, h⟩ := bind_ok_inv h
  cases o with
  | none => exact new_within iR iM eR eM c pl hold cold h
  | some p =>
    obtain ⟨_, -, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨o1, ho1, h⟩ := bind_ok_inv h
      cases o1 with
      | none => cases (ok_inj h)
      | some a =>
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact withinMax_of_quiet c a (planQuiet_of_ack iR iM eR eM c a ho1)
    · obtain rfl := output.Planned.Segment.inj (ok_inj h)
      unfold output.Conn.plan_resend at ho
      have first : output.Conn.plan_first iR iM eR eM c = ok (some p) → WithinMax c p := by
        intro hf
        have bound := (TcpLayerSegmentOut.plan_first_ok iR iM eR eM c p hf).2.1
        unfold WithinMax
        rcases Nat.eq_zero_or_pos p.text.val with h0 | _
        · exact Or.inl h0
        · right; omega
      cases hr : c.incarnation.resend with
      | No =>
        rw [hr] at ho
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ho
        have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.No } } :
            conn.Conn B E) = c := by rw [← hr]
        rw [hc_eq] at ho
        exact first ho
      | First =>
        rw [hr] at ho
        simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at ho
        have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.First } } :
            conn.Conn B E) = c := by rw [← hr]
        rw [hc_eq] at ho
        exact first ho
      | Lost =>
        rw [hr] at ho
        simp only [bind_ok, uncurry_apply_pair, ↓reduceIte] at ho
        have hc_eq : ({ c with incarnation := { c.incarnation with resend := conn.Resend.Lost } } :
            conn.Conn B E) = c := by rw [← hr]
        rw [hc_eq] at ho
        obtain ⟨lw, hap, hin⟩ := hlost hr
        exact Or.inr (Nat.le_of_lt (TcpLayerSackRecovery.plan_lost_within iR iM eR eM lw c p ho hap hin).2.1)

/-- **What `output.Conn.plan` sends under the ECN timer hold**: with the hold and the `COLD_TX`
bit, a planned segment has no text past SND.MAX. -/
theorem plan_hold_within (c : conn.Conn B E) (pl : output.Plan)
    (hold : c.incarnation.ecn.timer_hold = true)
    (cold : (c.incarnation.cold_mask.val &&& conn.COLD_TX.val) ≠ 0)
    (hlost : c.incarnation.resend = conn.Resend.Lost →
      ∃ lw : PoolProofs.Lawful eR eM,
        TcpProtoSpec.SackRecovery.Apart (TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len) ∧
        ∀ r ∈ TcpLayerSackInv.boardOf (lw.view c.sacked.rows) c.sacked.len,
          r.2 ≤ c.incarnation.send.max.val)
    (h : output.Conn.plan iR iM eR eM c = ok (.Segment pl)) :
    WithinMax c pl := by
  have ack_or_nothing : ∀ (c' : conn.Conn B E) (o : Option output.Plan),
      output.Conn.plan_ack iR iM eR eM c' = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → WithinMax c pl := by
    intro c' o ho h
    unfold output.segment_or_nothing at h
    cases o with
    | none => cases (ok_inj h)
    | some p =>
      obtain rfl := output.Planned.Segment.inj (ok_inj h)
      exact withinMax_of_quiet c p (planQuiet_of_ack iR iM eR eM c' p ho)
  have syn_ok : ∀ (fl : U8) (o : Option output.Plan),
      output.Conn.plan_syn iR iM eR eM c fl = ok o →
      output.segment_or_nothing o = ok (.Segment pl) → WithinMax c pl := by
    intro fl o ho h
    unfold output.Conn.plan_syn at ho
    split at ho
    · have e := ok_inj ho
      unfold output.segment_or_nothing at h
      cases o with
      | none => cases e
      | some p =>
        obtain rfl := Option.some.inj e
        obtain rfl := output.Planned.Segment.inj (ok_inj h)
        exact Or.inl rfl
    · exact ack_or_nothing c o ho h
  have syn_received : output.Conn.plan_syn_received iR iM eR eM c = ok (.Segment pl) →
      WithinMax c pl := by
    intro h
    unfold output.Conn.plan_syn_received at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      exact syn_ok _ o ho h
    · obtain ⟨⟨f, b⟩, -, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      split at h
      · split at h
        · obtain ⟨_, -, h⟩ := bind_ok_inv h
          obtain rfl := output.Planned.Segment.inj (ok_inj h)
          exact Or.inl rfl
        · obtain ⟨o, ho, h⟩ := bind_ok_inv h
          exact ack_or_nothing _ o ho h
      · obtain ⟨o, ho, h⟩ := bind_ok_inv h
        exact ack_or_nothing _ o ho h
  unfold output.Conn.plan at h
  cases hst : c.incarnation.state <;> simp only [hst] at h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing c o ho h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing c o ho h
  · obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact syn_ok _ o ho h
  · exact syn_received h
  all_goals first
  | (
    unfold output.Conn.plan_open at h
    split at h
    · simp only [lift, bind_ok] at h
      obtain ⟨o, ho, h⟩ := bind_ok_inv h
      exact syn_ok _ o ho h
    · obtain ⟨⟨r, b⟩, hrb, h⟩ := bind_ok_inv h
      simp only [uncurry_apply_pair] at h
      cases hr : c.incarnation.resend <;> rw [hr] at hrb <;>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hrb) <;>
        simp only [↓reduceIte, Bool.false_eq_true] at h <;>
        (have hc_eq : ({ c with incarnation := { c.incarnation with resend := c.incarnation.resend } } :
            conn.Conn B E) = c := rfl
         rw [← hr] at h
         rw [hc_eq] at h)
      · exact new_within iR iM eR eM c pl hold cold h
      · exact owed_within iR iM eR eM c pl hold cold hlost h
      · exact owed_within iR iM eR eM c pl hold cold hlost h)
  | (obtain ⟨o, ho, h⟩ := bind_ok_inv h; exact ack_or_nothing c o ho h)

end HoldPlan

section Emit

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize}
  {s' : Tcp M Bf Rn Rw Ow} {cs : Nat → List (Inc Msg)} {l : List (CallsEv Msg)} {at_ : Usize}
  {row row' : conn.Conn Bf Rn} {inc : Inc Msg} {built : output.Built} {len : Usize}
  {tx : Tx} {end1 : U64}

/-- The new octets of a prepared row emit: the plan's text past SND.MAX
(`RowMatchesInc.sent_before`, as in `row_ecn_after_emit_of_prepared`). -/
theorem emit_new_count
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (flags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row built.plan)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (cursor : TcpLayerTopTimersBurstSent.SentCursor row built.plan row' end1)
    (extent : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (seqEq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (textEq : tx.seg.data.length = built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (noRst : tx.seg.header.flags.rst = false)
    (trace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (TcpLayerTopTimersRowEmit.rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (sendOk : SendOk (TcpLayerTopTimersRowEmit.rowNet row.ends.network)
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto tx) :
    newOctets inc.agreed inc.proto tx.seg =
      built.plan.seq.val + built.plan.text.val - max row.send.max.val built.plan.seq.val := by
  have four : HasFourTuple row.state := ready.live
  have flight := ((rows.slot_wf at_ row slot).connected four).send_room
  have events := trace.events_ok
  apply TcpLayerTopTimersRowEmitActive.newOctets_of_sentBefore four matched noRst seqEq textEq
  · intro syn
    exact (flags.syn_at_iss (synBit.symm.trans syn)).2.1
  · exact TcpLayerTopTimersRowEmitResidual.prepared_text_starts_in_stream ready matched trace.1
      events span sendOk seqEq textEq synBit noRst (span_of_room flight)
  · intro _
    exact ready.plan_facts.seq_le_max
  · intro positive
    have enough := (span positive).2.1
    have before : row.incarnation.send.una.val ≤ textStart row := by
      unfold textStart conn.Conn.send
      omega
    omega
  · intro _
    have ends := cursor.end_val
    change built.plan.seq.val + built.plan.text.val ≤ row.incarnation.send.una.val + 2147483648
    omega
  · omega

/-- **A prepared row emit under the ECN timer hold sends no new octet**: the planner run of the
prepared plan (`PreparedRowReady.plan_source`) is on a row with the same hold, cold bits, resend,
scoreboard and send sequence, the hold sets `COLD_TX` (`RowsInv.cold_mask_sound`), and the plan
ends by SND.MAX (`plan_hold_within`). -/
theorem emit_hold_no_new
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (count : newOctets inc.agreed inc.proto tx.seg =
      built.plan.seq.val + built.plan.text.val - max row.send.max.val built.plan.seq.val)
    (hold : row.ecn.timer_hold = true) :
    newOctets inc.agreed inc.proto tx.seg = 0 := by
  rw [count]
  rcases Nat.eq_zero_or_pos built.plan.text.val with zero | positive
  · omega
  obtain ⟨src, srcEq, -, srcPlan⟩ := ready.plan_source (Or.inl positive)
  have esend : src.incarnation.send = row.incarnation.send := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.send) srcEq; exact e
  have eresend : src.incarnation.resend = row.incarnation.resend := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.resend) srcEq; exact e
  have emask : src.incarnation.cold_mask = row.incarnation.cold_mask := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.cold_mask) srcEq; exact e
  have esack : src.sacked = row.sacked := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.sacked) srcEq; exact e
  have eecn : src.incarnation.ecn = row.incarnation.ecn := by
    have e := congrArg (fun r : conn.Conn Bf Rn => r.incarnation.ecn) srcEq; exact e
  have coldTxOn : coldTx row = true := by
    simp [coldTx, hold]
  have cold := (rows.cold_mask_sound at_ row slot).1 coldTxOn
  have lost := TcpLayerTopInv.hlost_of_rowsInv rows slot
  have within := plan_hold_within _ _ _ _ src built.plan
    (by rw [eecn]; exact hold) (by rw [emask]; exact cold)
    (fun hl => by
      rw [eresend] at hl
      rw [esack, esend]
      exact lost hl) srcPlan
  unfold WithinMax at within
  rw [esend] at within
  have seqMax := ready.plan_facts.seq_le_max
  change built.plan.seq.val ≤ row.incarnation.send.max.val at seqMax
  rcases within with h0 | hle
  · omega
  · change built.plan.seq.val + built.plan.text.val ≤ row.incarnation.send.max.val at hle
    show built.plan.seq.val + built.plan.text.val - max row.incarnation.send.max.val built.plan.seq.val = 0
    omega

/-- **`eceTim_new` at a prepared row emit** (expiry read as `Entry.ecnHoldExpiry?`, as
`EceTimerOk` reads it). A send with new octets after a reaction to ECE at cwnd <= SMSS that no
expiry has answered would be held (`RowMatchesInc.ecn_sync` keeps `timer_hold` for it), and a
held emit sends no new octet (`emit_hold_no_new`); so an expiry lies between, and the first one
is at least one RTO after the reaction (`EceTimerOk`, second conjunct). -/
theorem emit_eceTim_new
    (rows : RowsInv mem laws config key s' cs l) (slot : SlotSome mem s' at_ row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row built.plan)
    (flags : TcpLayerTopTimersRowEmitResidual.PlanFlagFacts row built.plan)
    (matched : RowMatchesInc (bufLaw laws) (runsLaw laws) l (slotRecordId at_ row) row inc)
    (cursor : TcpLayerTopTimersBurstSent.SentCursor row built.plan row' end1)
    (extent : end1.val - row.incarnation.send.una.val ≤ 1073741826)
    (seqEq : tx.seg.header.seq = UInt32.ofNat built.plan.seq.val)
    (textEq : tx.seg.data.length = built.plan.text.val)
    (synBit : tx.seg.header.flags.syn = built.plan.flags.val.testBit 1)
    (noRst : tx.seg.header.flags.rst = false)
    (trace : EndpointTraceUntimed (tcpLocalConfigOf config.receive_bytes) key
      (TcpLayerTopTimersRowEmit.rowNet row.ends.network) 0 tcpEndpointConfig inc.agreed
      (entries inc.log) inc.start.isReopened)
    (sendOk : SendOk (TcpLayerTopTimersRowEmit.rowNet row.ends.network)
      (tcpLocalConfigOf config.receive_bytes key) inc.agreed inc.proto tx) :
    let tr := entries inc.log
    ∀ i r m', i < tr.length → tr[i]? = some (.received r m') → r.d.action = .process →
      r.seg.header.flags.ece = true → ecnMayMark (proj (tr.take i)) = true →
      reducedThisWindow inc.agreed (tr.take i) = false →
      ∀ c, congestionNow (tr.take i) = some c → c.cwnd ≤ c.smss →
      0 < newOctets inc.agreed (proj tr) tx.seg →
      ∃ k t, i < k ∧ k < tr.length ∧ (tr[k]?.bind Entry.ecnHoldExpiry?) = some t ∧
        (r.t : Rat) + rtoAtReaction tcpEndpointConfig.rto inc.agreed tr i ≤ (t : Rat) := by
  intro tr i r m' _ hr hact hece hmay hred c hc hcw hnew
  have four : HasFourTuple row.state := ready.live
  have count := emit_new_count rows slot ready span flags matched cursor extent seqEq textEq synBit
    noRst trace sendOk
  have hnew' : 0 < newOctets inc.agreed inc.proto tx.seg := hnew
  have positive : 0 < built.plan.text.val := by
    rw [count] at hnew'
    omega
  have notTw : row.state ≠ .TimeWait := ready.occupied_not_time_wait (Or.inl positive)
  obtain ⟨_, _, _, _, _, _, _, held, _⟩ := matched.ecn_sync four
  have expiry : ∃ k, i < k ∧ k < tr.length ∧ ∃ t, (tr[k]?.bind Entry.ecnHoldExpiry?) = some t := by
    by_contra hnone
    have quiet : ∀ j, i < j → j < tr.length → ∀ e', tr[j]? = some e' →
        e'.ecnHoldExpiry? = none := by
      intro j hij hjl e' hj
      cases he : e'.ecnHoldExpiry? with
      | none => rfl
      | some t => exact absurd ⟨j, hij, hjl, t, by rw [hj]; simp [he]⟩ hnone
    have hold := (held notTw i r m' hr hact hece hmay hred c hc hcw quiet).1
    have zero := emit_hold_no_new rows slot ready count hold
    omega
  classical
  let k := Nat.find expiry
  obtain ⟨hik, hkl, t, ht⟩ := Nat.find_spec expiry
  refine ⟨k, t, hik, hkl, ht, ?_⟩
  have timer := trace.ece_timer
  refine timer.2 i r m' hr hact hece hmay hred c hc hcw k t hik ht ?_
  intro j hij hjk e' hj
  cases he : e'.ecnHoldExpiry? with
  | none => rfl
  | some t' =>
    exact absurd ⟨hij, by omega, t', by rw [hj]; simp [he]⟩ (Nat.find_min expiry hjk)

end Emit

end TcpLayerTopStreamEceHold

#print axioms TcpLayerTopStreamEceHold.plan_hold_within
#print axioms TcpLayerTopStreamEceHold.emit_eceTim_new
