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
import Endpoints
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Row.Unsent.Ifs
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop

/-! # TcpLayerTopStreamResendGate: the R1/R2 gate of a prepared resend

`plan_row` (lib.rs) asks `retransmission_allowed` before it builds a segment that starts below
SND.MAX with text, SYN or FIN, at the clock it plans with; a denied resend is replaced by the
bare acknowledgment `plan_ack` builds. The first SYN,ACK after a crossing SYN goes whatever R2
says (`TcpLayerRetransAllowed.FirstSynAckExempt`; RFC 9293 section 3.10.7.3). The offer plans at `max(now, clock)` and stores that clock,
so a row that `prepare` selects with an occupying resend passed the gate at the prepared clock
(`prepare_resend_gate`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok)
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopStreamResendGate

/-- `check_retrans_r1_r2` denies a resend (`TcpLayerTopTimersTickRow.check_retrans_r1_r2_spec`):
more than R1 timeouts, no answered zero-window probe, and the R2 time since the stall's clock
has passed (the probe clock at `FAR` is no clock). -/
def R2Blocked {B E : Type} (row : conn.Conn B E) (now : U64) : Prop :=
  let syn : Bool := decide (row.incarnation.send.una = row.incarnation.send.iss)
  let zwp : Bool := !syn && (row.incarnation.send.window == 0#u64)
  let zwpAnswered : Prop :=
    row.incarnation.send.una ≠ row.incarnation.send.iss ∧ row.incarnation.send.window = 0#u64 ∧
      row.incarnation.probe_answered = conn.Answered.Yes
  let since : U64 := if zwp then row.incarnation.retrans.probe_since else row.incarnation.retrans.retry_since
  let r2 : U64 := if syn then row.incarnation.retrans.r2_syn_ms else row.settings.r2_ms
  ¬ zwpAnswered ∧ ¬ (zwp = true ∧ since = seq.FAR) ∧
    r2.val < seq.FAR.val ∧ r2.val ≤ now.val - since.val ∧
    conn.R1_RETRANSMISSIONS.val < row.incarnation.retrans.retransmissions.val

/-- A denied plan still meets the same threshold at the prepared clock. -/
theorem r2Blocked_of_denied {Bf Rn : Type} {row : conn.Conn Bf Rn}
    {iR : core.convert.AsRef Bf (Slice U8)} {iM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    (denial : TcpLayerTopTimersBurstHost.DeniedRetransmission iR iM eR eM row) :
    R2Blocked row row.now := by
  obtain ⟨_, gate, checked, plan, t, _, _, _, _, outcome, frame, clock⟩ := denial
  obtain ⟨_, _, run, onDenial, _⟩ :=
    TcpLayerRetransAllowed.retransmission_allowed_spec iR iM eR eM gate plan.flags t
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (TcpLayerArrive.ok_inj (outcome.symm.trans run))
  obtain ⟨blocked, same⟩ := onDenial rfl
  obtain ⟨unanswered, started, finite, elapsed, count⟩ := blocked
  have later : t.val ≤ row.now.val := by
    rw [clock]
    split
    · exact Nat.le_refl _
    · rename_i earlier
      exact Nat.le_of_not_gt earlier
  rw [same] at frame
  rw [← frame]
  exact ⟨unanswered, started, finite, elapsed.trans (Nat.sub_le_sub_right later _), count⟩

/-- An occupying plan that starts below SND.MAX and is not the exempt first SYN,ACK passed the
R1/R2 gate at `now`. -/
def ResendGate {B E : Type} (row : conn.Conn B E) (now : U64) (pl : output.Plan) : Prop :=
  pl.seq.val < row.incarnation.send.max.val →
    (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
    ¬ TcpLayerRetransAllowed.FirstSynAckExempt row pl.flags →
    ¬ R2Blocked row now

theorem R2Blocked_now {B E : Type} (row : conn.Conn B E) (t now : U64) :
    R2Blocked { row with now := t } now ↔ R2Blocked row now := Iff.rfl

private theorem plan_row_resend_gate {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row3 : conn.Conn B E) (key : Array U8 32#usize)
    (built b5 : output.Built) (now : U64) (res : U8)
    (hres : res = 1#u8)
    (hplan : plan_row bR bM eR eM row key built now = ok (res, row3, b5)) :
    ResendGate row3 now b5.plan := by
  have hres0 : res ≠ 0#u8 := by rw [hres]; decide
  have hres2 : res ≠ PLAN_AGAIN := by rw [hres]; simp [PLAN_AGAIN_eq]
  simp only [TcpEffect.plan_row_eq] at hplan
  obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row1, _, hplan⟩ := bind_ok_inv hplan
  obtain ⟨p, _, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Nothing =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres0 rfl).elim
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres0 rfl).elim
  | Segment pl =>
    dsimp only at hplan
    have hfinish : ∀ (r_out : conn.Conn B E),
        (pl.seq.val < r_out.incarnation.send.max.val →
          (0 < pl.text.val ∨ (pl.flags &&& (arrive.SYN ||| arrive.FIN)) ≠ 0#u8) →
          ¬ TcpLayerRetransAllowed.FirstSynAckExempt r_out pl.flags →
          ¬ R2Blocked r_out now) →
        (do
          let i_now ← if now > r_out.now then ok now else ok r_out.now
          let o ← output.Conn.build bR bM eR eM { r_out with now := i_now } pl
          match o with
          | none => ok (0#u8, { r_out with now := i_now }, built)
          | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res, row3, b5) →
        ResendGate row3 now b5.plan := by
      intro r_out hgate hrun
      obtain ⟨i_now, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hrun); exact (hres0 rfl).elim
      | some b5 =>
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun)
        have hbf := TcpLayerSegmentOut.build_facts bR bM eR eM { r_out with now := i_now } pl b5 ho
        intro hlt hocc hx
        rw [hbf] at hlt hocc hx
        exact hgate hlt hocc hx
    have hcheck_branch : ∀ (r_in : conn.Conn B E),
        (if pl.seq < r_in.incarnation.send.max then do
          let i2 ← lift (arrive.SYN ||| arrive.FIN)
          let i3 ← lift (pl.flags &&& i2)
          if (pl.text > 0#u64) || (i3 != 0#u8) then do
            let (b2, row2) ← arrive.Conn.retransmission_allowed bR bM eR eM r_in pl.flags now
            if b2 then do
              let i4 ← if now > row2.now then ok now else ok row2.now
              let o ← output.Conn.build bR bM eR eM { row2 with now := i4 } pl
              match o with
              | none => ok (0#u8, { row2 with now := i4 }, built)
              | some b3 => ok (1#u8, { row2 with now := i4 }, b3)
            else do
              let b3 ← seq.reached row2.incarnation.timers.persist now
              let t ← if b3 then conn.Timers.settle { row2.incarnation.timers with persist := seq.FAR } else ok row2.incarnation.timers
              let o ← output.Conn.plan_ack bR bM eR eM { row2 with incarnation := { row2.incarnation with timers := t } }
              match o with
              | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, owes := false }, built)
              | some ack => do
                let i4 ← if now > row2.now then ok now else ok row2.now
                let o1 ← output.Conn.build bR bM eR eM { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 } ack
                match o1 with
                | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, built)
                | some b4 => ok (1#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b4)
          else do
            let i4 ← if now > r_in.now then ok now else ok r_in.now
            let o ← output.Conn.build bR bM eR eM { r_in with now := i4 } pl
            match o with
            | none => ok (0#u8, { r_in with now := i4 }, built)
            | some b3 => ok (1#u8, { r_in with now := i4 }, b3)
        else do
          let i4 ← if now > r_in.now then ok now else ok r_in.now
          let o ← output.Conn.build bR bM eR eM { r_in with now := i4 } pl
          match o with
          | none => ok (0#u8, { r_in with now := i4 }, built)
          | some b3 => ok (1#u8, { r_in with now := i4 }, b3)) = ok (res, row3, b5) →
        ResendGate row3 now b5.plan := by
      intro r_in hcb0
      split at hcb0
      · rename_i hlt0
        simp only [lift, bind_ok] at hcb0
        split at hcb0
        · obtain ⟨⟨allow, row2⟩, hcr, hcb1⟩ := bind_ok_inv hcb0; simp only [uncurry_apply_pair] at hcb1
          obtain ⟨_, row2', hcr', _, hallowed⟩ := TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM r_in pl.flags now
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
          cases allow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcb1
            obtain ⟨_, _, hcb2⟩ := bind_ok_inv hcb1
            obtain ⟨_, _, hcb3⟩ := bind_ok_inv hcb2
            obtain ⟨ack, hack, hcb4⟩ := bind_ok_inv hcb3
            cases ack with
            | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hcb4); exact (hres0 rfl).elim
            | some apl =>
              obtain ⟨_, _, hcb5⟩ := bind_ok_inv hcb4
              obtain ⟨o, ho, hcb6⟩ := bind_ok_inv hcb5
              cases o with
              | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hcb6); exact (hres0 rfl).elim
              | some b5 =>
                obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hcb6)
                have hbf := TcpLayerSegmentOut.build_facts bR bM eR eM _ apl b5 ho
                have hq := TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ apl hack
                intro _ hocc
                rw [hbf, hq.1, hq.2] at hocc
                simp at hocc
          | true =>
            simp only [↓reduceIte] at hcb1
            obtain ⟨hr_eq, hnb⟩ := hallowed rfl
            rw [hr_eq] at hcb1
            exact hfinish r_in (fun _ _ hx => hnb hx) hcb1
        · rename_i hq0
          refine hfinish r_in (fun _ hocc _ => ?_) hcb0
          exfalso; apply hq0
          rcases hocc with h | h
          · simp only [Bool.or_eq_true, decide_eq_true_eq]; left; exact h
          · simp only [Bool.or_eq_true, bne_iff_ne, ne_eq]; right; exact h
      · rename_i hge
        refine hfinish r_in (fun hlt _ _ => ?_) hcb0
        exact absurd hlt hge
    by_cases htxt : pl.text > 0#u64
    · rw [TcpLayerTopTimersRowUnsent.if_true' htxt] at hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      split at hplan
      · obtain ⟨⟨b1, row2⟩, _, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hplan
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres2 rfl).elim
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hplan
          exact hcheck_branch row2 hplan
      · exact hcheck_branch row1 hplan
    · rw [TcpLayerTopTimersRowUnsent.if_false' htxt] at hplan
      exact hcheck_branch row1 hplan

variable {M Bf Rn Rw Ow : Type}

private theorem offer_tail_resend_gate
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (row : conn.Conn Bf Rn)
    (back : Option (conn.Conn Bf Rn) → Rw) (len : Usize)
    (hmut : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut s.rows at_ = ok (some row, back))
    (h : (if row.owes then do
        let (r, b) ← match row.reset with
          | conn.Reset.None => ok (conn.Reset.None, true)
          | conn.Reset.Owed _ _ _ _ _ _ _ => ok (row.reset, false)
        if b then do
          let (i, eff1) ← if now > s.clock then ok (now, now) else ok (s.clock, s.clock)
          let (planned, row3, b3) ←
            plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              { row with reset := r } s.key s.built eff1
          let (b4, row4, planned1) ←
            if planned = PLAN_AGAIN then do
              let (planned2, row5, b5) ←
                plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                  mem.coreconvertAsMutSelf_BufferSliceU8Inst
                  mem.coreconvertAsRefSelf_RunsSliceRunInst
                  mem.coreconvertAsMutSelf_RunsSliceRunInst
                  row3 s.key b3 eff1
              ok (b5, row5, planned2)
            else ok (b3, row3, planned)
          if planned1 != 1#u8 then
            let t1 := back (some row4)
            ok (none, { s with rows := t1, built := b4, clock := i })
          else do
            let i1 ← output.Built.length b4
            let t1 := back (some row4)
            ok (some i1, { s with rows := t1, prepared := Prepared.Row at_, built := b4, clock := i })
        else do
          let t1 := back (some { row with reset := r })
          Tcp.offer_reset mem { s with rows := t1 } at_ now
      else do
        let t1 := back (some row)
        ok (none, { s with rows := t1 })) = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ResendGate c s1.clock s1.built.plan) := by
  split at h
  · obtain ⟨⟨r, b⟩, hr, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨_, _, _, hprep, _⟩ :=
        TcpLayerTopTimersProgress.offer_reset_facts_at mem hRows { s with rows := back (some { row with reset := r }) }
          s1 at_ now (some len) h
      exact Or.inl (hprep len rfl)
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨⟨i, eff1⟩, hie, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      have hclk : i = eff1 := by
        split at hie <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hie) <;> rfl
      obtain ⟨⟨planned, row3, b3⟩, hplan1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      obtain ⟨⟨b4, row4, planned1⟩, hplan2, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      by_cases hne : (planned1 != 1#u8) = true
      · simp only [hne, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
      · have hne' : (planned1 != 1#u8) = false := Bool.eq_false_iff.mpr hne
        have hp1_eq : planned1 = 1#u8 := by
          by_contra h1; exact hne (bne_iff_ne.mpr h1)
        simp only [hne', Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
        obtain ⟨_, hread⟩ := hRows.2.1 s.rows at_ row back hmut row4
        refine Or.inr ⟨rfl, row4, ?_, ?_⟩
        · change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row4)) at_ = _
          rw [hread at_]; simp
        · split at hplan2
          · obtain ⟨⟨planned2, row5, b5⟩, hp2, heq2⟩ := bind_ok_inv hplan2
            obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj heq2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq]
            dsimp only
            rw [← hb4_eq, hclk]
            exact plan_row_resend_gate _ _ _ _ row3 row5 s.key b3 b5 eff1 planned2 hp1_eq hp2
          · obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hplan2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq]
            dsimp only
            rw [← hb4_eq, hclk]
            exact plan_row_resend_gate _ _ _ _ { row with reset := r } row3 s.key s.built b3 eff1
              planned hp1_eq hplan1
  · cases (Prod.mk.inj (ok_inj h)).1

private theorem offer_after_tick_resend_gate
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (len : Usize)
    (h : Tcp.offer_after_tick mem s at_ now eff = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ResendGate c s1.clock s1.built.plan) := by
  simp only [TcpEffect.Tcp.offer_after_tick_eq] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    obtain ⟨⟨⟨_, _⟩, row1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨⟨written, rep⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
    obtain ⟨adv, _, h⟩ := bind_ok_inv h
    obtain ⟨o1, back1, _, hmut1⟩ := hRows.1 written at_
    rw [hmut1, bind_ok] at h; simp only [uncurry_apply_pair] at h
    cases o1 with
    | none => cases (Prod.mk.inj (ok_inj h)).1
    | some row2 =>
      exact offer_tail_resend_gate mem hRows
          { s with rows := written, reports_owed := rep, advice_owed := adv, clock := eff } s1 at_ now row2 back1 len hmut1 h

private theorem offer_resend_gate
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ now = ok (some len, s1)) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ResendGate c s1.clock s1.built.plan) := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 s.rows at_
  rw [hmut0, bind_ok] at h; simp only [uncurry_apply_pair] at h
  cases o0 with
  | none => cases (Prod.mk.inj (ok_inj h)).1
  | some row =>
    by_cases hwf : TcpLayerTier1.offerWakeActive row = true
    · simp only [hwf, ↓reduceIte] at h
      obtain ⟨eff, _, h⟩ := bind_ok_inv h
      by_cases hle : row.timers.wake <= eff
      · simp only [hle, ↓reduceIte] at h
        exact offer_after_tick_resend_gate mem hRows { s with rows := back0 (some row) } s1 at_ now eff len h
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
        exact offer_tail_resend_gate mem hRows s s1 at_ now row back0 len hmut0 h
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
      exact offer_tail_resend_gate mem hRows s s1 at_ now row back0 len hmut0 h

private theorem choose_rows_cold_loop_resend_gate
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (ridx len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s now count at_ seen = ok (some (ridx, len), s1) →
      s1.prepared = Prepared.Row ridx ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
        ResendGate c s1.clock s1.built.plan := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen ridx len hfuel hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    cases (Prod.mk.inj (ok_inj hloop)).1
  | succ fuel ih =>
    intro s s1 now count at_ seen ridx len hfuel hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := TcpLayerScoreboard.add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · exact ih s2 s1 now count 0#usize seen1 ridx len (by omega) hloop
        · exact ih s2 s1 now count at1 seen1 ridx len (by omega) hloop
      | some len0 =>
        cases hp : s2.prepared with
        | Nothing | Reset =>
          simp only [hp] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
        | Row j =>
          simp only [hp] at hloop
          obtain ⟨hpeq, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rcases offer_resend_gate mem hRows s s2 at_ now len0 hoff with hr | ⟨hrow_eq, c, hc, src⟩
          · rw [hp] at hr; cases hr
          · rw [hp] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
            exact ⟨hp, c, hc, src⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      cases (Prod.mk.inj (ok_inj hloop)).1

private theorem choose_len_loop0_resend_gate
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count start at_ len : Usize),
      start.val < count.val → at_.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start at_ ≤ fuel →
      Tcp.choose_len_loop0 mem now s count start at_ = ok (some len, s1) →
      s1.prepared = Prepared.Reset ∨
      ∃ at_ c, s1.prepared = Prepared.Row at_ ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ResendGate c s1.clock s1.built.plan := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count start at_ len hs ha hfuel _
    have := TcpEffect.Tcp.chooseLenRem_pos hs ha
    omega
  | succ fuel ih =>
    intro s s1 now count start at_ len hs ha hfuel hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at hloop
    obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
    cases o0 with
    | some len0 =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
      rcases offer_resend_gate mem hRows s s2 at_ now len0 hoff with hr | ⟨hp, c, hc, src⟩
      · exact Or.inl hr
      · exact Or.inr ⟨at_, c, hp, hc, src⟩
    | none =>
      obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
      obtain ⟨at2, hat2, hloop⟩ := bind_ok_inv hloop
      have hat1v : at1.val = at_.val + 1 := by
        have := TcpLayerScoreboard.add_ok at_ 1#usize at1 hat1; simpa using this
      obtain ⟨hat2_lt, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hat2
      split at hloop
      · cases (Prod.mk.inj (ok_inj hloop)).1
      · rename_i hne
        exact ih s2 s1 now count start at2 len hs hat2_lt (by have := hrem hne; omega) hloop

private theorem choose_len_resend_gate
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (len at_ : Usize)
    (hcl : Tcp.choose_len mem s now = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_) :
    ∃ c : conn.Conn Bf Rn,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
      ResendGate c s1.clock s1.built.plan := by
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    obtain ⟨⟨eff, s1'⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
    obtain ⟨s2, _, hcl⟩ := bind_ok_inv hcl
    by_cases howed : s2.owed_len > 0#usize
    · simp only [howed, ite_true] at hcl
      obtain ⟨i, -, hcl⟩ := bind_ok_inv hcl
      by_cases hdef : (i != 0#u8) = true
      · simp only [hdef, ↓reduceIte] at hcl
        obtain ⟨⟨o, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        cases o with
        | none =>
          obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
          obtain ⟨o1, -, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
        | some p =>
          rcases p with ⟨ridx, len'⟩
          obtain ⟨hopt, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          have hlen_eq : len' = len := Option.some.inj hopt
          obtain rfl := Prepared.Row.inj hsel.symm
          simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hcold
          obtain ⟨count, _, hcold⟩ := bind_ok_inv hcold
          obtain ⟨at0, _, hcold⟩ := bind_ok_inv hcold
          exact (choose_rows_cold_loop_resend_gate mem hRows count.val s2 s3 eff count at0 0#usize at_ len'
            (Nat.sub_le _ _) hcold).2
      · have hdef' : (i != 0#u8) = false := Bool.eq_false_iff.mpr hdef
        simp only [hdef', Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o, -, hcl⟩ := bind_ok_inv hcl
        split at hcl
        · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
        · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsel
    · simp only [howed, ite_false] at hcl
      obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
      split at hcl
      · rename_i hpos
        obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
        rcases choose_len_loop0_resend_gate mem hRows count.val s2 s1 (TcpLayerStepClock.clockAt now) count at0 at0 len
            hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl with hr | ⟨at1, c, hp1, hc1, src⟩
        · rw [hsel] at hr; cases hr
        · rw [hsel] at hp1; obtain rfl := Prepared.Row.inj hp1; exact ⟨c, hc1, src⟩
      · cases (Prod.mk.inj (ok_inj hcl)).1
  · have hcond' : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hcl
    obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
    split at hcl
    · rename_i hpos
      obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
      rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 _ _ _ _ _ _ hslt hslt] at hcl
      rcases choose_len_loop0_resend_gate mem hRows count.val s s1 (TcpLayerStepClock.clockAt now) count at0 at0 len
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl with hr | ⟨at1, c, hp1, hc1, src⟩
      · rw [hsel] at hr; cases hr
      · rw [hsel] at hp1; obtain rfl := Prepared.Row.inj hp1; exact ⟨c, hc1, src⟩
    · cases (Prod.mk.inj (ok_inj hcl)).1
/-- **The R1/R2 gate of a prepared row**: when `prepare` selects a row, an occupying plan that
starts below SND.MAX passed `retransmission_allowed` at the prepared clock. -/
theorem prepare_resend_gate {mem : memory.Memory M Bf Rn Rw Ow}
    (laws : TcpLayerTopInv.TcpStorageLaws mem) {s s' : Tcp M Bf Rn Rw Ow}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hprep : (TcpLayerTopInv.tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hslot : TcpLayerTopInv.SlotSome mem s' at_ row) :
    ResendGate row s'.clock s'.built.plan := by
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, self1⟩, hcl, hprep⟩ := bind_ok_inv hprep
  simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hsp : self1.prepared with
    | Nothing => simp only [hsp] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hsp] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hsel] at hsp; cases hsp
    | Row at1 =>
      simp only [hsp] at hprep
      obtain ⟨o1, _, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some r0 =>
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨⟨b, _⟩, hb, hprep⟩ := bind_ok_inv hprep
        have hb_eq : b = self1.built := by
          split at hb
          · obtain ⟨_, _, hb⟩ := bind_ok_inv hb
            exact (Prod.mk.inj (ok_inj hb)).1.symm
          · exact (Prod.mk.inj (ok_inj hb)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        have hat_eq : at1 = at_ := Prepared.Row.inj hsel
        subst hat_eq
        obtain ⟨c, hc, gate⟩ := choose_len_resend_gate mem laws.rows s self1 now len at1 hcl hsp
        have ⟨_, _, _, hslot_r⟩ := hslot
        change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row self1.rows at1 = ok (some row) at hslot_r
        have hc_eq : c = row := Option.some.inj (ok_inj (hc.symm.trans hslot_r))
        subst hc_eq
        show ResendGate c self1.clock b.plan
        rw [hb_eq]
        exact gate

#print axioms prepare_resend_gate

end TcpLayerTopStreamResendGate
