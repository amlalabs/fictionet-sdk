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
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Tier1.OfferWakeActiveIff
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Row.Unsent.Ifs
import TcpLayer.Lemmas.Timers.Row.Unsent.TextBound
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop

/-! # TcpLayerTopTimersRowUnsent: the plan source through the offer and the choose loops, and prepare_row_buf_bound -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (planOccupies rowAtClock_same rowAtClock_result_same)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option quotPrecheck false

namespace TcpLayerTopTimersRowUnsent

section Section4B_UnsentRel
open TcpLayerTopFrame
local notation "⟪" l "⟫" => List.map (fun b : U8 => UInt8.ofNat (UScalar.val b)) l
local notation "net⟦" n "⟧" => (match n with
  | fictionet_proto_tcp.segment.Network.V4 s d => TcpProtoSpec.Network.ipv4 (UScalar.bv s) (UScalar.bv d)
  | fictionet_proto_tcp.segment.Network.V6 s d => TcpProtoSpec.Network.ipv6 (UScalar.bv s) (UScalar.bv d))

private theorem plan_row_plan_source {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row3 : conn.Conn B E) (key : Array U8 32#usize)
    (built b5 : output.Built) (now : U64) (res : U8)
    (hres : res = 1#u8)
    (hplan : plan_row bR bM eR eM row key built now = ok (res, row3, b5))
    (hpos : 0 < b5.plan.text.val) :
    ∃ source : conn.Conn B E,
      source.incarnation.send = row3.incarnation.send ∧
      source.send_buffer = row3.send_buffer ∧
      source.sacked = row3.sacked ∧
      source.incarnation.state = row3.incarnation.state ∧
      source.incarnation.resend = row3.incarnation.resend ∧
      output.Conn.plan bR bM eR eM source = ok (.Segment b5.plan) := by
  have hres0 : res ≠ 0#u8 := by rw [hres]; decide
  have hres2 : res ≠ PLAN_AGAIN := by rw [hres]; simp [PLAN_AGAIN_eq]
  simp only [TcpEffect.plan_row_eq] at hplan
  obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
  obtain ⟨row1, _, hplan⟩ := bind_ok_inv hplan
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  cases p with
  | Nothing =>
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres0 rfl).elim
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres0 rfl).elim
  | Segment pl =>
    dsimp only at hplan
    have hfinish : ∀ (r_out : conn.Conn B E),
        r_out.incarnation.send = row1.incarnation.send →
        r_out.send_buffer = row1.send_buffer →
        r_out.sacked = row1.sacked →
        r_out.incarnation.state = row1.incarnation.state →
        r_out.incarnation.resend = row1.incarnation.resend →
        (do
          let i_now ← if now > r_out.now then ok now else ok r_out.now
          let o ← output.Conn.build bR bM eR eM { r_out with now := i_now } pl
          match o with
          | none => ok (0#u8, { r_out with now := i_now }, built)
          | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res, row3, b5) →
        ∃ source : conn.Conn B E,
          source.incarnation.send = row3.incarnation.send ∧
          source.send_buffer = row3.send_buffer ∧
          source.sacked = row3.sacked ∧
          source.incarnation.state = row3.incarnation.state ∧
          source.incarnation.resend = row3.incarnation.resend ∧
          output.Conn.plan bR bM eR eM source = ok (.Segment b5.plan) := by
      intro r_out h1 h2 h3 h4 h5 hrun
      obtain ⟨i_now, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hrun); exact (hres0 rfl).elim
      | some b5 =>
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun)
        have hbf := TcpLayerSegmentOut.build_facts bR bM eR eM { r_out with now := i_now } pl b5 ho
        rw [hbf]
        exact ⟨row1, h1.symm, h2.symm, h3.symm, h4.symm, h5.symm, hp⟩
    have hcheck_branch : ∀ (r_in : conn.Conn B E),
        r_in.incarnation.send = row1.incarnation.send →
        r_in.send_buffer = row1.send_buffer →
        r_in.sacked = row1.sacked →
        r_in.incarnation.state = row1.incarnation.state →
        r_in.incarnation.resend = row1.incarnation.resend →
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
        ∃ source : conn.Conn B E,
          source.incarnation.send = row3.incarnation.send ∧
          source.send_buffer = row3.send_buffer ∧
          source.sacked = row3.sacked ∧
          source.incarnation.state = row3.incarnation.state ∧
          source.incarnation.resend = row3.incarnation.resend ∧
          output.Conn.plan bR bM eR eM source = ok (.Segment b5.plan) := by
      intro r_in hs1 hs2 hs3 hs4 hs5 hcb0
      split at hcb0
      · simp only [lift, bind_ok] at hcb0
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
                have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ apl hack).1
                rw [hbf, hq] at hpos; exact absurd hpos (Nat.lt_irrefl 0)
          | true =>
            simp only [↓reduceIte] at hcb1
            obtain ⟨hr_eq, _⟩ := hallowed rfl
            rw [hr_eq] at hcb1
            exact hfinish r_in hs1 hs2 hs3 hs4 hs5 hcb1
        · exact hfinish r_in hs1 hs2 hs3 hs4 hs5 hcb0
      · exact hfinish r_in hs1 hs2 hs3 hs4 hs5 hcb0
    by_cases htxt : pl.text > 0#u64
    · rw [if_true' htxt] at hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      split at hplan
      · obtain ⟨⟨b1, row2⟩, hrst, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
        have hr2_eq : row2.incarnation.send = row1.incarnation.send ∧
            row2.send_buffer = row1.send_buffer ∧ row2.sacked = row1.sacked ∧
            row2.incarnation.state = row1.incarnation.state ∧
            row2.incarnation.resend = row1.incarnation.resend := by
          unfold output.Conn.restart_after_idle at hrst
          obtain ⟨_, _, hrst⟩ := bind_ok_inv hrst
          obtain ⟨_, _, hrst⟩ := bind_ok_inv hrst
          obtain ⟨⟨_, _⟩, _, hrst⟩ := bind_ok_inv hrst; simp only [uncurry_apply_pair] at hrst
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hrst); exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hplan
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact (hres2 rfl).elim
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hplan
          exact hcheck_branch row2 hr2_eq.1 hr2_eq.2.1 hr2_eq.2.2.1 hr2_eq.2.2.2.1 hr2_eq.2.2.2.2 hplan
      · exact hcheck_branch row1 rfl rfl rfl rfl rfl hplan
    · rw [if_false' htxt] at hplan
      exact hcheck_branch row1 rfl rfl rfl rfl rfl hplan

variable {M Bf Rn Rw Ow : Type}

private theorem offer_tail_plan_source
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
        ok (none, { s with rows := t1 })) = ok (some len, s1))
    (hpos : 0 < s1.built.plan.text.val) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan)) := by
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
      obtain ⟨⟨_, eff1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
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
            rw [← hb4_eq]
            exact plan_row_plan_source _ _ _ _ row3 row5 s.key b3 b5 eff1 planned2 hp1_eq hp2 (hb4_eq ▸ hpos)
          · obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hplan2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq]
            dsimp only
            rw [← hb4_eq]
            exact plan_row_plan_source _ _ _ _ { row with reset := r } row3 s.key s.built b3 eff1
              planned hp1_eq hplan1 (hb4_eq ▸ hpos)
  · cases (Prod.mk.inj (ok_inj h)).1

private theorem offer_after_tick_plan_source
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now eff : U64) (len : Usize)
    (h : Tcp.offer_after_tick mem s at_ now eff = ok (some len, s1))
    (hpos : 0 < s1.built.plan.text.val) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan)) := by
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
      exact offer_tail_plan_source mem hRows
          { s with rows := written, reports_owed := rep, advice_owed := adv, clock := eff } s1 at_ now row2 back1 len hmut1 h hpos

private theorem offer_plan_source
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (at_ : Usize) (now : U64) (len : Usize)
    (h : Tcp.offer mem s at_ now = ok (some len, s1))
    (hpos : 0 < s1.built.plan.text.val) :
    s1.prepared = Prepared.Reset ∨
    (s1.prepared = Prepared.Row at_ ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan)) := by
  simp only [TcpEffect.Tcp.offer_eq] at h
  simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at h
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
        exact offer_after_tick_plan_source mem hRows { s with rows := back0 (some row) } s1 at_ now eff len h hpos
      · simp only [hle, Bool.false_eq_true, ↓reduceIte] at h
        exact offer_tail_plan_source mem hRows s s1 at_ now row back0 len hmut0 h hpos
    · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at h
      exact offer_tail_plan_source mem hRows s s1 at_ now row back0 len hmut0 h hpos

private theorem choose_rows_cold_loop_plan_source
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen : Usize)
      (ridx len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem s now count at_ seen = ok (some (ridx, len), s1) →
      0 < s1.built.plan.text.val →
      s1.prepared = Prepared.Row ridx ∧
      ∃ c : conn.Conn Bf Rn,
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen ridx len hfuel hloop
    rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    cases (Prod.mk.inj (ok_inj hloop)).1
  | succ fuel ih =>
    intro s s1 now count at_ seen ridx len hfuel hloop hpos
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
        · exact ih s2 s1 now count 0#usize seen1 ridx len (by omega) hloop hpos
        · exact ih s2 s1 now count at1 seen1 ridx len (by omega) hloop hpos
      | some len0 =>
        cases hp : s2.prepared with
        | Nothing | Reset =>
          simp only [hp] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
        | Row j =>
          simp only [hp] at hloop
          obtain ⟨hpeq, rfl⟩ := Prod.mk.inj (ok_inj hloop)
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
          rcases offer_plan_source mem hRows s s2 at_ now len0 hoff hpos with hr | ⟨hrow_eq, c, hc, src⟩
          · rw [hp] at hr; cases hr
          · rw [hp] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
            exact ⟨hp, c, hc, src⟩
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      cases (Prod.mk.inj (ok_inj hloop)).1

private theorem choose_len_loop0_plan_source
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) :
    ∀ (fuel : Nat) (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (count at_ seen len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_len_loop0 mem s now count at_ seen = ok (some len, s1) →
      0 < s1.built.plan.text.val →
      s1.prepared = Prepared.Reset ∨
      ∃ at_ c, s1.prepared = Prepared.Row at_ ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
        ∃ source : conn.Conn Bf Rn,
          source.incarnation.send = c.incarnation.send ∧
          source.send_buffer = c.send_buffer ∧
          source.sacked = c.sacked ∧
          source.incarnation.state = c.incarnation.state ∧
          source.incarnation.resend = c.incarnation.resend ∧
          output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
            mem.coreconvertAsMutSelf_BufferSliceU8Inst
            mem.coreconvertAsRefSelf_RunsSliceRunInst
            mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan) := by
  intro fuel
  induction fuel with
  | zero =>
    intro s s1 now count at_ seen len hfuel hloop
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at hloop
    have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
    simp only [hge, ↓reduceIte] at hloop
    cases (Prod.mk.inj (ok_inj hloop)).1
  | succ fuel ih =>
    intro s s1 now count at_ seen len hfuel hloop hpos
    rw [TcpEffect.Tcp.choose_len_loop0_eq] at hloop
    by_cases hlt : seen.val < count.val
    · have hlt' : seen < count := hlt
      simp only [hlt', ↓reduceIte] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        rcases offer_plan_source mem hRows s s2 at_ now len0 hoff hpos with hr | ⟨hp, c, hc, src⟩
        · exact Or.inl hr
        · exact Or.inr ⟨at_, c, hp, hc, src⟩
      | none =>
        obtain ⟨seen1, hseen1, hloop⟩ := bind_ok_inv hloop
        have hseen1v : seen1.val = seen.val + 1 := TcpLayerScoreboard.add_ok seen 1#usize seen1 hseen1
        obtain ⟨at1, _, hloop⟩ := bind_ok_inv hloop
        split at hloop
        · exact ih s2 s1 now count 0#usize seen1 len (by omega) hloop hpos
        · exact ih s2 s1 now count at1 seen1 len (by omega) hloop hpos
    · have hge : ¬ (seen < count) := hlt
      simp only [hge, ↓reduceIte] at hloop
      cases (Prod.mk.inj (ok_inj hloop)).1

private theorem choose_len_plan_source
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s1 : Tcp M Bf Rn Rw Ow) (now : U64) (len at_ : Usize)
    (hcl : Tcp.choose_len mem s now = ok (some len, s1))
    (hsel : s1.prepared = Prepared.Row at_)
    (hpos : 0 < s1.built.plan.text.val) :
    ∃ c : conn.Conn Bf Rn,
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) ∧
      ∃ source : conn.Conn Bf Rn,
        source.incarnation.send = c.incarnation.send ∧
        source.send_buffer = c.send_buffer ∧
        source.sacked = c.sacked ∧
        source.incarnation.state = c.incarnation.state ∧
        source.incarnation.resend = c.incarnation.resend ∧
        output.Conn.plan mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst source = ok (.Segment s1.built.plan) := by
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
          exact (choose_rows_cold_loop_plan_source mem hRows count.val s2 s3 eff count at0 0#usize at_ len'
            (Nat.sub_le _ _) hcold hpos).2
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
      obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
      rcases choose_len_loop0_plan_source mem hRows count.val s2 s1 (TcpLayerStepClock.clockAt now) count at0 0#usize len
          (Nat.sub_le _ _) hcl hpos with hr | ⟨at1, c, hp1, hc1, src⟩
      · rw [hsel] at hr; cases hr
      · rw [hsel] at hp1; obtain rfl := Prepared.Row.inj hp1; exact ⟨c, hc1, src⟩
  · have hcond' : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := Bool.eq_false_iff.mpr hcond
    simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hcl
    obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
    obtain ⟨at0, _, hcl⟩ := bind_ok_inv hcl
    rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0] at hcl
    rcases choose_len_loop0_plan_source mem hRows count.val s s1 (TcpLayerStepClock.clockAt now) count at0 0#usize len
        (Nat.sub_le _ _) hcl hpos with hr | ⟨at1, c, hp1, hc1, src⟩
    · rw [hsel] at hr; cases hr
    · rw [hsel] at hp1; obtain rfl := Prepared.Row.inj hp1; exact ⟨c, hc1, src⟩

theorem prepare_row_buf_bound {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) {row : conn.Conn Bf Rn}
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hRel' : TcpTopRel mem laws config key s' (l ++ es) h)
    (hslot : SlotSome mem s' at_ row) :
    s'.built.plan.text.val = 0 ∨
      (row.send.una.val ≤ s'.built.plan.seq.val ∧
        (s'.built.plan.seq.val - row.send.una.val) + s'.built.plan.text.val ≤ row.send_buffer.len.val) := by
  by_cases hpos : 0 < s'.built.plan.text.val
  · right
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
        obtain ⟨o1, ho1, hprep⟩ := bind_ok_inv hprep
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
          have hbuilt_eq : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).built = self1.built := hb_eq
          have hrows_eq : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).rows = self1.rows := rfl
          simp only [hsp] at hsel
          have hat_eq : at1 = at_ := Prepared.Row.inj hsel
          rw [← hat_eq] at hslot
          rw [hbuilt_eq] at hpos ⊢
          obtain ⟨c, hc, source, hs_snd, hs_buf, hs_sack, hs_st, hs_res, hplan⟩ :=
            choose_len_plan_source mem laws.rows s self1 now len at1 hcl hsp hpos
          have ⟨_, _, _, hslot_r⟩ := hslot
          rw [hrows_eq, hslot_r] at hc
          have hc_eq : c = row := Option.some.inj (ok_inj hc.symm)
          rw [hc_eq] at hs_snd hs_buf hs_sack hs_st hs_res
          obtain ⟨_, _, hRows', _, _⟩ := hRel'.witness
          have hft : HasFourTuple row.incarnation.state := by
            by_contra hno
            have hcl_or_li : row.incarnation.state = .Closed ∨ row.incarnation.state = .Listen := by
              cases hcs : row.incarnation.state <;> simp [HasFourTuple, hcs] at hno ⊢
            have hs_cl : source.incarnation.state = .Closed ∨ source.incarnation.state = .Listen := by
              rw [hs_st]; exact hcl_or_li
            have ackOnly : TcpEffect.AckOnly source.incarnation.state := by
              rcases hs_cl with h1 | h1
              · exact Or.inl h1
              · exact Or.inr (Or.inl h1)
            rw [TcpEffect.plan_of_ackOnly _ _ _ _ ackOnly] at hplan
            rcases hs_cl with h1 | h1 <;>
              obtain ⟨o0, ho0, hplan⟩ := bind_ok_inv hplan <;>
              rw [TcpEffect.segment_or_nothing_eq] at hplan <;>
              (cases o0 with
               | none => cases ok_inj hplan
               | some p0 =>
                 have hp_eq := output.Planned.Segment.inj (ok_inj hplan)
                 have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet _ _ _ _ source p0 ho0).1
                 rw [hp_eq] at hq
                 rw [hq] at hpos; exact Nat.lt_irrefl 0 hpos)
          have hwf := (hRows'.slot_wf at1 row hslot).connected hft
          have huna_next : source.incarnation.state ≠ .SynSent ∧ source.incarnation.state ≠ .SynReceived →
              source.incarnation.send.una.val ≤ source.incarnation.send.next.val := by
            rw [hs_st, hs_snd]; exact fun _ => hwf.una_le_next
          have hnext_max : source.incarnation.send.next.val ≤ source.incarnation.send.max.val := by
            rw [hs_snd]; exact hwf.next_le_max
          have huna_max : source.incarnation.send.una.val ≤ source.incarnation.send.max.val := by
            rw [hs_snd]; exact le_trans hwf.una_le_next hwf.next_le_max
          have hres := plan_text_le_unsent _ _ _ _ source self1.built.plan hpos huna_next hnext_max huna_max
            hplan
          rw [hs_snd, hs_buf] at hres
          exact hres
  · left; omega

end Section4B_UnsentRel

#print axioms prepare_row_buf_bound

end TcpLayerTopTimersRowUnsent
