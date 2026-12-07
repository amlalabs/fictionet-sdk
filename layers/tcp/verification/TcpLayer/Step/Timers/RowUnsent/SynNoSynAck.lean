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
import TcpLayer.Lemmas.Timers.Burst.Sent.Plan.PlanNewTxFacts
import TcpLayer.Lemmas.Timers.Emit.Row.PlanRowResult
import TcpLayer.Lemmas.Timers.Progress.OfferAfterTickNoneFacts
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Row.Unsent.Ifs
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.Offer
import TcpLayer.Effect.Tcp.OfferAfterTick
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseLenFirstLoop
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Tcp.ChooseRowsColdLoop
import TcpLayer.Effect.Output.RestartAfterIdle

/-! # TcpLayerTopTimersRowUnsent: a planned SYN row carries no SYN,ACK -/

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

private theorem plan_row_syn_no_syn_ack {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row row3 : conn.Conn B E) (key : Array U8 32#usize)
    (built b5 : output.Built) (now : U64) (res : U8)
    (hres : res = 1#u8)
    (hss : row.incarnation.state = .SynSent)
    (hplan : plan_row bR bM eR eM row key built now = ok (res, row3, b5)) :
    ¬ ((b5.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (b5.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
  intro ⟨hack_f, hsyn_f⟩
  have hres0 : res ≠ 0#u8 := by rw [hres]; decide
  have hres2 : res ≠ PLAN_AGAIN := by rw [hres]; simp [PLAN_AGAIN_eq]
  simp only [TcpEffect.plan_row_eq] at hplan
  obtain ⟨syn, hsyn_call, hplan⟩ := bind_ok_inv hplan
  obtain ⟨selected, hsel_call, hplan⟩ := bind_ok_inv hplan
  have hst_sel : selected.incarnation.state = .SynSent := by
    cases syn
    · simp only [Bool.false_eq_true, ↓reduceIte] at hsel_call
      rw [← ok_inj hsel_call]; exact hss
    · simp only [↓reduceIte] at hsel_call
      obtain ⟨_, _, seated, hseat, _, _, _, _, _, hseat_eq⟩ :=
        TcpLayerTopTimersEmitRow.seat_syn_iss_spec bR bM eR eM row key now
      rw [← ok_inj (hseat.symm.trans hsel_call), hseat_eq]; exact hss
  obtain ⟨p, hp, hplan⟩ := bind_ok_inv hplan
  have hplan_syn_ack : ∀ (c : conn.Conn B E) (pl : output.Plan),
      c.incarnation.state = .SynSent →
      output.Conn.plan bR bM eR eM c = ok (.Segment pl) →
      (pl.flags &&& arrive.ACK) ≠ 0#u8 → (pl.flags &&& arrive.SYN) ≠ 0#u8 → False := by
    intro c pl hcst hpc hfa hfs
    rw [TcpEffect.plan_of_synSent _ _ _ _ hcst] at hpc
    obtain ⟨o, ho, hpc⟩ := bind_ok_inv hpc
    rw [TcpEffect.segment_or_nothing_eq] at hpc
    cases o with
    | none => cases ok_inj hpc
    | some pl0 =>
      obtain rfl := output.Planned.Segment.inj (ok_inj hpc)
      cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp ho with
      | syn _ =>
        have hzero : (arrive.SYN &&& arrive.ACK) = 0#u8 := by rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
        exact hfa hzero
      | ack _ ho =>
        have hq := TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM c pl0 ho
        have hzero : (pl0.flags &&& arrive.SYN) = 0#u8 := by
          have hq_flags : (pl0.flags &&& (arrive.SYN ||| arrive.FIN)) = 0#u8 := hq.2
          apply UScalar.eq_of_val_eq
          have h1 := congrArg UScalar.val hq_flags
          have h1' : (pl0.flags.val &&& (2 ||| 1)) = 0 := by
            simpa [arrive.SYN_eq, arrive.FIN_eq, UScalar.val_and] using h1
          simp only [arrive.SYN_eq, UScalar.val_and]
          change (pl0.flags.val &&& 2) = 0
          calc pl0.flags.val &&& 2
              = pl0.flags.val &&& ((2 ||| 1) &&& 2) := rfl
            _ = (pl0.flags.val &&& (2 ||| 1)) &&& 2 := (Nat.and_assoc _ _ _).symm
            _ = 0 &&& 2 := by rw [h1']
            _ = 0 := rfl
        exact hfs hzero
  cases p with
  | Nothing => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact hres0 rfl
  | Held =>
    obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
    obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact hres0 rfl
  | Segment pl =>
    dsimp only at hplan
    have hfin_eq : ∀ (r_out : conn.Conn B E) (pl0 : output.Plan),
        (do
          let i_now ← if now > r_out.now then ok now else ok r_out.now
          let o ← output.Conn.build bR bM eR eM { r_out with now := i_now } pl0
          match o with
          | none => ok (0#u8, { r_out with now := i_now }, built)
          | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res, row3, b5) →
        b5.plan = pl0 := by
      intro r_out pl0 hrun
      obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨o, ho, hrun⟩ := bind_ok_inv hrun
      cases o with
      | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hrun); exact (hres0 rfl).elim
      | some b5 =>
        obtain ⟨_, rfl, rfl⟩ := Prod.mk.inj (ok_inj hrun)
        exact TcpLayerSegmentOut.build_facts bR bM eR eM _ pl0 b5 ho
    have hcb : ∀ (r_in : conn.Conn B E),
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
        False := by
      intro r_in hcb0
      split at hcb0
      · simp only [lift, bind_ok] at hcb0
        split at hcb0
        · obtain ⟨⟨allow, row2⟩, _, hcb1⟩ := bind_ok_inv hcb0; simp only [uncurry_apply_pair] at hcb1
          cases allow with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hcb1
            obtain ⟨_, _, hcb2⟩ := bind_ok_inv hcb1
            obtain ⟨t, _, hcb3⟩ := bind_ok_inv hcb2
            obtain ⟨ack, hack, hcb4⟩ := bind_ok_inv hcb3
            cases ack with
            | none => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hcb4); exact hres0 rfl
            | some apl =>
              dsimp only at hcb4
              have hpeq := hfin_eq { row2 with incarnation := { row2.incarnation with timers := t } } apl hcb4
              rw [hpeq] at hsyn_f
              have hq := (TcpLayerTopTimersBurstSent.plan_ack_quiet bR bM eR eM _ apl hack).2
              have hzero : (apl.flags &&& arrive.SYN) = 0#u8 := by
                apply UScalar.eq_of_val_eq
                have h1 := congrArg UScalar.val hq
                have h1' : (apl.flags.val &&& (2 ||| 1)) = 0 := by
                  simpa [arrive.SYN_eq, arrive.FIN_eq, UScalar.val_and] using h1
                simp only [arrive.SYN_eq, UScalar.val_and]
                change (apl.flags.val &&& 2) = 0
                calc apl.flags.val &&& 2
                    = apl.flags.val &&& ((2 ||| 1) &&& 2) := rfl
                  _ = (apl.flags.val &&& (2 ||| 1)) &&& 2 := (Nat.and_assoc _ _ _).symm
                  _ = 0 &&& 2 := by rw [h1']
                  _ = 0 := rfl
              exact hsyn_f hzero
          | true =>
            simp only [↓reduceIte] at hcb1
            have hpeq := hfin_eq row2 pl hcb1
            rw [hpeq] at hack_f hsyn_f
            exact hplan_syn_ack selected pl hst_sel hp hack_f hsyn_f
        · have hpeq := hfin_eq r_in pl hcb0
          rw [hpeq] at hack_f hsyn_f
          exact hplan_syn_ack selected pl hst_sel hp hack_f hsyn_f
      · have hpeq := hfin_eq r_in pl hcb0
        rw [hpeq] at hack_f hsyn_f
        exact hplan_syn_ack selected pl hst_sel hp hack_f hsyn_f
    by_cases htxt : pl.text > 0#u64
    · rw [if_true' htxt] at hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      obtain ⟨_, _, hplan⟩ := bind_ok_inv hplan
      split at hplan
      · obtain ⟨⟨b1, row2⟩, _, hplan⟩ := bind_ok_inv hplan; simp only [uncurry_apply_pair] at hplan
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hplan
          obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hplan); exact hres2 rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hplan
          exact hcb row2 hplan
      · exact hcb selected hplan
    · rw [if_false' htxt] at hplan
      exact hcb selected hplan

variable {M Bf Rn Rw Ow : Type}

private theorem prepare_syn_no_syn_ack
    (mem : memory.Memory M Bf Rn Rw Ow)
    (hRows : Machines.Storage.RowsLawful mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst)
    (s s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (hsel : s'.prepared = Prepared.Row at_)
    (hrow : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row))
    (hss : row.incarnation.state = .SynSent) :
    ¬ ((s'.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s'.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
  have htail : ∀ (ridx : Usize) (sx s1 : Tcp M Bf Rn Rw Ow) (r0 : conn.Conn Bf Rn)
      (back : Option (conn.Conn Bf Rn) → Rw) (len : Usize) (eff0 : U64),
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row_mut sx.rows ridx = ok (some r0, back) →
      (if r0.owes then do
          let (r, b) ← match r0.reset with
            | conn.Reset.None => ok (conn.Reset.None, true)
            | conn.Reset.Owed _ _ _ _ _ _ _ => ok (r0.reset, false)
          if b then do
            let (i, eff1) ← if eff0 > sx.clock then ok (eff0, eff0) else ok (sx.clock, sx.clock)
            let (planned, row3, b3) ←
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst
                { r0 with reset := r } sx.key sx.built eff1
            let (b4, row4, planned1) ←
              if planned = PLAN_AGAIN then do
                let (planned2, row5, b5) ←
                  plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                    mem.coreconvertAsMutSelf_BufferSliceU8Inst
                    mem.coreconvertAsRefSelf_RunsSliceRunInst
                    mem.coreconvertAsMutSelf_RunsSliceRunInst
                    row3 sx.key b3 eff1
                ok (b5, row5, planned2)
              else ok (b3, row3, planned)
            if planned1 != 1#u8 then
              let t1 := back (some row4)
              ok (none, { sx with rows := t1, built := b4, clock := i })
            else do
              let i1 ← output.Built.length b4
              let t1 := back (some row4)
              ok (some i1, { sx with rows := t1, prepared := Prepared.Row ridx, built := b4, clock := i })
          else do
            let t1 := back (some { r0 with reset := r })
            Tcp.offer_reset mem { sx with rows := t1 } ridx eff0
        else do
          let t1 := back (some r0)
          ok (none, { sx with rows := t1 })) = ok (some len, s1) →
      s1.prepared = Prepared.Row ridx →
      ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro ridx sx s1 r0 back len eff0 hmut h hp1 c hc hcs
    split at h
    · obtain ⟨⟨r, b⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨_, _, _, hpr, _⟩ :=
          TcpLayerTopTimersProgress.offer_reset_facts_at mem hRows { sx with rows := back (some { r0 with reset := r }) }
            s1 ridx eff0 (some len) h
        rw [hp1] at hpr; cases hpr len rfl
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨⟨_, eff1⟩, _, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨⟨planned, row3, b3⟩, hpl1, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        obtain ⟨⟨b4, row4, planned1⟩, hpl2, h⟩ := bind_ok_inv h; simp only [uncurry_apply_pair] at h
        by_cases hne : (planned1 != 1#u8) = true
        · simp only [hne, ↓reduceIte] at h; cases (Prod.mk.inj (ok_inj h)).1
        · have hp1_eq : planned1 = 1#u8 := by by_contra h1; exact hne (bne_iff_ne.mpr h1)
          have hne' : (planned1 != 1#u8) = false := Bool.eq_false_iff.mpr hne
          simp only [hne', Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj h)
          obtain ⟨_, hread⟩ := hRows.2.1 sx.rows ridx r0 back hmut row4
          have hrc : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back (some row4)) ridx = ok (some row4) := by
            rw [hread ridx]; simp
          rw [hrc] at hc; obtain rfl := Option.some.inj (ok_inj hc)
          have hst_from : ∀ (a b : conn.Conn Bf Rn) res_in b_in b_out,
              res_in ≠ 0#u8 →
              plan_row mem.coreconvertAsRefSelf_BufferSliceU8Inst
                mem.coreconvertAsMutSelf_BufferSliceU8Inst
                mem.coreconvertAsRefSelf_RunsSliceRunInst
                mem.coreconvertAsMutSelf_RunsSliceRunInst a sx.key b_in eff1 = ok (res_in, b, b_out) →
              b.incarnation.state = .SynSent → a.incarnation.state = .SynSent := by
            intro a b res_in b_in b_out hnonzero hpr hbs
            simp only [TcpEffect.plan_row_eq] at hpr
            obtain ⟨syn, _, hpr⟩ := bind_ok_inv hpr
            obtain ⟨sel, hsel_r, hpr⟩ := bind_ok_inv hpr
            have hsel_st : sel.incarnation.state = a.incarnation.state := by
              cases syn
              · simp only [Bool.false_eq_true, ↓reduceIte] at hsel_r; rw [← ok_inj hsel_r]
              · simp only [↓reduceIte] at hsel_r
                obtain ⟨_, _, seated, hseat, _, _, _, _, _, hseat_eq⟩ :=
                  TcpLayerTopTimersEmitRow.seat_syn_iss_spec _ _ _ _ a sx.key eff1
                rw [← ok_inj (hseat.symm.trans hsel_r), hseat_eq]
            obtain ⟨p, _, hpr⟩ := bind_ok_inv hpr
            cases p with
            | Nothing => obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hpr); exact absurd rfl hnonzero
            | Held =>
              obtain ⟨_, _, hpr⟩ := bind_ok_inv hpr
              obtain ⟨rfl, _, _⟩ := Prod.mk.inj (ok_inj hpr); exact absurd rfl hnonzero
            | Segment pl =>
              dsimp only at hpr
              have hf : ∀ (r_out : conn.Conn Bf Rn),
                  r_out.incarnation.state = a.incarnation.state →
                  (do
                    let i_now ← if eff1 > r_out.now then ok eff1 else ok r_out.now
                    let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst { r_out with now := i_now } pl
                    match o with
                    | none => ok (0#u8, { r_out with now := i_now }, b_in)
                    | some out => ok (1#u8, { r_out with now := i_now }, out)) = ok (res_in, b, b_out) →
                  a.incarnation.state = .SynSent := by
                intro r_out hre hrun
                obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
                obtain ⟨o, _, hrun⟩ := bind_ok_inv hrun
                cases o <;>
                  (obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hrun); rw [← hre]; exact hbs)
              have hcb : ∀ (r_in : conn.Conn Bf Rn),
                  r_in.incarnation.state = a.incarnation.state →
                  (if pl.seq < r_in.incarnation.send.max then do
                    let i2 ← lift (arrive.SYN ||| arrive.FIN)
                    let i3 ← lift (pl.flags &&& i2)
                    if (pl.text > 0#u64) || (i3 != 0#u8) then do
                      let (b2, row2) ← arrive.Conn.retransmission_allowed mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r_in pl.flags eff1
                      if b2 then do
                        let i4 ← if eff1 > row2.now then ok eff1 else ok row2.now
                        let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with now := i4 } pl
                        match o with
                        | none => ok (0#u8, { row2 with now := i4 }, b_in)
                        | some b3 => ok (1#u8, { row2 with now := i4 }, b3)
                      else do
                        let b3 ← seq.reached row2.incarnation.timers.persist eff1
                        let t ← if b3 then conn.Timers.settle { row2.incarnation.timers with persist := seq.FAR } else ok row2.incarnation.timers
                        let o ← output.Conn.plan_ack mem.coreconvertAsRefSelf_BufferSliceU8Inst
                          mem.coreconvertAsMutSelf_BufferSliceU8Inst
                          mem.coreconvertAsRefSelf_RunsSliceRunInst
                          mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with incarnation := { row2.incarnation with timers := t } }
                        match o with
                        | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, owes := false }, b_in)
                        | some ack => do
                          let i4 ← if eff1 > row2.now then ok eff1 else ok row2.now
                          let o1 ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                            mem.coreconvertAsMutSelf_BufferSliceU8Inst
                            mem.coreconvertAsRefSelf_RunsSliceRunInst
                            mem.coreconvertAsMutSelf_RunsSliceRunInst { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 } ack
                          match o1 with
                          | none => ok (0#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b_in)
                          | some b4 => ok (1#u8, { row2 with incarnation := { row2.incarnation with timers := t }, now := i4 }, b4)
                    else do
                      let i4 ← if eff1 > r_in.now then ok eff1 else ok r_in.now
                      let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst { r_in with now := i4 } pl
                      match o with
                      | none => ok (0#u8, { r_in with now := i4 }, b_in)
                      | some b3 => ok (1#u8, { r_in with now := i4 }, b3)
                  else do
                    let i4 ← if eff1 > r_in.now then ok eff1 else ok r_in.now
                    let o ← output.Conn.build mem.coreconvertAsRefSelf_BufferSliceU8Inst
                      mem.coreconvertAsMutSelf_BufferSliceU8Inst
                      mem.coreconvertAsRefSelf_RunsSliceRunInst
                      mem.coreconvertAsMutSelf_RunsSliceRunInst { r_in with now := i4 } pl
                    match o with
                    | none => ok (0#u8, { r_in with now := i4 }, b_in)
                    | some b3 => ok (1#u8, { r_in with now := i4 }, b3)) = ok (res_in, b, b_out) →
                  a.incarnation.state = .SynSent := by
                intro r_in hri hcb
                split at hcb
                · simp only [lift, bind_ok] at hcb
                  split at hcb
                  · obtain ⟨⟨al, r2⟩, hcr, hcb⟩ := bind_ok_inv hcb; simp only [uncurry_apply_pair] at hcb
                    obtain ⟨_, _, hcr', hdn, hda⟩ :=
                      TcpLayerRetransAllowed.retransmission_allowed_spec mem.coreconvertAsRefSelf_BufferSliceU8Inst
                        mem.coreconvertAsMutSelf_BufferSliceU8Inst
                        mem.coreconvertAsRefSelf_RunsSliceRunInst
                        mem.coreconvertAsMutSelf_RunsSliceRunInst r_in pl.flags eff1
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj (hcr.symm.trans hcr'))
                    cases al with
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hcb
                      obtain ⟨_, _, hcb⟩ := bind_ok_inv hcb
                      obtain ⟨_, _, hcb⟩ := bind_ok_inv hcb
                      obtain ⟨ack, _, hcb⟩ := bind_ok_inv hcb
                      have hr2_st : r2.incarnation.state = a.incarnation.state := by
                        rw [(hdn rfl).2]; exact hri
                      cases ack with
                      | none => obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hcb); rw [← hr2_st]; exact hbs
                      | some apl =>
                        obtain ⟨_, _, hcb⟩ := bind_ok_inv hcb
                        obtain ⟨o, _, hcb⟩ := bind_ok_inv hcb
                        cases o <;>
                          (obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hcb); rw [← hr2_st]; exact hbs)
                    | true =>
                      simp only [↓reduceIte] at hcb
                      rw [(hda rfl).1] at hcb
                      exact hf r_in hri hcb
                  · exact hf r_in hri hcb
                · exact hf r_in hri hcb
              by_cases hpt : pl.text > 0#u64
              · rw [if_true' hpt] at hpr
                obtain ⟨_, _, hpr⟩ := bind_ok_inv hpr
                obtain ⟨_, _, hpr⟩ := bind_ok_inv hpr
                split at hpr
                · obtain ⟨⟨b1, row2⟩, hrst, hpr⟩ := bind_ok_inv hpr; simp only [uncurry_apply_pair] at hpr
                  have hr2_st : row2.incarnation.state = a.incarnation.state := by
                    obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape _ _ _ _ hrst
                    exact hsel_st
                  cases b1 with
                  | true =>
                    simp only [↓reduceIte] at hpr
                    obtain ⟨_, rfl, _⟩ := Prod.mk.inj (ok_inj hpr); rw [← hr2_st]; exact hbs
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hpr
                    exact hcb row2 hr2_st hpr
                · exact hcb sel hsel_st hpr
              · rw [if_false' hpt] at hpr
                exact hcb sel hsel_st hpr
          split at hpl2
          · obtain ⟨⟨planned2, row5, b5⟩, hpl2_r, heq2⟩ := bind_ok_inv hpl2
            obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj heq2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq] at hcs
            rw [← hb4_eq]
            exact plan_row_syn_no_syn_ack _ _ _ _ row3 row5 sx.key b3 b5 eff1 planned2 hp1_eq
              (hst_from row3 row5 _ _ _ (by rw [hp1_eq]; decide) hpl2_r hcs) hpl2_r
          · obtain ⟨hb4_eq, hp_eq⟩ := Prod.mk.inj (ok_inj hpl2)
            obtain ⟨hr4_eq, hpl1_eq⟩ := Prod.mk.inj hp_eq
            rw [← hpl1_eq] at hp1_eq
            rw [← hr4_eq] at hcs
            rw [← hb4_eq]
            exact plan_row_syn_no_syn_ack _ _ _ _ { r0 with reset := r } row3 sx.key sx.built b3 eff1 planned hp1_eq
              (hst_from { r0 with reset := r } row3 _ _ _ (by rw [hp1_eq]; decide) hpl1 hcs) hpl1
    · cases (Prod.mk.inj (ok_inj h)).1
  have hoffer : ∀ (sx s1 : Tcp M Bf Rn Rw Ow) (ridx len : Usize) (eff0 : U64),
      Tcp.offer mem sx ridx eff0 = ok (some len, s1) →
      s1.prepared = Prepared.Row ridx →
      ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro sx s1 ridx len eff0 ho hp1 c hc hcs
    simp only [TcpEffect.Tcp.offer_eq] at ho
    simp only [TcpLayerTier1.offer_time_wait_read, bind_ok, TcpLayerTier1.offer_wake_active_read] at ho
    obtain ⟨o0, back0, _, hmut0⟩ := hRows.1 sx.rows ridx
    rw [hmut0, bind_ok] at ho; simp only [uncurry_apply_pair] at ho
    cases o0 with
    | none => cases (Prod.mk.inj (ok_inj ho)).1
    | some r0 =>
      by_cases hwf : TcpLayerTier1.offerWakeActive r0 = true
      · simp only [hwf, ↓reduceIte] at ho
        obtain ⟨eff, _, ho⟩ := bind_ok_inv ho
        by_cases hle : r0.timers.wake <= eff
        · simp only [hle, ↓reduceIte] at ho
          simp only [TcpEffect.Tcp.offer_after_tick_eq] at ho
          obtain ⟨o1, back1, _, hmut1⟩ := hRows.1 (back0 (some r0)) ridx
          rw [hmut1, bind_ok] at ho; simp only [uncurry_apply_pair] at ho
          cases o1 with
          | none => cases (Prod.mk.inj (ok_inj ho)).1
          | some _ =>
            obtain ⟨⟨⟨_, _⟩, r1⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨⟨written, rep⟩, _, ho⟩ := bind_ok_inv ho; simp only [uncurry_apply_pair] at ho
            obtain ⟨adv, _, ho⟩ := bind_ok_inv ho
            obtain ⟨o2, back2, _, hmut2⟩ := hRows.1 written ridx
            rw [hmut2, bind_ok] at ho; simp only [uncurry_apply_pair] at ho
            cases o2 with
            | none => cases (Prod.mk.inj (ok_inj ho)).1
            | some r2 =>
              exact htail ridx
                { sx with rows := written, reports_owed := rep, advice_owed := adv, clock := eff }
                s1 r2 back2 len eff0 hmut2 ho hp1 c hc hcs
        · simp only [hle, Bool.false_eq_true, ↓reduceIte] at ho
          exact htail ridx sx s1 r0 back0 len eff0 hmut0 ho hp1 c hc hcs
      · simp only [hwf, Bool.false_eq_true, ↓reduceIte] at ho
        exact htail ridx sx s1 r0 back0 len eff0 hmut0 ho hp1 c hc hcs
  have hcold : ∀ (fuel : Nat) (sx s1 : Tcp M Bf Rn Rw Ow) (eff : U64) (count r0 seen ridx len : Usize),
      count.val - seen.val ≤ fuel →
      Tcp.choose_rows_cold_loop mem sx eff count r0 seen = ok (some (ridx, len), s1) →
      ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro fuel
    induction fuel with
    | zero =>
      intro sx s1 eff count r0 seen ridx len _ hloop
      rw [TcpEffect.Tcp.choose_rows_cold_loop_eq] at hloop
      have hge : ¬ (seen < count) := fun h => by have : seen.val < count.val := h; omega
      simp only [hge, ↓reduceIte] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
    | succ fuel ih =>
      intro sx s1 eff count r0 seen ridx len hfuel hloop c hc hcs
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
          · exact ih s2 s1 eff count 0#usize seen1 ridx len (by omega) hloop c hc hcs
          · exact ih s2 s1 eff count at1 seen1 ridx len (by omega) hloop c hc hcs
        | some len0 =>
          cases hp2 : s2.prepared with
          | Nothing | Reset => simp only [hp2] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
          | Row j =>
            simp only [hp2] at hloop
            obtain ⟨hpeq, rfl⟩ := Prod.mk.inj (ok_inj hloop)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hpeq)
            obtain ⟨_, _, hs2⟩ := TcpLayerTopTimersProgress.offer_some_facts mem hRows sx s2 r0 eff len0 hoff
            rcases hs2 with hr | ⟨hrow_eq, _⟩
            · rw [hp2] at hr; cases hr
            · rw [hp2] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
              exact hoffer sx s2 j len0 eff hoff hp2 c hc hcs
      · have hge : ¬ (seen < count) := hlt
        simp only [hge, ↓reduceIte] at hloop; cases (Prod.mk.inj (ok_inj hloop)).1
  have hloop0 : ∀ (fuel : Nat) (sx s1 : Tcp M Bf Rn Rw Ow) (count start r0 len : Usize),
      start.val < count.val → r0.val < count.val →
      TcpEffect.Tcp.chooseLenRem count start r0 ≤ fuel →
      Tcp.choose_len_loop0 mem (TcpLayerStepClock.clockAt now) sx count start r0 = ok (some len, s1) →
      s1.prepared = Prepared.Row at_ →
      ∀ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows at_ = ok (some c) →
      c.incarnation.state = .SynSent →
      ¬ ((s1.built.plan.flags &&& arrive.ACK) ≠ 0#u8 ∧ (s1.built.plan.flags &&& arrive.SYN) ≠ 0#u8) := by
    intro fuel
    induction fuel with
    | zero =>
      intro sx s1 count start r0 len hs ha hfuel _ _ _ _ _
      have := TcpEffect.Tcp.chooseLenRem_pos hs ha
      omega
    | succ fuel ih =>
      intro sx s1 count start r0 len hs ha hfuel hloop hp1 c hc hcs
      rw [TcpEffect.Tcp.choose_len_loop0_eq] at hloop
      obtain ⟨⟨o0, s2⟩, hoff, hloop⟩ := bind_ok_inv hloop; simp only [uncurry_apply_pair] at hloop
      cases o0 with
      | some len0 =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hloop)
        obtain ⟨_, _, hs2⟩ := TcpLayerTopTimersProgress.offer_some_facts mem hRows sx s2 r0 (TcpLayerStepClock.clockAt now) len0 hoff
        rcases hs2 with hr | ⟨hrow_eq, _⟩
        · rw [hp1] at hr; cases hr
        · rw [hp1] at hrow_eq; obtain rfl := Prepared.Row.inj hrow_eq
          exact hoffer sx s2 at_ len0 (TcpLayerStepClock.clockAt now) hoff hp1 c hc hcs
      | none =>
        obtain ⟨at1, hat1, hloop⟩ := bind_ok_inv hloop
        obtain ⟨at2, hat2, hloop⟩ := bind_ok_inv hloop
        have hat1v : at1.val = r0.val + 1 := by
          have := TcpLayerScoreboard.add_ok r0 1#usize at1 hat1; simpa using this
        obtain ⟨hat2_lt, -, -, hrem, -⟩ := TcpEffect.Tcp.chooseLenStep_next hs ha hat1v hat2
        split at hloop
        · cases (Prod.mk.inj (ok_inj hloop)).1
        · rename_i hne
          exact ih s2 s1 count start at2 len hs hat2_lt (by have := hrem hne; omega) hloop hp1 c hc hcs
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
          · obtain ⟨_, _, hb⟩ := bind_ok_inv hb; exact (Prod.mk.inj (ok_inj hb)).1.symm
          · exact (Prod.mk.inj (ok_inj hb)).1.symm
        obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
        have hs'_built : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).built = self1.built := hb_eq
        have hs'_rows : ({ self1 with built := b } : Tcp M Bf Rn Rw Ow).rows = self1.rows := rfl
        simp only [hsp] at hsel
        obtain rfl := Prepared.Row.inj hsel.symm
        rw [hs'_built]
        rw [hs'_rows] at hrow
        simp only [TcpEffect.Tcp.choose_len_eq] at hcl
        rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
        by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
        · simp only [hcond, ↓reduceIte] at hcl
          obtain ⟨⟨eff, _⟩, _, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
          obtain ⟨s2, _, hcl⟩ := bind_ok_inv hcl
          by_cases howed : s2.owed_len > 0#usize
          · simp only [howed, ite_true] at hcl
            obtain ⟨i, -, hcl⟩ := bind_ok_inv hcl
            by_cases hdef : (i != 0#u8) = true
            · simp only [hdef, ↓reduceIte] at hcl
              obtain ⟨⟨oc, s3⟩, hcold_c, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
              cases oc with
              | none =>
                obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                split at hcl
                · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                  obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
                · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
              | some p =>
                rcases p with ⟨ridx, len'⟩
                obtain ⟨hopt, rfl⟩ := Prod.mk.inj (ok_inj hcl)
                have hlen_eq : len' = len := Option.some.inj hopt
                obtain rfl := Prepared.Row.inj hsp.symm
                simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hcold_c
                obtain ⟨count, _, hcold_c⟩ := bind_ok_inv hcold_c
                obtain ⟨at0, _, hcold_c⟩ := bind_ok_inv hcold_c
                exact hcold count.val s2 s3 eff count at0 0#usize at_ len' (Nat.sub_le _ _) hcold_c row hrow hss
            · have hdef' : (i != 0#u8) = false := Bool.eq_false_iff.mpr hdef
              simp only [hdef', Bool.false_eq_true, ↓reduceIte] at hcl
              obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
              obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
              split at hcl
              · obtain ⟨_, -, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
              · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl); cases hsp
          · simp only [howed, ite_false] at hcl
            obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
            split at hcl
            · rename_i hpos
              obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
              have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
              exact hloop0 count.val s2 self1 count at0 at0 len hslt hslt
                (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl hsp row hrow hss
            · cases (Prod.mk.inj (ok_inj hcl)).1
        · have hcond' : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := Bool.eq_false_iff.mpr hcond
          simp only [hcond', Bool.false_eq_true, ↓reduceIte] at hcl
          obtain ⟨count, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · rename_i hpos
            obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
            have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
            rw [TcpLayerTopTimersProgress.choose_len_loop1_eq_loop0 _ _ _ _ _ _ hslt hslt] at hcl
            exact hloop0 count.val s self1 count at0 at0 len hslt hslt
              (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl hsp row hrow hss
          · cases (Prod.mk.inj (ok_inj hcl)).1

end Section4B_UnsentRel

end TcpLayerTopTimersRowUnsent
