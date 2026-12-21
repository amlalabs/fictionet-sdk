import RfcFormTcpHeldReadings
import FictionetLayerTcp
import RfcFormTcpReading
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
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Lemmas.Frame.Host
import TcpLayer.Effect.Conn.TxTsval
import TcpLayer.Lemmas.RetransAllowed
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanFinSpan
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedSpec
import TcpLayer.Lemmas.Segment.Out.BeginEstablishedTotal
import TcpLayer.Lemmas.Segment.Out.NativeBounds
import TcpLayer.Lemmas.Timers.AuxRfc.EndpointTraceUntimedAndNoPendingSnocAux
import TcpLayer.Lemmas.Timers.AuxRfc.ValidTraceUntimedSnocCwndReduced
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Emit.Sent.ResentSpec
import TcpLayer.Lemmas.Timers.Emit.Sent.SentColdTimerEnd
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Tick.Row.RefreshColdMaskSpec
import TcpLayer.Effect.Output.SegmentOrNothing
import TcpLayer.Effect.Output.PlanSyn
import TcpLayer.Effect.Output.Plan
import TcpLayer.Effect.Output.RestartAfterIdle
import TcpLayer.Effect.Output.Write
import TcpLayer.Effect.Output.NeedsFullHeader
import TcpLayer.Effect.Output.BeginSyn
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Output.PlanAck
import TcpLayer.Effect.Seq.Wire
import TcpLayer.Effect.Tcp.PlanRow
import TcpLayer.Lemmas.Cookie.Tag

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopTimersEmitRow (PreparedPlanRuns)
open TcpLayerTopFrame
open TcpLayerTopFrameHost TcpLayerTopFrameHostRows
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersBurst (rowAtClock_result_same write_chosen_row_spec)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section PrepareRowOrigin

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- Any segment produced by `plan_row` with `flags = 1#u8` satisfies `FinOk` and
`PlanTextSpan` on the resulting row `after`, given `SND.UNA ≤ SND.NXT` and `finAt` on `after`. -/
theorem plan_row_fin_span {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) (key : Array U8 32#usize)
    (built built' : output.Built) (now : U64) (flags : U8)
    (hrun : plan_row bR bM eR eM row key built now = ok (flags, after, built'))
    (h1 : flags = 1#u8)
    (huna_nxt : after.incarnation.send.una.val ≤ after.incarnation.send.next.val)
    (hfinAt : ∀ at' : U64, after.incarnation.send.fin = conn.Fin.Sent at' →
      after.incarnation.send.una.val ≤ at'.val →
      after.incarnation.send.una.val + after.send_buffer.len.val ≤ at'.val) :
    TcpLayerSegmentFin.FinOk after built'.plan ∧
      TcpLayerSegmentFin.PlanTextSpan after built'.plan ∧
      ¬ (after.incarnation.state = .SynSent ∧
          ((built'.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((built'.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
  have hne : flags ≠ 0#u8 := by rw [h1]; decide
  have hnot_pa : PLAN_AGAIN ≠ flags := by rw [h1]; rewrite [PLAN_AGAIN_eq]; decide
  have hnot_synack_of_ack : ∀ {cur : conn.Conn B E} {ack : output.Plan},
      output.Conn.plan_ack bR bM eR eM cur = ok (some ack) →
      ack.text = 0#u64 ∧ ack.flags = arrive.ACK := by
    intro cur ack hAck
    obtain rfl := TcpEffect.plan_ack_some _ _ _ _ hAck
    exact ⟨rfl, rfl⟩
  have finishBuild (cur : conn.Conn B E) (clk : U64) (chosen : output.Plan)
      (hfin : TcpLayerSegmentFin.FinOk cur chosen)
      (hspan : TcpLayerSegmentFin.PlanTextSpan cur chosen)
      (hnsa : cur.incarnation.state = .SynSent →
        ¬ (((chosen.flags &&& arrive.ACK) != 0#u8) = true ∧
            (((chosen.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true))
      (hbr : (do
        let output ← output.Conn.build bR bM eR eM { cur with now := clk } chosen
        match output with
        | none => ok (0#u8, { cur with now := clk }, built)
        | some out => ok (1#u8, { cur with now := clk }, out)) = ok (flags, after, built')) :
      TcpLayerSegmentFin.FinOk after built'.plan ∧
        TcpLayerSegmentFin.PlanTextSpan after built'.plan ∧
        ¬ (after.incarnation.state = .SynSent ∧
            ((built'.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
            (((built'.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
    obtain ⟨output, hb, hfin_out⟩ := bind_ok_inv hbr
    cases output with
    | none =>
      exact absurd (Prod.mk.inj (ok_inj hfin_out)).1.symm hne
    | some out =>
      obtain ⟨_, hp_ab⟩ := Prod.mk.inj (ok_inj hfin_out)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_ab
      have hpl := TcpLayerSegmentOut.build_facts bR bM eR eM { cur with now := clk } chosen out hb
      rw [hpl]
      exact ⟨hfin, hspan, fun ⟨hss, ha, hs⟩ => hnsa hss ⟨ha, hs⟩⟩
  have finishSelected (selected cur : conn.Conn B E) (clk : U64) (pl : output.Plan)
      (hp : output.Conn.plan bR bM eR eM selected = ok (.Segment pl))
      (hst : cur.incarnation.state = selected.incarnation.state)
      (hsend : cur.incarnation.send = selected.incarnation.send)
      (hbuf : cur.send_buffer = selected.send_buffer)
      (hbr : (do
        let output ← output.Conn.build bR bM eR eM { cur with now := clk } pl
        match output with
        | none => ok (0#u8, { cur with now := clk }, built)
        | some out => ok (1#u8, { cur with now := clk }, out)) = ok (flags, after, built')) :
      TcpLayerSegmentFin.FinOk after built'.plan ∧
        TcpLayerSegmentFin.PlanTextSpan after built'.plan ∧
        ¬ (after.incarnation.state = .SynSent ∧
            ((built'.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
            (((built'.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
    obtain ⟨output, hb, hfin_out⟩ := bind_ok_inv hbr
    cases output with
    | none =>
      exact absurd (Prod.mk.inj (ok_inj hfin_out)).1.symm hne
    | some out =>
      obtain ⟨_, hp_ab⟩ := Prod.mk.inj (ok_inj hfin_out)
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_ab
      have hpl := TcpLayerSegmentOut.build_facts bR bM eR eM { cur with now := clk } pl out hb
      have huna_s : selected.incarnation.send.una.val ≤ selected.incarnation.send.next.val := by
        change ({ cur with now := clk } : conn.Conn B E).incarnation.send.una.val ≤
          ({ cur with now := clk } : conn.Conn B E).incarnation.send.next.val at huna_nxt
        simpa [hsend] using huna_nxt
      have hfin_s : ∀ at' : U64, selected.incarnation.send.fin = conn.Fin.Sent at' →
          selected.incarnation.send.una.val ≤ at'.val →
          selected.incarnation.send.una.val + selected.send_buffer.len.val ≤ at'.val := by
        intro at' hf hu
        have hf' : ({ cur with now := clk } : conn.Conn B E).incarnation.send.fin = conn.Fin.Sent at' := by
          simpa [hsend] using hf
        have hu' : ({ cur with now := clk } : conn.Conn B E).incarnation.send.una.val ≤ at'.val := by
          simpa [hsend] using hu
        simpa [hsend, hbuf] using hfinAt at' hf' hu'
      obtain ⟨hf0, hs0⟩ := TcpLayerSegmentFin.plan_fin_span bR bM eR eM selected pl huna_s hfin_s hp
      have hnsa : ¬ (({ cur with now := clk } : conn.Conn B E).incarnation.state = .SynSent ∧
          ((pl.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((pl.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) := by
        rintro ⟨hss, ha, hs⟩
        have hss' : selected.incarnation.state = .SynSent := hst.symm.trans hss
        rw [TcpEffect.plan_of_synSent _ _ _ _ hss'] at hp
        obtain ⟨o_syn, hps, hson⟩ := bind_ok_inv hp
        rw [TcpEffect.segment_or_nothing_eq] at hson
        cases o_syn with
        | none => cases ok_inj hson
        | some p0 =>
          obtain rfl := output.Planned.Segment.inj (ok_inj hson)
          cases (TcpEffect.plan_syn_effect _ _ _ _ _ _ _).mp hps with
          | syn _ =>
            have : ((arrive.SYN &&& arrive.ACK) != 0#u8) = false := by
              rewrite [arrive.SYN_eq, arrive.ACK_eq]; decide
            exact absurd ha (by rw [this]; decide)
          | ack _ hps =>
            have ⟨_, hfl⟩ := hnot_synack_of_ack hps
            rw [hfl] at hs
            exact absurd hs (by rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide)
      rw [hpl]
      exact ⟨fun hb0 => by simpa [hsend, hbuf] using hf0 hb0,
        fun hp0 => by simpa [hsend, hbuf] using hs0 hp0, hnsa⟩
  simp only [TcpEffect.plan_row_eq] at hrun
  obtain ⟨_, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨selected, _, hrun⟩ := bind_ok_inv hrun
  obtain ⟨plan, planned, hrun⟩ := bind_ok_inv hrun
  cases plan with
  | Nothing =>
    exact absurd (Prod.mk.inj (ok_inj hrun)).1.symm hne
  | Held =>
    obtain ⟨_, _, finished⟩ := bind_ok_inv hrun
    exact absurd (Prod.mk.inj (ok_inj finished)).1.symm hne
  | Segment pl =>
    dsimp only at hrun
    by_cases hasText : pl.text > 0#u64
    case' neg =>
      rw [ite_eq_right hasText] at hrun
      let restarted := selected
      have unchanged : restarted = selected := rfl
      rw [← unchanged] at hrun
      have hrest_st : restarted.incarnation.state = selected.incarnation.state := rfl
      have hrest_send : restarted.incarnation.send = selected.incarnation.send := rfl
      have hrest_buf : restarted.send_buffer = selected.send_buffer := rfl
    case' pos =>
      rw [ite_eq_left hasText] at hrun
      obtain ⟨idle, _, hrun⟩ := bind_ok_inv hrun
      obtain ⟨rto, _, hrun⟩ := bind_ok_inv hrun
      by_cases idleDue : idle > rto
      case' neg =>
        rw [ite_eq_right idleDue] at hrun
        let restarted := selected
        have unchanged : restarted = selected := rfl
        rw [← unchanged] at hrun
        have hrest_st : restarted.incarnation.state = selected.incarnation.state := rfl
        have hrest_send : restarted.incarnation.send = selected.incarnation.send := rfl
        have hrest_buf : restarted.send_buffer = selected.send_buffer := rfl
      case' pos =>
        rw [ite_eq_left idleDue] at hrun
        obtain ⟨⟨again, restarted⟩, restartRun, hrun⟩ := bind_ok_inv hrun
        simp only [uncurry_apply_pair] at hrun
        have hrest_eqs : restarted.incarnation.state = selected.incarnation.state ∧
            restarted.incarnation.send = selected.incarnation.send ∧
            restarted.send_buffer = selected.send_buffer := by
          obtain ⟨_, _, _, rfl⟩ := TcpEffect.restart_after_idle_shape bR bM eR eM restartRun
          exact ⟨rfl, rfl, rfl⟩
        obtain ⟨hrest_st, hrest_send, hrest_buf⟩ := hrest_eqs
        by_cases retry : again = true
        case' neg =>
          rw [ite_eq_right retry] at hrun
        case' pos =>
          rw [ite_eq_left retry] at hrun
          exact absurd (Prod.mk.inj (ok_inj hrun)).1 hnot_pa
    all_goals
      split at hrun
      · simp only [lift, bind_ok] at hrun
        split at hrun
        · obtain ⟨⟨allow, checked⟩, checkedRun, hrun⟩ := bind_ok_inv hrun
          simp only [uncurry_apply_pair] at hrun
          obtain ⟨actualAllow, actual, actualRun, _, allowed⟩ :=
            TcpLayerRetransAllowed.retransmission_allowed_spec bR bM eR eM restarted pl.flags now
          obtain ⟨sameAllow, sameRow⟩ := Prod.mk.inj (ok_inj (actualRun.symm.trans checkedRun))
          subst actualAllow; subst sameRow
          cases allow with
          | true =>
            simp only [↓reduceIte] at hrun
            obtain ⟨clk, _, finished⟩ := bind_ok_inv hrun
            have hshape := (allowed rfl).1
            exact finishSelected selected actual clk pl planned
              ((congrArg (fun x => x.incarnation.state) hshape).trans hrest_st)
              ((congrArg (fun x => x.incarnation.send) hshape).trans hrest_send)
              ((congrArg conn.Conn.send_buffer hshape).trans hrest_buf) finished
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨_, _, finished⟩ := bind_ok_inv hrun
            obtain ⟨timers, _, finished⟩ := bind_ok_inv finished
            obtain ⟨ack, hAck, finished⟩ := bind_ok_inv finished
            cases ack with
            | none =>
              exact absurd (Prod.mk.inj (ok_inj finished)).1.symm hne
            | some ack =>
              obtain ⟨clk, _, finished⟩ := bind_ok_inv finished
              let act_t : conn.Conn B E := { actual with incarnation := { actual.incarnation with timers := timers } }
              have hfin_ack := TcpLayerSegmentFin.plan_ack_fin bR bM eR eM act_t ack hAck
              obtain ⟨htxt0, hfl_ack⟩ := hnot_synack_of_ack hAck
              exact finishBuild act_t clk ack hfin_ack (no_text_span _ ack htxt0)
                (fun _ ⟨_, hs⟩ => by
                  rw [hfl_ack] at hs
                  exact absurd hs (by rewrite [arrive.ACK_eq, arrive.SYN_eq, arrive.FIN_eq]; decide)) finished
        · obtain ⟨clk, _, finished⟩ := bind_ok_inv hrun
          exact finishSelected selected restarted clk pl planned hrest_st hrest_send hrest_buf finished
      · obtain ⟨clk, _, finished⟩ := bind_ok_inv hrun
        exact finishSelected selected restarted clk pl planned hrest_st hrest_send hrest_buf finished

end PrepareRowOrigin

section WriteSentEmitTotal

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

/-- `output.Conn.write` is unconditionally total on a prepared row whose buffer satisfies
`RingWf` and whose plan satisfies `PlanTextSpan`. -/
theorem write_total_of_ready {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lwB : PoolProofs.Lawful bR bM)
    (c : conn.Conn B E) (b : output.Built) (len : Usize) (out : Slice U8)
    (ready : PreparedRowReady bR bM eR eM c b len)
    (hwf : RingWf lwB c.send_buffer)
    (hspan : TcpLayerSegmentFin.PlanTextSpan c b.plan)
    (hout : out.length = len.val) :
    ∃ out', output.Conn.write bR bM eR eM c b out = ok (true, out') ∧
      out'.length = len.val := by
  obtain ⟨_, htot_le, hmax_le, hhdr_fast, hhdr_full⟩ :=
    build_header_and_len bR bM eR eM c b.plan b ready.cold_tx_sound ready.tx_ok ready.built_ok
  set text : Usize := UScalar.cast .Usize b.plan.text
  have htot65 : b.header.val + text.val ≤ 65535 := le_trans htot_le hmax_le
  have husize_max : 65535 ≤ UScalar.max .Usize := by
    rw [UScalar.max_def]
    rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e]
  have htv : text.val = b.plan.text.val := by
    rw [UScalar.cast_val_eq]
    apply Nat.mod_eq_of_lt
    by_cases h0 : b.plan.text.val = 0
    · rw [h0]; positivity
    · have hp : 0 < b.plan.text.val := Nat.pos_of_ne_zero h0
      have h1 := (hspan hp).1
      have h2 := (hspan hp).2.1
      have h3 := c.send_buffer.len.hBounds
      omega
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (UScalar.add_spec (x := b.header) (y := text) (by omega))
  have hol : out.length = b.header.val + text.val := hout.trans ready.len_eq
  have hol_eq : Slice.len out = i1 := by
    apply UScalar.eq_of_val_eq
    simpa [Slice.len_val, hi1v] using hol
  have tail_of_finish : ∀ (s2 : Slice U8) (back : Slice U8 → Slice U8)
      (sum : fictionet_codec.checksum.Internet) (out' : Slice U8),
      (do
        let (out1, sum1) ←
          if text > 0#usize then do
            let i5 ← seq.sub0 b.plan.seq c.incarnation.send.una
            let (s4, index_mut_back1) ←
              core.slice.index.Slice.index_mut
                (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (back s2)
                { start := b.header }
            let (s5, s6) ← output.Conn.copy_text bR bM eR eM c sum (UScalar.cast .Usize i5) s4
            ok (index_mut_back1 s6, s5)
          else ok (back s2, sum)
        let (s4, index_mut_back1) ←
          core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeToUsizeSlice U8) out1
            { «end» := b.header }
        let s5 ← fictionet_proto_tcp.segment.seal s4 sum1
        ok (true, index_mut_back1 s5)) = ok (true, out') →
      TcpEffect.OutputWriteTail bR bM eR eM c b (back s2) sum out' := by
    intro s2 back sum out' hfin
    obtain ⟨⟨out1, sum1⟩, hmid, htail_rest⟩ := bind_ok_inv hfin
    obtain ⟨⟨hdrSeal, backSeal⟩, hsl, htail_rest⟩ := bind_ok_inv htail_rest
    simp only [uncurry_apply_pair] at htail_rest
    obtain ⟨hdrSealed, hseal, hok⟩ := bind_ok_inv htail_rest
    obtain ⟨_, hout'_eq⟩ := Prod.mk.inj (ok_inj hok)
    subst hout'_eq
    by_cases hgt : text > 0#usize
    · simp only [hgt, ↓reduceIte] at hmid
      obtain ⟨seqOff, hsub, hmid⟩ := bind_ok_inv hmid
      obtain ⟨⟨body, backBody⟩, hbd, hmid⟩ := bind_ok_inv hmid
      simp only [uncurry_apply_pair] at hmid
      obtain ⟨⟨sum1', body1⟩, hcopy, hmid⟩ := bind_ok_inv hmid
      simp only [uncurry_apply_pair] at hmid
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmid)
      exact .with_text hgt hsub hbd hcopy hsl hseal
    · simp only [hgt, ↓reduceIte] at hmid
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj hmid)
      have hzero : TcpEffect.writeText b = 0#usize := by
        apply UScalar.eq_of_val_eq
        change text.val = 0
        have : ¬ 0 < text.val := hgt
        omega
      exact .empty_text hzero hsl hseal
  have hnf_ex : ∃ nf, output.Conn.needs_full_header bR bM eR eM c b.plan = ok nf :=
    ⟨_, TcpEffect.needs_full_header_val bR bM eR eM c b.plan⟩
  obtain ⟨nf, hnf⟩ := hnf_ex
  cases nf with
  | true =>
    obtain ⟨outg, houtg, hhl⟩ := hhdr_full hnf
    obtain ⟨⟨s1, back⟩, hs1, _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    obtain ⟨⟨osum, s2⟩, hbeg_raw, hsp⟩ := ok_of_spec
      (TcpSegmentRfc.begin_spec c.incarnation.ends.network outg
        (Array.to_slice (Std.Array.empty U8)) s1 text)
    have hsl_eq : Slice.len s1 = b.header := UScalar.eq_of_val_eq (by simpa [Slice.len_val] using hs1l)
    cases osum with
    | none =>
      exfalso
      have hemp : (Array.to_slice (Std.Array.empty U8)).length = 0 := by simp [Std.Array.empty]
      have hneg := hsp.2
      rw [hemp, hsl_eq] at hneg
      exact hneg hhl
    | some sum =>
      have hemp_v : ((Array.to_slice (Std.Array.empty U8)).val) = [] := by simp [Std.Array.empty]
      simp only [hemp_v] at hsp
      obtain ⟨hhl', hs2v, hhs⟩ := hsp
      have hs2l : s2.length = b.header.val := by
        show s2.val.length = b.header.val
        rw [hs2v, TcpLayerSegmentOut.hdrR_length _ _ _ (by
          simp only [TcpSegmentRfc.HlOut, Slice.len_val] at hhl'
          simp only [List.length_nil]; omega)]
        exact hs1l
      have hhdr20 : 20 ≤ b.header.val := by
        simp only [TcpSegmentRfc.HlOut, Slice.len_val, hsl_eq] at hhl'
        omega
      rw [hs1l] at hhs
      obtain ⟨out', hfin, hout'_len⟩ :=
        finish_write_total bR bM eR eM lwB c b out s2 back text sum hwf hspan hol htv htot65
          hs2l hhdr20 hback hhs
      have hbeg : output.Conn.begin_syn bR bM eR eM c b s1 text = ok (some sum, s2) :=
        (TcpEffect.begin_syn_effect bR bM eR eM c b s1 text (some sum, s2)).mpr (.mk houtg hbeg_raw)
      have hhdr_run : TcpEffect.OutputWriteHeader bR bM eR eM c b out (some sum, back s2) :=
        .full hnf (by simpa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs1) hbeg
      have hwrite := (TcpEffect.output_write_effect bR bM eR eM c b out (true, out')).mpr
        (.written hi1 hol_eq hhdr_run (tail_of_finish s2 back sum out' hfin))
      exact ⟨out', hwrite, hout'_len.trans hout⟩
  | false =>
    have hhdr_v := hhdr_fast hnf
    have hack_ex : ∃ ack : U32, TcpEffect.OutputWriteAck c b.plan ack := by
      by_cases ha : (b.plan.flags &&& arrive.ACK != 0#u8) = true
      · have hwire : ∃ ack : U32, seq.wire c.incarnation.recv.next = ok ack := by
          exact ⟨_, TcpEffect.wire_eq _⟩
        obtain ⟨ack, hwire⟩ := hwire
        exact ⟨ack, .ack ha hwire⟩
      · exact ⟨0#u32, .no_ack (Bool.eq_false_iff.mpr ha)⟩
    obtain ⟨ack, hack_run⟩ := hack_ex
    have hwire_seq : ∃ sq : U32, seq.wire b.plan.seq = ok sq := by
      exact ⟨_, TcpEffect.wire_eq _⟩
    obtain ⟨sq, hsq⟩ := hwire_seq
    obtain ⟨⟨s1, back⟩, hs1, _, hs1l, hback⟩ := ok_of_spec
      (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := b.header } out
        (by show b.header.val ≤ out.length; omega))
    obtain ⟨pc, hpc, hbs⟩ := ready.tx_ok.1
    have hbs' : c.incarnation.tx_base_sum.val =
        pc.val + c.incarnation.ends.local_port.val + c.incarnation.ends.remote_port.val := hbs
    have hpc_b := pseudo_const_bound c.ends.network pc hpc
    have hport1 : c.incarnation.ends.local_port.val ≤ 65535 := by
      have := c.incarnation.ends.local_port.hBounds; simp [UScalarTy.numBits] at this; omega
    have hport2 : c.incarnation.ends.remote_port.val ≤ 65535 := by
      have := c.incarnation.ends.remote_port.hBounds; simp [UScalarTy.numBits] at this; omega
    cases hs_ag : c.incarnation.agreed.stamps with
    | Off =>
      have hhdr_ts : s1.length = if (none : Option (U32 × U32)).isSome then 32 else 20 := by
        rw [hs1l, hhdr_v, hs_ag]; rfl
      obtain ⟨sum, s2, hbeg, hs2l⟩ := TcpLayerSegmentOut.begin_established_total
        c.incarnation.tx_base_sum c.incarnation.tx_max_len c.incarnation.ends.local_port
        c.incarnation.ends.remote_port sq ack b.plan.flags b.window none s1 text
        (by omega) hmax_le hhdr_ts (by rw [hs1l]; exact htot_le)
      obtain ⟨_, _, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len c.ends.local_port c.ends.remote_port
        sq ack b.plan.flags b.window none s1 text sum s2 hpc hbs ready.tx_ok.2 hbeg
      rw [hs1l] at hhs
      obtain ⟨out', hfin, hout'_len⟩ :=
        finish_write_total bR bM eR eM lwB c b out s2 back text sum hwf hspan hol htv htot65
          (hs2l.trans hs1l) (by have := hhdr_v; rw [hs_ag] at this; dsimp only at this; omega) hback hhs
      have hhdr_run : TcpEffect.OutputWriteHeader bR bM eR eM c b out (some sum, back s2) :=
        .established hnf hack_run (.off hs_ag) hsq
          (by simpa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs1) hbeg
      have hwrite := (TcpEffect.output_write_effect bR bM eR eM c b out (true, out')).mpr
        (.written hi1 hol_eq hhdr_run (tail_of_finish s2 back sum out' hfin))
      exact ⟨out', hwrite, hout'_len.trans hout⟩
    | On =>
      obtain ⟨tv, htv_ok, _⟩ := TcpLayerTopCloseSpec.tx_tsval_spec bR bM eR eM c
      have hhdr_ts : s1.length = if (some (tv, c.incarnation.ts_recent)).isSome then 32 else 20 := by
        rw [hs1l, hhdr_v, hs_ag]; rfl
      obtain ⟨sum, s2, hbeg, hs2l⟩ := TcpLayerSegmentOut.begin_established_total
        c.incarnation.tx_base_sum c.incarnation.tx_max_len c.incarnation.ends.local_port
        c.incarnation.ends.remote_port sq ack b.plan.flags b.window (some (tv, c.incarnation.ts_recent)) s1 text
        (by omega) hmax_le hhdr_ts (by rw [hs1l]; exact htot_le)
      obtain ⟨_, _, hhs⟩ := TcpLayerSegmentOut.begin_established_spec
        c.ends.network c.tx_base_sum pc c.tx_max_len c.ends.local_port c.ends.remote_port
        sq ack b.plan.flags b.window (some (tv, c.incarnation.ts_recent)) s1 text sum s2 hpc hbs ready.tx_ok.2 hbeg
      rw [hs1l] at hhs
      obtain ⟨out', hfin, hout'_len⟩ :=
        finish_write_total bR bM eR eM lwB c b out s2 back text sum hwf hspan hol htv htot65
          (hs2l.trans hs1l) (by have := hhdr_v; rw [hs_ag] at this; dsimp only at this; omega) hback hhs
      have hhdr_run : TcpEffect.OutputWriteHeader bR bM eR eM c b out (some sum, back s2) :=
        .established hnf hack_run (.on hs_ag htv_ok) hsq
          (by simpa [Slice.index_mut_SliceIndexRangeToUsizeSliceInst] using hs1) hbeg
      have hwrite := (TcpEffect.output_write_effect bR bM eR eM c b out (true, out')).mpr
        (.written hi1 hol_eq hhdr_run (tail_of_finish s2 back sum out' hfin))
      exact ⟨out', hwrite, hout'_len.trans hout⟩

theorem sent_cold_core {B E : Type}
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (r : conn.Conn B E) (pl : output.Plan) (pm ex now : U64)
    (hiss : r.incarnation.send.iss.val < U64.max)
    (hsound : ColdMaskSound r) :
    ∃ r' : conn.Conn B E,
      output.Conn.sent_cold bR bM eR eM r pl pm ex now = ok r' ∧
      SentCorePreserved r r' ∧
      r'.incarnation.congestion = r.incarnation.congestion ∧
      r'.flight = r.flight ∧ r'.send.max = r.send.max := by
  obtain ⟨counted, hcnt⟩ := TcpLayerTopTimersEmitSent.sent_cold_counted_ok bR bM eR eM r hiss
  obtain ⟨r', hr', hdef, _, _, _, _, _, _, hcong, _⟩ :=
    TcpLayerTopTimersEmitSent.sent_cold_spec bR bM eR eM r pl pm ex now hcnt hsound
  have htail : ∀ sc : conn.SendCold, ∀ out : conn.Conn B E,
      sc.urgent = r.incarnation.send_cold.urgent →
      sc.urgent_active = r.incarnation.send_cold.urgent_active →
      sc.active_ts_offer = r.incarnation.send_cold.active_ts_offer →
      sc.crossing = r.incarnation.send_cold.crossing →
      sc.sack_dups = r.incarnation.send_cold.sack_dups →
      TcpLayerTopTimersEmitSent.sentColdTail bR bM eR eM
        { r with incarnation := { r.incarnation with send_cold := sc } } pl pm ex now = ok out →
      (out.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) = (r.incarnation.cold_mask.val &&& conn.COLD_DEFERRED.val) →
      SentCorePreserved r out ∧ out.flight = r.flight ∧ out.send.max = r.send.max := by
    intro sc out hurg hurga hato hcro hsd ht _
    unfold TcpLayerTopTimersEmitSent.sentColdTail at ht
    obtain ⟨s1, hs1, ht⟩ := bind_ok_inv ht
    obtain ⟨hs1_p, hs1Flight, hs1Max⟩ : SentCorePreserved r s1 ∧
        s1.flight = r.flight ∧ s1.send.max = r.send.max := by
      let r_sc : conn.Conn B E := { r with incarnation := { r.incarnation with send_cold := sc } }
      have hbase : SentCorePreserved r r_sc :=
        { SentCorePreserved.refl r with
          send_cold_urgent_eq := hurg,
          send_cold_urgent_active_eq := hurga,
          send_cold_active_ts_offer_eq := hato,
          send_cold_crossing_eq := hcro,
          send_cold_sack_dups_eq := hsd }
      split at hs1
      · rw [TcpLayerTopTimersEmitSent.sent_zwp_spec] at hs1
        obtain rfl := ok_inj hs1
        split
        · exact ⟨hbase, rfl, rfl⟩
        · dsimp only
          split <;> exact ⟨hbase.trans (by sent_core_rfl), rfl, rfl⟩
      · obtain rfl := ok_inj hs1; exact ⟨hbase, rfl, rfl⟩
    obtain ⟨⟨e_ecn, _⟩, he_ecn, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    have he_eq : e_ecn = s1.incarnation.agreed.ecn := by
      cases hh : s1.incarnation.agreed.ecn <;> rw [hh] at he_ecn <;> exact (Prod.mk.inj (ok_inj he_ecn)).1.symm
    obtain ⟨s2, hs2, ht⟩ := bind_ok_inv ht
    obtain ⟨hs2_p, hs2Flight, hs2Max⟩ : SentCorePreserved r s2 ∧
        s2.flight = r.flight ∧ s2.send.max = r.send.max := by
      have hid := conn_agreed_ecn_id s1 e_ecn he_eq
      split at hs2
      · let s1_cwr : conn.Conn B E :=
          { s1 with incarnation := { s1.incarnation with
              agreed := { s1.incarnation.agreed with ecn := e_ecn },
              ecn := { s1.incarnation.ecn with cwr_owed := false } } }
        obtain ⟨mask, hmask, hcm_def⟩ := TcpLayerTopTimersTickRow.refresh_cold_mask_spec bR bM eR eM s1_cwr
        rw [hmask] at hs2; obtain rfl := ok_inj hs2
        have hp_cwr : SentCorePreserved s1 s1_cwr := by
          have heq_cwr : s1_cwr = { s1 with incarnation := { s1.incarnation with ecn := { s1.incarnation.ecn with cwr_owed := false } } } := by
            dsimp only [s1_cwr]
            have hag : { s1.incarnation.agreed with ecn := e_ecn } = s1.incarnation.agreed := by
              cases hh : s1.incarnation.agreed; rw [hh] at he_eq; simp only at he_eq; subst e_ecn; rfl
            rw [hag]
          rw [heq_cwr]; sent_core_rfl
        exact ⟨(hs1_p.trans hp_cwr).trans { SentCorePreserved.refl s1_cwr with
          deferred_bit_eq := hcm_def }, hs1Flight, hs1Max⟩
      · obtain rfl := ok_inj hs2
        rw [hid]
        exact ⟨hs1_p, hs1Flight, hs1Max⟩
    obtain ⟨⟨r_rec, _⟩, hr_rec, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair, lift, bind_ok] at ht
    have hr_eq : r_rec = s2.incarnation.congestion.recovery := by
      cases hh : s2.incarnation.congestion.recovery <;> rw [hh] at hr_rec <;> exact (Prod.mk.inj (ok_inj hr_rec)).1.symm
    obtain ⟨sc0, hsc0, ht⟩ := bind_ok_inv ht
    have hsc0_u : sc0.urgent = s2.incarnation.send_cold.urgent ∧
        sc0.urgent_active = s2.incarnation.send_cold.urgent_active ∧
        sc0.active_ts_offer = s2.incarnation.send_cold.active_ts_offer ∧
        sc0.crossing = s2.incarnation.send_cold.crossing ∧
        sc0.sack_dups = s2.incarnation.send_cold.sack_dups := by
      split at hsc0
      · obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0; obtain ⟨_, _, hsc0⟩ := bind_ok_inv hsc0
        obtain rfl := ok_inj hsc0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hsc0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨sc1, hsc1, ht⟩ := bind_ok_inv ht
    have hsc1_u : sc1.urgent = sc0.urgent ∧ sc1.urgent_active = sc0.urgent_active ∧
        sc1.active_ts_offer = sc0.active_ts_offer ∧ sc1.crossing = sc0.crossing ∧
        sc1.sack_dups = sc0.sack_dups := by
      split at hsc1
      · obtain ⟨_, rfl⟩ := TcpLayerTopTimersEmitSent.round_sent_ok hsc1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
      · obtain rfl := ok_inj hsc1; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨urgent0, active0, offer0, crossing0, dups0⟩ := hsc0_u
    obtain ⟨urgent1, active1, offer1, crossing1, dups1⟩ := hsc1_u
    obtain ⟨_, _, ht⟩ := bind_ok_inv ht
    obtain ⟨i4, _, ht⟩ := bind_ok_inv ht
    obtain ⟨⟨st_s, _⟩, hst_s, ht⟩ := bind_ok_inv ht; simp only [uncurry_apply_pair] at ht
    have hst_eq : st_s = s2.incarnation.agreed.stamps := by
      cases hh : s2.incarnation.agreed.stamps <;> rw [hh] at hst_s <;> exact (Prod.mk.inj (ok_inj hst_s)).1.symm
    have hid_s2 := conn_stamps_rec_id s2 st_s r_rec hst_eq hr_eq
    have finish (sc_f : conn.SendCold)
        (hu1 : sc_f.urgent = sc1.urgent)
        (hu2 : sc_f.urgent_active = sc1.urgent_active)
        (hu3 : sc_f.active_ts_offer = sc1.active_ts_offer)
        (hu4 : sc_f.crossing = sc1.crossing)
        (hu5 : sc_f.sack_dups = sc1.sack_dups) :
        SentCorePreserved r
          { s2 with incarnation := { s2.incarnation with
              agreed := { s2.incarnation.agreed with stamps := st_s },
              congestion := { s2.incarnation.congestion with recovery := r_rec },
              send_cold := sc_f } } ∧ s2.flight = r.flight ∧ s2.send.max = r.send.max := by
      let s2_sr : conn.Conn B E :=
        { s2 with incarnation := { s2.incarnation with
            agreed := { s2.incarnation.agreed with stamps := st_s },
            congestion := { s2.incarnation.congestion with recovery := r_rec } } }
      change SentCorePreserved r { s2_sr with incarnation := { s2_sr.incarnation with send_cold := sc_f } } ∧
        s2.flight = r.flight ∧ s2.send.max = r.send.max
      rw [show s2_sr = s2 from hid_s2]
      refine ⟨hs2_p.trans { SentCorePreserved.refl s2 with
        send_cold_urgent_eq := hu1.trans (urgent1.trans urgent0),
        send_cold_urgent_active_eq := hu2.trans (active1.trans active0),
        send_cold_active_ts_offer_eq := hu3.trans (offer1.trans offer0),
        send_cold_crossing_eq := hu4.trans (crossing1.trans crossing0),
        send_cold_sack_dups_eq := hu5.trans (dups1.trans dups0) }, hs2Flight, hs2Max⟩
    split at ht
    · split at ht
      · obtain rfl := ok_inj ht; exact finish _ rfl rfl rfl rfl rfl
      · obtain rfl := ok_inj ht; exact finish _ rfl rfl rfl rfl rfl
    · obtain rfl := ok_inj ht; exact finish _ rfl rfl rfl rfl rfl
  have preserved : SentCorePreserved r r' ∧ r'.flight = r.flight ∧ r'.send.max = r.send.max := by
    have hrun := hr'
    rw [TcpLayerTopTimersEmitSent.sent_cold_eq bR bM eR eM r pl pm ex now hcnt] at hrun
    dsimp only at hrun
    let sc_lim := TcpLayerTopTimersEmitSent.scLimited r pl pm counted
    let sc_cnt : conn.SendCold := { sc_lim with iw_sent := (TcpLayerTopTimersEmitSent.scIW r pl pm ex).iw_sent }
    split at hrun
    · split at hrun
      · obtain rfl := ok_inj hrun
        exact ⟨by sent_core_rfl, rfl, rfl⟩
      · exact htail sc_cnt r' rfl rfl rfl rfl rfl hrun hdef
    · exact htail sc_lim r' rfl rfl rfl rfl rfl hrun hdef

  obtain ⟨core, flight, lastSent⟩ := preserved
  exact ⟨r', hr', core, hcong, flight, lastSent⟩

end WriteSentEmitTotal

section HostBurstAndAssembly

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type}

/-- `ChangedPairs` when the updated row keeps `ends`, `bound`, `HasFourTuple`, and non-`Listen`
status (handling `after_fin_sent` transitions `.SynReceived`/`.Established` -> `.FinWait1` and
`.CloseWait` -> `.LastAck`). -/
theorem changedPairs_of_fourTuple
    {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {cs cs' : Nat → List (Inc Msg)}
    {l evs : List (CallsEv Msg)} {tq : Nat} {at_ : Usize}
    {row row' : conn.Conn Bf Rn} {init : List (Inc Msg)} {inc inc2 : Inc Msg}
    (H : SlotStep deviceMtu mem laws s s' cs cs' l evs tq at_ row row' init inc inc2)
    (hRows : RowsInv mem laws config key cookieKey deviceMtu s cs l)
    (hcore : SentCorePreserved row row')
    (hft : HasFourTuple row.state) :
    ChangedPairs mem s' at_ row' where
  unique_tcb := fun j r2 hj hs2 _ hf2 => by
    rw [show row'.ends = row.ends from hcore.ends_eq]
    exact hRows.unique_tcb at_ j row r2 hj H.slot (slot_other_before H hj hs2) hft hf2

/-- Fold `endpointTraceUntimed_and_noPending_snoc_aux` across a post-send `aux` list
starting from `tr₁ = tr ++ [.sent tx more]` (where `NotInRxOrLossReaction tr₁` holds
automatically because `(Entry.sent tx more).isReaction = false`). -/
def AuxTraceChainOk {Secret M : Type} (cfgOf : Secret → LocalConfig) (secret : Secret)
    (net : Network) (cfg : EndpointConfig) (a : Agreed) :
    List (Entry M) → Nat → List TimerAuxEntry → Prop
  | _, _, [] => True
  | tr, t, k :: ks =>
      ValidTraceUntimed cfgOf secret net 0 a (proj (tr ++ [k.toEntry t])) ∧
      TimerAuxCond net cfg a tr t k ∧
      (match k with
       | .congestion c => CongestionRecordOk (cfgOf secret) net a tr c
       | _ => True) ∧
      AuxTraceChainOk cfgOf secret net cfg a (tr ++ [k.toEntry t]) t ks

theorem endpointTrace_snoc_aux_list {Secret M : Type}
    (cfgOf : Secret → LocalConfig) (secret : Secret) (net : Network) (cfg : EndpointConfig)
    (a : Agreed) (reopened : Bool) (t : Nat)
    {offer : Nat → List (Option Bool)} {handed cookie : Bool} :
    ∀ (tr : List (Entry M)) (aux : List TimerAuxEntry),
      EndpointTraceUntimed cfgOf secret net 0 cfg a tr reopened offer handed cookie →
      NoPendingEndpointObligations cfg a tr reopened (cookie := cookie) →
      NotInRxOrLossReaction tr →
      (∀ y ∈ tr, y.time ≤ t) →
      AuxTraceChainOk cfgOf secret net cfg a tr t aux →
      EndpointTraceUntimed cfgOf secret net 0 cfg a
        (tr ++ aux.map (TimerAuxEntry.toEntry t)) reopened offer handed cookie ∧
      NoPendingEndpointObligations cfg a
        (tr ++ aux.map (TimerAuxEntry.toEntry t)) reopened (cookie := cookie)
  | tr, [], htr, hno, _, _, _ => by simpa using ⟨htr, hno⟩
  | tr, k :: ks, htr, hno, hbar, ht, ⟨hvu, hcond, hrec, hrest⟩ => by
    obtain ⟨htr1, hno1, hbar1⟩ := endpointTraceUntimed_and_noPending_snoc_aux
      cfgOf secret net 0 cfg a tr reopened t k htr hno ht (fun _ => hbar) hvu hcond hrec
    have ht1 : ∀ y ∈ tr ++ [k.toEntry t], y.time ≤ t := by
      intro y hy
      rcases List.mem_append.mp hy with hy0 | hy1
      · exact ht y hy0
      · obtain rfl := List.mem_singleton.mp hy1
        cases k <;> exact le_refl t
    have htail := endpointTrace_snoc_aux_list cfgOf secret net cfg a reopened t
      (tr ++ [k.toEntry t]) ks htr1 hno1 hbar1 ht1 hrest
    simpa only [List.map_cons, List.append_assoc, List.singleton_append] using htail

/-- An emitted initial SYN belongs to the active OPEN of the selected row. -/
theorem openedActively_of_initial_send {Bf Rn : Type}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {tolPpm : Nat}
    {log : List (Tagged Msg)} {zs : List (Inc Msg)} {k : Nat} {net : Network} {tx : Tx} {more : SendMore}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (live : HasFourTuple row.state)
    {offers : Inc Msg → Nat → List (Option Bool)} {handoffs : Inc Msg → Bool}
    (reads : RecReads cfgOf secret tolPpm tcpEndpointConfig log zs offers handoffs) (atInc : zs[k]? = some inc)
    (valid : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (proj (entries inc.log ++ [.sent tx more])))
    (initial : tx.seg.isInitialSyn = true) :
    openedActively (entries inc.log) = true := by
  have validSent : ValidTraceUntimed cfgOf secret net tolPpm inc.agreed (inc.proto ++ [.sent tx]) := by
    rwa [Uniq.proj_append, show proj [Entry.sent tx more] = [.sent tx] from rfl] at valid
  have send : SendOk net (cfgOf secret) inc.agreed inc.proto tx :=
    (validSent.2.2.2.2.2.2.2.2.2.2 (inc.proto, .sent tx) (Uniq.mem_withPrefix_split _ _ [])).2.2.2.2.2.2
  have flags : tx.seg.header.flags.syn = true ∧ tx.seg.header.flags.ack = false := by
    simpa [Segment.isInitialSyn] using initial
  have early := send.2.1.2.2.2.2.1 flags.1 flags.2
  have state : row.state = .SynSent := by
    rw [matched.phase_eq] at early
    cases hs : row.state with
    | SynSent => rfl
    | Closed => simp [HasFourTuple, hs] at live
    | Listen => simp [HasFourTuple, hs] at live
    | _ => simp [rowPhase, hs] at early
  have notReopened := not_reopened_of_early_phase reads atInc early
  have openCall : (entries inc.log).any Entry.openCall = true := by
    have alive := (matched.live_sync live).1
    simp only [connectionLive, notReopened, Bool.false_and, Bool.or_false, Bool.and_eq_true] at alive
    exact alive.1
  exact activeOpen_of_open_not_listens_local inc.log openCall ((matched.live_sync live).2 state)

#print axioms openedActively_of_initial_send

end HostBurstAndAssembly

#print axioms plan_row_fin_span
#print axioms write_total_of_ready
end TcpLayerTopTimersRowEmit
