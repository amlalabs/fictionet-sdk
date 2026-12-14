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
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Inv.TopInv.DeferredRtoOriginSnocReceivedNp
import TcpLayer.Inv.TopInv.OfFrame
import TcpLayer.Inv.TopInv.RowsInv
import TcpLayer.Inv.TopInv.TaggedList
import TcpLayer.Inv.TopInv.TcpTopRel
import TcpLayer.Lemmas.Frame.Rows.Same
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Sack.Inv.PruneBelowLen
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Segment.Fin.PlanResendFinSpan
import TcpLayer.Lemmas.Segment.Out.SegmentOutRfc
import TcpLayer.Lemmas.Timers.Burst.Host.BuildHeaderLen
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareRowPayloadBound
import TcpLayer.Lemmas.Timers.Burst.Host.WaitingBackoffPreservesWf
import TcpLayer.Lemmas.Timers.Burst.Lex6Le
import TcpLayer.Lemmas.Timers.Burst.TakeOwedBurstLt
import TcpLayer.Lemmas.Timers.Emit.Row.HoldSpecWithTimestampWake
import TcpLayer.Lemmas.Timers.Row.Emit.EmitCallsEvsProjections
import TcpLayer.Lemmas.Timers.Row.Emit.PairMemStateOfTcbsOfFourTuple
import TcpLayer.Lemmas.Timers.Row.Emit.SentColdCore
import TcpLayer.Lemmas.Timers.Row.Emit.SentTotalAndCore
import TcpLayer.Lemmas.Timers.Burst.Sent.Sent.Facts.SentCursorTimeout
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.SendOfWith
import TcpLayer.Effect.Tcp.TxIpFields
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Effect.Conn.TxTos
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
open TcpLayerTopTimersBurst (rowAtClock rowAtClock_same rowAtClock_result_same write_chosen_row_spec
  unsent_chosen_row_spec unsentAfterSent planOccupies)
open TcpLayerTopTimersBurstHost (PreparedRowReady build_header_and_len write_ok_of_built prepare_some_spec)
open TcpLayerTopTimersBurstSent (SentCursor sent_cursor sent_retransmit_timer sent_starts_wire_retry
  sent_keeps_armed_retry)
open TcpLayerTopTimersAuxRfc (TimerAuxEntry TimerAuxCond NotInRxOrLossReaction
  notInRxOrLossReaction_snoc_barrier endpointTraceUntimed_and_noPending_snoc_aux)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok sub_ok ok_of_spec)

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowEmit

variable {cookieKey : Option TcpCookieKey}

section PrepareRowOrigin

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

/-- Full post-`prepare` readback when `s'.prepared = .Row at_`:
gives the selected row, `PreparedRowReady`, `FinOk`, `PlanTextSpan`, clock alignment
(`effNow s' now = s'.clock` and `row.now = s'.clock`), and the exact IP header fields
in `hd.requested`. -/
theorem prepare_row_origin_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h) :
    ∃ row : conn.Conn Bf Rn,
      SlotSome mem s' at_ row ∧
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      TcpLayerSegmentFin.FinOk row s'.built.plan ∧
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan ∧
      ¬ (row.incarnation.state = .SynSent ∧
          ((s'.built.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) ∧
      effNow s' now = s'.clock ∧
      row.now = s'.clock ∧
      ∃ tos : U8,
        conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
        send_of_with row.incarnation.ends.network hd.len tos row.settings.hop_limit =
          ok hd.requested ∧
        tos.val / 4 = row.settings.tos.val / 4 ∧
        ∃ (initialRow : conn.Conn Bf Rn) (initialBuilt : output.Built),
          PreparedPlanRuns mem initialRow row key initialBuilt s'.built s'.clock 1#u8 := by
  obtain ⟨_, hreset | ⟨at0, row, hp0, hslot, ready⟩⟩ := prepare_some_spec now hd rel prep
  · cases hreset.symm.trans selected
  have hat_eq : at0 = at_ := Prepared.Row.inj (hp0.symm.trans selected)
  subst at0
  have ⟨_, _, _, hslot_row⟩ := hslot
  have hprep := prep
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at hprep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at hprep
  obtain ⟨⟨o, s1⟩, hcl, hprep⟩ := bind_ok_inv hprep; simp only [uncurry_apply_pair] at hprep
  cases o with
  | none => cases (Prod.mk.inj (ok_inj hprep)).1
  | some len =>
    cases hp1 : s1.prepared with
    | Nothing => simp only [hp1] at hprep; cases (Prod.mk.inj (ok_inj hprep)).1
    | Reset =>
      simp only [hp1] at hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, _, hprep⟩ := bind_ok_inv hprep
      obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hprep)
      rw [hp1] at selected; cases selected
    | Row ridx =>
      simp only [hp1] at hprep
      obtain ⟨o1, ho1, hprep⟩ := bind_ok_inv hprep
      cases o1 with
      | none => cases (Prod.mk.inj (ok_inj hprep)).1
      | some row1 =>
        simp only [lift, bind_ok] at hprep
        obtain ⟨⟨b_out, reqTos, reqHop⟩, hbo, hprep⟩ := bind_ok_inv hprep
        simp only [uncurry_apply_pair] at hprep
        obtain ⟨_, hsend, hprep⟩ := bind_ok_inv hprep
        obtain ⟨hhd, hs'_eq⟩ := Prod.mk.inj (ok_inj hprep)
        obtain rfl := Option.some.inj hhd
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        have hs1_eq : s1 = s' := (by rw [← hs'_eq, hb_eq, ← hp1] : s' = s1).symm
        subst s1
        have hridx : ridx = at_ := Prepared.Row.inj (hp1.symm.trans selected)
        subst ridx
        have hrow1_eq : row1 = row := Option.some.inj (ok_inj (ho1.symm.trans hslot_row))
        subst row1
        have horig : callTime now ≤ s'.clock.val ∧
            ∃ (r0 row_p : conn.Conn Bf Rn) (built0 : output.Built) (flags : U8),
              flags = 1#u8 ∧
              mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows at_ = ok (some row_p) ∧
              s'.clock.val ≤ row_p.now.val ∧
              PreparedPlanRuns mem r0 row_p s'.key built0 s'.built s'.clock flags := by
          simp only [TcpEffect.Tcp.choose_len_eq] at hcl
          rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
          split at hcl
          · obtain ⟨⟨eff, self1⟩, hsc, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
            have heff_ge : callTime now ≤ eff.val := by
              rw [TcpLayerStepClock.step_clock_clockAt] at hsc
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hsc)
              rw [effNow_val]; exact Nat.le_max_left _ _
            have heff_far : eff.val < seq.FAR.val := by
              rw [TcpLayerStepClock.step_clock_clockAt] at hsc
              obtain ⟨rfl, _⟩ := Prod.mk.inj (ok_inj hsc)
              exact TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
            obtain ⟨self2, _, hcl⟩ := bind_ok_inv hcl
            split at hcl
            · simp only [lift, bind_ok] at hcl
              split at hcl
              · obtain ⟨⟨o3, self3⟩, hc3, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
                cases o3 with
                | none =>
                  obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                  split at hcl
                  · obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                    rw [← hs_r] at selected; cases selected
                  · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                    obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                    obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                    obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                    rw [← hs_r] at selected; cases selected
                | some p =>
                  obtain ⟨p_at, p_len⟩ := p
                  obtain ⟨hlo, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                  obtain rfl := Option.some.inj hlo
                  simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hc3
                  obtain ⟨cnt, _, hc3⟩ := bind_ok_inv hc3
                  obtain ⟨at0, _, hc3⟩ := bind_ok_inv hc3
                  obtain ⟨hp3, hclk3, hor3⟩ := choose_rows_cold_loop_origin laws.rows cnt.val
                    self2 self3 eff cnt at0 0#usize p_at p_len (by simp) (by
                      have hmax : U64.max = 18446744073709551615 := U64.max_eq
                      have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
                      rw [TcpLayerStepClock.clockAt_of_lt eff (by omega)]; exact hc3)
                  rw [TcpLayerStepClock.callTime_of_lt heff_far] at hclk3
                  have hs3_eq : self3 = s' := (by rw [← hs_r, ← hp3] : s' = self3).symm
                  subst self3
                  have hp1_eq : p_at = at_ := Prepared.Row.inj (hp3.symm.trans selected)
                  subst p_at
                  exact ⟨le_trans heff_ge hclk3, hor3⟩
              · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
                obtain ⟨_, hs_r⟩ := Prod.mk.inj (ok_inj hcl)
                rw [← hs_r] at selected; cases selected
            · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
              split at hcl
              · rename_i hpos
                obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
                have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
                exact choose_len_loop0_origin laws.rows cnt.val self2 s' now cnt at0 at0 at_ len
                  hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl selected
              · cases (Prod.mk.inj (ok_inj hcl)).1
          · obtain ⟨cnt, _, hcl⟩ := bind_ok_inv hcl
            split at hcl
            · rename_i hpos
              obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
              have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
              exact choose_len_loop1_origin laws.rows cnt.val s s' now cnt at0 at0 at_ len
                hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) hcl selected
            · cases (Prod.mk.inj (ok_inj hcl)).1
        obtain ⟨hnow_le, r0, row_p, built0, flags, hflags_ne, hrow_p, hclk_le_row, runs⟩ := horig
        have hrow_eq : row_p = row := Option.some.inj (ok_inj (hrow_p.symm.trans hslot_row))
        subst row_p
        obtain ⟨_, _, hRows', _, _⟩ := rel'.witness
        have hrow_le_clk := rel'.clock_inv.row_now_le at_ row hslot
        have hrow_now_eq : row.now = s'.clock := UScalar.eq_of_val_eq (by omega)
        have heff_eq : effNow s' now = s'.clock := by
          apply UScalar.eq_of_val_eq
          rw [effNow_val]; omega
        have hwf_slot := (hRows'.slot_wf at_ row hslot).connected ready.live
        have huna_nxt := hwf_slot.una_le_next
        have hfin_slot := hwf_slot.fin_sent
        have hfinAt : ∀ at' : U64, row.incarnation.send.fin = conn.Fin.Sent at' →
            row.incarnation.send.una.val ≤ at'.val →
            row.incarnation.send.una.val + row.send_buffer.len.val ≤ at'.val := by
          intro at' hf hu
          have heq := (hfin_slot at' hf).1 hu
          have hts : row.incarnation.send.una.val ≤ textStart row := by
            unfold textStart
            change row.send.una.val ≤ max row.send.una.val (row.send.iss.val + 1)
            exact Nat.le_max_left _ _
          omega
        obtain ⟨lastRow, lastBuilt, hpr⟩ := runs.last_run
        obtain ⟨hfinOk, hspan, hno_ss_synack⟩ := plan_row_fin_span
          mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
          lastRow row s'.key lastBuilt s'.built s'.clock flags hpr hflags_ne huna_nxt hfinAt
        have hcms := (hRows'.cold_mask_sound at_ row hslot).1
        have htos_hop : ∃ tos : U8,
            reqTos = tos ∧ reqHop = row.settings.hop_limit ∧
            conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
              mem.coreconvertAsMutSelf_BufferSliceU8Inst
              mem.coreconvertAsRefSelf_RunsSliceRunInst
              mem.coreconvertAsMutSelf_RunsSliceRunInst
              row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos := by
          by_cases hct : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = true
          · simp only [hct, ↓reduceIte] at hbo
            obtain ⟨⟨_, _⟩, htxf, hbo⟩ := bind_ok_inv hbo
            obtain ⟨_, hp_eq⟩ := Prod.mk.inj (ok_inj hbo)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            simp only [TcpEffect.tx_ip_fields_eq] at htxf
            obtain ⟨i_tos, hitos, htxf⟩ := bind_ok_inv htxf
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj htxf)
            exact ⟨i_tos, rfl, rfl, hitos⟩
          · have hct_f : ((row.incarnation.cold_mask &&& conn.COLD_TX) != 0#u8) = false :=
              Bool.eq_false_iff.mpr hct
            simp only [hct_f, Bool.false_eq_true, ↓reduceIte] at hbo
            obtain ⟨_, hp_eq⟩ := Prod.mk.inj (ok_inj hbo)
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp_eq
            have hzero : (row.cold_mask.val &&& conn.COLD_TX.val) = 0 := by
              have heq0 : (row.incarnation.cold_mask &&& conn.COLD_TX) = 0#u8 :=
                bne_eq_false_iff_eq.mp hct_f
              simpa [UScalar.val_and] using congrArg UScalar.val heq0
            have hnct : coldTx row = false := by
              cases hc : coldTx row
              · rfl
              · exact absurd hzero (hcms hc)
            have htos0 : row.settings.tos = 0#u8 := by
              by_contra hne_t
              have : coldTx row = true := by
                unfold coldTx
                have hb : (row.tos != 0#u8) = true := bne_iff_ne.mpr hne_t
                simp [hb]
              rw [hnct] at this; cases this
            have hhop0 : row.settings.hop_limit = none := by
              cases hh : row.settings.hop_limit with
              | none => rfl
              | some _ =>
                exfalso
                have : coldTx row = true := by
                  unfold coldTx
                  have hb : row.hop_limit.isSome = true := by
                    change row.settings.hop_limit.isSome = true; simp [hh]
                  simp [hb]
                rw [hnct] at this; cases this
            have hecn0 : row.incarnation.agreed.ecn = .Off := by
              cases he : row.incarnation.agreed.ecn with
              | Off => rfl
              | On =>
                exfalso
                have : coldTx row = true := by
                  unfold coldTx
                  change (_ || _ || _ || (match row.incarnation.agreed.ecn with | .On => true | .Off => false) ||
                    _ || _ || _ || _ || _ || _ || _ || _ || _ || _) = true
                  simp [he]
                rw [hnct] at this; cases this
            refine ⟨0#u8, rfl, hhop0.symm, ?_⟩
            rewrite [conn.Conn.tx_tos_eq]
            simp only [hecn0, bind_ok, Bool.false_eq_true, ↓reduceIte, htos0]
            rfl
        obtain ⟨tos, hrt, hrh, htx_tos⟩ := htos_hop
        subst reqTos; subst reqHop
        refine ⟨row, hslot, ready, hfinOk, hspan, hno_ss_synack, heff_eq, hrow_now_eq,
          tos, htx_tos, hsend, tx_tos_div4 _ _ _ _ _ _ _ _ _ htx_tos, r0, built0, ?_⟩
        rw [← rel'.clock_inv.key_eq, ← hflags_ne]
        exact runs

/-- What `prepare_row_origin_spec` reads off a prepare that chose the row in
slot `at_`: the facts on the chosen row and the header that the emit and the
refusal steps take from the prepare. -/
def RowOriginSpec (mem : memory.Memory M Bf Rn Rw Ow) (key : Std.Array U8 32#usize)
    (s' : Tcp M Bf Rn Rw Ow) (now : U64)
    (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) : Prop :=
    ∃ row : conn.Conn Bf Rn,
      SlotSome mem s' at_ row ∧
      PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built hd.len ∧
      TcpLayerSegmentFin.FinOk row s'.built.plan ∧
      TcpLayerSegmentFin.PlanTextSpan row s'.built.plan ∧
      ¬ (row.incarnation.state = .SynSent ∧
          ((s'.built.plan.flags &&& arrive.ACK) != 0#u8) = true ∧
          (((s'.built.plan.flags &&& (arrive.SYN ||| arrive.FIN)) &&& arrive.SYN) != 0#u8) = true) ∧
      effNow s' now = s'.clock ∧
      row.now = s'.clock ∧
      ∃ tos : U8,
        conn.Conn.tx_tos mem.coreconvertAsRefSelf_BufferSliceU8Inst
          mem.coreconvertAsMutSelf_BufferSliceU8Inst
          mem.coreconvertAsRefSelf_RunsSliceRunInst
          mem.coreconvertAsMutSelf_RunsSliceRunInst
          row s'.built.plan.seq s'.built.plan.text s'.built.plan.flags = ok tos ∧
        send_of_with row.incarnation.ends.network hd.len tos row.settings.hop_limit =
          ok hd.requested ∧
        tos.val / 4 = row.settings.tos.val / 4 ∧
        ∃ (initialRow : conn.Conn Bf Rn) (initialBuilt : output.Built),
          PreparedPlanRuns mem initialRow row key initialBuilt s'.built s'.clock 1#u8

end PrepareRowOrigin

section WriteSentEmitTotal

variable {cookieKey : Option TcpCookieKey}

variable {M Bf Rn Rw Ow : Type}

theorem prepared_sent_total_of_slot {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s : Tcp M Bf Rn Rw Ow} {events : List (CallsEv Msg)} {history : List LayerEv}
    {i len : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey s events history)
    (present : SlotSome mem s i row)
    (ready : PreparedRowReady mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built len)
    (span : TcpLayerSegmentFin.PlanTextSpan row s.built.plan)
    (flight : RowFlightWf (runsLaw laws) row) :
    ∃ after, output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s.built s.clock = ok after ∧
      SentCorePreserved row after ∧
      SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst row after s.built.plan := by
  obtain ⟨records, _, rows, _, _⟩ := rel.witness
  have rowWf := rows.slot_wf i row present
  have connected := rowWf.connected ready.live
  have queuedEnd : textStart row + row.send_buffer.len.val < seq.LIMIT.val := by
    obtain ⟨_, bound⟩ := connected.send_room
    unfold sendEnd at bound
    omega
  exact sent_total_and_core _ _ _ _ (runsLaw laws) row s.built len s.clock ready
    (rows.cold_mask_sound i row present) rowWf.sack_board
    (span_of_room connected.send_room) span connected.receive_shift_le connected.edge_lt_limit
    connected.next_le_edge connected.congestion_wf.1 flight queuedEnd connected.iss_min

theorem prepared_sent_post_of_run {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {events es : List (CallsEv Msg)} {history : List LayerEv}
    {i : Usize} {row after : conn.Conn Bf Rn}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (rel : TcpTopRel mem laws config key cookieKey s events history)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (nextRel : TcpTopRel mem laws config key cookieKey s' (events ++ es) history)
    (selected : s'.prepared = .Row i) (present : SlotSome mem s' i row)
    (flight : RowFlightWf (runsLaw laws) row)
    (actual : output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst (rowAtClock (effNow s' now) row) s'.built
      (effNow s' now) = ok after) :
    SentCorePreserved (rowAtClock (effNow s' now) row) after ∧
    SentFlightPost (runsLaw laws) mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst (rowAtClock (effNow s' now) row) after s'.built.plan := by
  obtain ⟨selectedRow, selectedSlot, ready, _, span, _, effective, clock, _⟩ :=
    prepare_row_origin_spec now hd i rel prep selected nextRel
  have same : selectedRow = row := by
    obtain ⟨_, _, _, selectedRead⟩ := selectedSlot
    obtain ⟨_, _, _, rowRead⟩ := present
    exact Option.some.inj (ok_inj (selectedRead.symm.trans rowRead))
  subst selectedRow
  have unchanged : rowAtClock (effNow s' now) row = row := by
    rw [effective]
    exact rowAtClock_same clock
  rw [unchanged, effective] at actual
  rw [unchanged]
  obtain ⟨result, native, core, post⟩ := prepared_sent_total_of_slot nextRel present ready span flight
  obtain rfl := ok_inj (actual.symm.trans native)
  exact ⟨core, post⟩

/-- Unconditional concrete execution of `(tcpTakes mem).LayerInst.emit s' now out` when
`prepare s now = ok (some hd, s')` selects `s'.prepared = .Row at_`. -/
theorem emit_row_exec_spec_of {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (out : Slice U8)
    (origin : RowOriginSpec mem key s' now hd at_)
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (hout : out.length = hd.len.val) :
    ∃ (s'' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (row row' : conn.Conn Bf Rn),
      (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out') ∧
      out'.length = hd.len.val ∧
      SlotSome mem s' at_ row ∧
      SlotSome mem s'' at_ row' ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' ∧
      SentCorePreserved row row' ∧
      s''.clock = s'.clock ∧
      s''.key = s'.key ∧
      s''.owed = s'.owed ∧
      s''.owed_start = s'.owed_start ∧
      s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧
      s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧
      s''.advice_owed = s'.advice_owed ∧
      s''.prepared = .Nothing ∧
      s''.cookies = s'.cookies ∧
      s''.cookie_ack_mtu = s'.cookie_ack_mtu ∧
      s''.device_mtu = s'.device_mtu ∧
      (∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n →
        0 < n.val → s''.turn.val < n.val) := by
  obtain ⟨row, hslot, ready, _, hspan, _, heff_eq, hrow_now, _⟩ :=
    origin
  obtain ⟨_, _, rows, _, _⟩ := rel'.witness
  have rowWf := rows.slot_wf at_ row hslot
  have flightRows : RowsFlightWf laws s' := rows.flight_wf
  obtain ⟨out', hwr, hout'_len⟩ := write_total_of_ready
    mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
    mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
    (bufLaw laws) row s'.built hd.len out ready rowWf.send_ring hspan hout
  obtain ⟨row', hsent, hcore, _⟩ :=
    prepared_sent_total_of_slot rel' hslot ready hspan (flightRows at_ row hslot)
  -- Execute `Tcp.write_chosen mem s' now out`.
  have ⟨cnt, hcnt, hat_lt, hrow_at⟩ := hslot
  obtain ⟨o0, back0, hrow0, hmut0⟩ := laws.rows.1 s'.rows at_
  rw [hrow_at] at hrow0; obtain rfl := (ok_inj hrow0).symm
  obtain ⟨hcnt_back, hread_back⟩ := laws.rows.2.1 s'.rows at_ row back0 hmut0 row'
  have hat_add : at_.val + (1#usize).val ≤ UScalar.max .Usize := by
    have hc := cnt.hBounds
    rw [UScalar.max_def]
    have h1 : (1#usize).val = 1 := rfl
    rw [h1]
    omega
  obtain ⟨next_turn, hnext_turn, hnext_val⟩ := ok_of_spec (UScalar.add_spec (x := at_) (y := 1#usize) hat_add)
  have hstep_s' : stepped s' now = s' := by
    unfold stepped
    split
    · rename_i hgt
      have hgt_v : s'.clock.val < (TcpLayerStepClock.clockAt now).val := hgt
      have := TcpLayerStepClock.clockAt_val now
      have hev := congrArg UScalar.val heff_eq
      rw [effNow_val] at hev; omega
    · rfl
  let turn' : Usize := if next_turn < cnt then next_turn else 0#usize
  let s'' : Tcp M Bf Rn Rw Ow :=
    { s' with rows := back0 (some row'), turn := turn', prepared := .Nothing }
  have hemit : (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out') := by
    change Tcp.write_chosen mem s' now out = ok (s'', out')
    simp only [TcpEffect.Tcp.write_chosen_eq]
    rw [step_clock_eq, bind_ok]
    simp only [uncurry_apply_pair, hstep_s', selected, heff_eq]
    rw [hmut0, bind_ok]; simp only [uncurry_apply_pair]
    rw [hwr, bind_ok]; simp only [uncurry_apply_pair, ↓reduceIte]
    simp only [rowAtClock_result_same hrow_now, bind_ok, hsent, uncurry_apply_pair]
    rw [hnext_turn, bind_ok, hcnt_back.trans hcnt, bind_ok]
    dsimp only [s'', turn']
    split <;> rfl
  refine ⟨s'', out', row, row', hemit, hout'_len, hslot,
    ⟨cnt, hcnt_back.trans hcnt, hat_lt, by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) at_ = _; rw [hread_back at_]; simp⟩,
    hcnt_back,
    fun j hj => by change mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row (back0 (some row')) j = _; rw [hread_back j]; simp [hj],
    hwr, hsent, hcore, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  intro n hn hpos
  change _ at hn
  have hcnt' : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok cnt := hcnt_back.trans hcnt
  rw [hcnt'] at hn; obtain rfl := ok_inj hn
  dsimp only [s'', turn']
  split
  · rename_i hlt_n; exact hlt_n
  · exact hpos


theorem emit_row_exec_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (out : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (hout : out.length = hd.len.val) :
    ∃ (s'' : Tcp M Bf Rn Rw Ow) (out' : Slice U8) (row row' : conn.Conn Bf Rn),
      (tcpTakes mem).LayerInst.emit s' now out = ok (s'', out') ∧
      out'.length = hd.len.val ∧
      SlotSome mem s' at_ row ∧
      SlotSome mem s'' at_ row' ∧
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s'.rows ∧
      (∀ j, j ≠ at_ → mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s''.rows j =
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s'.rows j) ∧
      output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out') ∧
      output.Conn.sent mem.coreconvertAsRefSelf_BufferSliceU8Inst
        mem.coreconvertAsMutSelf_BufferSliceU8Inst
        mem.coreconvertAsRefSelf_RunsSliceRunInst
        mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built s'.clock = ok row' ∧
      SentCorePreserved row row' ∧
      s''.clock = s'.clock ∧
      s''.key = s'.key ∧
      s''.owed = s'.owed ∧
      s''.owed_start = s'.owed_start ∧
      s''.owed_len = s'.owed_len ∧
      s''.deferred_mask = s'.deferred_mask ∧
      s''.deferred_at = s'.deferred_at ∧
      s''.reports_owed = s'.reports_owed ∧
      s''.advice_owed = s'.advice_owed ∧
      s''.prepared = .Nothing ∧
      s''.cookies = s'.cookies ∧
      s''.cookie_ack_mtu = s'.cookie_ack_mtu ∧
      s''.device_mtu = s'.device_mtu ∧
      (∀ n, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s''.rows = ok n →
        0 < n.val → s''.turn.val < n.val) :=
  emit_row_exec_spec_of now hd at_ out (prepare_row_origin_spec now hd at_ rel prep selected rel') selected rel' hout
end WriteSentEmitTotal

section WireDecodeAndDown

variable {cookieKey : Option TcpCookieKey}

/-- Canonical `SendMore` for a connection row `row`. -/
def rowSendMore {B E : Type} (row : conn.Conn B E) (pair : Lookup.Pair Address) : SendMore :=
  { diffserv := row.settings.tos.val / 4
    ttl := match row.settings.hop_limit with
      | none => tcpEndpointConfig.ttl
      | some v => v.val
    localAddress := pair.localSocket.address
    sourceRoute := none }

variable {M Bf Rn Rw Ow : Type}

/-- Unconditional wire decoding and `tcpReading.down` correspondence for a prepared row
segment written by `output.Conn.write`. -/
theorem emit_row_wire_spec_of {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pair : Lookup.Pair Address) (out out' : Slice U8)
    (origin : RowOriginSpec mem key s' now hd at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (hslot : SlotSome mem s' at_ row)
    (hpair : endsToPair row.ends = pair)
    (hout' : out'.length = hd.len.val)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')) :
    ∃ (seg : TcpProtoSpec.Segment),
      TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) ∧
      TcpProtoSpec.decode (rowNet row.ends.network) (tcpOcts out'.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      tcpReading.down (.unit hd.requested out'.val)
        (.conn pair.localSocket.address pair.remoteSocket.address
          (.segment (tcpOcts out'.val)
            ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            true (rowSendMore row pair))) := by
  obtain ⟨row0, hslot0, ready, _, hspan, _, _, _, tos, _, hsend, htos_div, _⟩ :=
    origin
  have ⟨_, _, _, hr0⟩ := hslot0
  have ⟨_, _, _, hr⟩ := hslot
  have hrow_eq : row0 = row := Option.some.inj (ok_inj (hr0.symm.trans hr))
  subst row0
  obtain ⟨_, _, hRows', _, _⟩ := rel'.witness
  have hwf0 := hRows'.slot_wf at_ row hslot
  have hwf_sb := hwf0.send_ring
  have hft_wf := hwf0.connected
  obtain ⟨_, _, _, _, _, hspan_max, _⟩ := hft_wf ready.live
  have htxt_le : s'.built.plan.text.val ≤ 1073741826 := by
    obtain ⟨_, htot_le, hmax_le, _, _⟩ := build_header_and_len
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan s'.built ready.cold_tx_sound ready.tx_ok ready.built_ok
    by_cases h0 : s'.built.plan.text.val = 0
    · omega
    · have hp := Nat.pos_of_ne_zero h0
      have htv : (UScalar.cast .Usize s'.built.plan.text).val = s'.built.plan.text.val := by
        rw [UScalar.cast_val_eq]
        have h1 := (hspan hp).1
        have h2 := (hspan hp).2.1
        have h3 := row.send_buffer.len.hBounds
        exact Nat.mod_eq_of_lt (by omega)
      omega
  have hpow : 4294967296 ≤ 2 ^ System.Platform.numBits := by
    rcases System.Platform.numBits_eq with e | e <;> rw [e] <;> norm_num
  have hmax_u : 4294967295 ≤ Usize.max := by
    rw [Usize.max_def]; rcases System.Platform.numBits_eq with e | e <;> simp [Usize.numBits, e]
  obtain ⟨_, s0, _, _, hencs, h1, h2, h3, hsyn, hfin, hdl, _⟩ :=
    TcpLayerSegmentOut.write_facts
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built out out'
      (by rw [Nat.mod_eq_of_lt (by omega)]; omega)
      ready.tx_ok.1 ready.tx_ok.2 ⟨_, (bufLaw laws).as_ref row.send_buffer.storage⟩ hwr
  rw [Nat.mod_eq_of_lt (by omega : s'.built.plan.text.val < 2 ^ System.Platform.numBits)] at hdl
  set seg := TcpProtoSpec.WireRoundTrip.sent (rowNet row.ends.network) s0
  have hencs' : TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) := hencs
  -- Unpack `send_of_with` (`hsend`) to match `tcpReading.down`.
  simp only [TcpEffect.send_of_with_eq] at hsend
  obtain ⟨⟨src_ip, dst_ip⟩, haddr, hsend⟩ := bind_ok_inv hsend
  obtain ⟨plen, hplen, hsend⟩ := bind_ok_inv hsend
  have hreq_eq := (ok_inj hsend).symm
  have hplen_val : plen.val = hd.len.val := by
    obtain ⟨_, hml_le, _⟩ := build_header_and_len
      mem.coreconvertAsRefSelf_BufferSliceU8Inst mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst mem.coreconvertAsMutSelf_RunsSliceRunInst
      row s'.built.plan s'.built ready.cold_tx_sound ready.tx_ok ready.built_ok
    have hlen65 : hd.len.val ≤ 65535 := by rw [ready.len_eq]; omega
    unfold fictionet_interface_datagrams.length at hplen
    simp only [lift, bind_ok] at hplen
    have hlt_m : ¬ (hd.len > (UScalar.cast .Usize core.num.U32.MAX)) := by
      intro hgt
      have hgt_v : (UScalar.cast .Usize core.num.U32.MAX).val < hd.len.val := hgt
      rw [UScalar.cast_val_eq] at hgt_v
      have hm32 : core.num.U32.MAX.val = 4294967295 := by simp [core.num.U32.MAX, U32.rMax]
      have hpow_u : 4294967295 < 2 ^ UScalarTy.Usize.numBits := by
        change 4294967295 < 2 ^ System.Platform.numBits; omega
      rw [hm32, Nat.mod_eq_of_lt hpow_u] at hgt_v
      omega
    simp only [hlt_m, ↓reduceIte] at hplen
    obtain rfl := ok_inj hplen
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
  have hsrc_dst : tcpToAddr src_ip = pair.localSocket.address ∧
      tcpToAddr dst_ip = pair.remoteSocket.address := by
    rw [← hpair]
    cases hn : row.incarnation.ends.network with
    | V4 s4 d4 =>
      rw [hn, TcpLayerHost.addresses_of_v4] at haddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr)
      simp [endsToPair, hn, tcpToAddr, AddressOctets.u32_from_to]
    | V6 s6 d6 =>
      rw [hn, TcpLayerHost.addresses_of_v6] at haddr
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok_inj haddr)
      simp [endsToPair, hn, tcpToAddr, AddressOctets.u128_from_to]
  refine ⟨seg, hencs', hencs'.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]; exact h1
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    intro ha; rw [h3] at ha; exact h2 ha
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent]; exact hdl
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hsyn
  · simp only [seg, TcpProtoSpec.WireRoundTrip.sent, TcpProtoSpec.WireRoundTrip.frame]
    simpa only [TcpProtoSpec.Flags.ofNat] using hfin
  · dsimp only [tcpReading]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, rfl⟩
    · rw [hreq_eq]; exact hsrc_dst.1
    · rw [hreq_eq]; exact hsrc_dst.2
    · rw [hreq_eq]; rewrite [PROTOCOL_eq]; rfl
    · rw [hreq_eq]; rfl
    · rw [hreq_eq]; exact htos_div
    · intro v hv; rw [hreq_eq] at hv; dsimp only at hv; simp only [rowSendMore, hv]
    · rw [hreq_eq]; exact hplen_val.trans hout'.symm


theorem emit_row_wire_spec {mem : memory.Memory M Bf Rn Rw Ow}
    {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}
    {s s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv}
    (now : U64) (hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit))
    (at_ : Usize) (row : conn.Conn Bf Rn) (pair : Lookup.Pair Address) (out out' : Slice U8)
    (rel : TcpTopRel mem laws config key cookieKey s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_)
    (rel' : TcpTopRel mem laws config key cookieKey s' (l ++ es) h)
    (hslot : SlotSome mem s' at_ row)
    (hpair : endsToPair row.ends = pair)
    (hout' : out'.length = hd.len.val)
    (hwr : output.Conn.write mem.coreconvertAsRefSelf_BufferSliceU8Inst
      mem.coreconvertAsMutSelf_BufferSliceU8Inst
      mem.coreconvertAsRefSelf_RunsSliceRunInst
      mem.coreconvertAsMutSelf_RunsSliceRunInst row s'.built out = ok (true, out')) :
    ∃ (seg : TcpProtoSpec.Segment),
      TcpProtoSpec.Encodes (rowNet row.ends.network) seg (tcpOcts out'.val) ∧
      TcpProtoSpec.decode (rowNet row.ends.network) (tcpOcts out'.val) = .ok seg ∧
      seg.header.seq = UInt32.ofNat s'.built.plan.seq.val ∧
      (seg.header.flags.ack = true → seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val) ∧
      seg.data.length = s'.built.plan.text.val ∧
      seg.header.flags.syn = s'.built.plan.flags.val.testBit 1 ∧
      seg.header.flags.fin = s'.built.plan.flags.val.testBit 0 ∧
      tcpReading.down (.unit hd.requested out'.val)
        (.conn pair.localSocket.address pair.remoteSocket.address
          (.segment (tcpOcts out'.val)
            ((hd.requested.tos.val % 4 == 2) || (hd.requested.tos.val % 4 == 1))
            true (rowSendMore row pair))) :=
  emit_row_wire_spec_of now hd at_ row pair out out' (prepare_row_origin_spec now hd at_ rel prep selected rel') rel'
    hslot hpair hout' hwr
end WireDecodeAndDown

#print axioms prepare_row_origin_spec
#print axioms emit_row_exec_spec
#print axioms emit_row_wire_spec
end TcpLayerTopTimersRowEmit
