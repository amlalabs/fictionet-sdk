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
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Lemmas.Timers.Deferred.UnblockedStep
import TcpLayer.Lemmas.Timers.Deferred.WalkRowColdMaskSound
import TcpLayer.Lemmas.Timers.Progress.OfferReplanFacts
import TcpLayer.Lemmas.Timers.Progress.ProgressClause3
import TcpLayer.Lemmas.Timers.Reset.PopOwedRelCore
import TcpLayer.Lemmas.Timers.Row.TwLive.RowTwOfRel
import TcpLayer.Lemmas.Timers.Tick.TwLive
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.MaybeClearDeferred
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.ChooseRowsCold
import TcpLayer.Lemmas.Cookie.Tag
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerStepClock (stepped effNow step_clock_eq effNow_val stepped_clock)
open TcpLayerTopTimersDeferred (clear_deferred_spec)
open TcpLayerTopTimersProgress (offerTail offer_reset_facts offer_none_facts cycDist
  choose_len_loop1_eq_loop0 choose_len_facts)
open TcpLayerScoreboard (ok_inj bind_ok_inv add_ok ok_of_spec)
open TcpLayerTopTimersTickTwLive (TwLive)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersRowTwLive

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

section Main

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : memory.Config} {key : Std.Array U8 32#usize}

/-- **The walk.** The row `choose_len` prepares is live at `effNow s now`. -/
theorem choose_len_tw {s s1 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (now : U64) (o : Option Usize) (count ridx : Usize)
    (hcnt : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s.rows = ok count)
    (hcl : Tcp.choose_len mem s now = ok (o, s1))
    (hprep : s1.prepared = Prepared.Row ridx) :
    s1.clock = effNow s now ∧
    ∃ c, mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s1.rows ridx = ok (some c) ∧
      TwLive (effNow s now) c := by
  have hRows := laws.rows
  simp only [TcpEffect.Tcp.choose_len_eq] at hcl
  rw [TcpLayerStepClock.clock_at_eq, bind_ok] at hcl
  by_cases hcond : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = true
  · simp only [hcond, ↓reduceIte] at hcl
    rw [TcpLayerStepClock.step_clock_clockAt, bind_ok] at hcl; simp only [uncurry_apply_pair] at hcl
    have hst_rows : (stepped s now).rows = s.rows := by unfold stepped; split <;> rfl
    have relSt := (TcpLayerTopTimersReset.step_clock_rel now rel).1
    obtain ⟨s2, hs2, hcl⟩ := bind_ok_inv hcl
    have hs2_fields : (∃ l2 h2, TcpTopRel mem laws config key cookieKey deviceMtu s2 l2 h2) ∧ s2.clock = effNow s now ∧
        (s2.deferred_mask ≠ 0#u8 → s2.deferred_at = effNow s now) ∧
        mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.count s2.rows = ok count := by
      by_cases hdm : ((stepped s now).deferred_mask != 0#u8) = true
      · simp only [hdm, ↓reduceIte] at hs2
        simp only [TcpEffect.Tcp.maybe_clear_deferred_eq] at hs2
        by_cases hne : ((stepped s now).deferred_at != effNow s now) = true
        · simp only [hne, ↓reduceIte] at hs2
          obtain ⟨s', hcd, rel'⟩ := TcpLayerTopTimersDeferred.clear_deferred_keeps relSt
          rw [hcd] at hs2; obtain rfl := ok_inj hs2
          obtain ⟨t', ht', hc', _⟩ := clear_deferred_spec mem hRows (stepped s now)
            (fun _ => ⟨count, by rw [hst_rows]; exact hcnt⟩)
          rw [ht'] at hcd; obtain rfl := ok_inj hcd
          exact ⟨⟨_, _, rel'⟩, stepped_clock s now, fun hn => absurd rfl hn,
            hc'.trans (by rw [hst_rows]; exact hcnt)⟩
        · have hne_f : ((stepped s now).deferred_at != effNow s now) = false := Bool.eq_false_iff.mpr hne
          simp only [hne_f, Bool.false_eq_true, ↓reduceIte] at hs2
          obtain rfl := ok_inj hs2
          have heq : (stepped s now).deferred_at = effNow s now := by
            have : ¬ ((stepped s now).deferred_at ≠ effNow s now) := fun h0 => hne (bne_iff_ne.mpr h0)
            exact Classical.not_not.mp this
          exact ⟨⟨_, _, relSt⟩, stepped_clock s now, fun _ => heq, by rw [hst_rows]; exact hcnt⟩
      · have hdm_f : ((stepped s now).deferred_mask != 0#u8) = false := Bool.eq_false_iff.mpr hdm
        simp only [hdm_f, Bool.false_eq_true, ↓reduceIte] at hs2
        obtain rfl := ok_inj hs2
        have hdm0 : (stepped s now).deferred_mask = 0#u8 := by
          have : ¬ ((stepped s now).deferred_mask ≠ 0#u8) := fun h0 => hdm (bne_iff_ne.mpr h0)
          exact Classical.not_not.mp this
        exact ⟨⟨_, _, relSt⟩, stepped_clock s now, fun hn => absurd hdm0 hn, by rw [hst_rows]; exact hcnt⟩
    obtain ⟨⟨l2, h2, rel2⟩, hs2_clk, hs2_da, hs2_cnt⟩ := hs2_fields
    have huv0 : ∀ at_, UnvisitedTw mem s2 (effNow s now) count at_ 0#usize :=
      fun at_ j r hj _ hr => rowTw_of_rel rel2 (effNow s now) hs2_da j r (slotSome_of_count hs2_cnt hj hr)
    by_cases how : s2.owed_len > 0#usize
    · simp only [how, ↓reduceIte, lift, bind_ok] at hcl
      by_cases hdo : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = true
      · simp only [hdo, ↓reduceIte] at hcl
        obtain ⟨⟨oc, s3⟩, hcold, hcl⟩ := bind_ok_inv hcl; simp only [uncurry_apply_pair] at hcl
        simp only [TcpEffect.Tcp.choose_rows_cold_eq] at hcold
        rw [hs2_cnt, bind_ok] at hcold
        obtain ⟨at0, hat0, hcold⟩ := bind_ok_inv hcold
        have hat0_lt : 0 < count.val → at0.val < count.val := by
          intro hpos
          split at hat0
          · rename_i hlt; obtain rfl := ok_inj hat0; exact hlt
          · obtain rfl := ok_inj hat0; exact hpos
        cases oc with
        | none =>
          obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
          split at hcl
          · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            cases hprep
          · obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
            obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
            cases hprep
        | some p =>
          obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
          obtain rfl := Prepared.Row.inj hprep
          have heff2 : effNow s2 (effNow s now) = effNow s now := by
            have := TcpLayerStepClock.callTime_le (effNow s now)
            apply UScalar.eq_of_val_eq; rw [effNow_val, hs2_clk]; omega
          have hcold' : Tcp.choose_rows_cold_loop mem s2 (TcpLayerStepClock.clockAt (effNow s now)) count at0
              0#usize = ok (some p, s3) := by
            have hlt := TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far
            have hmax : U64.max = 18446744073709551615 := U64.max_eq
            have hf : seq.FAR.val = 18446744073709551615 := seq.FAR_val
            rw [TcpLayerStepClock.clockAt_of_lt _ (by omega)]; exact hcold
          exact choose_rows_cold_loop_tw mem hRows (effNow s now) (runsLaw laws)
            (TcpLayerStepClock.effNow_lt_far s now rel.clock_inv.clock_lt_far) count.val s2 s3 (effNow s now)
            count at0 0#usize (some p) (by simp) (fun h0 => hat0_lt (by omega)) heff2 (huv0 at0)
            (fun j r hj _ hr => TcpLayerTopTimersQuiet.quietRowWf_of_rel rel2 (slotSome_of_count hs2_cnt hj hr))
            hcold' p.1 p.2 rfl
      · have hdo_f : ((s2.deferred_mask &&& DEFERRED_OWED) != 0#u8) = false := Bool.eq_false_iff.mpr hdo
        simp only [hdo_f, Bool.false_eq_true, ↓reduceIte] at hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨o1, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨_, _, hcl⟩ := bind_ok_inv hcl
        obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        cases hprep
    · simp only [how, ↓reduceIte, hs2_cnt, bind_ok] at hcl
      split at hcl
      · rename_i hpos
        obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
        have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
        have heff2 : effNow s2 now = effNow s now := by
          apply UScalar.eq_of_val_eq; rw [effNow_val, hs2_clk, effNow_val]; omega
        exact choose_len_loop0_tw mem hRows (effNow s now) count.val s2 s1 now count at0 at0 o
          hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) heff2
          (fun j r hj _ hr => rowTw_of_rel rel2 (effNow s now) hs2_da j r (slotSome_of_count hs2_cnt hj hr))
          hcl ridx hprep
      · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
        cases hprep
  · have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false :=
      Bool.eq_false_iff.mpr hcond
    simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hcl
    have hdm0 : s.deferred_mask = 0#u8 := by
      have h2 : (s.deferred_mask != 0#u8) = false := (Bool.or_eq_false_iff.mp hcond_f).2
      have : ¬ (s.deferred_mask ≠ 0#u8) := fun h0 => by rw [bne_iff_ne.mpr h0] at h2; cases h2
      exact Classical.not_not.mp this
    split at hcl
    · rename_i hpos
      obtain ⟨at0, hat0, hcl⟩ := bind_ok_inv hcl
      have hslt := TcpEffect.Tcp.chooseLenStart_lt hpos hat0
      rw [choose_len_loop1_eq_loop0 mem s now count at0 at0 hslt hslt] at hcl
      exact choose_len_loop0_tw mem hRows (effNow s now) count.val s s1 now count at0 at0 o
        hslt hslt (Nat.le_of_eq (TcpEffect.Tcp.chooseLenRem_self hslt)) rfl
        (fun j r hj _ hr => rowTw_of_rel rel (effNow s now) (fun hn => absurd hdm0 hn) j r
          (slotSome_of_count hcnt hj hr)) hcl ridx hprep
    · obtain ⟨_, rfl⟩ := Prod.mk.inj (ok_inj hcl)
      cases hprep

/-- **The prepared row is live in TIME-WAIT** at the prepared host's clock. -/
theorem prepare_row_tw_live {s s' : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv}
    {now : U64} {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)}
    {at_ : Usize}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h)
    (prep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s'))
    (selected : s'.prepared = .Row at_) :
    effNow s' now = s'.clock ∧ ∀ c, SlotSome mem s' at_ c → TcpLayerTopInv.DeferredTwLive s'.clock c := by
  obtain ⟨_, _, hRows, _, _⟩ := rel.witness
  obtain ⟨count, hcnt, _⟩ := hRows.count_ok
  change Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare mem s now =
    ok (some hd, s') at prep
  simp only [TcpEffect.Tcp.layer_prepare_eq] at prep
  obtain ⟨⟨o, s1⟩, hcl, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
  obtain ⟨hclk_ge, _, _, _⟩ := choose_len_facts mem laws.rows s s1 now o count hcnt
    rel.clock_inv.clock_lt_far hcl
  cases o with
  | none => cases (Prod.mk.inj (ok_inj prep)).1
  | some len =>
    cases hp : s1.prepared with
    | Nothing => simp only [hp] at prep; cases (Prod.mk.inj (ok_inj prep)).1
    | Reset =>
      simp only [hp] at prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, _, prep⟩ := bind_ok_inv prep
      obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj prep)
      subst hs_eq
      rw [hp] at selected
      cases selected
    | Row ridx =>
      simp only [hp] at prep
      obtain ⟨o_row, _, prep⟩ := bind_ok_inv prep
      cases o_row with
      | none => cases (Prod.mk.inj (ok_inj prep)).1
      | some row0 =>
        simp only [lift, bind_ok] at prep
        obtain ⟨⟨b_out, _, _⟩, hbo, prep⟩ := bind_ok_inv prep; simp only [uncurry_apply_pair] at prep
        have hb_eq : b_out = s1.built := by
          split at hbo
          · obtain ⟨_, _, hbo⟩ := bind_ok_inv hbo; exact (Prod.mk.inj (ok_inj hbo)).1.symm
          · exact (Prod.mk.inj (ok_inj hbo)).1.symm
        obtain ⟨_, _, prep⟩ := bind_ok_inv prep
        obtain ⟨_, hs_eq⟩ := Prod.mk.inj (ok_inj prep)
        have hs'_eq : s' = s1 := by rw [← hs_eq, ← hp, hb_eq]
        rw [hs'_eq] at selected ⊢
        rw [hp] at selected
        obtain rfl := Prepared.Row.inj selected
        obtain ⟨hclk1, c, hc, hl⟩ := choose_len_tw rel now (some len) count ridx hcnt hcl hp
        refine ⟨?_, fun c' hc' => ?_⟩
        · apply UScalar.eq_of_val_eq
          rw [effNow_val, hclk1, effNow_val]; omega
        obtain ⟨_, hcnt', _, hr'⟩ := hc'
        rw [hc] at hr'; obtain rfl := Option.some.inj (ok_inj hr')
        rw [hclk1]; exact hl

end Main
end TcpLayerTopTimersRowTwLive
