import RfcFormTcpCalls
import RfcFormTcpCalls.Bridge
import TcpLayer.Effect.Tcp.LayerUnsentNotRow
import LayerRfc
import Pool
import Sockets.Spec.Core
import TcpLayer.Effect.Tcp.HostWalks
import TcpLayer.Effect.Tcp.StepClock
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Lemmas.Arrive.OfferSynWindowResult
import TcpLayer.Lemmas.Host.SendOfOwedOk
import TcpLayer.Lemmas.Scoreboard
import TcpLayer.Top.CallForm.OwedEncodes
import TcpLayer.Top.CallForm.PseudoHeaderOnesSumSwap
import TcpLayer.Top.CallForm.ReportClosed
import TcpLayer.Top.CallForm.PrepareClosed
import TcpLayer.Effect.Seq.Constants
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Effect.Tcp.LayerEmit
import TcpLayer.Effect.Tcp.LayerPrepare
import TcpLayer.Effect.Tcp.LayerWake
import TcpLayer.Effect.Tcp.TakeOwed
import TcpLayer.Effect.Tcp.TakesPull
import TcpLayer.Effect.Tcp.UnsentChosen
import TcpLayer.Effect.Tcp.WriteReset
import TcpLayer.Effect.Tcp.OwedWireLen
import TcpLayer.Effect.Tcp.WriteChosen
import TcpLayer.Effect.Tcp.ChooseLen
import TcpLayer.Effect.Tcp.Earliest
import TcpLayer.Top.CallForm.SendOfOwedFacts
import TcpLayer.Top.CallForm.TopRel
import TcpSegmentRfc.Constants

/-! # `progress` of `tcp_meets_rfc_quiet_of_rows`

The `progress` clause of `MeetsRfc` for the translated TCP layer over `topRel`, with
rank `0` and burst `owed_len`: `pull` takes nothing, a quiet `prepare` leaves no finite
wake unless the head waits deferred (then the wake is `FAR - 1` and there the head is
answered), and `emit` and `unsent` each take one reply off the queue. -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTop

open TcpLayerArrive (bind_ok_inv ok_inj)
open TcpLayerAcceptable (ok_of_spec)

variable {M Bf Rn Rw Ow : Type}

/-- The `progress` clause of `MeetsRfc` for `tcp_meets_rfc_quiet_of_rows`, over `topRel`. -/
theorem tcp_meets_rfc_progress {Secret : Type}
    (mem : memory.Memory M Bf Rn Rw Ow)
    (cfgOf : Secret → TcpProtoSpec.LocalConfig) (secret : Secret) (tolPpm : Nat)
    (cfg : TcpProtoSpec.EndpointConfig)
    (s₀ : Tcp M Bf Rn Rw Ow) (n : Usize)
    (lw : PoolProofs.Lawful mem.coreconvertAsRefSelf_OwedSliceOwedInst
      mem.coreconvertAsMutSelf_OwedSliceOwedInst)
    (hRows' : RowsLaw mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst) (rowsOk : Rw → Prop := fun _ => True) :
    let m := Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple mem
    let cap : Nat := (lw.view s₀.owed).length
    let rfc := TcpProtoSpec.HostCalls.form Msg cfgOf secret tolPpm cfg
    let rd : Reading (TcpProtoSpec.HostCalls.CallsBelow Msg) TcpProtoSpec.HostForm.Up
        TcpProtoSpec.HostForm.Above TcpProtoSpec.HostForm.Down
        (Took Bl Nr) (Told Ab Empty Nr) (Asked fictionet_core.layer.NoUnit Ur Empty) (Item Rd Rf) :=
      tcpReadingN
    let Rel := topRel mem lw cap n s₀ rfc rd rowsOk
    ∃ (rank burst : Tcp M Bf Rn Rw Ow → Nat),
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Taken, s') → rank s' < rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.pull s now = ok (.Nothing, s') → rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s', Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        rank s' ≤ rank s) ∧
      (∀ {s l h} (now : U64) s' s'' (w : U64),
        Rel s l h → m.LayerInst.prepare s now = ok (none, s') →
        m.pull s' now = ok (.Nothing, s'') →
        m.LayerInst.wake s' = ok w → w.val ≠ U64.max → rfc.clock l now < U64.max / 2 →
        rfc.clock l now < w.val ∧
          ∃ o'' s3, m.LayerInst.prepare s' w = ok (o'', s3) ∧
            (o''.isSome = true ∨ (∃ x s4, m.pull s3 w = ok (.Up x, s4)) ∨
              (∃ w'' s4, m.LayerInst.wake s3 = ok w'' ∧ w''.val = U64.max ∧
                m.pull s3 w = ok (.Nothing, s4)) ∨
              rank s3 < rank s')) ∧
      (∀ {s l h} (now : U64) hd s' out s'' out',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        out.length = hd.len.val → m.LayerInst.emit s' now out = ok (s'', out') →
        burst s'' < burst s) ∧
      (∀ {s l h} (now : U64) hd s' f s'',
        Rel s l h → m.LayerInst.prepare s now = ok (some hd, s') →
        m.LayerInst.unsent s' now f = ok s'' →
        burst s'' < burst s) := by
  intro m cap rfc rd Rel
  have hclk_qm : ∀ (s : Tcp M Bf Rn Rw Ow) (q : List TcpProtoSpec.HostCalls.QueuedReply) (now : U64),
      QueueMatch lw cap s q →
      QueueMatch lw cap (if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s) q :=
    fun s q now hqm => queueMatch_clockAt lw cap s q now hqm
  refine ⟨fun _ => 0, fun s => s.owed_len.val, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- pull = .Taken impossible while reports_owed = false
    intro s l h now s' ⟨_, _, hrep_s, _, _, _, _, _, _, _, _⟩ hpull
    have hpull' : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        mem s now = ok (.Nothing, s) := by
      simp only [TcpEffect.Tcp.takes_pull_eq]
      simp [hrep_s]
    have hpull0 : Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.pull
        mem s now = ok (.Taken, s') := hpull
    rw [hpull'] at hpull0
    simp only [Result.ok.injEq, Prod.mk.injEq] at hpull0
    cases hpull0.1
  · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
  · intro _ _ _ _ _ _ _; exact Nat.le_refl 0
  · -- prepare = none ∧ pull = .Nothing ⇒ wake = seq.FAR = U64.max
    intro s l h now s' s'' w ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _, _⟩ hprep _ hwake hne hclock
    cases q with
    | nil =>
      have hlen0 : s.owed_len = 0#usize :=
        UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
      have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
      have hdef0 : s.deferred_mask = 0#u8 :=
        hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
      obtain ⟨t', hloop, hcl', -⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
      have hclen : Tcp.choose_len mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
        simp only [TcpEffect.Tcp.choose_len_eq]
        rw [TcpLayerStepClock.clock_at_eq, bind_ok]
        have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
          simp [hnotpos, hdef0]
        simp only [hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
        exact hloop
      have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
        exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet hclen)
      have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (none, s') := hprep
      rw [hprep'] at hprep0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      have hm0 : (0#u8 &&& DEFERRED_OWED) = 0#u8 := by rewrite [DEFERRED_OWED_eq]; decide
      have hw' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          mem { s with rows := t', prepared := .Nothing } = ok seq.FAR := by
        simp only [TcpEffect.Tcp.layer_wake_eq, TcpEffect.Tcp.earliest_eq]
        simp only [hnotpos, hdef0, hm0, lift, bind_ok, decide_false, Bool.false_and,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hcl'.1]
        simpa [hdef0, TcpLayerHostWalks.walk] using earliest_loop_closed hRows' { s with rows := t', prepared := .Nothing }
          n hcl' n.val 0#usize (by simp)
      have hw0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake
          mem { s with rows := t', prepared := .Nothing } = ok w := hwake
      rw [hw'] at hw0
      obtain rfl := ok_inj hw0
      exact absurd (by simp [seq.FAR_eq, core.num.U64.MAX, U64.max_eq, U64.rMax]) hne
    | cons head rest =>
      let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
      have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
      have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
      have hqm_clk : QueueMatch lw cap sClk (head :: rest) := hclk_qm s _ now hqm
      have hpos : s.owed_len > 0#usize := by
        have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
      have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
        rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
      obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
      have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
        simpa [hsClk_owed, hsClk_start] using ho
      have hmss := (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
      obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
      by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
      · -- held: `prepare` answers nothing, the wake is `FAR - 1`, and there the head goes
        obtain ⟨hdmo, hat, hbelow⟩ := hheld
        obtain ⟨t', hprepN, hcl', -⟩ := prepare_closed_held hRows' s n now hcl hpos hdmo hat hbelow
        have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (none, s') := hprep
        rw [hprepN] at hprep0
        obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
        have hsClk_dm : sClk.deferred_mask = s.deferred_mask := by dsimp [sClk]; split <;> rfl
        have hsClk_len : sClk.owed_len = s.owed_len := by dsimp [sClk]; split <;> rfl
        let s1 : Tcp M Bf Rn Rw Ow := { sClk with rows := t', prepared := .Nothing }
        have hpos1 : s1.owed_len > 0#usize := by
          show sClk.owed_len > 0#usize; rw [hsClk_len]; exact hpos
        have hdm1 : s1.deferred_mask = DEFERRED_OWED := by
          show sClk.deferred_mask = _; rw [hsClk_dm]; exact hdmo
        have hclk1 : s1.clock = s1.deferred_at := by
          show sClk.clock = sClk.deferred_at
          dsimp only [sClk]
          by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
          · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
          · simp only [hgt, ↓reduceIte] at hat ⊢; exact hat.symm
        obtain ⟨w0, hw0, hw0v⟩ := wake_closed_held hRows' lw s1 n hcl' hpos1 hdm1 hclk1
        have hw1 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.wake mem s1 = ok w := hwake
        rw [hw0] at hw1
        have hwv : w.val = seq.FAR.val - 1 := by rw [← ok_inj hw1]; exact hw0v
        have hF := seq.FAR_val_max
        have hF2 := seq.FAR_val
        refine ⟨by omega, ?_⟩
        have ho1 : Slice.index_usize (lw.view s1.owed) s1.owed_start = ok o := ho
        obtain ⟨t2, dm2, da2, hclen2, -, -, -⟩ :=
          choose_len_closed_owed hRows' lw s1 n w o hcl' hpos1 ho1 (Or.inr hdm1)
            (fun _ _ => by
              have heff := TcpLayerStepClock.effNow_val s1 w
              simp only [TcpLayerStepClock.effNow, callTime] at heff
              omega) hmss
        exact ⟨_, _, prepare_of_choose_len_reset lw hclen2 rfl (by split <;> exact ho1) hrq,
          Or.inl rfl⟩
      obtain ⟨t', dm', da', hclen, -, -, -⟩ :=
        choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left) (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) hmss
      have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
            { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) := by
        change Tcp.choose_len mem s now =
          ok (some (owedLen o),
            { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }) at hclen
        exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.reset hclen rfl (lw.as_ref _) ho hrq)
      have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (none, s') := hprep
      rw [hprep'] at hprep0
      simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
      cases hprep0.1
  · -- emit strictly decreases owed_len
    intro s l h now hd s' out s'' out' ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _, _⟩ hprep hout hemit
    cases q with
    | nil =>
      have hlen0 : s.owed_len = 0#usize :=
        UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
      have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
      have hdef0 : s.deferred_mask = 0#u8 :=
        hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
      obtain ⟨t', hloop, -⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
      have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
        refine (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet ?_)
        simp only [TcpEffect.Tcp.choose_len_eq]
        have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
          simp [hnotpos, hdef0]
        simp only [TcpLayerStepClock.clock_at_eq, hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
        exact hloop
      have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some hd, s') := hprep
      rw [hprep'] at hprep0
      simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
      cases hprep0.1
    | cons head rest =>
      have h0_raw := hqm.entry 0 (by simp)
      obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
      simp only [List.getElem_cons_zero] at hhead_eq
      subst hhead_eq
      let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
      have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
      have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
      have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
      have hpos : s.owed_len > 0#usize := by
        have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
      have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
        rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
      obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
      have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
        simpa [hsClk_owed, hsClk_start] using ho
      by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
      · obtain ⟨t'', hprepN, -, -⟩ :=
          prepare_closed_held hRows' s n now hcl hpos hheld.1 hheld.2.1 hheld.2.2
        have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (some hd, s') := hprep
        rw [hprepN] at hprep0
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
        cases hprep0.1
      obtain ⟨t', dm', da', hclen, -, -, -⟩ :=
        choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left) (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
      obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
      let s1 : Tcp M Bf Rn Rw Ow :=
        { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
      have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
        rw [TcpLayerStepClock.step_clock_ite]
        by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
        · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
          simp [s1, sClk, hgt, hnot]
        · simp [s1, sClk, hgt]
      have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
            s1) := by
        change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
        exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.reset hclen rfl (lw.as_ref _) ho hrq)
      have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some hd, s') := hprep
      rw [hprep'] at hprep0
      obtain ⟨hhd, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      obtain rfl := Option.some.inj hhd
      have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
        (hqm_clk.frame rfl rfl rfl)
      obtain ⟨o', s2, htake, -, -, -, -, hqm2, -, -, -⟩ := take_owed_pop_spec lw hqm1
      have ho_eq : o' = o := by
        simp only [TcpEffect.Tcp.take_owed_eq] at htake
        dsimp only [s1] at htake
        rw [lw.as_ref, bind_ok, ho, bind_ok] at htake
        obtain ⟨_, _, htake⟩ := bind_ok_inv htake
        obtain ⟨_, _, htake⟩ := bind_ok_inv htake
        simp only [lift, bind_ok] at htake
        split at htake <;> exact (Prod.mk.inj (ok_inj htake)).1.symm
      subst o'
      have hout20 : out.length = (owedLen o).val := hout
      obtain ⟨out2, hwr, -, -, -⟩ := owed_write_spec o out hout20
      have hemit' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
          mem s1 now out = ok ({ s2 with prepared := .Nothing }, out2) := by
        simp only [TcpEffect.Tcp.layer_emit_eq, TcpEffect.Tcp.write_chosen_eq, TcpEffect.Tcp.write_reset_eq]
        rw [hs1_sc, bind_ok]
        have hmss : o.syn_mss = 0#u16 := hqm1.head_syn_mss (by simp) (by dsimp only [s1]; exact ho)
        cases hts : o.ts_present <;>
          simp only [s1, htake, hts, hmss, bne_self_eq_false, TcpEffect.owed_wire_len_reset_eq hmss, Bool.false_eq_true, ↓reduceIte, fixed_len_add_12, owedLen,
            fictionet_proto_tcp.segment.Summary.absent_eq, lift, bind_ok, uncurry, uncurry_apply_pair] at hwr ⊢ <;>
          (rw [hwr]; simp only [bind_ok, uncurry_apply_pair, ite_self])
      have hemit0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit
          mem s1 now out = ok (s'', out') := hemit
      rw [hemit'] at hemit0
      obtain ⟨rfl, -⟩ := Prod.mk.inj (ok_inj hemit0)
      have hq1 := hqm.q_len
      have hq2 := hqm2.q_len
      simp only [List.length_cons] at hq1
      dsimp only
      omega
  · -- unsent strictly decreases owed_len
    intro s l h now hd s' f s'' ⟨q, hcl, _, hdef_s, hqm, _, _, _, _, _, _⟩ hprep hunsent
    cases q with
    | nil =>
      have hlen0 : s.owed_len = 0#usize :=
        UScalar.eq_of_val_eq (by have := hqm.q_len; simp at this ⊢; omega)
      have hnotpos : ¬ (s.owed_len > 0#usize) := by rw [hlen0]; decide
      have hdef0 : s.deferred_mask = 0#u8 :=
        hdef_s.resolve_right (fun ⟨_, h⟩ => by rw [hlen0] at h; simp at h)
      obtain ⟨t', hloop, -⟩ := choose_len_loop1_closed_or_empty hRows' n (TcpLayerStepClock.clockAt now) s hcl
      have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (none, { s with rows := t', prepared := .Nothing }) := by
        refine (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.quiet ?_)
        simp only [TcpEffect.Tcp.choose_len_eq]
        have hcond_f : ((s.owed_len > 0#usize) || (s.deferred_mask != 0#u8)) = false := by
          simp [hnotpos, hdef0]
        simp only [TcpLayerStepClock.clock_at_eq, hcond_f, Bool.false_eq_true, ↓reduceIte, hcl.1, bind_ok]
        exact hloop
      have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some hd, s') := hprep
      rw [hprep'] at hprep0
      simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
      cases hprep0.1
    | cons head rest =>
      have h0_raw := hqm.entry 0 (by simp)
      obtain ⟨a, r, bs, hhead_eq, -, -, -, -⟩ := h0_raw
      simp only [List.getElem_cons_zero] at hhead_eq
      subst hhead_eq
      let sClk : Tcp M Bf Rn Rw Ow := if TcpLayerStepClock.clockAt now > s.clock then { s with clock := TcpLayerStepClock.clockAt now } else s
      have hsClk_owed : sClk.owed = s.owed := by dsimp [sClk]; split <;> rfl
      have hsClk_start : sClk.owed_start = s.owed_start := by dsimp [sClk]; split <;> rfl
      have hqm_clk : QueueMatch lw cap sClk (.reply a r bs :: rest) := hclk_qm s _ now hqm
      have hpos : s.owed_len > 0#usize := by
        have := hqm.q_len; simp at this; show (0#usize).val < s.owed_len.val; simp; omega
      have hst_lt : sClk.owed_start.val < (lw.view sClk.owed).length := by
        rw [hqm_clk.cap_eq]; exact hqm_clk.start_lt
      obtain ⟨o, ho, -⟩ := ok_of_spec (Slice.index_usize_spec (lw.view sClk.owed) sClk.owed_start hst_lt)
      have ho_s : Slice.index_usize (lw.view s.owed) s.owed_start = ok o := by
        simpa [hsClk_owed, hsClk_start] using ho
      by_cases hheld : s.deferred_mask = DEFERRED_OWED ∧ s.deferred_at = (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock) ∧ (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock).val < seq.FAR.val - 1
      · obtain ⟨t'', hprepN, -, -⟩ :=
          prepare_closed_held hRows' s n now hcl hpos hheld.1 hheld.2.1 hheld.2.2
        have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
            mem s now = ok (some hd, s') := hprep
        rw [hprepN] at hprep0
        simp only [Result.ok.injEq, Prod.mk.injEq] at hprep0
        cases hprep0.1
      obtain ⟨t', dm', da', hclen, -, -, -⟩ :=
        choose_len_closed_owed hRows' lw s n now o hcl hpos ho_s (hdef_s.imp id And.left) (fun h1 h2 => Classical.byContradiction fun hc => hheld ⟨h1, h2, Nat.lt_of_not_le hc⟩) (hqm.head_syn_mss (by have := hqm.q_len; have h' : (0#usize).val < s.owed_len.val := hpos; simp at h'; omega) ho_s)
      obtain ⟨rq, hrq, -, -, -, -⟩ := send_of_owed_facts o
      let s1 : Tcp M Bf Rn Rw Ow :=
        { sClk with rows := t', deferred_mask := dm', deferred_at := da', prepared := .Reset }
      have hprep' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some { len := owedLen o, requested := rq, least := 0#usize },
            s1) := by
        change Tcp.choose_len mem s now = ok (some (owedLen o), s1) at hclen
        exact (TcpEffect.Tcp.prepare_effect mem s now _ _).mpr (.reset hclen rfl (lw.as_ref _) ho hrq)
      have hprep0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
          mem s now = ok (some hd, s') := hprep
      rw [hprep'] at hprep0
      obtain ⟨-, rfl⟩ := Prod.mk.inj (ok_inj hprep0)
      have hqm1 : QueueMatch lw cap s1 (.reply a r bs :: rest) :=
        (hqm_clk.frame rfl rfl rfl)
      obtain ⟨o', s2, htake, -, -, -, -, hqm2, -, -, -⟩ := take_owed_pop_spec lw hqm1
      have hs1_sc : Tcp.step_clock mem s1 now = ok (if TcpLayerStepClock.clockAt now > s.clock then TcpLayerStepClock.clockAt now else s.clock, s1) := by
        rw [TcpLayerStepClock.step_clock_ite]
        by_cases hgt : TcpLayerStepClock.clockAt now > s.clock
        · have hnot : ¬ (TcpLayerStepClock.clockAt now > TcpLayerStepClock.clockAt now) := fun h => Nat.lt_irrefl _ h
          simp [s1, sClk, hgt, hnot]
        · simp [s1, sClk, hgt]
      have huns' : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
          mem s1 now f = ok { s2 with prepared := .Nothing } := by
        rw [TcpEffect.Tcp.layer_unsent_not_row mem s1 now f (fun r hr => by simp [s1] at hr)]
        simp only [TcpEffect.Tcp.unsent_chosen_eq]
        rw [hs1_sc, bind_ok]
        simp [s1, htake]
      have huns0 : Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.unsent
          mem s1 now f = ok s'' := hunsent
      rw [huns'] at huns0
      obtain rfl := ok_inj huns0
      have hq1 := hqm.q_len
      have hq2 := hqm2.q_len
      simp only [List.length_cons] at hq1
      dsimp only
      omega

end TcpLayerTop
