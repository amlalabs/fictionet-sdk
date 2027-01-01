import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Effect.Tx.FrameLen

/-! # Every frame that a drain of Link and IP sends lowers `lowerDrainRank` -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Every `.Sent` step of `InterfaceOf.lower_step` strictly decreases `lowerDrainRank`,
and leaves IP no more to do. -/
theorem lower_step_sent_rank_lt
    {im : IpMemory} {D : Type}
    (driver : device.Device D) (now : fictionet_core.Time)
    {s next : stackOn! lm im} {dev nextDev : D}
    (called : LinkCalled .DEFAULT False s.link) (reached : IpReached s.ip s.last_now)
    (step : iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (.Sent, next, nextDev)) :
    lowerDrainRank next < lowerDrainRank s ∧
      ipLeft next ≤ ipLeft s := by
  unfold iface.egress.InterfaceOf.lower_step at step
  obtain ⟨⟨plan, mid⟩, hprep, step⟩ := Library.bind_ok_inv step
  simp only [Std.uncurry_apply_pair] at step
  cases plan with
  | none =>
    cases Library.ok_inj step
  | some lowerStep =>
    have hPrep := prepare_lower_spec hprep
    change iface.egress.InterfaceOf.lower_send lm.mem im.mem driver mid now dev lowerStep = _ at step
    unfold iface.egress.InterfaceOf.lower_send at step
    obtain ⟨len, hflen, step⟩ := Library.bind_ok_inv step
    obtain ⟨⟨lent, back⟩, hlent, step⟩ := Library.bind_ok_inv step
    simp only [Std.uncurry_apply_pair] at step
    cases lent with
    | none => cases Library.ok_inj step
    | some buf =>
      have hbufGe : len ≤ buf.len := by
        unfold iface.egress.lent at hlent
        obtain ⟨⟨o, _⟩, -, hlent⟩ := Library.bind_ok_inv hlent
        simp only [Std.uncurry_apply_pair] at hlent
        cases o with
        | none => cases Library.ok_inj hlent
        | some b =>
          dsimp only at hlent
          by_cases hge : b.len ≥ len
          · rw [ite_eq_left hge] at hlent
            have hbEq := Option.some.inj (Prod.mk.inj (Library.ok_inj hlent)).1
            subst hbEq; exact hge
          · rw [ite_eq_right hge] at hlent
            cases Library.ok_inj hlent
      obtain ⟨⟨final, out⟩, hemit, step⟩ := Library.bind_ok_inv step
      simp only [Std.uncurry_apply_pair] at step
      obtain ⟨_, -, step⟩ := Library.bind_ok_inv step
      have hfinalEq := (Prod.mk.inj (Prod.mk.inj (Library.ok_inj step)).2).1
      subst hfinalEq
      cases hPrep with
      | @link lplan asked hd hMidN kept hIpLe hLinkPrep hPlanLen hPlanBnd =>
        simp only [StackEffect.Tx.frame_len_eq] at hflen
        cases Library.ok_inj hflen
        unfold tx.Stack.emit_lower tx.Stack.emit_link at hemit
        have hcond : ((lplan.len <= lplan.frame_len) && (lplan.frame_len <= Slice.len buf)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hPlanBnd, hbufGe⟩
        dsimp only at hemit
        rw [ite_eq_left hcond] at hemit
        obtain ⟨⟨sl, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨l2, _⟩, hlemit, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨ip2, hprog, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨s1, hsync, hemit⟩ := Library.bind_ok_inv hemit
        have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
        subst heq
        obtain ⟨hL, hI, hN⟩ := StackEffect.sync_link_due_frame hsync
        rw [hMidN] at hlemit
        obtain ⟨askedCalled, most⟩ := kept (link_frames _) ⟨called, Nat.le_refl _⟩
        have hLinkLt := (emit_uses_up askedCalled hLinkPrep hlemit).trans_le most
        have hIpFinal : ipLeft s1 ≤ ipLeft s := by
          unfold ipLeft at hIpLe ⊢
          rw [hI, ip_lower_progress_burst_eq hprog]
          exact hIpLe reached
        unfold lowerDrainRank
        rw [hN, hMidN, hL]
        exact ⟨Nat.add_lt_add_of_le_of_lt hIpFinal hLinkLt, hIpFinal⟩
      | @ip iplan hd hMidN hIpPrep hPlanTot hPlanBnd =>
        have mostMid := prepare_lower_keeps_link (link_frames _) hprep ⟨called, Nat.le_refl _⟩
        simp only [StackEffect.Tx.frame_len_eq] at hflen
        cases Library.ok_inj hflen
        unfold tx.Stack.emit_lower tx.Stack.emit_ip at hemit
        have hcond : (((iplan.link_len <= iplan.total) && (iplan.total <= iplan.frame_len)) &&
            (iplan.frame_len <= Slice.len buf)) = true := by
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨hPlanBnd, hbufGe⟩
        dsimp only at hemit
        rw [ite_eq_left hcond] at hemit
        obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨ip2, _⟩, hipEmit, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨_, _⟩, -, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨⟨l2, _⟩, hwrap, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        obtain ⟨_, -, hemit⟩ := Library.bind_ok_inv hemit
        obtain ⟨s1, hsync, hemit⟩ := Library.bind_ok_inv hemit
        have heq := (Prod.mk.inj (Library.ok_inj hemit)).1
        subst heq
        obtain ⟨hL, hI, hN⟩ := StackEffect.sync_link_due_frame hsync
        rw [hMidN] at hipEmit hwrap
        obtain ⟨⟨_, _, _, at_⟩, clock⟩ := reached
        have hIpLt := at_.emit_burst clock hIpPrep hipEmit
        rw [hMidN] at mostMid
        have hLinkLe := (wrap_no_more mostMid.1 hwrap).trans mostMid.2
        unfold lowerDrainRank ipLeft
        rw [hN, hMidN, hL, hI]
        exact ⟨Nat.add_lt_add_of_lt_of_le hIpLt hLinkLe, Nat.le_of_lt hIpLt⟩

/-- `live` holds of every state between two lower steps, and gives what a step needs. -/
structure EveryLowerStep {im : IpMemory} {D : Type} (driver : device.Device D) (now : fictionet_core.Time)
    (live : stackOn! lm im → D → Prop) : Prop where
  called : ∀ {s dev}, live s dev → LinkCalled .DEFAULT False s.link
  reached : ∀ {s dev}, live s dev → IpReached s.ip s.last_now
  ready : ∀ {s dev}, live s dev → LowerStackReady s
  small : ∀ {s dev}, live s dev → s.last_now.val < U64.max
  keeps : ∀ {s dev went next nextDev},
    iface.egress.InterfaceOf.lower_step lm.mem im.mem driver s now dev = ok (went, next, nextDev) → live s dev → live next nextDev

/-- A drain keeps the clock of the stack. -/
theorem lower_drain_keeps_last_now
    {im : IpMemory} {D : Type} {driver : device.Device D} {now : fictionet_core.Time}
    {s out : stackOn! lm im} {dev outDev : D} {before cont ch : Bool}
    (drain : LowerDrain driver now s dev before out outDev cont ch) :
    out.last_now = s.last_now := by
  induction drain with
  | idle step | retry step | blocked step => exact lower_step_keeps_last_now step
  | sent step _ ih | dropped step _ _ ih => exact ih.trans (lower_step_keeps_last_now step)

end StackGlue.Poll
