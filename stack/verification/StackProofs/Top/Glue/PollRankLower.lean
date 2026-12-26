import StackProofs.Top.Glue.PollRankLowerIp
import StackProofs.Effect.Tx.FrameLen

/-! # A drain of Link and IP comes to an end

Every frame it sends lowers `lowerDrainRank`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

/-- Every `.Sent` step of `InterfaceOf.lower_step` strictly decreases `lowerDrainRank`,
and leaves IP no more to do. -/
theorem lower_step_sent_rank_lt
    {R MB : Usize} {D : Type}
    (driver : device.Device D) (now : time.Instant)
    {s next : Stack R MB} {dev nextDev : D}
    (called : LinkCalled .DEFAULT False s.link)
    (step : iface.egress.InterfaceOf.lower_step driver s now dev = ok (.Sent, next, nextDev)) :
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
    change iface.egress.InterfaceOf.lower_send driver mid now dev lowerStep = _ at step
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
          exact hIpLe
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
        obtain ⟨⟨body, _⟩, hslice, hemit⟩ := Library.bind_ok_inv hemit
        simp only [Std.uncurry_apply_pair] at hemit
        have hbodyLen : body.length = hd.len.val := by
          have hle : iplan.total.val ≤ buf.length := by
            have h1 : iplan.total.val ≤ iplan.frame_len.val := hPlanBnd.2
            have h2 : iplan.frame_len.val ≤ buf.len.val := hbufGe
            have h3 : buf.len.val = buf.length := by simp [Slice.len, Slice.length]
            omega
          obtain ⟨range, _, rangeRun, rangeVal, _⟩ :=
            Machines.Calls.index_range_mut buf iplan.link_len iplan.total ⟨hPlanBnd.1, hle⟩
          have hbodyEq : body = range :=
            (Prod.mk.inj (Library.ok_inj (hslice.symm.trans rangeRun))).1
          subst hbodyEq
          simp only [Slice.length, rangeVal, List.slice, List.length_take, List.length_drop]
          have hlenEq : buf.val.length = buf.length := rfl
          omega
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
        have hIpLt := ip_emit_after_prepare_burst_lt hIpPrep hipEmit
        rw [hMidN] at mostMid
        have hLinkLe := (wrap_no_more mostMid.1 hwrap).trans mostMid.2
        unfold lowerDrainRank ipLeft
        rw [hN, hMidN, hL, hI]
        exact ⟨Nat.add_lt_add_of_lt_of_le hIpLt hLinkLe, Nat.le_of_lt hIpLt⟩

/-- Discharge `LowerDrain` from one-step `lower_step` totality and preservation
using well-founded induction on `lowerDrainRank`. -/
theorem lower_drain_of_step_progress
    {R MB : Usize} {D : Type}
    (driver : device.Device D) (now : time.Instant)
    {live : Stack R MB → D → Prop}
    (called : ∀ s dev, live s dev → LinkCalled .DEFAULT False s.link)
    (stepOk : ∀ s dev, live s dev →
      ∃ answer next nextDev,
        iface.egress.InterfaceOf.lower_step driver s now dev = ok (answer, next, nextDev) ∧
        live next nextDev)
    {s : Stack R MB} {dev : D} (before : Bool) (initial : live s dev) :
    ∃ stack dev' continues changed,
      LowerDrain driver now s dev before stack dev' continues changed ∧
      live stack dev' := by
  have hrec : ∀ (k : Nat) (s : Stack R MB) (dev : D) (before : Bool),
      lowerDrainRank s = k → live s dev →
      ∃ stack dev' continues changed,
        LowerDrain driver now s dev before stack dev' continues changed ∧ live stack dev' := by
    intro k
    refine Nat.strongRecOn k ?_
    intro k ih s dev before hrank hlive
    obtain ⟨answer, next, nextDev, hstep, hnext⟩ := stepOk s dev hlive
    cases answer with
    | Nothing => exact ⟨next, nextDev, true, before, .idle hstep, hnext⟩
    | Retry => exact (lower_step_not_retry driver now s next dev nextDev hstep).elim
    | Full => exact ⟨next, nextDev, false, before, .blocked hstep, hnext⟩
    | Sent =>
      have hlt : lowerDrainRank next < k := by
        rw [← hrank]
        exact (lower_step_sent_rank_lt driver now (called s dev hlive) hstep).1
      obtain ⟨stack, dev', continues, changed, hrest, hfinal⟩ :=
        ih (lowerDrainRank next) hlt next nextDev true rfl hnext
      exact ⟨stack, dev', continues, changed, .sent hstep hrest, hfinal⟩
  exact hrec (lowerDrainRank s) s dev before rfl initial

/-- A drain keeps the clock of the stack. -/
theorem lower_drain_keeps_last_now
    {R MB : Usize} {D : Type} {driver : device.Device D} {now : time.Instant}
    {s out : Stack R MB} {dev outDev : D} {before cont ch : Bool}
    (drain : LowerDrain driver now s dev before out outDev cont ch) :
    out.last_now = s.last_now := by
  induction drain with
  | idle step | retry step | blocked step => exact lower_step_keeps_last_now step
  | sent step _ ih => exact ih.trans (lower_step_keeps_last_now step)

end StackGlue.Poll
