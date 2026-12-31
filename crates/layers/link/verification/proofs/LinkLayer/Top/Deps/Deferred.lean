import LinkLayer.Inv.State.MarkDeferred
import LinkLayer.Top.Deps.Quiet
import LinkLayer.Top.Deps.NsLateNative
import LinkLayer.Lemmas.WakeProgress.HeldQuiet

/-! # The `deferred` call at the top (`DeferredThen`, second branch)

The layer below answered "later" for the frame `prepare` offered at `now`.
`Link::deferred` marks it (`LinkEffect.markDeferred`); the RFC log grows by
one deferral at the link's time (`Ev.deferred`), and what crossed records
the "later" at the call's time. The outputs the deferral delays (`Waits`:
a solicitation, a Duplicate Address Detection solicitation or an
advertisement at the same time) each make one frame down, which asks the
layer below for the device. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

/-- An owed ring of no frames holds no advertisement. -/
theorem owedNds_len_zero {s : lm.State} (h : s.owed_len = 0#usize) :
    owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) = [] := by
  rw [h]
  simp [ringElems, owedNds]

/-- A frame down the link reads as asked of the layer below for the device. -/
theorem asks_frame (rq : fictionet_interface_frames.Device) (w : _root_.Link.Bytes) :
    ∃ out, linkReading.down (.unit rq out) (_root_.Link.Calls.Down.frame w) :=
  ⟨w.map _root_.Link.toWire, by
    show _root_.Link.Calls.Down.frame w =
      .frame ((w.map _root_.Link.toWire).map _root_.Link.ofWire)
    rw [List.map_map]
    congr 1
    induction w with
    | nil => rfl
    | cons x xs ih => rw [List.map_cons, ← ih]; rfl⟩

theorem deferred_keeps_top {c : _root_.Link.Calls.Config} {s' : lm.State}
    {l : List _root_.Link.Calls.Ev}
    {h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    {now : U64} (rq : fictionet_interface_frames.Device)
    (hle : min now.val (U64.max - 1) ≤ s'.now.val) (hrel : TopRel c s' l h)
    (hfresh : ∀ out ∈ owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8),
      ∀ t0 : U64, out.anycast_at = .At t0 →
        s'.now.val < t0.val + 1001 ∨ LinkEffect.deferredBefore s' s'.now = true)
    (settled : LinkLayerNdBridge.Settled s') :
    ∃ s'' es', lm.layer.deferred s' now = ok s'' ∧
      Machines.Calls.DeferredThen (_root_.Link.Calls.rfc c) linkReading (TopRel c) s'' l es' h rq now ∧
      (_root_.Link.Calls.rfc c).At ((_root_.Link.Calls.rfc c).clock l now) es' ∧
      Machines.Calls.OnTime (_root_.Link.Calls.rfc c) l es'
        ((_root_.Link.Calls.rfc c).clock l now) ((_root_.Link.Calls.rfc c).clock l now) := by
  classical
  obtain ⟨q, hrun, hkept, inv, hsol, ⟨hcap, htab⟩, hquiet, -⟩ := hrel
  have hnot : ¬ (callNow now > s'.now) := by
    intro hgt; have hlt : s'.now.val < (callNow now).val := hgt; rw [callNow_val] at hlt; omega
  have hadv : LinkEffect.advancedLink s' now = s' := by
    simp only [LinkEffect.advancedLink, LinkEffect.advancedNow, hnot, ↓reduceIte]
  have hclk : (_root_.Link.Calls.rfc c).clock l now = s'.now.val := by
    rw [clock_eq_max hrun inv now]; omega
  let N := s'.now.val
  let src : Bool := decide (∃ a, q.nd.assignedUnicast a = true)
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd N
  have hat : q.at N = q := by
    show ({ q with arp := { q.arp with clock := s'.now.val } } : _root_.Link.Calls.State) = q
    rw [← inv.clock_eq]
  let q'' : _root_.Link.Calls.State := { q with nd := { q.nd.withDeferral N src with missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q (.deferred N) q'' :=
    ⟨le_of_eq inv.clock_eq, m, hm, src, by simp [src], by rw [hat]⟩
  have inv'' : StateInv c (LinkEffect.markDeferred s') q'' :=
    inv.markDeferred src m hm.mpr hfresh
  have hkept'' := kept_extend hrun (runs_single hstep) hkept
    (xs := [.deferred (Machines.callTime now)])
    (by simp [Machines.Calls.tookBelow, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps, linkReading])
    (by simp [Machines.Calls.tookAbove, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.ups, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
    (by simp [Machines.Calls.downs, _root_.Link.Calls.rfc, Machines.Rfc.ofSteps])
  have hnod_iff : q''.nd.Overdue c N ↔ q.nd.Overdue c N := overdue_withDeferral c q.nd N src m
  have quiet'' : Quiet c (LinkEffect.markDeferred s') q'' := by
    intro _ hm'' hod
    have : m = true := hm.mpr (Or.inr (hnod_iff.mp hod))
    change m = false at hm''
    rw [this] at hm''; cases hm''
  have late'' : NsLate (LinkEffect.markDeferred s') q'' := by
    intro hd sends p hp
    change (if s'.now.val = s'.now.val then some src else q.nd.deferrals s'.now.val) = some false at hd
    simp only [↓reduceIte, Option.some.injEq] at hd
    have hnoa : ¬ ∃ a, q.nd.assignedUnicast a = true := by
      intro h; simp [src, h] at hd
    exact (nsDue_of_native inv hnoa settled (fun _ => hcap.room_for_nd) sends p hp).le
  have qnext'' : QuietNext c (LinkEffect.markDeferred s') q'' := fun hsome =>
    LinkLayerWakeProgress.not_overdue_next_of_held inv'' late''
      (fun hd => by
        change (if s'.now.val = s'.now.val then some src else q.nd.deferrals s'.now.val) = some false at hd
        simp only [↓reduceIte, Option.some.injEq] at hd
        rintro ⟨a, ha⟩
        have ha' : q.nd.assignedUnicast a = true := ha
        simp [src] at hd
        exact Bool.false_ne_true ((hd a).symm.trans ha'))
      hsome (settled.of_nd rfl rfl le_rfl)
      fun _ => hcap.room_for_nd
  have hrel'' : TopRel c (LinkEffect.markDeferred s') (l ++ [.deferred N])
      (h ++ [.deferred (Machines.callTime now)]) :=
    ⟨q'', runs_append hrun (runs_single hstep), hkept'', inv'', hsol,
      ⟨hcap.frame rfl rfl (le_refl _), htab⟩, quiet'', late'', qnext''⟩
  refine ⟨LinkEffect.markDeferred s', [.deferred N], ?_, ⟨hrel'', Or.inr ⟨.deferred N, rfl, ⟨N, rfl⟩,
    by rw [hclk]; rfl, ?_⟩⟩,
    at_of_time_eq (fun e he => by
      simp only [List.mem_singleton] at he; subst he
      exact Or.inr (by rw [hclk]; rfl)), ?_⟩
  · change fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred lm.mem s' now = _
    rw [LinkEffect.deferred_eq, hadv]
  · intro e hw
    cases e <;> simp only [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at hw <;>
      exact ⟨by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps],
          fun o ho => by
            simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ho
            subst ho
            exact asks_frame rq _⟩
  · rw [hclk]
    apply onTime_of_cleanAt (t := s'.now.val) (t' := s'.now.val) hrun (runs_single hstep) inv inv''
      hquiet (le_refl _) (le_of_eq inv.clock_eq)
    intro hcl
    obtain ⟨hnm, hnod, live, hperm, hlive⟩ := hcl
    have hm_f : m = false := by
      cases hmb : m
      · rfl
      · rcases hm.mp hmb with h1 | h1
        · rw [hnm] at h1; cases h1
        · exact absurd h1 hnod
    refine ⟨hm_f, fun hod => hnod (hnod_iff.mp hod), live, hperm, ?_⟩
    exact hlive.imp fun _ _ h => by
      simpa [q'', NdNaRel, _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.withDeferral,
        LinkEffect.markDeferred] using h

end LinkLayerTop
