import LinkLayer.Inv.State.Quiet
import LinkLayer.Lemmas.Progress.KeepsDeferrals
import LinkLayer.Top.Deps.Macros

/-! # `Quiet` across a call that records no deferral

A call whose events record no deferral keeps `Quiet`: at a later time the
RFC state records no deferral there; at the same time a "later" recorded now
was recorded before the call, so nothing was overdue then, the RFC state
owed no dropped advertisement, and the call's `SettledAt` step keeps nothing
overdue. A call's events record no deferral when what it took from below
holds no "later" (`no_deferred_of_below`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

theorem Quiet.of_clean {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q q' : _root_.Link.Calls.State} {es : List _root_.Link.Calls.Ev}
    (hrun_es : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q')
    (inv : StateInv c s q) (quiet : Quiet c s q)
    (hnow : s.now.val ≤ s'.now.val)
    (hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t)
    (hclean : SettledAt c s q s'.now.val → SettledAt c s' q' s'.now.val) :
    Quiet c s' q' := by
  intro hsome hm'
  have hm : q.nd.missedDeadline = false := by
    cases h : q.nd.missedDeadline
    · rfl
    · rw [LinkLayerProgress.runs_missedDeadline_mono hrun_es h] at hm'; cases hm'
  rw [LinkLayerProgress.runs_keeps_deferrals hrun_es hnodef] at hsome
  have heq := inv.deferral_at_now hnow hsome
  rw [heq] at hsome
  have hnod := quiet hsome hm
  obtain ⟨live, hperm, hlive⟩ := inv.no_dropped_of_deferral hsome hm
  exact (hclean ⟨hm, heq ▸ hnod, live, hperm, hlive⟩).2.1

/-- What a call took from below holds no "later" unless it holds a deferral. -/
theorem later_not_tookBelow :
    ∀ (done xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)),
      (∀ t, Machines.Calls.Ev.deferred t ∉ xs) →
      _root_.Link.Calls.Below.later ∉ Machines.Calls.tookBelow linkReading done xs
  | _, [], _ => by simp [Machines.Calls.tookBelow]
  | done, e :: es, h => by
    simp only [Machines.Calls.tookBelow, List.mem_append, not_or]
    refine ⟨?_, later_not_tookBelow _ es (fun t ht => h t (List.mem_cons_of_mem _ ht))⟩
    cases e with
    | deferred t => exact absurd List.mem_cons_self (h t)
    | below b => cases b; simp [linkReading]
    | unsent _ => simp [linkReading]
    | failed _ | waiting _ =>
      change _root_.Link.Calls.Below.later ∉ ([] : List _root_.Link.Calls.Below)
      simp
    | _ => simp

/-- The events of a call that took no "later" from below record no deferral. -/
theorem no_deferred_of_below {c : _root_.Link.Calls.Config} {es : List _root_.Link.Calls.Ev}
    {h xs : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)}
    (hb : es.flatMap (_root_.Link.Calls.rfc c).below = Machines.Calls.tookBelow linkReading h xs)
    (hxs : ∀ t, Machines.Calls.Ev.deferred t ∉ xs) :
    ∀ e ∈ es, ∀ t, e ≠ .deferred t := by
  rintro e he t rfl
  have hmem : _root_.Link.Calls.Below.later ∈ es.flatMap (_root_.Link.Calls.rfc c).below :=
    List.mem_flatMap.mpr ⟨_, he, by simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps]⟩
  rw [hb] at hmem
  exact later_not_tookBelow h xs hxs hmem

/-- What `pull` hands over holds no "later". -/
theorem deferred_not_mem_pulled (p) (t) : (Machines.Calls.Ev.deferred t : (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) ∉ Machines.Calls.pulled p := by
  cases p <;> simp [Machines.Calls.pulled]

/-- What `arrive` answers holds no "later". -/
theorem deferred_not_mem_answer (a) (t) : (Machines.Calls.Ev.deferred t : (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) ∉ Machines.Calls.answer a := by
  cases a <;> simp [Machines.Calls.answer]

end LinkLayerTop
