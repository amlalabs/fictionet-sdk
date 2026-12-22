import StackProofs.Top.Glue.PollEntryLinkConfigSpec
import StackProofs.Top.Glue.PollEntryRoutesLinkFactor
import LinkLayer.Top.Nd.Bridge
import LinkLayer.Step.Driven.Plan.PullsEnd

/-! # Actual Link-to-IP report-path replay under `LinkConfigRel` (Lane 10b part 1)

Proves that any IPv6-capable Ethernet link state under the evolving
`LinkConfigRel c₀` (including after arbitrary direct `address4`, live
`set_ipv4_broadcasts`, and unchanged-clock `request6` configuration updates):
1. Keeps pending Link-to-IP reports in `s.owed_up` aligned in exact FIFO order
   with `cs.state.nd.owedUp` (`linkConfigRel_pending_reports_agree`).
2. Replays every `linkTakes.pull` and `linkTakes.refused` step through the real
   Link-to-IP report path (`linkReading`), strictly lowering `pullsLeft` on every
   `.Up` notice (`linkConfigRel_pull_step`).
3. Terminates under iterated `linkTakes.pull` drain (`LinkPullDrain`), delivering
   every queued notice into `h₁` in FIFO order until `s'.owed_up_len = 0#usize`
   (`linkConfigRel_drain_pending_reports`).
4. Preserves the exact head Link-to-IP answer and remaining FIFO order across a
   live `Link.set_ipv4_broadcasts` update followed by `linkTakes.pull`
   (`linkConfigRel_broadcast_change_then_pull_report`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

open LinkLayerForm

namespace StackGlue.Poll

/-- Pending Link-to-IP reports in `s.owed_up` match `cs.state.nd.owedUp` in exact FIFO order. -/
theorem linkConfigRel_pending_reports_agree {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hrel : LinkConfigRel c₀ s g₁ h₁) :
    ∃ cs, LinkConfigRelBody c₀ s g₁ h₁ cs ∧
      cs.state.nd.owedUp = (linkPendingReports s).map readOwedUp := by
  obtain ⟨cs, body⟩ := hrel
  exact ⟨cs, body, LinkConfigRel.pending_reports_eq body⟩

private theorem link_pull_nothing_owed_up_len_zero
    {s s' : StackDriven.LinkState} {now : U64}
    (hpull : StackDriven.Prepare.linkTakes.pull s now = ok (.Nothing, s')) :
    s'.owed_up_len = 0#usize := by
  dsimp only [StackDriven.Prepare.linkTakes,
    Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple] at hpull
  unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull at hpull
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true
  · simp only [hfast, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hpull
    obtain ⟨-, rfl⟩ := hpull
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hfast
    exact hfast.1.1
  · simp only [hfast, Bool.false_eq_true, ↓reduceIte] at hpull
    unfold Link.pull_owed at hpull
    obtain ⟨s1, _, hpull⟩ := Library.bind_ok_inv hpull
    obtain ⟨s2, _, hpull⟩ := Library.bind_ok_inv hpull
    obtain ⟨s3, _, hpull⟩ := Library.bind_ok_inv hpull
    by_cases hzero : s3.owed_up_len = 0#usize
    · simp only [hzero, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hpull
      obtain ⟨-, rfl⟩ := hpull
      exact hzero
    · simp only [hzero, ↓reduceIte] at hpull
      obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
      obtain ⟨item, _, hpull⟩ := Library.bind_ok_inv hpull
      obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
      obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
      obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
      obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
      cases item with
      | Address _ => cases (Library.ok_pair_inj hpull).1
      | Parameters _ => cases (Library.ok_pair_inj hpull).1
      | Unreachable _ _ =>
        obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
        obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
        cases (Library.ok_pair_inj hpull).1
      | Unreachable4 _ =>
        obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
        obtain ⟨_, _, hpull⟩ := Library.bind_ok_inv hpull
        cases (Library.ok_pair_inj hpull).1

/-- Any state under `LinkConfigRel c₀` (including after arbitrary live broadcast
updates, `address4`, and `request6`) replays actual `linkTakes.pull` and
`linkTakes.refused` steps through the real Link-to-IP report path (`linkReading`),
strictly lowering `pullsLeft` on every `.Up` notice. -/
theorem linkConfigRel_pull_step {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s g₁ h₁) :
    ∃ p s' es, StackDriven.Prepare.linkTakes.pull s now = ok (p, s') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      LinkConfigRel c₀ s' (g₁ ++ es) (h₁ ++ Machines.Calls.pulled p) ∧
      (∀ x, p = .Up x →
        pullsLeft now s' < pullsLeft now s ∧
        ∀ why, ∃ s'' es', StackDriven.Prepare.linkTakes.refused s' now why = ok s'' ∧
          LinkConfigRel c₀ s'' (g₁ ++ es ++ es') (h₁ ++ [.up (.record x), .above (.refusal why)])) := by
  obtain ⟨cs, body⟩ := hrel
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true
  · refine ⟨.Nothing, s, [], ?_, Or.inl rfl, ⟨cs, by simpa [Machines.Calls.pulled] using body⟩,
      fun _ hc => by cases hc⟩
    dsimp only [StackDriven.Prepare.linkTakes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hfast, ↓reduceIte]
  · let deps := LinkLayerNdBridge.topDeps (effectiveConfig c₀ cs)
    obtain ⟨p, s', es, q', post⟩ := pull_owed_spec deps body.inv body.solicit_at now
    have hpull : StackDriven.Prepare.linkTakes.pull s now = ok (p, s') := by
      dsimp only [StackDriven.Prepare.linkTakes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      exact post.run
    have hcap' : ResolutionCapacity s' :=
      LinkLayerWakeProgress.pull_preserves_resolution_capacity body.inv body.cap_fresh.1 hpull
    have hnowLe : s.now.val ≤ s'.now.val := by rw [post.now_eq]; exact le_max_left _ _
    have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t :=
      LinkLayerProgress.no_deferred_of_below_nil (List.flatMap_eq_nil_iff.mp post.below_nil)
    obtain ⟨es_all, qf, body'⟩ :=
      body.normal_extend (xs := Machines.Calls.pulled p) post.runs
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;>
          simpa [Machines.Calls.pulled, Machines.Calls.tookBelow] using post.below_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;>
          simpa [Machines.Calls.pulled, Machines.Calls.tookAbove] using post.above_nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩
            · rw [post.up_out]; exact .nil
            · rw [post.up_out]; exact .cons rfl .nil)
        (by rcases post.cases with rfl | ⟨x, rfl⟩ <;> (rw [post.down_nil]; exact .nil))
        post.inv post.solicit_at hcap' hnowLe hnodef
        (by rw [post.now_eq]; exact post.clean)
    refine ⟨p, s', es_all.map LinkConfigEv.normal, hpull, post.cases,
      ⟨{ cs with state := qf }, body'⟩, ?_⟩
    intro x hpEq
    subst hpEq
    refine ⟨pullsLeft_lowers body.inv body.cap_fresh.1 hpull, ?_⟩
    intro why
    have hrf := refused_spec body'.inv now why
    have hrun_t : Machines.Rfc.Runs (fun z => z = qf)
        (_root_.Link.Calls.Step (effectiveConfig c₀ { cs with state := qf })) [.station .taken] qf :=
      runs_single hrf.step
    obtain ⟨es_r, qr, body''⟩ :=
      body'.normal_extend (xs := [.above (.refusal why)]) hrun_t
        (by simp [Machines.Calls.tookBelow, hrf.below_nil])
        (by simp [Machines.Calls.tookAbove, hrf.above_eq, linkReading])
        (by simp [Machines.Calls.ups, hrf.up_nil])
        (by simp [Machines.Calls.downs, hrf.down_nil])
        hrf.inv body'.solicit_at body'.cap_fresh.1 (le_refl _)
        (fun e he _ => by simp at he; subst he; intro hc; cases hc)
        id
    refine ⟨s', es_r.map LinkConfigEv.normal, hrf.refused_ok, ⟨{ cs with state := qr }, ?_⟩⟩
    simpa [Machines.Calls.pulled, List.append_assoc] using body''

/-- Inductive trace witnessing iterated native `linkTakes.pull` drain at fixed `now`
producing Link-to-IP notices `reports` in FIFO order until `pull` returns `.Nothing`. -/
inductive LinkPullDrain (now : U64) :
    StackDriven.LinkState → StackDriven.LinkState →
      List (fictionet_interface_packets.ToIp (Slice U8)) → Prop where
  | stop {s s' : StackDriven.LinkState} :
      StackDriven.Prepare.linkTakes.pull s now = ok (.Nothing, s') →
      LinkPullDrain now s s' []
  | step {s s₁ s₂ : StackDriven.LinkState} {x : fictionet_interface_packets.ToIp (Slice U8)}
      {rest : List (fictionet_interface_packets.ToIp (Slice U8))} :
      StackDriven.Prepare.linkTakes.pull s now = ok (.Up x, s₁) →
      LinkPullDrain now s₁ s₂ rest →
      LinkPullDrain now s s₂ (x :: rest)

/-- Iterated `linkTakes.pull` drain at fixed `now` terminates from any `LinkConfigRel c₀`
state (strictly decreasing `pullsLeft`), replays every queued Link-to-IP notice through
the actual report path into `h₁`, and ends with `s'.owed_up_len = 0#usize`. -/
theorem linkConfigRel_drain_pending_reports {c₀ : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s g₁ h₁) :
    ∃ s' es reports,
      LinkPullDrain now s s' reports ∧
      LinkConfigRel c₀ s' (g₁ ++ es) (h₁ ++ reports.map (fun x => .up (.record x))) ∧
      s'.owed_up_len = 0#usize := by
  have hMain : ∀ (n : Nat) (s : StackDriven.LinkState) (g₁ : List LinkConfigEv) (h₁ : LinkCrossed),
      pullsLeft now s ≤ n → LinkConfigRel c₀ s g₁ h₁ →
      ∃ s' es reports,
        LinkPullDrain now s s' reports ∧
        LinkConfigRel c₀ s' (g₁ ++ es) (h₁ ++ reports.map (fun x => .up (.record x))) ∧
        s'.owed_up_len = 0#usize := by
    intro n
    induction n with
    | zero =>
      intro s g₁ h₁ hle hrel
      obtain ⟨p, s₁, es₁, hpull, hcases, hrel₁, hup⟩ := linkConfigRel_pull_step now hrel
      rcases hcases with rfl | ⟨x, rfl⟩
      · exact ⟨s₁, es₁, [], .stop hpull, by simpa [Machines.Calls.pulled] using hrel₁,
          link_pull_nothing_owed_up_len_zero hpull⟩
      · have hlt := (hup x rfl).1
        omega
    | succ k ih =>
      intro s g₁ h₁ hle hrel
      obtain ⟨p, s₁, es₁, hpull, hcases, hrel₁, hup⟩ := linkConfigRel_pull_step now hrel
      rcases hcases with rfl | ⟨x, rfl⟩
      · exact ⟨s₁, es₁, [], .stop hpull, by simpa [Machines.Calls.pulled] using hrel₁,
          link_pull_nothing_owed_up_len_zero hpull⟩
      · have hlt := (hup x rfl).1
        obtain ⟨s₂, es₂, rest, hdrain, hrel₂, hzero⟩ :=
          ih s₁ (g₁ ++ es₁) (h₁ ++ Machines.Calls.pulled (.Up x)) (by omega) hrel₁
        refine ⟨s₂, es₁ ++ es₂, x :: rest, .step hpull hdrain, ?_, hzero⟩
        simpa [Machines.Calls.pulled, List.append_assoc] using hrel₂
  exact hMain (pullsLeft now s) s g₁ h₁ (le_refl _) hrel

/-- End-to-end replay witness: applying a live `Link.set_ipv4_broadcasts` update
(changing effective station broadcasts at unchanged clock) followed by `linkTakes.pull`
preserves `LinkConfigRel c₀` and delivers the exact same head Link-to-IP answer `p`
and remaining pending report FIFO order as pulling before the broadcast update. -/
theorem linkConfigRel_broadcast_change_then_pull_report {c₀ : _root_.Link.Calls.Config}
    {s t : StackDriven.LinkState} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    {bs : Slice U32} {p : layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (hrel : LinkConfigRel c₀ s g₁ h₁)
    (hPos : s.owed_up_len ≠ 0#usize)
    (hNoDue : ¬ (s.now ≥ s.due)) (hNoArp : ¬ (s.now ≥ s.arp_due))
    (hPullBefore : StackDriven.Prepare.linkTakes.pull s s.now = ok (p, t))
    (hNoArpAfter : ∀ s', Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' →
      ¬ (s'.now ≥ s'.arp_due)) :
    ∃ s' t' es₁ es₂,
      Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      s'.now = s.now ∧
      linkPendingReports s' = linkPendingReports s ∧
      StackDriven.Prepare.linkTakes.pull s' s'.now = ok (p, t') ∧
      linkPendingReports t' = linkPendingReports t ∧
      LinkConfigRel c₀ t' (g₁ ++ es₁ ++ es₂) (h₁ ++ Machines.Calls.pulled p) := by
  obtain ⟨s', hBcast, hrel1⟩ := LinkConfigRel.set_ipv4_broadcasts_step hrel bs
  obtain ⟨hKeeps, hNowEq, hRepEq⟩ := link_set_ipv4_broadcasts_keeps_parts hBcast
  have hNdEq : s'.nd = s.nd := (set_ipv4_broadcasts_keeps hBcast).2.2.2.1
  obtain ⟨t', hPullAfter, hRemEq⟩ :=
    link_pull_preserves_head_report
      (hKeeps .medium (by decide)) hNdEq
      (hKeeps .owedUp (by decide)) (hKeeps .owedUpStart (by decide))
      (hKeeps .owedUpLen (by decide)) (hKeeps .upwardNotices (by decide))
      hNowEq (hKeeps .due (by decide)) hPos hNoDue hNoArp (hNoArpAfter s' hBcast) hPullBefore
  obtain ⟨p', t'', es₂, hPullStep, _, hrel2, _⟩ := linkConfigRel_pull_step s'.now hrel1
  obtain ⟨hpEq, htEq⟩ := Library.ok_pair_inj (hPullAfter.symm.trans hPullStep)
  subst hpEq; subst htEq
  exact ⟨s', t',
    [.directSetIpv4Broadcasts ((bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4)],
    es₂, hBcast, hNowEq, hRepEq, hPullAfter, hRemEq, hrel2⟩

#print axioms linkConfigRel_pending_reports_agree
#print axioms linkConfigRel_pull_step
#print axioms linkConfigRel_drain_pending_reports
#print axioms linkConfigRel_broadcast_change_then_pull_report

end StackGlue.Poll
