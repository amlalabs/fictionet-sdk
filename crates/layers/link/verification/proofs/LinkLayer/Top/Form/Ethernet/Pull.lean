import LinkLayer.Lemmas.ResCap.Prepare
import LinkLayer.Step.Driven.Plan.PullsEnd
import LinkLayer.Top.Form.Ethernet.Rel
import LinkLayer.Top.Nd.Bridge

/-! # Reports to IP on Ethernet with IPv6

The reports the link owes IP are those the log owes, in order. `pull` gives the first one, and repeated
pulls give them all and end. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open Machines Machines.Calls
open LinkLayerState LinkLayerTop LinkLayerArp LinkLayerNdCore LinkLayerNdBridge LinkDriven LinkEffect

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

/-- Pending Link-to-IP reports in `s.owed_up` match `cs.state.nd.owedUp` in exact FIFO order. -/
theorem linkConfigRel_pending_reports_agree {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (hrel : LinkConfigRel c₀ s g₁ h₁) :
    ∃ cs, LinkConfigRelBody c₀ s g₁ h₁ cs ∧
      cs.state.nd.owedUp = (linkPendingReports s).map readOwedUp := by
  obtain ⟨cs, body⟩ := hrel
  exact ⟨cs, body, LinkConfigRel.pending_reports_eq body⟩

/-- Any state under `LinkConfigRel c₀` (including after arbitrary live broadcast
updates, `address4`, and `request6`) replays actual `lm.takes.pull` and
`lm.takes.refused` steps through the real Link-to-IP report path (`linkReading`),
strictly lowering `pullsLeft` on every `.Up` notice. -/
theorem linkConfigRel_pull_step {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s g₁ h₁) :
    ∃ p s' es, lm.takes.pull s now = ok (p, s') ∧
      (p = .Nothing ∨ ∃ x, p = .Up x) ∧
      LinkConfigRel c₀ s' (g₁ ++ es) (h₁ ++ Machines.Calls.pulled p) ∧
      (∀ x, p = .Up x →
        pullsLeft now s' < pullsLeft now s ∧
        ∀ why, ∃ s'' es', lm.takes.refused s' now why = ok s'' ∧
          LinkConfigRel c₀ s'' (g₁ ++ es ++ es') (h₁ ++ [.up (.record x), .above (.refusal why)])) := by
  obtain ⟨cs, body⟩ := hrel
  by_cases hfast : ((s.owed_up_len = 0#usize) && (now < s.due) && (now < s.arp_due)) = true
  · refine ⟨.Nothing, s, [], ?_, Or.inl rfl, ⟨cs, by simpa [Machines.Calls.pulled] using body⟩,
      fun _ hc => by cases hc⟩
    dsimp only [_root_.Link.Calls.LinkMemory.takes,
      Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
    unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
    simp only [hfast, ↓reduceIte]
  · let deps := LinkLayerNdBridge.topDeps (lm := lm) (effectiveConfig c₀ cs)
    obtain ⟨p, s', es, q', post⟩ := pull_owed_spec deps body.inv body.solicit_at now
    have hpull : lm.takes.pull s now = ok (p, s') := by
      dsimp only [_root_.Link.Calls.LinkMemory.takes,
        Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple]
      unfold Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.pull
      simp only [hfast, Bool.false_eq_true, ↓reduceIte]
      exact post.run
    have hcap' : ResolutionCapacity s' :=
      LinkLayerWakeProgress.pull_preserves_resolution_capacity body.inv body.cap_fresh.1 hpull
    have hnowLe : s.now.val ≤ s'.now.val := by rw [post.now_eq]; exact le_max_left _ _
    have hnodef : ∀ e ∈ es, ∀ t, e ≠ .deferred t :=
      LinkLayerProgress.no_deferred_of_below_nil (List.flatMap_eq_nil_iff.mp post.below_nil)
    obtain ⟨es_all, qf, body', -⟩ :=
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
        (by rw [post.now_eq]; exact post.clean) post.puts
    refine ⟨p, s', es_all.map LinkConfigEv.normal, hpull, post.cases,
      ⟨{ cs with state := qf }, body'⟩, ?_⟩
    intro x hpEq
    subst hpEq
    refine ⟨pullsLeft_lowers body.inv hpull, ?_⟩
    intro why
    have hrf := refused_spec body'.inv now why
    have hrun_t : Machines.Rfc.Runs (fun z => z = qf)
        (_root_.Link.Calls.Step (effectiveConfig c₀ { cs with state := qf })) [.station .taken] qf :=
      runs_single hrf.step
    have hkept'' : Machines.Calls.Kept (linkConfigRfc c₀) linkReading
        (g₁ ++ es_all.map LinkConfigEv.normal ++ [.normal (.station .taken)])
        (h₁ ++ [.up (.record x), .above (.refusal why)]) := by
      simpa [Machines.Calls.pulled, List.append_assoc] using
        linkConfigKept_extend_normal body'.runs hrun_t body'.kept
          (xs := [.above (.refusal why)])
          (by simp [Machines.Calls.tookBelow, hrf.below_nil])
          (by simp [Machines.Calls.tookAbove, hrf.above_eq, linkReading])
          (by simp [Machines.Calls.ups, hrf.up_nil])
          (by simp [Machines.Calls.downs, hrf.down_nil])
    exact ⟨s', [.normal (.station .taken)], hrf.refused_ok,
      ⟨{ cs with state := qf },
        { body' with
          runs := by simpa using linkConfigRuns_append_normal body'.runs hrun_t
          kept := hkept''
          plain := body'.plain.event }⟩⟩

private theorem owes_nothing_after_pull {s s' : lm.State} {now : U64}
    (ran : lm.takes.pull s now = ok (.Nothing, s')) : s'.owed_up_len = 0#usize := by
  rcases pull_nothing_read lm.mem s now ran with ⟨none_, _, rfl⟩ | owed
  · exact none_
  · obtain ⟨_, _, _, none_⟩ := pull_owed_nothing lm.mem s now owed
    exact none_

/-- Inductive trace witnessing iterated native `lm.takes.pull` drain at fixed `now`
producing Link-to-IP notices `reports` in FIFO order until `pull` returns `.Nothing`. -/
inductive LinkPullDrain (now : U64) :
    lm.State → lm.State →
      List (fictionet_interface_packets.ToIp (Slice U8)) → Prop where
  | stop {s s' : lm.State} :
      lm.takes.pull s now = ok (.Nothing, s') →
      LinkPullDrain now s s' []
  | step {s s₁ s₂ : lm.State} {x : fictionet_interface_packets.ToIp (Slice U8)}
      {rest : List (fictionet_interface_packets.ToIp (Slice U8))} :
      lm.takes.pull s now = ok (.Up x, s₁) →
      LinkPullDrain now s₁ s₂ rest →
      LinkPullDrain now s s₂ (x :: rest)

/-- Iterated `lm.takes.pull` drain at fixed `now` terminates from any `LinkConfigRel c₀`
state (strictly decreasing `pullsLeft`), replays every queued Link-to-IP notice through
the actual report path into `h₁`, and ends with `s'.owed_up_len = 0#usize`. -/
theorem linkConfigRel_drain_pending_reports {c₀ : _root_.Link.Calls.Config}
    {s : lm.State} {g₁ : List LinkConfigEv} {h₁ : LinkCrossed}
    (now : U64) (hrel : LinkConfigRel c₀ s g₁ h₁) :
    ∃ s' es reports,
      LinkPullDrain now s s' reports ∧
      LinkConfigRel c₀ s' (g₁ ++ es) (h₁ ++ reports.map (fun x => .up (.record x))) ∧
      s'.owed_up_len = 0#usize := by
  have hMain : ∀ (n : Nat) (s : lm.State) (g₁ : List LinkConfigEv) (h₁ : LinkCrossed),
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
          owes_nothing_after_pull hpull⟩
      · have hlt := (hup x rfl).1
        omega
    | succ k ih =>
      intro s g₁ h₁ hle hrel
      obtain ⟨p, s₁, es₁, hpull, hcases, hrel₁, hup⟩ := linkConfigRel_pull_step now hrel
      rcases hcases with rfl | ⟨x, rfl⟩
      · exact ⟨s₁, es₁, [], .stop hpull, by simpa [Machines.Calls.pulled] using hrel₁,
          owes_nothing_after_pull hpull⟩
      · have hlt := (hup x rfl).1
        obtain ⟨s₂, es₂, rest, hdrain, hrel₂, hzero⟩ :=
          ih s₁ (g₁ ++ es₁) (h₁ ++ Machines.Calls.pulled (.Up x)) (by omega) hrel₁
        refine ⟨s₂, es₁ ++ es₂, x :: rest, .step hpull hdrain, ?_, hzero⟩
        simpa [Machines.Calls.pulled, List.append_assoc] using hrel₂
  exact hMain (pullsLeft now s) s g₁ h₁ (le_refl _) hrel

end LinkLayerForm
