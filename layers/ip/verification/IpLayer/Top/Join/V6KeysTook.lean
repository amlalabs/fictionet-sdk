import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.Runs
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.StepPaths
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.HostStep

/-! # An IPv6 reassembly of a run started with an IPv6 packet from below

Only `frag6` and `completeReasmFrag6` put an IPv6 key in the reassembly table. The first takes an IPv6 packet from
below (`TakesV6`), the second needs an IPv6 reassembly that is there. Every other event keeps the table's
entries, drops some, or (`frag4`) adds an IPv4 key. So in every state a run of `Whole.wholeAnyIds4` reaches, each IPv6
reassembly is there because the run took an IPv6 packet from below
(`runs_v6_key_took`). -/

open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

/-- The event takes an IPv6 packet from below. -/
def TakesV6 (H : Whole.Hosts) (ch : Whole.Choices) (e : Whole.Ev) : Prop :=
  ∃ p g, (Whole.wholeAnyIds4 H ch).below e = [.input (.ipv6 p g)]

/-- Each entry of the reassembly table after a step was there before, or
has an IPv4 key, or the step took an IPv6 packet from below, or it kept a packet put together from an IPv6
reassembly that was there. -/
theorem hostStep_reasm_entry {H : Whole.Hosts} {ch : Whole.Choices} {q0 q1 : Whole.State}
    {e : Whole.Ev} (hstep : Whole.HostStepAnyIds4 H ch q0 e q1) :
    ∀ kr ∈ q1.reasm, kr ∈ q0.reasm ∨ (∃ s d pr i, kr.1 = .v4 s d pr i) ∨ TakesV6 H ch e ∨
      ∃ from_ ∈ q0.reasm, ∃ s d i, from_.1 = .v6 s d i := by
  by_cases hre : e.Reconfig
  · intro kr hm
    rw [(hstep.reconfig_frame hre).1] at hm
    exact Or.inl hm
  obtain ⟨q2, hstep, rfl⟩ := hstep
  change ∀ kr ∈ q2.reasm, _
  replace hstep := (Whole.hostStep_iff hre).1 hstep
  cases e with
  | frag4 now p link =>
    obtain ⟨r', hf⟩ := step_frag4_facts hstep
    intro kr hmem
    rcases hf.next_state with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
      rw [hq1] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmf | rfl
      · exact Or.inl (List.mem_filter.mp hmf).1
      · exact Or.inr (Or.inl ⟨_, _, _, _, rfl⟩))
  | frag6 now p g pos fld =>
    obtain ⟨r', hf⟩ := step_frag6_facts hstep
    intro kr hmem
    rcases hf.next_state with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
      rw [hq1] at hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hmf | rfl
      · exact Or.inl (List.mem_filter.mp hmf).1
      · exact Or.inr (Or.inr (Or.inl ⟨p, g, rfl⟩)))
  | completeReasmFrag6 now k p g pos fld =>
    obtain ⟨r, _, _, _, _, there, key, _, _, _, _, _, _, _, _⟩ := hstep
    exact fun _ _ => Or.inr (Or.inr (Or.inr ⟨(k, r), there, key⟩))
  | discardOverlap4 _ _ _ =>
    obtain ⟨facts⟩ := step_discard_overlap4_facts hstep
    intro kr hm; rw [facts.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | completeReasm4 _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm_icmp4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | dropReasm4 _ =>
    obtain ⟨hf⟩ := step_drop_reasm4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | expireReasm4 _ _ _ =>
    obtain ⟨_, hf⟩ := step_expire_reasm4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | completeReasm6 _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | completeReasmIcmp6 _ _ _ _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm_icmp6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm_reject6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | dropReasm6 _ =>
    obtain ⟨hf⟩ := step_drop_reasm6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | setLoopback _ | setAnyIp _ =>
    simp only [Whole.Step] at hstep; subst hstep; intro kr hm; exact Or.inl hm
  | setReassemblyTimeout _ _ =>
    rw [FictionetSpec.Ip.Host.Whole.step_setReassemblyTimeout hstep]; intro kr hm; exact Or.inl hm
  | releaseHeld _ _ _ =>
    obtain ⟨hf⟩ := step_release_held_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | expireReasm6 _ _ _ =>
    obtain ⟨_, hf⟩ := step_expire_reasm6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl (List.mem_filter.mp hm).1
  | dropFull4 _ _ _ =>
    have hf := step_drop_full4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | recv4 _ _ _ =>
    have hf := step_recv4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | dropFull6 _ _ _ =>
    obtain ⟨_, hf⟩ := step_drop_full6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | recv6 _ _ _ =>
    have hf := step_recv6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | send4Unsent _ _ _ _ _ _ _ =>
    have hf := step_send4_unsent_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | send6Unsent _ _ _ _ _ _ =>
    have hf := step_send6_unsent_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | send4Refused _ _ _ _ =>
    have hf := step_send4_refused_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | send6Refused _ _ =>
    have hf := step_send6_refused_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | errorBack _ _ =>
    have hf := step_error_back_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | maxSizes _ _ _ =>
    have hf := step_max_sizes_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | reject6 _ _ _ _ _ =>
    have hf := step_reject6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | icmp4 _ _ _ _ _ _ =>
    obtain ⟨_, _, hf⟩ := step_icmp4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | icmp6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, hf⟩ := step_icmp6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | handBack4 _ _ _ _ _ =>
    have hf := step_hand_back4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | handBack6 _ _ _ _ _ =>
    have hf := step_hand_back6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | send4 _ _ _ _ _ _ =>
    obtain ⟨_, hf⟩ := step_send4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | send6 _ _ _ _ =>
    obtain ⟨_, _, hf⟩ := step_send6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | out _ f =>
    obtain ⟨_, _, hf⟩ := step_out_facts hstep
    have hq1 : if _ then _ else _ := hf.next_state
    have hqr : q2.reasm = q0.reasm := by
      split_ifs at hq1 <;> [rw [hq1]; (obtain ⟨_, _, _, hq1'⟩ := hq1; rw [hq1'])]
    intro kr hm; rw [hqr] at hm; exact Or.inl hm
  | outUnsent _ _ =>
    obtain ⟨_, hf⟩ := step_out_unsent_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | outTooBig _ _ =>
    obtain ⟨_, hf⟩ := step_out_too_big_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact Or.inl hm
  | setAcquiring4 _ | linkMtu _ | linkAddress _ | setGateway4 _ _ =>
    intro kr hm; rw [hstep] at hm; exact Or.inl hm
  | linkUnreachable _ | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
    obtain ⟨_, _, hq1⟩ := hstep
    intro kr hm; rw [hq1] at hm; exact Or.inl hm
  | pathTooBig _ _ =>
    obtain ⟨_, _, _, hq1⟩ := hstep
    intro kr hm; rw [hq1] at hm; exact Or.inl hm
  | age _ _ _ =>
    obtain ⟨_, _, hq1⟩ := hstep
    intro kr hm; rw [hq1] at hm; exact Or.inl hm

/-- **Every IPv6 reassembly of a run came from an IPv6 packet from below**:
in every state a run of `Whole.wholeAnyIds4` reaches, an entry of the reassembly
table with an IPv6 key has an event of the run before it that took an IPv6
packet from below. -/
theorem runs_v6_key_took (H : Whole.Hosts) (ch : Whole.Choices) :
    ∀ {l : List Whole.Ev} {q : Whole.State}, IpLayerRuns.Runs H ch l q →
      ∀ kr ∈ q.reasm, (∃ s d i, kr.1 = .v6 s d i) → ∃ e ∈ l, TakesV6 H ch e := by
  intro l q hrun
  induction hrun with
  | nil hinit =>
    intro kr hmem
    rw [hinit.1.fields.reasm_nil] at hmem; cases hmem
  | @snoc l0 q0 q1 e _ hstep ih =>
    intro kr hmem h6
    rcases hostStep_reasm_entry hstep kr hmem with old | ⟨s, d, pr, i, h4⟩ | took | ⟨from_, there, key⟩
    · obtain ⟨e', he', t⟩ := ih kr old h6
      exact ⟨e', List.mem_append_left _ he', t⟩
    · obtain ⟨_, _, _, h6'⟩ := h6
      rw [h4] at h6'
      cases h6'
    · exact ⟨e, List.mem_append_right _ (List.mem_singleton_self e), took⟩
    · obtain ⟨e', he', t⟩ := ih from_ there key
      exact ⟨e', List.mem_append_left _ he', t⟩

#print axioms hostStep_reasm_entry
#print axioms runs_v6_key_took

end IpLayerTop
