import StackProofs.Top.Glue.PollEntryIpTaken
import IpLayer.Top.Join.V6KeysTook

/-! The silent events before the end of an IPv6 reassembly end no IPv4 reassembly: they leave
every open one as it was, an end takes one away, and only an arriving fragment opens one. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- A step that takes no datagram in opens no reassembly. -/
theorem step_reasm_of_below_nil {H : Whole.Hosts} {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State}
    {e : Whole.Ev} (step : Whole.Step cfg ch q e q') (none_ : (Whole.whole H ch).below e = []) :
    ∀ kr ∈ q'.reasm, kr ∈ q.reasm := by
  have hstep := step
  have hre : ¬ e.Reconfig := Whole.not_reconfig_of_below_nil (H := H) (ch := ch) none_
  cases e with
  | frag4 | frag6 | evictReasm4 | evictReasm6 | discardOverlap4 => cases none_
  | completeReasm4 _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm_icmp4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | dropReasm4 _ =>
    obtain ⟨hf⟩ := step_drop_reasm4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | expireReasm4 _ _ _ =>
    obtain ⟨_, hf⟩ := step_expire_reasm4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | completeReasm6 _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | completeReasmIcmp6 _ _ _ _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm_icmp6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨hf⟩ := step_complete_reasm_reject6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | dropReasm6 _ =>
    obtain ⟨hf⟩ := step_drop_reasm6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | releaseHeld _ _ _ =>
    obtain ⟨hf⟩ := step_release_held_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | expireReasm6 _ _ _ =>
    obtain ⟨_, hf⟩ := step_expire_reasm6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact (List.mem_filter.mp hm).1
  | recv4 _ _ _ =>
    have hf := step_recv4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | recv6 _ _ _ =>
    have hf := step_recv6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | send4Unsent _ _ _ _ _ _ _ =>
    have hf := step_send4_unsent_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | send6Unsent _ _ _ _ _ _ =>
    have hf := step_send6_unsent_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | send4Refused _ _ _ _ =>
    have hf := step_send4_refused_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | send6Refused _ _ =>
    have hf := step_send6_refused_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | errorBack _ _ =>
    have hf := step_error_back_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | maxSizes _ _ _ =>
    have hf := step_max_sizes_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | reject6 _ _ _ _ _ =>
    have hf := step_reject6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | icmp4 _ _ _ _ _ _ =>
    obtain ⟨_, _, hf⟩ := step_icmp4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | icmp6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, hf⟩ := step_icmp6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | handBack4 _ _ _ _ _ =>
    have hf := step_hand_back4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | handBack6 _ _ _ _ _ =>
    have hf := step_hand_back6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | send4 _ _ _ _ _ _ =>
    obtain ⟨_, hf⟩ := step_send4_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | send6 _ _ _ _ =>
    obtain ⟨_, _, hf⟩ := step_send6_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | out _ f =>
    obtain ⟨_, _, hf⟩ := step_out_facts hstep
    have hq1 : if _ then _ else _ := hf.next_state
    have hqr : q'.reasm = q.reasm := by
      split_ifs at hq1 <;> [rw [hq1]; (obtain ⟨_, _, _, hq1'⟩ := hq1; rw [hq1'])]
    intro kr hm; rw [hqr] at hm; exact hm
  | outUnsent _ _ =>
    obtain ⟨_, hf⟩ := step_out_unsent_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | outTooBig _ _ =>
    obtain ⟨_, hf⟩ := step_out_too_big_facts hstep
    intro kr hm; rw [hf.state_eq] at hm; exact hm
  | linkUnreachable _ | setAcquiring4 _ | setLoopback _ | setAnyIp _ | linkMtu _ | linkAddress _ =>
    intro kr hm; rw [hstep] at hm; exact hm
  | setReassemblyTimeout _ _ =>
    obtain ⟨_, ⟨_, hq1⟩ | ⟨_, hq1⟩⟩ := hstep <;> intro kr hm <;> rw [hq1] at hm <;> exact hm
  | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
    obtain ⟨_, _, hq1⟩ := hstep
    intro kr hm; rw [hq1] at hm; exact hm
  | pathTooBig _ _ =>
    obtain ⟨_, _, _, hq1⟩ := hstep
    intro kr hm; rw [hq1] at hm; exact hm
  | age _ _ _ =>
    obtain ⟨_, _, hq1⟩ := hstep
    intro kr hm; rw [hq1] at hm; exact hm

#print axioms step_reasm_of_below_nil

end StackGlue.Poll
