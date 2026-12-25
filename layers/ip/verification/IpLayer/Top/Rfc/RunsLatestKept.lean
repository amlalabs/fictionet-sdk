import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Lemmas.V4.EndSlot
import IpLayer.Lemmas.V6.EndSlot
import IpLayer.Step.Send
import IpLayer.Step.V4.Refused
import IpLayer.Step.V6.Icmp
import IpLayer.Lemmas.SpecFields.HostState
import IpLayer.Lemmas.SpecFields.StepArrive
import IpLayer.Lemmas.SpecFields.StepPaths
import IpLayer.Lemmas.SpecFields.StepReasm4
import IpLayer.Lemmas.SpecFields.StepReasm6
import IpLayer.Lemmas.SpecFields.StepSend
import IpLayer.Lemmas.SpecFields.HostStep

/-! # Lemmas on `Runs`, `latest`, `Kept` and `ReasmV6Inv`

This file: `runs_append_list`, the `latest_*` lemmas, `runs_reasm_first_le_latest`,
`reasmV6Inv_of_step`, `IpEv`, `kept_step`, `kept_offered`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerReassemble
open IpLayerSend IpLayerV4 IpLayerV6
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}
open scoped Classical

/-! ## Pure `Runs`, `latest`, `Kept`, and `ReasmV6Inv` helpers -/

theorem runs_append_list {Q E : Type} {init : Q → Prop} {step : Q → E → Q → Prop}
    {l es : List E} {q q' : Q}
    (h1 : Machines.Rfc.Runs init step l q) (h2 : Machines.Rfc.Runs (· = q) step es q') :
    Machines.Rfc.Runs init step (l ++ es) q' := by
  induction h2 with
  | nil heq => subst heq; simpa using h1
  | snoc _ hstep ih =>
    rw [← List.append_assoc]
    exact .snoc ih hstep

theorem latest_append {E B U W D : Type} (r : Machines.Rfc E B U W D) (l es : List E) :
    r.latest (l ++ es) = max (r.latest l) (r.latest es) := by
  induction l with
  | nil => simp [Machines.Rfc.latest]
  | cons e l ih =>
    simp only [List.cons_append, Machines.Rfc.latest, ih, Nat.max_assoc]

theorem latest_singleton_none {E B U W D : Type} (r : Machines.Rfc E B U W D) (e : E)
    (h : r.time e = none) : r.latest [e] = 0 := by
  simp [Machines.Rfc.latest, h]

theorem latest_singleton_some {E B U W D : Type} (r : Machines.Rfc E B U W D) (e : E) (t : Nat)
    (h : r.time e = some t) : r.latest [e] = t := by
  simp [Machines.Rfc.latest, h]

private theorem latest_all_none {E B U W D : Type} (r : Machines.Rfc E B U W D) (es : List E)
    (hall : ∀ e ∈ es, r.time e = none) : r.latest es = 0 := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
    simp only [Machines.Rfc.latest, hall e List.mem_cons_self, Option.getD_none,
      ih (fun x hx => hall x (List.mem_cons_of_mem _ hx))]
    rfl

theorem latest_all_some {E B U W D : Type} (r : Machines.Rfc E B U W D) (es : List E) (t : Nat)
    (hall : ∀ e ∈ es, r.time e = some t) (hne : es ≠ []) : r.latest es = t := by
  induction es with
  | nil => exact absurd rfl hne
  | cons e rest ih =>
    have he := hall e List.mem_cons_self
    simp only [Machines.Rfc.latest, he, Option.getD_some]
    cases rest with
    | nil => simp [Machines.Rfc.latest]
    | cons e2 rest2 =>
      rw [ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) (List.cons_ne_nil _ _)]
      exact Nat.max_self t

theorem runs_reasm_first_le_latest (H : Whole.Hosts) (ch : Whole.Choices) :
    ∀ {l : List Whole.Ev} {q : Whole.State},
      IpLayerRuns.Runs H ch l q →
      ∀ kr ∈ q.reasm, kr.2.first ≤ (Whole.wholeAnyIds4 H ch).latest l := by
  intro l q hrun
  induction hrun with
  | nil hinit =>
    intro kr hmem
    rw [hinit.1.fields.reasm_nil] at hmem; cases hmem
  | snoc hprev hstep ih =>
    rename_i l0 q0 q1 e
    have hle_prev : (Whole.wholeAnyIds4 H ch).latest l0 ≤ (Whole.wholeAnyIds4 H ch).latest (l0 ++ [e]) := by
      rw [latest_append]; exact Nat.le_max_left _ _
    by_cases hre : e.Reconfig
    · intro kr hm
      rw [(hstep.reconfig_frame hre).1] at hm
      exact le_trans (ih kr hm) hle_prev
    obtain ⟨q2, hstep, rfl⟩ := hstep
    change ∀ kr ∈ q2.reasm, _
    replace hstep := (Whole.hostStep_iff hre).1 hstep
    cases e with
    | frag4 now p link =>
      obtain ⟨r', hf⟩ := step_frag4_facts hstep
      intro kr hmem
      have hnow_le : now ≤ (Whole.wholeAnyIds4 H ch).latest (l0 ++ [.frag4 now p link]) := by
        rw [latest_append, latest_singleton_some _ _ now rfl]; exact Nat.le_max_right _ _
      rcases hf.next_state with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
        rw [hq1] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmf | rfl
        · exact le_trans (ih kr (List.mem_filter.mp hmf).1) hle_prev
        · rcases hf.entry with ⟨_, rfl⟩ | ⟨r0, hm0, _, _, rfl⟩
          · exact hnow_le
          · exact le_trans (ih (_, r0) hm0) hle_prev)
    | frag6 now p g pos fld =>
      obtain ⟨r', hf⟩ := step_frag6_facts hstep
      intro kr hmem
      have hnow_le : now ≤ (Whole.wholeAnyIds4 H ch).latest (l0 ++ [.frag6 now p g pos fld]) := by
        rw [latest_append, latest_singleton_some _ _ now rfl]; exact Nat.le_max_right _ _
      rcases hf.next_state with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
        rw [hq1] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmf | rfl
        · exact le_trans (ih kr (List.mem_filter.mp hmf).1) hle_prev
        · rcases hf.entry with ⟨_, rfl⟩ | ⟨r0, hm0, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact hnow_le
          · exact le_trans (ih (_, r0) hm0) hle_prev
          · exact le_trans (ih (_, r0) hm0) hle_prev)
    | completeReasmFrag6 now k p g pos fld =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, kept⟩ := hstep
      obtain ⟨r', hf⟩ := step_frag6_facts kept
      intro kr hmem
      have hnow_le : now ≤ (Whole.wholeAnyIds4 H ch).latest (l0 ++ [.completeReasmFrag6 now k p g pos fld]) := by
        rw [latest_append, latest_singleton_some _ _ now rfl]; exact Nat.le_max_right _ _
      have before : ∀ e ∈ q0.reasm.filter (fun e => decide (e.1 ≠ k)), e.2.first ≤ (Whole.wholeAnyIds4 H ch).latest l0 :=
        fun e inside => ih e (List.mem_filter.mp inside).1
      rcases hf.next_state with ⟨_, hq1⟩ | ⟨_, hq1⟩ <;> (
        rw [hq1] at hmem
        simp only [List.mem_append, List.mem_singleton] at hmem
        rcases hmem with hmf | rfl
        · exact le_trans (before kr (List.mem_filter.mp hmf).1) hle_prev
        · rcases hf.entry with ⟨_, rfl⟩ | ⟨r0, hm0, _, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩
          · exact hnow_le
          · exact le_trans (before (_, r0) hm0) hle_prev
          · exact le_trans (before (_, r0) hm0) hle_prev)
    | discardOverlap4 _ _ _ =>
      obtain ⟨facts⟩ := step_discard_overlap4_facts hstep
      intro entry present
      rw [facts.state_eq] at present
      exact le_trans (ih entry (List.mem_filter.mp present).1) hle_prev
    | completeReasm4 _ _ _ _ =>
      obtain ⟨hf⟩ := step_complete_reasm4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasmIcmp4 _ _ _ _ _ _ _ =>
      obtain ⟨hf⟩ := step_complete_reasm_icmp4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | dropReasm4 _ =>
      obtain ⟨hf⟩ := step_drop_reasm4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | expireReasm4 _ _ _ =>
      obtain ⟨_, hf⟩ := step_expire_reasm4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasm6 _ _ _ _ =>
      obtain ⟨hf⟩ := step_complete_reasm6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasmIcmp6 _ _ _ _ _ _ _ =>
      obtain ⟨hf⟩ := step_complete_reasm_icmp6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | completeReasmReject6 _ _ _ _ _ _ =>
      obtain ⟨hf⟩ := step_complete_reasm_reject6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | dropReasm6 _ =>
      obtain ⟨hf⟩ := step_drop_reasm6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | releaseHeld _ _ _ =>
      obtain ⟨hf⟩ := step_release_held_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | expireReasm6 _ _ _ =>
      obtain ⟨_, hf⟩ := step_expire_reasm6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr (List.mem_filter.mp hm).1) hle_prev
    | dropFull4 _ _ _ =>
      have hf := step_drop_full4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | recv4 _ _ _ =>
      have hf := step_recv4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | dropFull6 _ _ _ =>
      obtain ⟨_, hf⟩ := step_drop_full6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | recv6 _ _ _ =>
      have hf := step_recv6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | send4Unsent _ _ _ _ _ _ _ =>
      have hf := step_send4_unsent_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | send6Unsent _ _ _ _ _ _ =>
      have hf := step_send6_unsent_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | send4Refused _ _ _ _ =>
      have hf := step_send4_refused_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | send6Refused _ _ =>
      have hf := step_send6_refused_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | errorBack _ _ =>
      have hf := step_error_back_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | maxSizes _ _ _ =>
      have hf := step_max_sizes_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | reject6 _ _ _ _ _ =>
      have hf := step_reject6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | icmp4 _ _ _ _ _ _ =>
      obtain ⟨_, _, hf⟩ := step_icmp4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | icmp6 _ _ _ _ _ _ =>
      obtain ⟨_, _, _, hf⟩ := step_icmp6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | handBack4 _ _ _ _ _ =>
      have hf := step_hand_back4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | handBack6 _ _ _ _ _ =>
      have hf := step_hand_back6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | send4 _ _ _ _ _ _ =>
      obtain ⟨_, hf⟩ := step_send4_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | send6 _ _ _ _ =>
      obtain ⟨_, _, hf⟩ := step_send6_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | out _ f =>
      obtain ⟨_, _, hf⟩ := step_out_facts hstep
      have hq1 : if _ then _ else _ := hf.next_state
      have hqr : q2.reasm = q0.reasm := by
        split_ifs at hq1 <;> [rw [hq1]; (obtain ⟨_, _, _, hq1'⟩ := hq1; rw [hq1'])]
      intro kr hm; rw [hqr] at hm; exact le_trans (ih kr hm) hle_prev
    | outUnsent _ _ =>
      obtain ⟨_, hf⟩ := step_out_unsent_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | outTooBig _ _ =>
      obtain ⟨_, hf⟩ := step_out_too_big_facts hstep
      intro kr hm; rw [hf.state_eq] at hm; exact le_trans (ih kr hm) hle_prev
    | setAcquiring4 _ | linkMtu _ | linkAddress _ | setGateway4 _ _ =>
      intro kr hm; rw [hstep] at hm; exact le_trans (ih kr hm) hle_prev
    | setLoopback _ | setAnyIp _ =>
      intro kr hm; rw [hstep] at hm; exact le_trans (ih kr hm) hle_prev
    | setReassemblyTimeout _ _ =>
      intro kr hm; rw [FictionetSpec.Ip.Host.Whole.step_setReassemblyTimeout hstep] at hm; exact le_trans (ih kr hm) hle_prev
    | linkUnreachable _ | advice _ _ | linkFailure _ | raise _ _ _ | forget _ _ =>
      obtain ⟨_, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | pathTooBig _ _ =>
      obtain ⟨_, _, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev
    | age _ _ _ =>
      obtain ⟨_, _, hq1⟩ := hstep
      intro kr hm; rw [hq1] at hm; exact le_trans (ih kr hm) hle_prev

theorem reasmV6Inv_of_step {cfg : HostConfig} {ch : Whole.Choices}
    {q q' : Whole.State} {ev : Whole.Ev}
    (hstep : Whole.Step cfg ch q ev q')
    (hnot6 : ∀ t p g pos fld, ev ≠ .frag6 t p g pos fld)
    (hnotWhole : ∀ t k p g pos fld, ev ≠ .completeReasmFrag6 t k p g pos fld)
    (hinv6 : ReasmV6Inv cfg q.reasm) :
    ReasmV6Inv cfg q'.reasm :=
  IpLayerV6.reasmV6Entries_of_step hstep hnot6 hnotWhole hinv6

private theorem forall₂_append {α β : Type} {R : α → β → Prop}
    {a1 a2 : List α} {b1 b2 : List β}
    (h1 : List.Forall₂ R a1 b1) (h2 : List.Forall₂ R a2 b2) :
    List.Forall₂ R (a1 ++ a2) (b1 ++ b2) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

abbrev IpEv :=
  Machines.Calls.Ev
    (fictionet_interface_packets.ToIp (Slice U8))
    (fictionet_interface_datagrams.Up
      (fictionet_interface_datagrams.Datagram (Slice U8))
      (fictionet_interface_datagrams.Errored (Slice U8)))
    (fictionet_interface_datagrams.IpSend U32 Unit)
    (fictionet_core.layer.PairRefusal
      (fictionet_interface_datagrams.Up
        (fictionet_interface_datagrams.Datagram (Slice U8))
        (fictionet_interface_datagrams.Errored (Slice U8)))
      (fictionet_interface_datagrams.PortUnreachable
        (fictionet_interface_datagrams.Datagram (Slice U8))))
    (fictionet_interface_packets.Frame U32)
    fictionet_interface_packets.Taken
    RfcFormIpReading.IpCall
    RfcFormIpReading.IpAnswer
    fictionet_interface_datagrams.SendRefusal

theorem kept_step {H : Whole.Hosts} {l es : List Whole.Ev} {q' : Whole.State}
    {h xs : List IpEv}
    (hrun' : IpLayerRuns.Runs H ipChoices (l ++ es) q')
    (k : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h)
    (hb : es.flatMap (Whole.wholeAnyIds4 H ipChoices).below =
      Machines.Calls.tookBelow RfcFormIpReading.ipReading h xs)
    (ha : es.flatMap (Whole.wholeAnyIds4 H ipChoices).above =
      Machines.Calls.tookAbove RfcFormIpReading.ipReading h xs)
    (hu : List.Forall₂ RfcFormIpReading.ipReading.up (Machines.Calls.ups xs)
      (es.flatMap (Whole.wholeAnyIds4 H ipChoices).up))
    (hd : List.Forall₂ RfcFormIpReading.ipReading.down (Machines.Calls.downs xs)
      (es.flatMap (Whole.wholeAnyIds4 H ipChoices).down)) :
    Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading (l ++ es) (h ++ xs) where
  allowed := ⟨q', hrun'⟩
  below := by
    rw [List.flatMap_append, k.below, Machines.Calls.tookBelow_append, List.nil_append, hb]
  above := by
    rw [List.flatMap_append, k.above, Machines.Calls.tookAbove_append, List.nil_append, ha]
  up := by
    show List.Forall₂ RfcFormIpReading.ipReading.up
      (Machines.Calls.ups (h ++ xs)) ((l ++ es).flatMap (Whole.wholeAnyIds4 H ipChoices).up)
    rw [Machines.Calls.ups_append, List.flatMap_append]
    exact forall₂_append k.up hu
  down := by
    show List.Forall₂ RfcFormIpReading.ipReading.down
      (Machines.Calls.downs (h ++ xs)) ((l ++ es).flatMap (Whole.wholeAnyIds4 H ipChoices).down)
    rw [Machines.Calls.downs_append, List.flatMap_append]
    exact forall₂_append k.down hd

theorem kept_offered {H : Whole.Hosts} {l : List Whole.Ev} {h : List IpEv}
    (b : fictionet_interface_packets.ToIp (Slice U8))
    (k : Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l h) :
    Machines.Calls.Kept (Whole.wholeAnyIds4 H ipChoices) RfcFormIpReading.ipReading l (h ++ [.offered b]) where
  allowed := k.allowed
  below := by
    rw [Machines.Calls.tookBelow_append, List.nil_append]
    simp [Machines.Calls.tookBelow, k.below]
  above := by
    rw [Machines.Calls.tookAbove_append, List.nil_append]
    simp [Machines.Calls.tookAbove, k.above]
  up := by
    rw [Machines.Calls.ups_append]
    simpa [Machines.Calls.ups, Machines.Calls.Ev.asUp, List.filterMap_cons, List.filterMap_nil] using k.up
  down := by
    rw [Machines.Calls.downs_append]
    simpa [Machines.Calls.downs, Machines.Calls.Ev.asDown, List.filterMap_cons, List.filterMap_nil] using k.down

end IpLayerTop
