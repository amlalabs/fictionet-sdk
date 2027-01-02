import IpLayer.Top.Form.MarkedAddresses

/-! # An address the link told IP is assigned stays so

`AllMarked six a`: the table has the address `a`, and each entry for it is marked as assigned. A report of the link marks
it, and only one that it is a duplicate or invalid takes the mark off. A configuration that has the address keeps the mark
(`marked_after`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {six : Whole.Six} {a : List UInt8}

/-- The table has the address `a`. -/
def Configured (six : Whole.Six) (a : List UInt8) : Prop := ∃ entry ∈ six.configured, entry.cidr.1 = a

/-- The table has `a`, and the link told IP that it is assigned. -/
structure AllMarked (six : Whole.Six) (a : List UInt8) : Prop where
  there : Configured six a
  marked : ∀ entry ∈ six.configured, entry.cidr.1 = a → entry.assigned = true

/-- No more addresses count for the host than the table has. -/
theorem assigned_le (six : Whole.Six) : six.assigned.length ≤ six.configured.length := by
  rw [Whole.Six.assigned, List.length_map, List.length_append]
  exact IpLayerSend.assigned_length_le _

/-- A report leaves the addresses of the table. -/
private theorem report_configured {b : List UInt8} (there : Configured six a) : Configured (six.report (.assigned b)) a := by
  obtain ⟨entry, here, named⟩ := there
  exact ⟨_, List.mem_map_of_mem here, by split <;> exact named⟩

/-- A report that an address is assigned keeps the marks and adds that one. -/
private theorem report_marks {b : List UInt8} (there : Configured six a) (known : AllMarked six a ∨ b = a) :
    AllMarked (six.report (.assigned b)) a := by
  refine ⟨report_configured there, fun _ here named => ?_⟩
  obtain ⟨entry, there, rfl⟩ := List.mem_map.mp here
  by_cases same : entry.cidr.1 = b
  · rw [ite_eq_left same]
  · rw [ite_eq_right same] at named ⊢
    exact (known.resolve_right fun is => same (named.trans is.symm)).marked entry there named

/-- A configuration keeps the marks of the addresses it has. -/
private theorem commit_marks {change : IpCommit} {gateway4 : U32} {q : Whole.State} (fits : change.Fits gateway4 q)
    (here : Configured change.six a) (marked : AllMarked q.six a) : AllMarked change.six a := by
  refine ⟨here, fun entry inside named => ?_⟩
  have flags := congrArg Prod.fst (fits.flags entry inside)
  rw [named, sixFlags] at flags
  cases found : q.six.configured.find? fun old => decide (old.cidr.1 = a) with
  | none =>
    obtain ⟨old, was, is⟩ := marked.there
    exact absurd is (by simpa using List.find?_eq_none.mp found old was)
  | some old =>
    rw [found] at flags
    exact flags.trans (marked.marked old (List.mem_of_find?_eq_some found) (by simpa using List.find?_some found))

/-- A message is lost about a packet or a datagram, not about a report of the link. -/
private theorem loses_report {cfg : HostConfig} {ch : Whole.Choices} {q q' : Whole.State} {lost : Whole.Lost} {no : Machines.Storage.Refusal}
    (loses : Whole.Loses cfg ch q no lost q') (report : StackBoundary.AddressReport) :
    .linkAddress report ∉ ipNativeRoutedBelow c₀ (.evolved (.normal (.refused lost no))) := by
  cases lost with
  | answer => exact fun inside => by cases List.mem_singleton.mp inside; exact loses.1
  | _ => exact nofun

/-- A step that is no configuration leaves the table's entries as they were, or as the one report it takes has them. -/
private theorem step_table {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (other : ∀ change, e ≠ .evolved (.commit change)) :
    (st'.q.six.configured = st.q.six.configured ∧ ∀ report, .linkAddress report ∉ ipNativeRoutedBelow c₀ e) ∨
      ∃ report, ipNativeRoutedBelow c₀ e = [.linkAddress report] ∧
        st'.q.six.configured = (st.q.six.report report).configured := by
  cases e with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact .inl ⟨rfl, nofun⟩
  | inHost => exact .inl ⟨congrArg _ step.keeps_table.1, nofun⟩
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact .inl ⟨rfl, nofun⟩
    | some =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .inl ⟨rfl, nofun⟩
  | evolved ev =>
    have step := step.1
    cases ev with
    | commit => exact absurd rfl (other _)
    | normal ev =>
      obtain ⟨⟨-, _, ⟨_, host, rfl⟩, rfl⟩, same⟩ := step
      cases ev with
      | linkAddress report =>
        refine .inr ⟨report, rfl, ?_⟩
        rcases host with ⟨still, rfl⟩ | ⟨differs, _, -, rfl⟩
        · exact still.symm
        · exact absurd (congrArg Whole.Six.configured same) differs
      | refused => exact .inl ⟨congrArg _ same, loses_report host.2⟩
      | _ => exact .inl ⟨congrArg _ same, nofun⟩
    | configuredReconfig6 ev =>
      obtain ⟨⟨-, made⟩, _, _, _, moved⟩ := step
      rcases moved with ⟨_, rfl, rfl⟩ | ⟨report, rfl, rfl⟩
      · exact .inl ⟨by rw [made]; rfl, nofun⟩
      · exact .inr ⟨report, rfl, by rw [made]; rfl⟩
    | routed ev | taken ev =>
      refine .inl ⟨congrArg _ ((IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)).1, ?_⟩
      cases ev <;> first
        | exact absurd trivial step.2.1
        | (obtain ⟨-, -, -, -, -, _, ⟨_, one, -⟩, -⟩ := step; exact one.elim)
        | (obtain ⟨-, -, -, -, -, -, _, ⟨_, one, -⟩, -⟩ := step; exact loses_report one)
        | exact nofun
    | routedWrap4 | routedWrap6 =>
      refine .inl ⟨congrArg _ ((IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)).1, ?_⟩
      first
        | obtain ⟨_, _, _, _, _, _, _, rfl, -⟩ := step; exact nofun
        | obtain ⟨_, _, _, _, rfl, -⟩ := step; exact nofun
    | _ => exact .inl ⟨congrArg _ ((IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)).1, nofun⟩

/-- **A step that has only reports of assigned addresses** keeps `a` in the table, unless it is a configuration without it,
and leaves it marked when it was or when the step takes that report. -/
private theorem step_marks {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') (there : Configured st.q.six a)
    (plain : ∀ report, .linkAddress report ∈ ipNativeRoutedBelow c₀ e → ∃ b, report = .assigned b)
    (commits : ∀ change, e = .evolved (.commit change) → Configured change.six a) :
    Configured st'.q.six a ∧
      (AllMarked st.q.six a ∨ .linkAddress (.assigned a) ∈ ipNativeRoutedBelow c₀ e → AllMarked st'.q.six a) := by
  by_cases commit : ∃ change, e = .evolved (.commit change)
  · obtain ⟨change, rfl⟩ := commit
    obtain ⟨fits, rfl⟩ := step.1
    exact ⟨commits _ rfl, fun known => commit_marks fits (commits _ rfl) (known.resolve_right List.not_mem_nil)⟩
  unfold Configured at there ⊢
  rcases step_table step fun change is => commit ⟨change, is⟩ with ⟨same, none_⟩ | ⟨report, below, same⟩
  · rw [same]
    refine ⟨there, fun known => ?_⟩
    have marked := known.resolve_right (none_ _)
    exact ⟨by rw [Configured, same]; exact there, by rw [same]; exact marked.marked⟩
  · obtain ⟨b, rfl⟩ := plain report (by rw [below]; exact List.mem_singleton_self _)
    rw [same]
    refine ⟨report_configured there, fun known => ?_⟩
    have marked := report_marks (b := b) there (known.imp_right fun here => by rw [below] at here; cases List.mem_singleton.mp here; rfl)
    exact ⟨by rw [Configured, same]; exact marked.there, by rw [same]; exact marked.marked⟩

/-- **An address in the table, marked before some steps or reported assigned in them, is marked after them**, when each
configuration among them has it and the link reports none of its addresses as a duplicate or invalid. -/
theorem marked_after {more : List IpNativeRoutedEv} (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) more st')
    (there : Configured st.q.six a)
    (plain : ∀ report, .linkAddress report ∈ more.flatMap (ipNativeRoutedBelow c₀) → ∃ b, report = .assigned b)
    (commits : ∀ change, .evolved (.commit change) ∈ more → Configured change.six a)
    (known : AllMarked st.q.six a ∨ .linkAddress (.assigned a) ∈ more.flatMap (ipNativeRoutedBelow c₀)) :
    AllMarked st'.q.six a := by
  suffices Configured st'.q.six a ∧
      (AllMarked st.q.six a ∨ .linkAddress (.assigned a) ∈ more.flatMap (ipNativeRoutedBelow c₀) → AllMarked st'.q.six a) from
    this.2 known
  clear known
  induction runs with
  | nil same => subst same; exact ⟨there, (·.resolve_right List.not_mem_nil)⟩
  | snoc _ step ih =>
    simp only [List.flatMap_append, List.flatMap_singleton, List.mem_append, List.mem_singleton] at plain commits ⊢
    have ⟨there, kept⟩ := ih (fun _ here => plain _ (.inl here)) fun _ here => commits _ (.inl here)
    have ⟨there', kept'⟩ := step_marks step there (fun _ here => plain _ (.inr here)) fun _ is => commits _ (.inr is.symm)
    exact ⟨there', fun known => kept' (by tauto)⟩

#print axioms marked_after

end IpLayerTop
