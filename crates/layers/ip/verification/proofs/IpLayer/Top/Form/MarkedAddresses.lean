import IpLayer.Top.Form.TableMoves
import IpLayer.Top.Runs.Routed

/-! # Which IPv6 addresses the link told IP are assigned

`Marked six a`: the table has the address `a` with the link's word that it is assigned. IP holds only such addresses
(`marked_of_assigned`). A step marks an address only by a report of the link that it takes from below (`IpNativeRoutedStep.marked`),
so an address marked after a run and not before was reported in it (`marked_of_runs`). And IP holds only marked addresses at
every step of a run that begins with none (`held_marked`). -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {c₀ : Config} {st st' : IpEvolvedState} {a : List UInt8}

/-- The link told IP that its address `a` is assigned, and took that back by no later report. -/
def Marked (six : Whole.Six) (a : List UInt8) : Prop := ∃ entry ∈ six.configured, entry.cidr.1 = a ∧ entry.assigned = true

theorem marked_of_assigned {six : Whole.Six} (held : ∃ cidr ∈ six.assigned, cidr.1 = a) : Marked six a := by
  obtain ⟨_, here, rfl⟩ := held
  obtain ⟨entry, there, rfl⟩ := List.mem_map.mp here
  rcases List.mem_append.mp there with there | there <;>
  · obtain ⟨there, flags⟩ := List.mem_filter.mp there
    exact ⟨entry, there, rfl, (Bool.and_eq_true_iff.mp flags).1⟩

/-- Only a report that an address is assigned marks it. -/
private theorem marked_of_report {six : Whole.Six} {ev : Whole.Ev} (marked : Marked (sixAfterReport six ev) a) :
    Marked six a ∨ ev = .linkAddress (.assigned a) := by
  have flagged {f : Whole.SixEntry → Whole.SixEntry} (same : ∀ entry, (f entry).cidr = entry.cidr)
      (less : ∀ entry, (f entry).assigned = true → entry.assigned = true)
      (marked : Marked { six with configured := six.configured.map f } a) : Marked six a := by
    obtain ⟨_, here, named, assigned⟩ := marked
    obtain ⟨entry, there, rfl⟩ := List.mem_map.mp here
    exact ⟨entry, there, same entry ▸ named, less entry assigned⟩
  cases ev with
  | linkAddress report =>
    cases report with
    | assigned b =>
      by_cases same : b = a
      · exact .inr (same ▸ rfl)
      obtain ⟨_, here, named, assigned⟩ := marked
      obtain ⟨entry, there, rfl⟩ := List.mem_map.mp here
      split at named
      next own => exact absurd (own.symm.trans named) same
      · rw [ite_eq_right ‹_›] at assigned
        exact .inl ⟨entry, there, named, assigned⟩
    | duplicate | invalid =>
      exact .inl (flagged (fun _ => by split <;> rfl) (fun _ => by split <;> first | exact id | exact (absurd · Bool.false_ne_true)) marked)
    | deprecated | preferred =>
      exact .inl (flagged (fun _ => by split <;> rfl) (fun _ => by split <;> exact id) marked)
  | _ => exact .inl marked

/-- A step leaves the table alone, commits one, or enters what the link reported. -/
private theorem IpNativeRoutedStep.table {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') :
    st'.q.six = st.q.six ∨ (∃ change, e = .evolved (.commit change) ∧ change.Fits st.gateway4 st.q ∧ st'.q.six = change.six) ∨
      ∃ ev, ipNativeRoutedBelow c₀ e = ipEvolvedBelow c₀ (.normal ev) ∧ ∃ n, let six := sixAfterReport st.q.six ev
        st'.q.six = { six with held := six.assigned.take n } := by
  cases e with
  | orderedExpire4 => obtain ⟨_, _, _, _, _, _, rfl⟩ := step; exact .inl rfl
  | inHost => exact .inl step.keeps_table.1
  | routedRedirect4 _ k =>
    cases k with
    | none => obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := step; exact .inl rfl
    | some =>
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := step
      exact .inl rfl
  | evolved ev =>
    have step := step.1
    cases ev with
    | normal => exact .inl step.2
    | commit change => obtain ⟨fits, rfl⟩ := step; exact .inr (.inl ⟨change, rfl, fits, rfl⟩)
    | configuredReconfig6 ev _ _ _ six =>
      obtain ⟨⟨-, made⟩, _, _, _, moved⟩ := step
      have table : st'.q.six = six := by rcases moved with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
      exact .inr (.inr ⟨ev, rfl, _, by rw [table, made]⟩)
    | _ => exact .inl ((IpEvolvedStep.move step).keeps_table (by simp) (by simp) (by simp)).1

/-- **A step marks an address only by a report of the link that it is assigned.** -/
theorem IpNativeRoutedStep.marked {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (marked : Marked st'.q.six a) :
    Marked st.q.six a ∨ .linkAddress (.assigned a) ∈ ipNativeRoutedBelow c₀ e := by
  obtain same | ⟨change, -, fits, same⟩ | ⟨ev, below, _, same⟩ := step.table <;> rw [same] at marked
  · exact .inl marked
  · obtain ⟨entry, here, rfl, assigned⟩ := marked
    have flags := congrArg Prod.fst (fits.flags entry here)
    dsimp only at flags
    rw [assigned, sixFlags] at flags
    cases found : st.q.six.configured.find? fun old => decide (old.cidr.1 = entry.cidr.1) with
    | none => rw [found] at flags; cases flags
    | some old =>
      rw [found] at flags
      exact .inl ⟨old, List.mem_of_find?_eq_some found, by simpa using List.find?_some found, flags.symm⟩
  · rw [below]
    exact (marked_of_report marked).imp_right fun is => by rw [is]; exact List.mem_singleton_self _

/-- A step leaves IP with only marked addresses held, when it had only such before. -/
private theorem IpNativeRoutedStep.held_marked {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st')
    (held : ∀ cidr ∈ st.q.six.held, Marked st.q.six cidr.1) : ∀ cidr ∈ st'.q.six.held, Marked st'.q.six cidr.1 := by
  have taken {n : Nat} (is : st'.q.six.held = st'.q.six.assigned.take n) :
      ∀ cidr ∈ st'.q.six.held, Marked st'.q.six cidr.1 := fun _ here =>
    marked_of_assigned ⟨_, List.mem_of_mem_take (is ▸ here), rfl⟩
  obtain same | ⟨_, -, fits, same⟩ | ⟨_, -, _, same⟩ := step.table
  · exact same ▸ held
  · exact taken (same ▸ fits.held_assigned)
  · exact taken (by rw [same]; rfl)

/-- **IP holds only addresses that the link told it are assigned**, after any run that begins with no address. -/
theorem held_marked {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}
    (runs : IpNativeRoutedRuns c₀ e4 g4 g6 six₀ log st) (none_ : six₀.table.held = []) :
    ∀ cidr ∈ st.q.six.held, Marked st.q.six cidr.1 := by
  induction log using List.reverseRecOn generalizing st with
  | nil =>
    obtain ⟨_, -, -, -, -, -, -, ⟨six, -⟩, -⟩ := ipNativeRoutedRuns_nil_inv runs
    intro _ here
    rw [six] at here
    cases none_ ▸ (here : _ ∈ six₀.table.held)
  | append_singleton log e ih => obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv runs; exact step.held_marked (ih runs)

private theorem cidrs_after_report (six : Whole.Six) (ev : Whole.Ev) :
    (sixAfterReport six ev).configured.map (·.cidr) = six.configured.map (·.cidr) := by
  cases ev with
  | linkAddress report =>
    cases report <;> exact (List.map_map ..).trans (List.map_congr_left fun _ _ => by dsimp only [Function.comp]; split <;> rfl)
  | _ => rfl

/-- **What is true of each address of the tables committed is true of those IP holds**, after any run that begins with no address.
-/
theorem held_of_commits {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}
    {P : List UInt8 → Prop} (runs : IpNativeRoutedRuns c₀ e4 g4 g6 six₀ log st)
    (none_ : six₀.table.configured = [] ∧ six₀.table.held = [])
    (commits : ∀ {change gateway q}, .evolved (.commit change) ∈ log → change.Fits gateway q →
      ∀ cidr ∈ change.six.configured.map (·.cidr), P cidr.1) :
    ∀ cidr ∈ st.q.six.held, P cidr.1 := by
  have configured : ∀ cidr ∈ st.q.six.configured.map (·.cidr), P cidr.1 := by
    induction log using List.reverseRecOn generalizing st with
    | nil =>
      obtain ⟨_, -, -, -, -, -, -, ⟨six, -⟩, -⟩ := ipNativeRoutedRuns_nil_inv runs
      rw [show st.q.six.configured = [] by rw [six]; exact none_.1]
      exact List.forall_mem_nil _
    | append_singleton log e ih =>
      obtain ⟨_, runs, step⟩ := ipNativeRoutedRuns_snoc_inv runs
      have before := ih runs fun inside => commits (List.mem_append_left _ inside)
      obtain same | ⟨change, rfl, fits, same⟩ | ⟨ev, -, _, same⟩ := step.table <;> rw [same]
      · exact before
      · exact commits (by simp) fits
      · exact fun cidr there => before cidr ((congrArg (cidr ∈ ·) (cidrs_after_report _ ev)).mp there)
  intro cidr here
  obtain ⟨entry, there, is, -⟩ := held_marked runs none_.2 cidr here
  exact is ▸ configured _ (List.mem_map_of_mem there)

/-- While each table committed has no address, IP holds none. -/
theorem held_none {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}
    (runs : IpNativeRoutedRuns c₀ e4 g4 g6 six₀ log st) (none_ : six₀.table.configured = [] ∧ six₀.table.held = [])
    (commits : ∀ change, .evolved (.commit change) ∈ log → change.six.configured = []) : st.q.six.held = [] :=
  List.eq_nil_iff_forall_not_mem.mpr <| held_of_commits (P := fun _ => False) runs none_ fun inside _ _ there => by
    rw [commits _ inside] at there; cases there

/-- Each address IP holds has sixteen octets. -/
theorem held_sixteen {e4 : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix} {log : List IpNativeRoutedEv}
    (runs : IpNativeRoutedRuns c₀ e4 g4 g6 six₀ log st) (none_ : six₀.table.configured = [] ∧ six₀.table.held = []) :
    ∀ cidr ∈ st.q.six.held, cidr.1.length = 16 :=
  held_of_commits (P := (·.length = 16)) runs none_ fun _ fits _ there => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.mp (fits.networks ▸ there)
    exact length_natBytes 16 _

/-- An address marked after the steps `more`, and not before them, was reported in them. -/
theorem marked_of_runs {more : List IpNativeRoutedEv} (runs : Machines.Rfc.Runs (· = st) (IpNativeRoutedStep c₀) more st')
    (marked : Marked st'.q.six a) :
    Marked st.q.six a ∨ .linkAddress (.assigned a) ∈ more.flatMap (ipNativeRoutedBelow c₀) := by
  induction runs with
  | nil same => exact .inl (same ▸ marked)
  | snoc _ step ih =>
    rw [List.flatMap_append, List.mem_append]
    rcases step.marked marked with old | new
    · exact (ih old).imp_right .inl
    · exact .inr (.inr (by simpa using new))

end IpLayerTop
