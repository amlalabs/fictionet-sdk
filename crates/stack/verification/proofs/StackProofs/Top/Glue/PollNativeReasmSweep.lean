import StackProofs.Top.Glue.PollEntryIpNativeHeaderBase
import StackProofs.Top.Glue.PollEntryIpConfiguredEvolvedV4Hop
import IpLayer.Lemmas.V4.Timeout
import IpLayer.Top.Error4.Key
import IpLayer.Top.Routed.PathsHop
import IpLayer.Top.Error4.TimeExceeded
import IpLayer.Top.Routed.At

/-! What the ends of reassemblies at their deadline leave of the native IP state and the model. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_core fictionet_layer_ip
open IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The datagram `k` has a reassembly, or no IPv6 one is past its deadline at `t`: a fragment of an IPv4 `k`
that arrives at `t` ends no IPv6 reassembly, so it owes no ICMPv6 error. -/
abbrev NoSweep6 (q : Whole.State) (k : Key) (t : Nat) : Prop :=
  (∃ r, (k, r) ∈ q.reasm) ∨ ∀ e ∈ q.reasm, (∃ source destination id, e.1 = .v6 source destination id) → t < e.2.deadline

/-- The state after the reassemblies of `ends` ended at `eff`: each stood in the table past its
deadline. Nothing else of the table's shape or of the model changed but what those ends owe. -/
structure ReasmSweep {im : IpMemory} (eff : Nat) (s : StackDriven.IpState im) (st : IpEvolvedState)
    (s' : StackDriven.IpState im) (st' : IpEvolvedState) (ends : List (Nat × Key)) : Prop where
  count : s'.reasm.count = s.reasm.count
  data_max : s'.reasm.data_max = s.reasm.data_max
  holding : s'.reasm.holding = s.reasm.holding
  settings : st' = { st with q := st'.q }
  sent4 : st'.q.sent4 = st.q.sent4
  reasm_subset : ∀ e ∈ st'.q.reasm, e ∈ st.q.reasm
  /-- What is not past its deadline stays. -/
  kept : ∀ e ∈ st.q.reasm, eff < e.2.deadline → e ∈ st'.q.reasm
  ended : ∀ x ∈ ends, ∃ k r, x = (eff, k) ∧ (k, r) ∈ st.q.reasm ∧ r.deadline ≤ eff
  /-- Only the end of an IPv6 reassembly moves the limit on the rate of ICMPv6 errors. -/
  limit_last : (∀ x ∈ ends, ∀ source destination id, x ≠ (eff, .v6 source destination id)) →
    s'.host.limit.last = s.host.limit.last

variable {im : IpMemory} {eff : Nat} {s s1 s2 : StackDriven.IpState im} {st st1 st2 : IpEvolvedState}

/-- Events at `t` that show no other layer anything (`quiet`), and the state after them. -/
structure SilentRun {im : IpMemory} {Ev : Type} (step : IpEvolvedState → Ev → IpEvolvedState → Prop)
    (quiet : Ev → Prop) (t : Nat) (s : StackDriven.IpState im) (st : IpEvolvedState)
    (s1 : StackDriven.IpState im) (q0 : Whole.State) (pre : List Ev) : Prop where
  runs : Machines.Rfc.Runs (· = st) step pre { st with q := q0 }
  quiet : ∀ ev ∈ pre, quiet ev
  none_ended : pre = [] → s1 = s ∧ q0 = st.q
  now_eq : pre ≠ [] → s1.host.now.val = t

/-- What the expiry before a fragment of the datagram `k` does at `t`, event by event. `pre` ends
reassemblies past their deadline: that of `k` alone when there is one, and otherwise all that are due.
`named` is the reassembly an event ends. -/
structure KeyEnds {im : IpMemory} {Ev : Type} (step : IpEvolvedState → Ev → IpEvolvedState → Prop)
    (quiet : Ev → Prop) (named : Ev → Option (Nat × Key)) (k : Key) (t : Nat)
    (s : StackDriven.IpState im) (st : IpEvolvedState) (s1 : StackDriven.IpState im) (q0 : Whole.State)
    (pre : List Ev) : Prop extends SilentRun step quiet t s st s1 q0 pre where
  ended : ∀ x ∈ pre.filterMap named, ∃ k' r, x = (t, k') ∧ (k', r) ∈ st.q.reasm ∧ r.deadline ≤ t
  /-- Every other reassembly stays, unless `k` has none and that one is past its deadline. -/
  kept : ∀ e ∈ st.q.reasm, e.1 ≠ k → (∃ r, (k, r) ∈ st.q.reasm) ∨ t < e.2.deadline → e ∈ q0.reasm
  own : (∃ r, (k, r) ∈ st.q.reasm) → pre = [] ∨ ∃ ev, pre = [ev] ∧ named ev = some (t, k)
  /-- No reassembly of `k` is left past its deadline. -/
  unexpired : ∀ r, (k, r) ∈ q0.reasm → t < r.deadline
  /-- When `k` had no reassembly, every one past its deadline ended. -/
  none_due : (∀ r, (k, r) ∉ st.q.reasm) → ∀ e ∈ q0.reasm, t < e.2.deadline

/-- What happens before a fragment is put into a reassembly: it is dropped first (`dropped`) and nothing
ends, or the expiry runs. -/
def FragmentEnds {im : IpMemory} {Ev : Type} (step : IpEvolvedState → Ev → IpEvolvedState → Prop)
    (quiet : Ev → Prop) (named : Ev → Option (Nat × Key)) (dropped : Prop) (k : Key) (t : Nat)
    (s : StackDriven.IpState im) (st : IpEvolvedState) (s1 : StackDriven.IpState im) (q0 : Whole.State)
    (pre : List Ev) : Prop :=
  (dropped ∧ pre = [] ∧ s1 = s ∧ q0 = st.q) ∨ KeyEnds step quiet named k t s st s1 q0 pre

section KeyEnds

variable {Ev : Type} {step : IpEvolvedState → Ev → IpEvolvedState → Prop} {quiet : Ev → Prop}
  {named : Ev → Option (Nat × Key)} {k : Key} {t : Nat} {q0 : Whole.State} {pre : List Ev}

theorem SilentRun.nil : SilentRun step quiet t s st s st.q [] :=
  ⟨.nil rfl, fun _ no => (nomatch no), fun _ => ⟨rfl, rfl⟩, fun no => absurd rfl no⟩

/-- In both cases the events, if any, are silent ends at `t`. -/
theorem FragmentEnds.run {dropped : Prop} (ends : FragmentEnds step quiet named dropped k t s st s1 q0 pre) :
    SilentRun step quiet t s st s1 q0 pre := by
  rcases ends with ⟨_, rfl, rfl, rfl⟩ | ends
  · exact .nil
  · exact ends.toSilentRun

/-- The expiry never sets the clock back, nor past `t`. -/
theorem KeyEnds.clock (ends : KeyEnds step quiet named k t s st s1 q0 pre) (le : s.host.now.val ≤ t) :
    s.host.now.val ≤ s1.host.now.val ∧ s1.host.now.val ≤ t := by
  by_cases no : pre = []
  · rw [(ends.none_ended no).1]; exact ⟨Nat.le_refl _, le⟩
  · rw [ends.now_eq no]; exact ⟨le, Nat.le_refl _⟩

end KeyEnds

end StackGlue.Poll
