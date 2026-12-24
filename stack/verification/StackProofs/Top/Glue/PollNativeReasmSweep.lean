import StackProofs.Top.Glue.PollEntryIpNativePrepareRoutes4
import IpLayer.Top.Form.Rfc

/-! What the ends of reassemblies at their deadline leave of the native IP state and the model. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_ip
open IpLayerTop
open FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

/-- The datagram `k` has a reassembly, or none at all is past its deadline at `t`: a fragment of `k` that
arrives at `t` ends no reassembly but its own. -/
abbrev NoSweep (q : Whole.State) (k : Key) (t : Nat) : Prop :=
  (∃ r, (k, r) ∈ q.reasm) ∨ ∀ e ∈ q.reasm, t < e.2.deadline

/-- The datagram `k` has a reassembly, or no IPv6 one is past its deadline at `t`: a fragment of an IPv4 `k`
that arrives at `t` ends no IPv6 reassembly, so it owes no ICMPv6 error. -/
abbrev NoSweep6 (q : Whole.State) (k : Key) (t : Nat) : Prop :=
  (∃ r, (k, r) ∈ q.reasm) ∨ ∀ e ∈ q.reasm, (∃ source destination id, e.1 = .v6 source destination id) → t < e.2.deadline

/-- The time and the key of an event that ends a reassembly at its deadline. -/
def _root_.IpLayerTop.IpEvolvedEv.reasmEnd : IpEvolvedEv → Option (Nat × Key)
  | .configuredExpire4 now k _ => some (now, k)
  | .normal (.expireReasm4 now k _) | .normal (.expireReasm6 now k _) | .routed (.expireReasm4 now k _) ..
  | .routed (.expireReasm6 now k _) .. | .taken (.expireReasm4 now k _) .. | .taken (.expireReasm6 now k _) .. =>
      some (now, k)
  | _ => none

/-- The time and the key of an event that ends a reassembly at its deadline. -/
def _root_.IpLayerTop.IpNativeRoutedEv.reasmEnd : IpNativeRoutedEv → Option (Nat × Key)
  | .evolved ev => ev.reasmEnd
  | .orderedExpire4 now k _ => some (now, k)
  | _ => none

/-- The state after the reassemblies of `ends` ended at `eff`: each stood in the table past its
deadline. Nothing else of the table's shape or of the model changed but what those ends owe. -/
structure ReasmSweep {R MB : Usize} (eff : Nat) (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (s' : StackDriven.IpState R MB) (st' : IpEvolvedState) (ends : List (Option (Nat × Key))) : Prop where
  count : s'.reasm.count = s.reasm.count
  data_max : s'.reasm.data_max = s.reasm.data_max
  holding : s'.reasm.holding = s.reasm.holding
  settings : st' = { st with q := st'.q }
  sent4 : st'.q.sent4 = st.q.sent4
  reasm_subset : ∀ e ∈ st'.q.reasm, e ∈ st.q.reasm
  /-- What is not past its deadline stays. -/
  kept : ∀ e ∈ st.q.reasm, eff < e.2.deadline → e ∈ st'.q.reasm
  ended : ∀ x ∈ ends, ∃ k r, x = some (eff, k) ∧ (k, r) ∈ st.q.reasm ∧ r.deadline ≤ eff
  /-- Only the end of an IPv6 reassembly moves the limit on the rate of ICMPv6 errors. -/
  limit_last : (∀ x ∈ ends, ∀ source destination id, x ≠ some (eff, .v6 source destination id)) →
    s'.host.limit.last = s.host.limit.last

variable {R MB : Usize} {eff : Nat} {s s1 s2 : StackDriven.IpState R MB} {st st1 st2 : IpEvolvedState}

theorem ReasmSweep.refl : ReasmSweep eff s st s st [] :=
  ⟨rfl, rfl, rfl, rfl, rfl, fun _ h => h, fun _ h _ => h, fun _ no => (nomatch no), fun _ => rfl⟩

/-- One end: the entry is taken out of the table. -/
theorem ReasmSweep.one {k : Key} {r : Reassembly} {x : Option (Nat × Key)}
    (unique : st.q.reasm.Pairwise (fun a b => a.1 ≠ b.1))
    (count : s1.reasm.count = s.reasm.count) (data_max : s1.reasm.data_max = s.reasm.data_max)
    (holding : s1.reasm.holding = s.reasm.holding) (settings : st1 = { st with q := st1.q })
    (sent4 : st1.q.sent4 = st.q.sent4) (reasm : st1.q.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k)))
    (named : x = some (eff, k)) (member : (k, r) ∈ st.q.reasm) (due : r.deadline ≤ eff)
    (limit : (∀ source destination id, k ≠ .v6 source destination id) → s1.host.limit.last = s.host.limit.last) :
    ReasmSweep eff s st s1 st1 [x] :=
  ⟨count, data_max, holding, settings, sent4, fun e h => (List.mem_filter.mp (reasm ▸ h)).1,
    fun e h later => reasm ▸ List.mem_filter.mpr ⟨h, decide_eq_true fun same => by
      obtain ⟨k', r'⟩ := e; obtain rfl : k' = k := same
      rw [IpLayerReassemble.pairwise_unique_val unique h member] at later; exact absurd later (Nat.not_lt.mpr due)⟩,
    fun y h => by rw [List.mem_singleton.mp h]; exact ⟨k, r, named, member, due⟩,
    fun only4 => limit fun source destination id same =>
      only4 x (List.mem_singleton.mpr rfl) source destination id (same ▸ named)⟩

theorem ReasmSweep.trans {ends ends' : List (Option (Nat × Key))}
    (first : ReasmSweep eff s st s1 st1 ends) (second : ReasmSweep eff s1 st1 s2 st2 ends') :
    ReasmSweep eff s st s2 st2 (ends ++ ends') where
  count := second.count.trans first.count
  data_max := second.data_max.trans first.data_max
  holding := second.holding.trans first.holding
  settings := by rw [second.settings, first.settings]
  sent4 := second.sent4.trans first.sent4
  reasm_subset := fun e h => first.reasm_subset e (second.reasm_subset e h)
  kept := fun e h later => second.kept e (first.kept e h later) later
  ended := fun x h => (List.mem_append.mp h).elim (first.ended x) fun h =>
    have ⟨k, r, named, member, due⟩ := second.ended x h
    ⟨k, r, named, first.reasm_subset _ member, due⟩
  limit_last := fun only4 => (second.limit_last fun x h => only4 x (List.mem_append_right _ h)).trans
    (first.limit_last fun x h => only4 x (List.mem_append_left _ h))

/-- A sweep before a fragment of a datagram with no reassembly, with no IPv6 reassembly due. -/
theorem ReasmSweep.limit_of_noSweep6 {k : Key} {ends : List (Option (Nat × Key))}
    (swept : ReasmSweep eff s st s1 st1 ends) (absent : ∀ r, (k, r) ∉ st.q.reasm) (late : NoSweep6 st.q k eff) :
    s1.host.limit.last = s.host.limit.last :=
  swept.limit_last fun x h source destination id same => by
    obtain ⟨k', r, named, member, due⟩ := swept.ended x h
    obtain rfl : k' = .v6 source destination id := by rw [named] at same; injection same with same; injection same
    exact absurd ((late.resolve_left fun ⟨r, held⟩ => absent r held) _ member ⟨_, _, _, rfl⟩) (Nat.not_lt.mpr due)

/-- Events at `t` that show no other layer anything (`quiet`), and the state after them. -/
structure SilentRun {R MB : Usize} {Ev : Type} (step : IpEvolvedState → Ev → IpEvolvedState → Prop)
    (quiet : Ev → Prop) (t : Nat) (s : StackDriven.IpState R MB) (st : IpEvolvedState)
    (s1 : StackDriven.IpState R MB) (q0 : Whole.State) (pre : List Ev) : Prop where
  runs : Machines.Rfc.Runs (· = st) step pre { st with q := q0 }
  quiet : ∀ ev ∈ pre, quiet ev
  none_ended : pre = [] → s1 = s ∧ q0 = st.q
  now_eq : pre ≠ [] → s1.host.now.val = t

/-- What the expiry before a fragment of the datagram `k` does at `t`, event by event. `pre` ends
reassemblies past their deadline: that of `k` alone when there is one, and otherwise all that are due.
`named` is the reassembly an event ends. -/
structure KeyEnds {R MB : Usize} {Ev : Type} (step : IpEvolvedState → Ev → IpEvolvedState → Prop)
    (quiet : Ev → Prop) (named : Ev → Option (Nat × Key)) (k : Key) (t : Nat)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (s1 : StackDriven.IpState R MB) (q0 : Whole.State)
    (pre : List Ev) : Prop extends SilentRun step quiet t s st s1 q0 pre where
  ended : ∀ x ∈ pre.map named, ∃ k' r, x = some (t, k') ∧ (k', r) ∈ st.q.reasm ∧ r.deadline ≤ t
  /-- Every other reassembly stays, unless `k` has none and that one is past its deadline. -/
  kept : ∀ e ∈ st.q.reasm, e.1 ≠ k → (∃ r, (k, r) ∈ st.q.reasm) ∨ t < e.2.deadline → e ∈ q0.reasm
  own : (∃ r, (k, r) ∈ st.q.reasm) → pre = [] ∨ ∃ ev, pre = [ev] ∧ named ev = some (t, k)
  /-- No reassembly of `k` is left past its deadline. -/
  unexpired : ∀ r, (k, r) ∈ q0.reasm → t < r.deadline
  /-- When `k` had no reassembly, every one past its deadline ended. -/
  none_due : (∀ r, (k, r) ∉ st.q.reasm) → ∀ e ∈ q0.reasm, t < e.2.deadline

/-- What happens before a fragment is put into a reassembly: it is dropped first (`dropped`) and nothing
ends, or the expiry runs. -/
def FragmentEnds {R MB : Usize} {Ev : Type} (step : IpEvolvedState → Ev → IpEvolvedState → Prop)
    (quiet : Ev → Prop) (named : Ev → Option (Nat × Key)) (dropped : Prop) (k : Key) (t : Nat)
    (s : StackDriven.IpState R MB) (st : IpEvolvedState) (s1 : StackDriven.IpState R MB) (q0 : Whole.State)
    (pre : List Ev) : Prop :=
  (dropped ∧ pre = [] ∧ s1 = s ∧ q0 = st.q) ∨ KeyEnds step quiet named k t s st s1 q0 pre

section KeyEnds

variable {Ev : Type} {step : IpEvolvedState → Ev → IpEvolvedState → Prop} {quiet : Ev → Prop}
  {named : Ev → Option (Nat × Key)} {k : Key} {t : Nat} {q0 : Whole.State} {pre : List Ev}

theorem SilentRun.nil : SilentRun step quiet t s st s st.q [] :=
  ⟨.nil rfl, fun _ no => (nomatch no), fun _ => ⟨rfl, rfl⟩, fun no => absurd rfl no⟩

/-- Nothing ends: the fragment sweeps no other reassembly, and its own is not past its deadline. -/
theorem KeyEnds.refl (alone : NoSweep st.q k t) (unexpired : ∀ r, (k, r) ∈ st.q.reasm → t < r.deadline) :
    KeyEnds step quiet named k t s st s st.q [] :=
  ⟨.nil, fun _ no => (nomatch no), fun _ h _ _ => h, fun _ => .inl rfl, unexpired,
    fun absent => alone.resolve_left fun ⟨r, held⟩ => absent r held⟩

/-- The reassembly of the datagram itself ends. -/
theorem KeyEnds.one {ev : Ev} {r : Reassembly} (made : step st ev { st with q := q0 }) (silent : quiet ev)
    (now_eq : s1.host.now.val = t) (called : named ev = some (t, k)) (member : (k, r) ∈ st.q.reasm)
    (due : r.deadline ≤ t) (table : q0.reasm = st.q.reasm.filter (fun p => decide (p.1 ≠ k))) :
    KeyEnds step quiet named k t s st s1 q0 [ev] :=
  ⟨⟨by simpa using (Machines.Rfc.Runs.nil rfl : Machines.Rfc.Runs (· = st) step [] st).snoc made,
      fun _ h => List.mem_singleton.mp h ▸ silent, fun no => (by cases no), fun _ => now_eq⟩,
    fun x h => ⟨k, r, (List.mem_singleton.mp h).trans called, member, due⟩,
    fun _ h other _ => table ▸ List.mem_filter.mpr ⟨h, decide_eq_true other⟩, fun _ => .inr ⟨ev, rfl, called⟩,
    fun _ h => by rw [table] at h; exact absurd rfl (of_decide_eq_true (List.mem_filter.mp h).2),
    fun absent => absurd member (absent r)⟩

/-- The datagram has no reassembly, and every reassembly that is due ends. -/
theorem KeyEnds.sweep (absent : ∀ r, (k, r) ∉ st.q.reasm) (runs : Machines.Rfc.Runs (· = st) step pre st1)
    (silent : ∀ ev ∈ pre, quiet ev) (none_ended : pre = [] → s1 = s ∧ st1 = st)
    (now_eq : pre ≠ [] → s1.host.now.val = t) (swept : ReasmSweep t s st s1 st1 (pre.map named))
    (not_due : ∀ e ∈ st1.q.reasm, t < e.2.deadline) :
    KeyEnds step quiet named k t s st s1 st1.q pre :=
  ⟨⟨swept.settings ▸ runs, silent, fun no => ⟨(none_ended no).1, by rw [(none_ended no).2]⟩, now_eq⟩, swept.ended,
    fun e h _ stays => stays.elim (fun ⟨r, held⟩ => absurd held (absent r)) (swept.kept e h),
    fun ⟨r, held⟩ => absurd held (absent r), fun _ => not_due _, fun _ => not_due⟩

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
