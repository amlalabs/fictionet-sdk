import IpHostFullTableWitnesses

/-!
# Witnesses for the number of reassembly places (`Hosts.slots₀`)

Three datagrams begin, at 0, 1 and 5, and none is completed. A host with two places gives the first up when the third
begins (`State.keep`), so its next deadline is that of the second, 60001. A host with three places still has the first,
whose deadline is 60000. `OnTimeLog` tells them apart by the host's own number.

* `two_places_on_time`: with two places the log that goes on at 60001 is on time.
* `two_places_late`: with two places the log that goes on at 60002 is not.
* `three_places_late`: a host with three places that lets 60000 pass is late, although one with two would not be.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.SlotCountWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
open FictionetSpec.Ip.Host.Whole.ClassWitnesses
open FictionetSpec.Ip.Host.Whole.FullTableWitnesses

/-- The host of `testCfg` with `n` places. -/
def hosts (n : Nat) : Hosts := { testHosts with slots₀ := n }

abbrev RunsOf (n : Nat) : List Ev → State → Prop :=
  Machines.Rfc.Runs (fun q₀ => State.Initial q₀ ∧ (hosts n).Start q₀) (HostStep (hosts n) testCh)

/-- The reassembly that the first fragment `p` opens at `now`. -/
def opened (now : Nat) (p : List UInt8) : Reassembly :=
  { first := now, deadline := now + 60000, fragments := [piece4 p], last := none, zero := zeroIf4 testCfg p .unicast (piece4 p),
    abandoned := false }

/-- The state once `p` has opened a reassembly at `now`. -/
def after (q : State) (now : Nat) (p : List UInt8) : State :=
  { q with reasm := q.keep (Host.key4 p) (opened now p) }

/-- A first fragment that a host of `testCfg` takes in. -/
structure First (p : List UInt8) : Prop where
  input : Frag4Input testCfg p .unicast testCh.timestampOption
  aligned : Aligned (piece4 p)
  more : (piece4 p).more = true

theorem timeout_key4 (p : List UInt8) : timeout testCfg (Host.key4 p) = 60000 := by
  simp only [timeout, testCfg]; split <;> rfl

theorem opens {q : State} {now : Nat} {p : List UInt8} (first : First p) (free : q.held = none)
    (fresh : ∀ r, (Host.key4 p, r) ∉ q.reasm) (inTime : ∀ e ∈ q.reasm, now < e.2.deadline) :
    Step testCfg testCh q (.frag4 now p .unicast) (after q now p) :=
  ⟨free, first.input.1, ⟨first.input.2.1, trivial⟩, first.input.2.2.1, first.input.2.2.2, first.aligned, opened now p,
    .inl ⟨fresh, fun _ => inTime, by simp [opened, first.more, timeout_key4]⟩, .inl ⟨not_finished_of_last_none _ rfl, rfl⟩⟩

theorem opens_only {q q' : State} {now : Nat} {p : List UInt8} (first : First p)
    (fresh : ∀ r, (Host.key4 p, r) ∉ q.reasm) (step : Step testCfg testCh q (.frag4 now p .unicast) q') :
    q' = after q now p := by
  obtain ⟨_, _, _, _, _, _, r', ⟨_, _, made⟩ | ⟨r, there, _⟩, ends⟩ := step
  · have same : r' = opened now p := by simp [made, opened, first.more, timeout_key4]
    subst same
    rcases ends with ⟨_, same⟩ | ⟨⟨n, z, finished⟩, _⟩
    · exact same
    · exact absurd ⟨n, z, finished⟩ (not_finished_of_last_none _ rfl)
  · exact absurd there (fresh r)

theorem icmp4Frag0_first : First icmp4Frag0 := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
  · unfold Addressed4 testCfg icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
  · unfold Aligned piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel
  · unfold piece4 icmp4Frag0 icmp4Frag0Hdr icmp4EchoReqMsg; decide +kernel

theorem frag4a_first : First frag4a := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · unfold WellFormed4 ChecksumVerifies frag4a frag4aHdr udp16Payload; decide +kernel
  · unfold Clean4 optionsFault4 routeOpen4 testCh frag4a frag4aHdr udp16Payload; decide +kernel
  · unfold Addressed4 testCfg frag4a frag4aHdr udp16Payload hostIp4 dirBcast4; decide +kernel
  · unfold Whole4 frag4a frag4aHdr udp16Payload; decide +kernel
  · unfold Aligned piece4 frag4a frag4aHdr udp16Payload; decide +kernel
  · unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel

theorem frag4c_first : First frag4c := ⟨frag4c_input, frag4c_aligned, frag4c_more⟩

/-- The three datagrams begin. -/
def arrivals : List Ev := [.frag4 0 icmp4Frag0 .unicast, .frag4 1 frag4a .unicast, .frag4 5 frag4c .unicast]

def one (q : State) : State := after q 0 icmp4Frag0
def two (q : State) : State := after (one q) 1 frag4a
def three (q : State) : State := after (two q) 5 frag4c

theorem one_reasm {q : State} (empty : q.reasm = []) :
    (one q).reasm = [(Host.key4 icmp4Frag0, opened 0 icmp4Frag0)] := by
  simp [one, after, State.keep, empty]

theorem two_reasm {q : State} (empty : q.reasm = []) (places : 2 ≤ q.slots) :
    (two q).reasm = [(Host.key4 icmp4Frag0, opened 0 icmp4Frag0), (Host.key4 frag4a, opened 1 frag4a)] := by
  have slots : ¬ (one q).slots ≤ 1 := Nat.not_le.mpr places
  simp [two, after, State.keep, one_reasm empty, key4_icmp_ne_frag4a, slots]

theorem three_reasm {q : State} (empty : q.reasm = []) (places : 2 ≤ q.slots) :
    (three q).reasm = (if q.slots = 2 then [] else [(Host.key4 icmp4Frag0, opened 0 icmp4Frag0)]) ++
      [(Host.key4 frag4a, opened 1 frag4a), (Host.key4 frag4c, opened 5 frag4c)] := by
  have slots : (two q).slots = q.slots := rfl
  by_cases full : q.slots = 2
  · simp [three, after, State.keep, two_reasm empty places, key4_frag4c_ne_icmp.symm, key4_frag4c_ne_frag4a.symm, slots, full]
  · have room : ¬ q.slots ≤ 2 := by omega
    simp [three, after, State.keep, two_reasm empty places, key4_frag4c_ne_icmp.symm, key4_frag4c_ne_frag4a.symm, slots, full, room]

theorem start_facts {n : Nat} {q : State} (start : State.Initial q ∧ (hosts n).Start q) :
    q.reasm = [] ∧ q.held = none ∧ q.slots = n :=
  ⟨start.1.2.2.2.2.2.2.1, start.1.2.2.2.2.2.2.2.1, start.2.2.2.2.2⟩

theorem snoc_inv {n : Nat} {log : List Ev} {e : Ev} {q' : State} (run : RunsOf n (log ++ [e]) q') :
    ∃ q, RunsOf n log q ∧ HostStep (hosts n) testCh q e q' := by
  generalize whole : log ++ [e] = l at run
  cases run with
  | nil _ => exact absurd whole (by simp)
  | snoc before step =>
    obtain ⟨rfl, same⟩ := List.append_inj' whole rfl
    obtain rfl := List.singleton_inj.1 same
    exact ⟨_, before, step⟩

theorem nil_inv {n : Nat} {q : State} (run : RunsOf n [] q) : State.Initial q ∧ (hosts n).Start q := by
  generalize whole : ([] : List Ev) = l at run
  cases run with
  | nil start => exact start
  | snoc _ _ => exact absurd whole (by simp)

theorem one_runs {n : Nat} {q : State} (run : RunsOf n [.frag4 0 icmp4Frag0 .unicast] q) :
    ∃ q₀, (State.Initial q₀ ∧ (hosts n).Start q₀) ∧ q = one q₀ := by
  obtain ⟨q₀, before, step⟩ := snoc_inv (log := []) run
  have start := nil_inv before
  exact ⟨q₀, start, opens_only icmp4Frag0_first (by simp [(start_facts start).1]) step⟩

theorem two_runs {n : Nat} {q : State} (run : RunsOf n [.frag4 0 icmp4Frag0 .unicast, .frag4 1 frag4a .unicast] q) :
    ∃ q₀, (State.Initial q₀ ∧ (hosts n).Start q₀) ∧ q = two q₀ := by
  obtain ⟨_, before, step⟩ := snoc_inv (log := [_]) run
  obtain ⟨q₀, start, rfl⟩ := one_runs before
  exact ⟨q₀, start, opens_only frag4a_first (by simp [one_reasm (start_facts start).1, key4_icmp_ne_frag4a.symm]) step⟩

theorem three_runs {n : Nat} (places : 2 ≤ n) {q : State} (run : RunsOf n arrivals q) :
    ∃ q₀, (State.Initial q₀ ∧ (hosts n).Start q₀) ∧ q = three q₀ := by
  obtain ⟨_, before, step⟩ := snoc_inv (log := [_, _]) run
  obtain ⟨q₀, start, rfl⟩ := two_runs before
  obtain ⟨empty, _, slots⟩ := start_facts start
  exact ⟨q₀, start, opens_only frag4c_first
    (by simp [two_reasm empty (slots ▸ places), key4_frag4c_ne_icmp, key4_frag4c_ne_frag4a]) step⟩

/-- A host with two places or more takes the three datagrams. -/
theorem takes_three {n : Nat} (places : 2 ≤ n) : RunsOf n arrivals (three { initState with slots := n }) := by
  have start : State.Initial { initState with slots := n } ∧ (hosts n).Start { initState with slots := n } :=
    ⟨⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by change 1 ≤ n; omega, Nat.le_succ 1, rfl, rfl, rfl, rfl⟩,
      rfl, rfl, rfl, rfl, rfl⟩
  refine .snoc (log := [_, _]) (.snoc (log := [_]) (.snoc (log := []) (.nil start) (opens icmp4Frag0_first rfl ?_ ?_))
    (opens frag4a_first rfl ?_ ?_)) (opens frag4c_first rfl ?_ ?_)
  · simp [initState]
  · simp [initState]
  · change ∀ r, _ ∉ (one _).reasm
    simp [one_reasm, initState, key4_icmp_ne_frag4a.symm]
  · change ∀ e ∈ (one _).reasm, _
    simp [one_reasm, initState, opened]
  · change ∀ r, _ ∉ (two _).reasm
    simp [two_reasm, initState, places, key4_frag4c_ne_icmp, key4_frag4c_ne_frag4a]
  · change ∀ e ∈ (two _).reasm, _
    simp [two_reasm, initState, places, opened]

/-- The time an event names, as `whole` reads it. -/
abbrev timeOf (n : Nat) : Ev → Option Nat := (whole (hosts n) testCh).time

theorem two_places_on_time (e : Ev) (at' : timeOf 2 e = some 60001) :
    OnTimeLog (hosts 2) testCh (timeOf 2) (arrivals ++ [e]) := by
  intro pre x post q t split run time
  have cases_ : (pre = [] ∧ t = 0) ∨ (pre = [.frag4 0 icmp4Frag0 .unicast] ∧ t = 1) ∨
      (pre = [.frag4 0 icmp4Frag0 .unicast, .frag4 1 frag4a .unicast] ∧ t = 5) ∨ (pre = arrivals ∧ t = 60001) := by
    rcases pre with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, rest⟩⟩⟩⟩ <;> simp [arrivals] at split ⊢
    · obtain ⟨rfl, _⟩ := split
      exact (Option.some.inj time).symm
    · obtain ⟨rfl, rfl, _⟩ := split
      exact ⟨rfl, (Option.some.inj time).symm⟩
    · obtain ⟨rfl, rfl, rfl, _⟩ := split
      exact ⟨rfl, rfl, (Option.some.inj time).symm⟩
    · obtain ⟨rfl, rfl, rfl, rfl, _⟩ := split
      exact ⟨rfl, rfl, rfl, Option.some.inj (time.symm.trans at')⟩
  rintro ⟨k, r, there, _, late⟩
  rcases cases_ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Nat.not_lt_zero _ late
  · obtain ⟨q₀, start, rfl⟩ := one_runs run
    simp only [one_reasm (start_facts start).1, List.mem_singleton, Prod.mk.injEq] at there
    obtain ⟨-, rfl⟩ := there
    simp [opened] at late
  · obtain ⟨q₀, start, rfl⟩ := two_runs run
    obtain ⟨empty, _, slots⟩ := start_facts start
    simp only [two_reasm empty slots.ge, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at there
    rcases there with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [opened] at late
  · obtain ⟨q₀, start, rfl⟩ := three_runs (Nat.le_refl 2) run
    obtain ⟨empty, _, slots⟩ := start_facts start
    simp only [three_reasm empty slots.ge, slots, ↓reduceIte, List.nil_append, List.mem_cons, List.not_mem_nil, or_false,
      Prod.mk.injEq] at there
    rcases there with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp [opened] at late

theorem two_places_late (e : Ev) (at' : timeOf 2 e = some 60002) (post : List Ev) :
    ¬ OnTimeLog (hosts 2) testCh (timeOf 2) (arrivals ++ e :: post) := fun onTime =>
  onTime _ _ _ _ _ rfl (takes_three (Nat.le_refl 2)) at'
    ⟨Host.key4 frag4a, opened 1 frag4a, by simp [three_reasm, initState], not_finished_of_last_none _ rfl, by simp [opened]⟩

theorem three_places_late (e : Ev) (at' : timeOf 3 e = some 60001) (post : List Ev) :
    ¬ OnTimeLog (hosts 3) testCh (timeOf 3) (arrivals ++ e :: post) := fun onTime =>
  onTime _ _ _ _ _ rfl (takes_three (by decide)) at'
    ⟨Host.key4 icmp4Frag0, opened 0 icmp4Frag0, by simp [three_reasm, initState], not_finished_of_last_none _ rfl,
      by simp [opened]⟩

end FictionetSpec.Ip.Host.Whole.SlotCountWitnesses
