import IpHostFullTableWitnesses
import IpHostFullTable6Witnesses

/-!
# Witnesses for the number of reassembly places (`Hosts.slots₀`)

Three datagrams begin, at 0, 1 and 5, and none is completed. A host with two places gives the first up when the third
begins (`State.keep`), so its next deadline is that of the second, 60001. A host with three places still has the first,
whose deadline is 60000. `OnTimeLog` tells them apart by the host's own number.

* `two_places_on_time`: with two places the log that goes on at 60001 is on time.
* `two_places_late`: with two places the log that goes on at 60002 is not.
* `three_places_late`: a host with three places that lets 60000 pass is late, although one with two would not be.
* `v4_drop_with_free_place_refused`, `v6_drop_with_free_place_refused`: while a place is free, no step of `whole`
  can drop a valid arriving IPv4 or IPv6 fragment or give up an open reassembly for it.
* `v4_planted_drop_run_refused`, `v6_planted_drop_run_refused`: a planted host that drops a valid arriving
  IPv4 or IPv6 fragment while a place is free (finishing silently with an empty reassembly table before
  timeout) is refused by `whole`.
-/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole.SlotCountWitnesses

open FictionetSpec.Ip
open FictionetSpec.Ip.Host
open FictionetSpec.Ip.Host.Whole
open FictionetSpec.Ip.Host.Whole.AuditR3Witnesses
open FictionetSpec.Ip.Host.Whole.ClassWitnesses
open FictionetSpec.Ip.Host.Whole.FullTableWitnesses
open FictionetSpec.Ip.Host.Whole.FullTable6Witnesses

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
  aligned : Aligned (piece4 p) ∧ (piece4 p).bytes ≠ []
  more : (piece4 p).more = true

theorem timeout_key4 (p : List UInt8) : timeout testCfg (Host.key4 p) = 60000 := by
  simp only [timeout, testCfg]; split <;> rfl

theorem waiting_none {q : State} (none_ : q.owed = []) : q.waiting = 0 := by simp [State.waiting, State.messages, none_]

theorem opens {q : State} {now : Nat} {p : List UInt8} (first : First p) (free : q.held = none) (none_ : q.owed = [])
    (fresh : ∀ r, (Host.key4 p, r) ∉ q.reasm) (inTime : ∀ e ∈ q.reasm, now < e.2.deadline) :
    Step testCfg testCh q (.frag4 now p .unicast) (after q now p) :=
  ⟨free, first.input.1, ⟨first.input.2.1, trivial⟩, first.input.2.2.1, first.input.2.2.2, first.aligned, opened now p,
    .inl ⟨fresh, ⟨.inl (waiting_none none_), fun _ => inTime⟩, by simp [opened, first.more, timeout_key4]⟩, .inl ⟨not_finished_of_last_none _ rfl, rfl⟩⟩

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

theorem frag4c_first : First frag4c := ⟨frag4c_input, ⟨frag4c_aligned, frag4c_data⟩, frag4c_more⟩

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
  refine .snoc (log := [_, _]) (.snoc (log := [_]) (.snoc (log := []) (.nil start) (opens icmp4Frag0_first rfl rfl ?_ ?_))
    (opens frag4a_first rfl rfl ?_ ?_)) (opens frag4c_first rfl rfl ?_ ?_)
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

/-! ## Dropping a fragment while a place is still free is refused (IPv4 and IPv6) -/

/-- The reassembly key of `frag6a`. -/
def key6a : Key := Key.v6 (source6 frag6a) (destination6 frag6a) (fragId frag6a 40)

/-- The reassembly `frag6a` opens at `now`. -/
def opened6 (now : Nat) : Reassembly := { r6a with first := now, deadline := now + 60000 }

/-- Two places, one held by the ICMPv6 packet of `qIcmp6a` and one still free. -/
def qOne6 : State := { initState with slots := 2, reasm := [(kIcmp6Echo, rIcmp6a)] }

private theorem hosts_now {n : Nat} {q : State} (hsix : q.six.configured = []) : (hosts n).now q = testCfg := by
  simp only [Hosts.now, hosts, testHosts, hsix, List.any_nil, Bool.or_false]

private theorem frag6a_no_error (e : Ipv6Error) : ¬ Ipv6HasError (protocolConfig6 testCfg) frag6a e := by
  intro err
  have walk : (ipv6Walk (protocolConfig6 testCfg) frag6a).result = .ok (.fragmentData 48) := by
    unfold protocolConfig6 testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have soft : (ipv6Walk (protocolConfig6 testCfg) frag6a).soft = [] := by
    unfold protocolConfig6 testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have early : v6EarlyHbhError (protocolConfig6 testCfg) frag6a = none := by
    unfold v6EarlyHbhError protocolConfig6 testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  cases e with
  | truncated =>
    revert err
    unfold Ipv6HasError v6Version v6PacketPayloadLength v6EarlyHbhError protocolConfig6 testCfg frag6a
      peerIp6 hostIp6 udp16Payload
    decide +kernel
  | badVersion =>
    revert err
    unfold Ipv6HasError v6Version frag6a peerIp6 hostIp6 udp16Payload
    decide +kernel
  | _ =>
    obtain ⟨_, _, h | ⟨_, h | ⟨_, h, _⟩⟩⟩ := err
    · rw [early] at h; cases h
    · rw [soft] at h; cases h
    · rw [walk] at h; cases h

private theorem frag4_not_recv4 {p : List UInt8} {q q' : State} {out : Upward}
    (none_ : q.owed = []) (inp : Frag4Input testCfg p .unicast testCh.timestampOption) (al : Aligned (piece4 p) ∧ (piece4 p).bytes ≠ [])
    (fit : ¬ BeyondReassemblyData4 testCfg q.reassembly_data4 (piece4 p).finish)
    (sr : SourceRouteAllowed4 testCh p) :
    ¬ Step testCfg testCh q (.recv4 p .unicast out) q' := by
  rintro ⟨⟨_, _, _, drop⟩ | ⟨bad, _⟩, _⟩
  · rcases drop inp with unal | beyond | ⟨⟨waits, _⟩, _⟩ | ⟨empty, _⟩
    · exact unal al.1
    · exact fit beyond
    · exact waits (waiting_none none_)
    · exact al.2 empty
  · exact bad sr

private theorem frag6_not_recv6 {p : List UInt8} {q q' : State} {out : Upward}
    (none_ : q.owed = []) (inp : Frag6Input testCfg p 40)
    (hasData : (piece6 p (limit6 p) 40).bytes ≠ [])
    (short : 40 + (piece6 p (limit6 p) 40).finish ≤ 1500)
    (small : limit6 p < 2 ^ 32) :
    ¬ Step testCfg testCh q (.recv6 p false out) q' := by
  rintro ⟨⟨_, _, named⟩ | ⟨_, _, long⟩, _⟩
  · rcases named 40 inp with empty_ | tooLong | narrow | ⟨_, lim, _⟩ | ⟨⟨waits, _⟩, _⟩
    · exact hasData empty_
    · omega
    · exact absurd narrow (by decide)
    · cases lim
    · exact waits (waiting_none none_)
  · omega

private theorem frag6_not_icmp6 {p : List UInt8} {q q' : State} {now : Nat} {out : Upward}
    {act : Icmp6Action} {owe : List StackBoundary.Frame}
    (walk : walkFrom testCfg p (limit6 p) (byteAt p 6) 40 6 true = .fragment 40 6) :
    ¬ Step testCfg testCh q (.icmp6 now p false out act owe) q' := by
  rintro ⟨_, _, _, _, acc, _⟩
  have h := acc.2.2
  rw [walk] at h
  cases h

private theorem frag6_not_reject6 {p : List UInt8} {q q' : State} {now : Nat} {err : Ipv6Error}
    {owe : Option StackBoundary.Frame} (noErr : ∀ e, ¬ Ipv6HasError (protocolConfig6 testCfg) p e) :
    ¬ Step testCfg testCh q (.reject6 now p false err owe) q' := by
  rintro ⟨rej | ⟨_, _, noOwn | ⟨_, rej, _⟩⟩, _⟩
  · obtain ⟨_, _, rep, _⟩ := rej
    exact noErr err rep.1
  · exact noOwn ⟨0x20010db8000000000000000000000002#128, by
      change testCfg.own6 (natBytes 16 (0x20010db8000000000000000000000002#128 : BitVec 128).toNat) = true
      unfold testCfg hostIp6; decide +kernel⟩
  · obtain ⟨_, _, rep, _⟩ := rej
    exact noErr err rep.1

/-- With a free place (two open datagrams, three places), any step of `whole` taking `frag4c`
must open a reassembly for `frag4c` and keep both existing datagrams. -/
theorem v4_free_place_must_keep {e : Ev} {q' : State}
    (arr : (whole (hosts 3) testCh).below e = [.input (.ipv4 frag4c .unicast)])
    (step : HostStep (hosts 3) testCh { qTwo with slots := 3 } e q') :
    ∃ now, e = .frag4 now frag4c .unicast ∧
      q'.reasm = qTwo.reasm ++ [(Host.key4 frag4c, opened now frag4c)] := by
  cases e with
  | recv4 p link out =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv4.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    change Step ((hosts 3).now { qTwo with slots := 3 }) testCh { qTwo with slots := 3 } (.recv4 frag4c .unicast out) q' at step
    rw [hosts_now rfl] at step
    exact absurd step (frag4_not_recv4 rfl frag4c_input ⟨frag4c_aligned, frag4c_data⟩
      (by
        change ¬ (limit4 testCfg < 20 + (piece4 frag4c).finish)
        unfold limit4 testCfg piece4 Fragment.finish frag4c frag4cHdr udp16Payload; decide +kernel)
      trivial)
  | icmp4 now p link out act owe =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv4.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    exact absurd step.1 (by unfold v4Protocol frag4c frag4cHdr udp16Payload; decide +kernel)
  | discardOverlap4 now p link =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv4.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    obtain ⟨_, _, _, _, r, there, _⟩ := step
    simp [qTwo, key4_frag4c_ne_icmp, key4_frag4c_ne_frag4a] at there
  | frag4 now p link =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv4.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    change Step ((hosts 3).now { qTwo with slots := 3 }) testCh { qTwo with slots := 3 } (.frag4 now frag4c .unicast) q' at step
    rw [hosts_now rfl] at step
    have eq := opens_only frag4c_first (by simp [qTwo, key4_frag4c_ne_icmp, key4_frag4c_ne_frag4a]) step
    refine ⟨now, rfl, ?_⟩
    rw [eq]
    simp [after, State.keep, qTwo, key4_frag4c_ne_icmp.symm, key4_frag4c_ne_frag4a.symm]
  | refused => exact step.1.elim
  | _ => simp [whole, Machines.Rfc.ofSteps] at arr

/-- While a place is still free, no step of `whole` can drop an arriving IPv4 fragment or
give up an existing reassembly for it. -/
theorem v4_drop_with_free_place_refused {e : Ev} {q' : State}
    (arr : (whole (hosts 3) testCh).below e = [.input (.ipv4 frag4c .unicast)])
    (dropped : (∀ r, (Host.key4 frag4c, r) ∉ q'.reasm) ∨ q'.reasm.length ≤ 2) :
    ¬ HostStep (hosts 3) testCh { qTwo with slots := 3 } e q' := by
  intro step
  obtain ⟨now, _, hreasm⟩ := v4_free_place_must_keep arr step
  rcases dropped with absent | shrunk
  · exact absent (opened now frag4c) (by simp [hreasm])
  · simp [hreasm, qTwo] at shrunk

/-- With a free place (one open packet, two places), any step of `whole` taking `frag6a`
must open a reassembly for `frag6a` and keep the existing reassembly. -/
theorem v6_free_place_must_keep {e : Ev} {q' : State}
    (arr : (whole (hosts 2) testCh).below e = [.input (.ipv6 frag6a false)])
    (step : HostStep (hosts 2) testCh qOne6 e q') :
    ∃ now, e = .frag6 now frag6a false 40 6 ∧
      q'.reasm = [(kIcmp6Echo, rIcmp6a), (key6a, opened6 now)] := by
  have hwalk : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  cases e with
  | recv6 p group out =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv6.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    change Step ((hosts 2).now qOne6) testCh qOne6 (.recv6 frag6a false out) q' at step
    rw [hosts_now rfl] at step
    exact absurd step (frag6_not_recv6 rfl frag6a_input frag6a_data.1 (by have := frag6a_data.2; omega)
      (by unfold limit6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel))
  | reject6 now p group err owe =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv6.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    change Step ((hosts 2).now qOne6) testCh qOne6 (.reject6 now frag6a false err owe) q' at step
    rw [hosts_now rfl] at step
    exact absurd step (frag6_not_reject6 frag6a_no_error)
  | icmp6 now p group out act owe =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv6.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    change Step ((hosts 2).now qOne6) testCh qOne6 (.icmp6 now frag6a false out act owe) q' at step
    rw [hosts_now rfl] at step
    exact absurd step (frag6_not_icmp6 hwalk)
  | frag6 now p group pos field =>
    simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
      StackBoundary.IpInput.ipv6.injEq] at arr
    obtain ⟨rfl, rfl⟩ := arr
    change Step ((hosts 2).now qOne6) testCh qOne6 (.frag6 now frag6a false pos field) q' at step
    rw [hosts_now rfl] at step
    obtain ⟨_, _, _, walk', _, r', ⟨_, _, made⟩ | ⟨r, there, _⟩, ends⟩ := step
    · rw [hwalk] at walk'
      injection walk' with hpos hfield
      subst hpos; subst hfield
      have hmore : (piece6 frag6a (limit6 frag6a) 40).more = true := by
        unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
      have hr' : r' = opened6 now := by simp [made, opened6, r6a, hmore, timeout]
      subst hr'
      rcases ends with ⟨_, rfl⟩ | ⟨fin, _⟩
      · refine ⟨now, rfl, ?_⟩
        simp [State.keep, qOne6, key6a, frag6a_key_ne]
      · exact absurd fin (not_finished_of_last_none _ rfl)
    · rw [hwalk] at walk'
      injection walk' with hpos hfield
      subst hpos; subst hfield
      simp [qOne6, frag6a_key_ne.symm] at there
  | refused => exact step.1.elim
  | _ => simp [whole, Machines.Rfc.ofSteps] at arr

/-- While a place is still free, no step of `whole` can drop an arriving IPv6 fragment or
give up an existing reassembly for it. -/
theorem v6_drop_with_free_place_refused {e : Ev} {q' : State}
    (arr : (whole (hosts 2) testCh).below e = [.input (.ipv6 frag6a false)])
    (dropped : (∀ r, (key6a, r) ∉ q'.reasm) ∨ q'.reasm.length ≤ 1) :
    ¬ HostStep (hosts 2) testCh qOne6 e q' := by
  intro step
  obtain ⟨now, _, hreasm⟩ := v6_free_place_must_keep arr step
  rcases dropped with absent | shrunk
  · exact absent (opened6 now) (by simp [hreasm])
  · simp [hreasm] at shrunk

/-- A planted host that drops a valid arriving IPv4 or IPv6 fragment while a place is still free
(ending silently with an empty table before the 60s reassembly timeout) is refused by `whole`. -/

private theorem ecn_piece4a : ReassemblyEcn [piece4 frag4a] 2 := by
  unfold ReassemblyEcn EcnReassembly piece4 frag4a frag4aHdr udp16Payload; decide +kernel

private theorem ecn_piece6a : ReassemblyEcn [piece6 frag6a (limit6 frag6a) 40] 0 := by
  unfold ReassemblyEcn EcnReassembly piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel

private theorem below_len_le_one {n : Nat} {e : Ev} {b0 : Below} {bs : List Below}
    (h : (whole (hosts n) testCh).below e = b0 :: bs) : bs = [] := by
  cases e with
  | refused lost => cases lost <;> cases h; rfl
  | _ =>
    simp only [whole, Machines.Rfc.ofSteps] at h
    cases h
    all_goals rfl

private theorem flatMap_prefix_one {α : Type} {xs ys : List α} {a : α}
    (h : xs ++ ys = [] ∨ xs ++ ys = [a]) : xs = [] ∨ xs = [a] := by
  rcases h with h0 | h1
  · exact .inl (List.append_eq_nil_iff.mp h0).1
  · cases xs with
    | nil => exact .inl rfl
    | cons x xs =>
      cases xs with
      | nil => injection h1 with hx _; subst hx; exact .inr rfl
      | cons _ _ => simp at h1

private theorem silent_preserves_open4 {n : Nat} {q q' : State} {e : Ev}
    (hB : (whole (hosts n) testCh).below e = [])
    (hA : (whole (hosts n) testCh).above e = [])
    (hU : (whole (hosts n) testCh).up e = [])
    (hD : (whole (hosts n) testCh).down e = [])
    (hT : ∀ t, timeOf n e = some t → t < 60000)
    (hOwed : q.owed = [])
    (hStep : HostStep (hosts n) testCh q e q')
    (hPh : (q.reasm = [] ∧ q.held = none) ∨
      (∃ t₁, q.reasm = [(Host.key4 frag4a, opened t₁ frag4a)] ∧ q.held = none)) :
    q'.owed = [] ∧ q'.slots = q.slots ∧ q'.reassembly_data4 = q.reassembly_data4 ∧
      q'.six = q.six ∧ q'.reasm = q.reasm ∧ q'.held = q.held := by
  cases e with
  | raise _ _ _ | age _ _ _ =>
    obtain ⟨_, _, rfl⟩ := hStep; exact ⟨hOwed, rfl, rfl, rfl, rfl, rfl⟩
  | forget _ _ =>
    obtain ⟨_, _, rfl⟩ := hStep; exact ⟨hOwed, rfl, rfl, rfl, rfl, rfl⟩
  | outTooBig _ _ =>
    obtain ⟨_, hq, _⟩ := hStep; rw [hOwed] at hq; cases hq
  | completeReasm4 _ _ _ _ | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨r, len, z, _, _, hmem, _, hfin, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨t₁, he, _⟩
    · simp [he] at hmem
    · simp [he] at hmem; obtain ⟨-, rfl⟩ := hmem
      exact absurd ⟨len, z, hfin⟩ (not_finished_of_last_none _ rfl)
  | dropReasm4 _ =>
    obtain ⟨r, hmem, _, hdrop, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨t₁, he, _⟩
    · simp [he] at hmem
    · simp [he] at hmem; obtain ⟨-, rfl⟩ := hmem
      rcases hdrop with ⟨len, z, hfin, _⟩ | hnoEcn | ⟨_, _, _, hl, _⟩ | ⟨f, hfm, hmore, _⟩
      · exact absurd ⟨len, z, hfin⟩ (not_finished_of_last_none _ rfl)
      · exact absurd ⟨2, ecn_piece4a⟩ hnoEcn
      · cases hl
      · simp [opened] at hfm; subst hfm
        exact absurd hmore (by unfold piece4 frag4a frag4aHdr udp16Payload; decide +kernel)
  | expireReasm4 now _ _ =>
    obtain ⟨r, hmem, _, hdue, _⟩ := hStep
    have hlt := hT now rfl
    rcases hPh with ⟨he, _⟩ | ⟨t₁, he, _⟩
    · simp [he] at hmem
    · simp [he] at hmem; obtain ⟨-, rfl⟩ := hmem; simp [opened] at hdue; omega
  | completeReasm6 _ _ _ _ | completeReasmIcmp6 _ _ _ _ _ _ _ | completeReasmFrag6 _ _ _ _ _ _
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, hmem, ⟨_, _, _, hk⟩, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨_, he, _⟩
    · rw [he] at hmem; cases hmem
    · rw [he] at hmem; cases List.mem_singleton.mp hmem; unfold Host.key4 at hk; cases hk
  | dropReasm6 _ | expireReasm6 _ _ _ =>
    obtain ⟨_, hmem, ⟨_, _, _, hk⟩, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨_, he, _⟩
    · rw [he] at hmem; cases hmem
    · rw [he] at hmem; cases List.mem_singleton.mp hmem; unfold Host.key4 at hk; cases hk
  | refused => exact hStep.1.elim
  | _ => simp [whole, Machines.Rfc.ofSteps] at hB hA hU hD

private theorem silent_preserves_open6 {n : Nat} {q q' : State} {e : Ev}
    (hB : (whole (hosts n) testCh).below e = [])
    (hA : (whole (hosts n) testCh).above e = [])
    (hU : (whole (hosts n) testCh).up e = [])
    (hD : (whole (hosts n) testCh).down e = [])
    (hT : ∀ t, timeOf n e = some t → t < 60000)
    (hOwed : q.owed = [])
    (hStep : HostStep (hosts n) testCh q e q')
    (hPh : (q.reasm = [] ∧ q.held = none) ∨
      (∃ t₁, q.reasm = [(key6a, opened6 t₁)] ∧ q.held = none)) :
    q'.owed = [] ∧ q'.slots = q.slots ∧ q'.six = q.six ∧ q'.reasm = q.reasm ∧ q'.held = q.held := by
  cases e with
  | raise _ _ _ | age _ _ _ =>
    obtain ⟨_, _, rfl⟩ := hStep; exact ⟨hOwed, rfl, rfl, rfl, rfl⟩
  | forget _ _ =>
    obtain ⟨_, _, rfl⟩ := hStep; exact ⟨hOwed, rfl, rfl, rfl, rfl⟩
  | outTooBig _ _ =>
    obtain ⟨_, hq, _⟩ := hStep; rw [hOwed] at hq; cases hq
  | completeReasm6 _ _ _ _ | completeReasmIcmp6 _ _ _ _ _ _ _ | completeReasmFrag6 _ _ _ _ _ _
  | completeReasmReject6 _ _ _ _ _ _ =>
    obtain ⟨r, len, z, _, _, hmem, _, _, _, hfin, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨t₁, he, _⟩
    · simp [he] at hmem
    · simp [he] at hmem; obtain ⟨-, rfl⟩ := hmem
      exact absurd ⟨len, z, hfin⟩ (not_finished_of_last_none _ rfl)
  | dropReasm6 _ =>
    obtain ⟨r, hmem, _, hdrop, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨t₁, he, _⟩
    · simp [he] at hmem
    · simp [he] at hmem; obtain ⟨-, rfl⟩ := hmem
      rcases hdrop with ⟨len, z, hfin, _⟩ | hnoEcn | ⟨f, hfm, hmore, _⟩
      · exact absurd ⟨len, z, hfin⟩ (not_finished_of_last_none _ rfl)
      · exact absurd ⟨0, ecn_piece6a⟩ hnoEcn
      · simp [opened6, r6a] at hfm; subst hfm
        exact absurd hmore (by unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel)
  | expireReasm6 now _ _ =>
    obtain ⟨r, hmem, _, hdue, _⟩ := hStep
    have hlt := hT now rfl
    rcases hPh with ⟨he, _⟩ | ⟨t₁, he, _⟩
    · simp [he] at hmem
    · simp [he] at hmem; obtain ⟨-, rfl⟩ := hmem; simp [opened6] at hdue; omega
  | completeReasm4 _ _ _ _ | completeReasmIcmp4 _ _ _ _ _ _ _ =>
    obtain ⟨_, _, _, _, _, hmem, ⟨_, _, _, _, hk⟩, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨_, he, _⟩
    · rw [he] at hmem; cases hmem
    · rw [he] at hmem; cases List.mem_singleton.mp hmem; unfold key6a at hk; cases hk
  | dropReasm4 _ | expireReasm4 _ _ _ =>
    obtain ⟨_, hmem, ⟨_, _, _, _, hk⟩, _⟩ := hStep
    rcases hPh with ⟨he, _⟩ | ⟨_, he, _⟩
    · rw [he] at hmem; cases hmem
    · rw [he] at hmem; cases List.mem_singleton.mp hmem; unfold key6a at hk; cases hk
  | refused => exact hStep.1.elim
  | _ => simp [whole, Machines.Rfc.ofSteps] at hB hA hU hD

/-- A planted IPv4 host that drops an arriving fragment while a place is free (finishing silently
with an empty reassembly table before timeout) is refused by `whole`. -/
theorem v4_planted_drop_run_refused {n : Nat} (_places : 1 ≤ n)
    {q₀ : State} (init : State.Initial q₀ ∧ (hosts n).Start q₀)
    (fits : ∀ cap, q₀.reassembly_data4 = some cap → 8 ≤ cap) :
    ¬ ∃ log q, Machines.Rfc.Runs (· = q₀) (HostStep (hosts n) testCh) log q ∧
      (q.owed = [] ∧ q.reasm = [] ∧ q.held = none) ∧
      log.flatMap (whole (hosts n) testCh).below = [.input (.ipv4 frag4a .unicast)] ∧
      log.flatMap (whole (hosts n) testCh).above = [] ∧
      log.flatMap (whole (hosts n) testCh).up = [] ∧
      log.flatMap (whole (hosts n) testCh).down = [] ∧
      (∀ e ∈ log, ∀ t, timeOf n e = some t → t < 60000) := by
  rintro ⟨log, q, run, hfin, hB, hA, hU, hD, hT⟩
  have hInv : ∀ {l st}, Machines.Rfc.Runs (· = q₀) (HostStep (hosts n) testCh) l st →
      l.flatMap (whole (hosts n) testCh).above = [] →
      l.flatMap (whole (hosts n) testCh).up = [] →
      l.flatMap (whole (hosts n) testCh).down = [] →
      (∀ e ∈ l, ∀ t, timeOf n e = some t → t < 60000) →
      (l.flatMap (whole (hosts n) testCh).below = [] ∨
       l.flatMap (whole (hosts n) testCh).below = [.input (.ipv4 frag4a .unicast)]) →
      st.owed = [] ∧ st.slots = n ∧ st.six.configured = [] ∧ (∀ cap, st.reassembly_data4 = some cap → 8 ≤ cap) ∧
      ((l.flatMap (whole (hosts n) testCh).below = [] ∧ st.reasm = [] ∧ st.held = none) ∨
       (l.flatMap (whole (hosts n) testCh).below = [.input (.ipv4 frag4a .unicast)] ∧
          ∃ t₁, st.reasm = [(Host.key4 frag4a, opened t₁ frag4a)] ∧ st.held = none)) := by
    intro l st hr hAl hUl hDl hTl hBl
    induction hr with
    | nil hq =>
      subst hq
      refine ⟨init.1.2.1, init.2.2.2.2.2, by rw [init.2.1]; rfl, fits,
        .inl ⟨rfl, init.1.2.2.2.2.2.2.1, init.1.2.2.2.2.2.2.2.1⟩⟩
    | @snoc pre a b e _ hstep ih =>
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hAl hUl hDl hBl ⊢
      obtain ⟨hApre, hAe⟩ := List.append_eq_nil_iff.mp hAl
      obtain ⟨hUpre, hUe⟩ := List.append_eq_nil_iff.mp hUl
      obtain ⟨hDpre, hDe⟩ := List.append_eq_nil_iff.mp hDl
      have hTe := hTl e (List.mem_append_right _ (List.mem_singleton_self _))
      have hBlPre := flatMap_prefix_one hBl
      obtain ⟨hOwed, hSlots, hSix, hCap, hPh⟩ := ih hApre hUpre hDpre (fun x hx => hTl x (List.mem_append_left _ hx)) hBlPre
      cases heB : (whole (hosts n) testCh).below e with
      | nil =>
        obtain ⟨ho', hs', hc', hsix', hr', hh'⟩ :=
          silent_preserves_open4 heB hAe hUe hDe hTe hOwed hstep (hPh.imp And.right And.right)
        refine ⟨ho', hs'.trans hSlots, by rw [hsix']; exact hSix, fun cap h => hCap cap (hc' ▸ h), ?_⟩
        rw [List.append_nil, hr', hh']; exact hPh
      | cons b0 bs =>
        obtain rfl := below_len_le_one heB
        rw [heB] at hBl
        have ⟨hp0, hb0⟩ : pre.flatMap (whole (hosts n) testCh).below = [] ∧ b0 = .input (.ipv4 frag4a .unicast) := by
          rcases hBlPre with hp | hp <;> rw [hp] at hBl
          · rcases hBl with h | h
            · cases h
            · injection h with hx _; exact ⟨hp, hx⟩
          · rcases hBl with h | h <;> simp at h
        subst hb0
        have ⟨hRe, hHe⟩ : a.reasm = [] ∧ a.held = none := by
          rcases hPh with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · rw [hp0] at h1; cases h1
        cases e with
        | recv4 p link out =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv4.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          change Step ((hosts n).now a) testCh a (.recv4 frag4a .unicast out) b at hstep
          rw [hosts_now hSix] at hstep
          exact absurd hstep (frag4_not_recv4 hOwed frag4a_first.input frag4a_first.aligned (by
            cases hda : a.reassembly_data4 with
            | none =>
              change ¬ (limit4 testCfg < 20 + (piece4 frag4a).finish)
              unfold limit4 testCfg piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel
            | some cap =>
              have hc := hCap cap hda
              have : (piece4 frag4a).finish = 8 := by
                unfold piece4 Fragment.finish frag4a frag4aHdr udp16Payload; decide +kernel
              change ¬ (cap < (piece4 frag4a).finish); omega) trivial)
        | icmp4 _ p link _ _ _ =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv4.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          exact absurd hstep.1 (by unfold v4Protocol frag4a frag4aHdr udp16Payload; decide +kernel)
        | discardOverlap4 _ p link =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv4.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          obtain ⟨_, _, _, _, _, there, _⟩ := hstep; simp [hRe] at there
        | frag4 now p link =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv4.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          change Step ((hosts n).now a) testCh a (.frag4 now frag4a .unicast) b at hstep
          rw [hosts_now hSix] at hstep
          rw [opens_only frag4a_first (by simp [hRe]) hstep, hp0]
          exact ⟨hOwed, hSlots, hSix, hCap, .inr ⟨rfl, now, by simp [after, State.keep, hRe], hHe⟩⟩
        | refused => exact hstep.1.elim
        | _ => simp [whole, Machines.Rfc.ofSteps] at heB
  obtain ⟨_, _, _, _, hPh⟩ := hInv run hA hU hD hT (.inr hB)
  rcases hPh with ⟨h0, _⟩ | ⟨_, _, hre, _⟩
  · rw [hB] at h0; cases h0
  · rw [hfin.2.1] at hre; cases hre

/-- A planted IPv6 host that drops an arriving fragment while a place is free (finishing silently
with an empty reassembly table before timeout) is refused by `whole`. -/
theorem v6_planted_drop_run_refused {n : Nat} (_places : 1 ≤ n) :
    ¬ ∃ log, (whole (hosts n) testCh).Finished log ∧
      log.flatMap (whole (hosts n) testCh).below = [.input (.ipv6 frag6a false)] ∧
      log.flatMap (whole (hosts n) testCh).above = [] ∧
      log.flatMap (whole (hosts n) testCh).up = [] ∧
      log.flatMap (whole (hosts n) testCh).down = [] ∧
      (∀ e ∈ log, ∀ t, timeOf n e = some t → t < 60000) := by
  rintro ⟨log, ⟨⟨q, run, hfin⟩, _⟩, hB, hA, hU, hD, hT⟩
  have hwalkA : walkFrom testCfg frag6a (limit6 frag6a) (byteAt frag6a 6) 40 6 true = .fragment 40 6 := by
    unfold testCfg frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
  have hInv : ∀ {l st}, RunsOf n l st →
      l.flatMap (whole (hosts n) testCh).above = [] →
      l.flatMap (whole (hosts n) testCh).up = [] →
      l.flatMap (whole (hosts n) testCh).down = [] →
      (∀ e ∈ l, ∀ t, timeOf n e = some t → t < 60000) →
      (l.flatMap (whole (hosts n) testCh).below = [] ∨
       l.flatMap (whole (hosts n) testCh).below = [.input (.ipv6 frag6a false)]) →
      st.owed = [] ∧ st.slots = n ∧ st.six.configured = [] ∧
      ((l.flatMap (whole (hosts n) testCh).below = [] ∧ st.reasm = [] ∧ st.held = none) ∨
       (l.flatMap (whole (hosts n) testCh).below = [.input (.ipv6 frag6a false)] ∧
          ∃ t₁, st.reasm = [(key6a, opened6 t₁)] ∧ st.held = none)) := by
    intro l st hr hAl hUl hDl hTl hBl
    induction hr with
    | nil init =>
      refine ⟨init.1.2.1, init.2.2.2.2.2, by rw [init.2.1]; rfl,
        .inl ⟨rfl, init.1.2.2.2.2.2.2.1, init.1.2.2.2.2.2.2.2.1⟩⟩
    | @snoc pre a b e _ hstep ih =>
      simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hAl hUl hDl hBl ⊢
      obtain ⟨hApre, hAe⟩ := List.append_eq_nil_iff.mp hAl
      obtain ⟨hUpre, hUe⟩ := List.append_eq_nil_iff.mp hUl
      obtain ⟨hDpre, hDe⟩ := List.append_eq_nil_iff.mp hDl
      have hTe := hTl e (List.mem_append_right _ (List.mem_singleton_self _))
      have hBlPre := flatMap_prefix_one hBl
      obtain ⟨hOwed, hSlots, hSix, hPh⟩ := ih hApre hUpre hDpre (fun x hx => hTl x (List.mem_append_left _ hx)) hBlPre
      cases heB : (whole (hosts n) testCh).below e with
      | nil =>
        obtain ⟨ho', hs', hsix', hr', hh'⟩ :=
          silent_preserves_open6 heB hAe hUe hDe hTe hOwed hstep (hPh.imp And.right And.right)
        refine ⟨ho', hs'.trans hSlots, by rw [hsix']; exact hSix, ?_⟩
        rw [List.append_nil, hr', hh']; exact hPh
      | cons b0 bs =>
        obtain rfl := below_len_le_one heB
        rw [heB] at hBl
        have ⟨hp0, hb0⟩ : pre.flatMap (whole (hosts n) testCh).below = [] ∧ b0 = .input (.ipv6 frag6a false) := by
          rcases hBlPre with hp | hp <;> rw [hp] at hBl
          · rcases hBl with h | h
            · cases h
            · injection h with hx _; exact ⟨hp, hx⟩
          · rcases hBl with h | h <;> simp at h
        subst hb0
        have ⟨hRe, hHe⟩ : a.reasm = [] ∧ a.held = none := by
          rcases hPh with ⟨_, h⟩ | ⟨h1, _⟩
          · exact h
          · rw [hp0] at h1; cases h1
        cases e with
        | recv6 p group out =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv6.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          change Step ((hosts n).now a) testCh a (.recv6 frag6a false out) b at hstep
          rw [hosts_now hSix] at hstep
          exact absurd hstep (frag6_not_recv6 hOwed frag6a_input frag6a_data.1 (by have := frag6a_data.2; omega)
            (by unfold limit6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel))
        | reject6 now p group err owe =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv6.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          change Step ((hosts n).now a) testCh a (.reject6 now frag6a false err owe) b at hstep
          rw [hosts_now hSix] at hstep
          exact absurd hstep (frag6_not_reject6 frag6a_no_error)
        | icmp6 now p group out act owe =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv6.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          change Step ((hosts n).now a) testCh a (.icmp6 now frag6a false out act owe) b at hstep
          rw [hosts_now hSix] at hstep
          exact absurd hstep (frag6_not_icmp6 hwalkA)
        | frag6 now p group pos field =>
          simp only [whole, Machines.Rfc.ofSteps, List.cons.injEq, and_true, Below.input.injEq,
            StackBoundary.IpInput.ipv6.injEq] at heB
          obtain ⟨rfl, rfl⟩ := heB
          change Step ((hosts n).now a) testCh a (.frag6 now frag6a false pos field) b at hstep
          rw [hosts_now hSix] at hstep
          obtain ⟨_, _, _, walk', _, r', ⟨_, _, made⟩ | ⟨_, there, _⟩, ends⟩ := hstep
          · rw [hwalkA] at walk'; injection walk' with hpos hfield; subst hpos; subst hfield
            have hmore : (piece6 frag6a (limit6 frag6a) 40).more = true := by
              unfold piece6 frag6a peerIp6 hostIp6 udp16Payload; decide +kernel
            have hr' : r' = opened6 now := by simp [made, opened6, r6a, hmore, timeout]
            subst hr'
            rcases ends with ⟨_, rfl⟩ | ⟨fin, _⟩
            · rw [hp0]
              exact ⟨hOwed, hSlots, hSix, .inr ⟨rfl, now, by simp [State.keep, hRe, key6a], hHe⟩⟩
            · exact absurd fin (not_finished_of_last_none _ rfl)
          · simp [hRe] at there
        | refused => exact hstep.1.elim
        | _ => simp [whole, Machines.Rfc.ofSteps] at heB
  obtain ⟨_, _, _, hPh⟩ := hInv run hA hU hD hT (.inr hB)
  rcases hPh with ⟨h0, _⟩ | ⟨_, _, hre, _⟩
  · rw [hB] at h0; cases h0
  · rw [hfin.2.1] at hre; cases hre

end FictionetSpec.Ip.Host.Whole.SlotCountWitnesses
