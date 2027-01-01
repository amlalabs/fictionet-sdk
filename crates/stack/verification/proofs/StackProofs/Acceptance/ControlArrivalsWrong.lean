import StackProofs.Acceptance.ControlOwed
import StackAcceptance.IpPackets6
import Ip.Facts.HeaderWalk
import IpLayer.Top.Form.InsideMove
import IpLayer.Top.Runs.FinishWitness

/-! # Hosts with six IP bugs are refused

No run of `ControlRun` has the step of a host that

* drops a packet whose headers end at an upper layer in silence (`ipsec_dropped_refuted`), or at a Next Header the host does not
  recognize, as AH and ESP are to a host without IPsec (`unrecognized_dropped_refuted`);
* says that such a packet has a Next Header it does not recognize, and tells the source nothing, with no reason (`unrecognized_untold_refuted`);
* hands up a packet to an interface-local group from another node (`interface_local_refuted`), or one with too much padding (`padded_refuted`);
* leaves an Echo Request to a group unanswered with no reason (`group_echo_refuted`);
* gives up a reassembly whose deadline is still to come for a fragment of another datagram, but the oldest one when every place is
  taken (`fragment_keeps_live_reassemblies`): not a newer one (`newer_given_up_refuted`), and none while a place is free
  (`given_up_with_a_free_place_refuted`).

`echo_sound`, `ah_packet`, `esp_packet`, `local_packet`, `padded_packet` and `echo_packet` are packets these speak of. -/

open Aeneas Aeneas.Std
open IpLayerHost IpLayerTop IpLayerAcceptance.Runs StackAcceptance.IpRuns
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls

set_option autoImplicit false

namespace StackAccept

variable {c₀ : fictionet_layer_ip.Config} {start : IpEvolvedState → Prop} {log : List IpNativeRoutedEv} {st : IpEvolvedState}
  {e : IpNativeRoutedEv}

/-- The last event of a run is a step of the rules, and one the text allows, at the state before it. -/
theorem last_event (run : ControlRun c₀ start (log ++ [e]) st) :
    ∃ before, ControlRun c₀ start log before ∧ IpNativeRoutedStep c₀ before e st ∧ Arrived c₀ before e ∧
      Explained c₀ (errors4 log) before e := by
  generalize is : log ++ [e] = whole at run
  cases run with
  | nil => exact absurd is (by simp)
  | next run step explained _ arrived =>
    obtain ⟨rfl, h⟩ := List.append_inj' is rfl
    cases h
    exact ⟨_, run, step, arrived, explained⟩

/-- The host in force at `e` walks a packet's headers as every host of the stack does. -/
theorem walks (st : IpEvolvedState) (e : IpNativeRoutedEv) : Walks
    (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))) := by
  unfold seenBy; split <;> exact ⟨rfl, rfl, rfl⟩

/-- The packet has no reason to be dropped whatever it is, and its options have no error. -/
structure Sound6 (p : List UInt8) : Prop where
  long : 40 ≤ p.length ∧ v6Version p = 6 ∧ 40 + v6PacketPayloadLength p ≤ p.length
  soft : (ipv6Walk (protocolConfig6 bare) p).soft = []
  early : v6EarlyHbhError (protocolConfig6 bare) p = none
  padded : overPadded bare p (p.length + 1) (byteAt p 6) 40 true = false
  size : limit6 p < 2 ^ 32
  source : multicast6 (source6 p) = false ∧ loopback6 (source6 p) = false
  destination : interfaceLocal6 (destination6 p) = false ∧ loopback6 (destination6 p) = false ∧ scopeZero6 (destination6 p) = false

/-- What ends the processing of such a packet is the error its headers end with. -/
theorem Sound6.stopped {cfg : HostConfig} {p : List UInt8} (same : Walks cfg) (sound : Sound6 p) {e : Ipv6Error} (stops : Stops6 cfg p e) :
    ∃ es, (ipv6Walk (protocolConfig6 bare) p).result = .error es ∧ e ∈ es := by
  obtain ⟨has, _, whole, version, _⟩ := stops
  rw [same.protocol] at has
  have met : v6EarlyHbhError (protocolConfig6 bare) p = some e ∨ e ∈ (ipv6Walk (protocolConfig6 bare) p).soft ∨
      ∃ es, (ipv6Walk (protocolConfig6 bare) p).result = .error es ∧ e ∈ es := by
    cases e
    case truncated => exact absurd rfl whole
    case badVersion => exact absurd rfl version
    all_goals
      obtain ⟨_, _, h | ⟨_, h | h⟩⟩ := has
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
  rcases met with h | h | h
  · rw [sound.early] at h; cases h
  · rw [sound.soft] at h; cases h
  · exact h

/-- A packet to the host that has no reason of `Dropped6`, is no fragment and has no error that needs no message is not dropped
in silence. -/
theorem silence_refuted {p : List UInt8} {group : Bool} (known : wholeEvent e = some (.recv6 p group .none)) (sound : Sound6 p)
    (next : walked bare p ≠ .noNext) (whole : ∀ position field, walked bare p ≠ .fragment position field)
    (told : ∀ cfg, Walks cfg → ¬ NeedsNoMessage6 cfg p)
    (here : ∀ st : IpEvolvedState, ControlRun c₀ start log st → ToHost (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e)))
        p) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, arrived, -⟩ := last_event run
  have same := walks (c₀ := c₀) before e
  simp only [Arrived, known] at arrived
  rcases arrived with (h | h | (h | h) | h | h | h) | h | ⟨_, _, h, _⟩
  · obtain ⟨a, b, c⟩ := sound.long
    rcases h with h | ⟨_, _, h⟩ <;> omega
  · exact h.2 sound.long.2.1
  · exact h ⟨sound.destination.2.1, here before ran, sound.source.1, sound.source.2, sound.destination.2.2,
    fun local_ => by rw [sound.destination.1] at local_; cases local_⟩
  · rw [sound.destination.1] at h; cases h.2
  · unfold OverPadded6 at h; rw [same.overPadded, sound.padded] at h; cases h
  · exact next (same.walked p ▸ h)
  · exact absurd h.1 (Nat.not_le.mpr sound.size)
  · exact told _ same h
  · exact whole _ _ (same.walked p ▸ h)

/-- A packet to the host whose headers end at an upper layer is not dropped in silence. -/
theorem ipsec_dropped_refuted {p : List UInt8} {group : Bool} {protocol position : Nat} (known : wholeEvent e = some (.recv6 p group .none))
    (sound : Sound6 p) (ipsec : walked bare p = .upper protocol position)
    (here : ∀ st : IpEvolvedState, ControlRun c₀ start log st → ToHost (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e)))
        p) :
    ¬ ControlRun c₀ start (log ++ [e]) st :=
  silence_refuted known sound (by simp [ipsec]) (by simp [ipsec]) (fun _ same ⟨_, stops, _⟩ => by
    obtain ⟨_, result, member⟩ := sound.stopped same stops
    obtain ⟨at_, rfl⟩ := upper_error sound.long.2.2 ipsec result
    exact stops.2.2.2.2 at_ (List.mem_singleton.mp member)) here

/-- Nor is one whose headers end at a Next Header the host does not recognize, as those of AH and ESP are (`ah_packet`, `esp_packet`). -/
theorem unrecognized_dropped_refuted {p : List UInt8} {group : Bool} {at_ : Nat} (known : wholeEvent e = some (.recv6 p group .none))
    (sound : Sound6 p) (walk : walked bare p = .problem 1 at_ false) (short : at_ < 2 ^ 32)
    (ends : (ipv6Walk (protocolConfig6 bare) p).result = .error [.nextHeaderUnrecognized at_])
    (here : ∀ st : IpEvolvedState, ControlRun c₀ start log st → ToHost (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e)))
        p) :
    ¬ ControlRun c₀ start (log ++ [e]) st :=
  silence_refuted known sound (by simp [walk]) (by simp [walk]) (fun _ same ⟨_, stops, _, other⟩ => by
    obtain ⟨_, result, member⟩ := sound.stopped same stops
    rw [ends] at result; cases result
    exact other ⟨at_, short, List.mem_singleton.mp member⟩) here

/-- A host that names the error and owes no message has one of the reasons of `QuietError6`. -/
theorem unrecognized_untold_refuted {now at_ : Nat} {p : List UInt8} {group : Bool}
    (known : wholeEvent e = some (.reject6 now p group (.nextHeaderUnrecognized at_) none)) (short : at_ < 2 ^ 32)
    (may : ∀ st : IpEvolvedState, ControlRun c₀ start log st → ¬ QuietError6 (seenBy e (st.hostConfig c₀)) st now p group) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, -, explained⟩ := last_event run
  rw [Explained, known] at explained
  exact may before ran (explained ⟨at_, short, rfl⟩)

/-- A packet with a reason to be dropped is not handed up. -/
theorem dropped_not_told {p : List UInt8} {group : Bool} {protocol : Nat} {d : Received}
    (known : wholeEvent e = some (.recv6 p group (.transport protocol d)))
    (drop : ∀ st : IpEvolvedState, ControlRun c₀ start log st →
      Dropped6 (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))) st.q.loopback p) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, arrived, -⟩ := last_event run
  simp only [Arrived, known, Told6] at arrived
  exact arrived (drop before ran)

theorem interface_local_refuted {p : List UInt8} {group : Bool} {protocol : Nat} {d : Received}
    (known : wholeEvent e = some (.recv6 p group (.transport protocol d))) (local_ : interfaceLocal6 (destination6 p) = true)
    (wire : ∀ st, ControlRun c₀ start log st → st.q.loopback = false) : ¬ ControlRun c₀ start (log ++ [e]) st :=
  dropped_not_told known fun st ran => .inr (.inr (.inl (.inr ⟨wire st ran, local_⟩)))

theorem padded_refuted {p : List UInt8} {group : Bool} {protocol : Nat} {d : Received}
    (known : wholeEvent e = some (.recv6 p group (.transport protocol d))) (padded : OverPadded6 bare p) :
    ¬ ControlRun c₀ start (log ++ [e]) st :=
  dropped_not_told known fun st _ => .inr (.inr (.inr (.inl (by
    unfold OverPadded6 at padded ⊢; rw [(walks st e).overPadded]; exact padded))))

/-- An Echo Request, to a group or not, is answered when the host has no reason not to. -/
theorem group_echo_refuted {now : Nat} {p : List UInt8} {group : Bool} {out : Host.Upward} {act : Icmp6Action}
    (known : wholeEvent e = some (.icmp6 now p group out act []))
    (asks : ∀ st : IpEvolvedState, ControlRun c₀ start log st →
      let cfg := seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))
      EchoRequest6 cfg p ∧ ¬ EchoDrop6 cfg st.q (Answerable6 st cfg p) p) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, arrived, -⟩ := last_event run
  simp only [Arrived, known, Told6] at arrived
  obtain ⟨echo, may⟩ := asks before ran
  exact may ((arrived.2 echo).mp trivial)

/-- A fragment of the datagram `k` arrives at the clock `now`, and the host takes it in or drops it. -/
def FragmentArrives (now : Nat) (k : Key) : Whole.Ev → Prop
  | .frag4 t p _ | .discardOverlap4 t p _ => t = now ∧ k = Host.key4 p
  | .frag6 t p _ position _ => t = now ∧ k = .v6 (source6 p) (destination6 p) (fragId p position)
  | _ => False

/-- The reassembly of `other` is the one a host may give up at the clock `now` for a fragment of the datagram `k`: every place is
taken, none by `k` or by a reassembly past its deadline, and it is the oldest. -/
def GivesWay (q : Whole.State) (now : Nat) (k other : Key) (r : Reassembly) : Prop :=
  q.slots ≤ q.reasm.length ∧ (∀ e ∈ q.reasm, e.1 ≠ k ∧ now < e.2.deadline) ∧ q.reasm.head? = some (other, r)

/-- A fragment kept leaves every reassembly of another datagram as it is, but one that gives way. -/
theorem keep_others {q : Whole.State} {now : Nat} {k other : Key} {r r' : Reassembly} (there : (other, r) ∈ q.reasm) (apart : other ≠ k)
    (due : (∀ r, (k, r) ∉ q.reasm) → q.slots ≤ q.reasm.length → ∀ e ∈ q.reasm, now < e.2.deadline) :
    (other, r) ∈ q.keep k r' ∨ GivesWay q now k other r := by
  unfold Whole.State.keep
  split
  · exact .inl (List.mem_map.mpr ⟨_, there, by simp [apart]⟩)
  · rename_i none_
    have new : ∀ e ∈ q.reasm, e.1 ≠ k := fun e he is => none_ (List.any_eq_true.mpr ⟨e, he, decide_eq_true is⟩)
    split
    · rename_i full
      have live := due (fun r h => new _ h rfl) full
      match h : q.reasm, there with
      | _ :: _, .head _ => exact .inr ⟨full, fun e he => ⟨new e he, live e he⟩, by rw [h]; rfl⟩
      | _ :: _, .tail _ there => exact .inl (List.mem_append_left _ there)
    · exact .inl (List.mem_append_left _ there)

/-- No rule for a fragment that arrives touches a reassembly of another datagram, but one that gives way. -/
theorem step_keeps_others {cfg : HostConfig} {q q' : Whole.State} {ev : Whole.Ev} {now : Nat} {k other : Key} {r : Reassembly}
    (arrives : FragmentArrives now k ev) (step : Whole.Step cfg ipChoices q ev q') (there : (other, r) ∈ q.reasm)
    (apart : other ≠ k) : (other, r) ∈ q'.reasm ∨ GivesWay q now k other r := by
  cases ev <;> try exact arrives.elim
  all_goals obtain ⟨rfl, rfl⟩ := arrives
  case discardOverlap4 =>
    obtain ⟨_, _, _, _, _, _, _, _, _, rfl⟩ := step
    exact .inl (List.mem_filter.mpr ⟨there, decide_eq_true apart⟩)
  case frag4 =>
    obtain ⟨_, _, _, _, _, _, _, opens, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := step <;>
      exact keep_others there apart fun new => opens.elim (·.2.1.2) fun ⟨r, h, _⟩ => absurd h (new r)
  case frag6 =>
    obtain ⟨_, _, _, _, _, _, opens, ⟨_, rfl⟩ | ⟨_, rfl⟩⟩ := step <;>
      exact keep_others there apart fun new => opens.elim (·.2.1.2) fun ⟨r, h, _⟩ => absurd h (new r)

/-- When a fragment arrives, every reassembly of another datagram whose deadline is still to come stays as it is, but one: when every
place is taken, none by a reassembly past its deadline, the oldest gives way to a new datagram. -/
theorem fragment_keeps_live_reassemblies {ev : Whole.Ev} {now : Nat} {k : Key} (known : wholeEvent e = some ev)
    (arrives : FragmentArrives now k ev) (run : ControlRun c₀ start (log ++ [e]) st) :
    ∃ before, ControlRun c₀ start log before ∧ IpNativeRoutedStep c₀ before e st ∧
      ∀ other r, (other, r) ∈ before.q.reasm → other ≠ k → now < r.deadline →
        (other, r) ∈ st.q.reasm ∨ GivesWay before.q now k other r := by
  obtain ⟨before, ran, step, -⟩ := last_event run
  refine ⟨before, ran, step, fun other r there apart _ => ?_⟩
  cases e with
  | evolved e =>
    obtain ⟨step, -, -⟩ := step
    cases e <;> simp only [wholeEvent, Option.some.injEq, reduceCtorEq] at known <;> subst known
    case normal ev =>
      obtain ⟨⟨_, _, ⟨_, step, rfl⟩, rfl⟩, _⟩ := step
      have ordinary : ¬ ev.Reconfig := by cases ev <;> first | exact arrives.elim | exact id
      exact (step_keeps_others arrives ((Whole.hostStep_iff ordinary).1 step) there apart :)
    case routed => obtain ⟨_, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step; exact (step_keeps_others arrives step there apart :)
    case taken ev _ _ _ _ =>
      obtain ⟨_, _, _, _, _, _, _, ⟨_, step, rfl⟩, rfl⟩ := step
      cases ev <;> first | exact arrives.elim | exact (step_keeps_others arrives step there apart :)
    case routedWrap4 => obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := step; exact arrives.elim
    case routedWrap6 => obtain ⟨_, _, _, _, rfl, _⟩ := step; exact arrives.elim
    case configuredReconfig6 => obtain ⟨_, _, _, _, ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩⟩ := step <;> exact arrives.elim
  | inHost =>
    cases known
    obtain ⟨_, _, move, rfl⟩ := IpNativeRoutedStep.inside step
    have moved := move.step
    cases ev <;> first | exact arrives.elim | exact (step_keeps_others arrives moved there apart :)
  | _ => cases known

/-- Another than the oldest is given up. -/
theorem newer_given_up_refuted {ev : Whole.Ev} {now : Nat} {k : Key} (known : wholeEvent e = some ev) (arrives : FragmentArrives now k ev)
    (gone : ∀ before, ControlRun c₀ start log before → ∃ other r, (other, r) ∈ before.q.reasm ∧ other ≠ k ∧ now < r.deadline ∧
      before.q.reasm.head? ≠ some (other, r) ∧ (other, r) ∉ st.q.reasm) : ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, keeps⟩ := fragment_keeps_live_reassemblies known arrives run
  obtain ⟨other, r, there, apart, live, newer, lost⟩ := gone before ran
  exact (keeps other r there apart live).elim lost (newer ·.2.2)

/-- One is given up while a place is free. -/
theorem given_up_with_a_free_place_refuted {ev : Whole.Ev} {now : Nat} {k : Key} (known : wholeEvent e = some ev)
    (arrives : FragmentArrives now k ev) (gone : ∀ before, ControlRun c₀ start log before → ∃ other r, (other, r) ∈ before.q.reasm ∧
      other ≠ k ∧ now < r.deadline ∧ before.q.reasm.length < before.q.slots ∧ (other, r) ∉ st.q.reasm) :
    ¬ ControlRun c₀ start (log ++ [e]) st := by
  intro run
  obtain ⟨before, ran, -, keeps⟩ := fragment_keeps_live_reassemblies known arrives run
  obtain ⟨other, r, there, apart, live, free, lost⟩ := gone before ran
  exact (keeps other r there apart live).elim lost (Nat.not_le.mpr free ·.1)

/-! ## The packets -/

/-- The octets of `fe80::2`. -/
private def far : List UInt8 := [0xfe, 0x80] ++ List.replicate 13 0 ++ [2]
private def packet (next : UInt8) (source destination body : List UInt8) : List UInt8 :=
  [0x60, 0, 0, 0, 0, UInt8.ofNat body.length, next, 64] ++ source ++ destination ++ body
private def udp : List UInt8 := [0x30, 0x39, 0x27, 0x0f, 0, 8, 0, 0]

private def nodeLocal : List UInt8 := packet 17 far ([0xff, 1] ++ List.replicate 13 0 ++ [1]) udp
/-- A Hop-by-Hop header with one PadN of ten octets. -/
private def padded : List UInt8 := packet 0 far allNodes ([17, 1, 1, 8] ++ List.replicate 8 0 ++ [1, 2, 0, 0] ++ udp)
private def echo : List UInt8 := packet 58 far allNodes [128, 0, 130, 52, 0, 1, 0, 1]

theorem echo_sound : Sound6 echo ∧ walked bare echo = .upper 58 40 := by
  refine ⟨?_, by decide +kernel⟩
  constructor <;> decide +kernel
/-- An Authentication Header with UDP after it, and an ESP, to `fe80::1`: `Next Header`, octet 6, is what the host does not recognize. -/
private def near : List UInt8 := [0xfe, 0x80] ++ List.replicate 13 0 ++ [1]
private def ah : List UInt8 := packet 51 far near ([17, 2] ++ List.replicate 5 0 ++ [1] ++ List.replicate 8 0 ++ udp)
private def esp : List UInt8 := packet 50 far near (List.replicate 3 0 ++ [1] ++ List.replicate 12 0)
theorem ah_packet : Sound6 ah ∧ walked bare ah = .problem 1 6 false ∧
    (ipv6Walk (protocolConfig6 bare) ah).result = .error [.nextHeaderUnrecognized 6] := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  constructor <;> decide +kernel
theorem esp_packet : Sound6 esp ∧ walked bare esp = .problem 1 6 false ∧
    (ipv6Walk (protocolConfig6 bare) esp).result = .error [.nextHeaderUnrecognized 6] := by
  refine ⟨?_, by decide +kernel, by decide +kernel⟩
  constructor <;> decide +kernel
theorem local_packet : interfaceLocal6 (destination6 nodeLocal) = true := by decide +kernel
theorem padded_packet : OverPadded6 bare padded := by unfold OverPadded6; decide +kernel
/-- Every host of the stack reads it as an Echo Request. -/
theorem echo_packet (st : IpEvolvedState) (e : IpNativeRoutedEv) :
    EchoRequest6 (seenBy e (hostConfigTaking (st.hostConfig c₀) (takenIn e))) echo := by
  refine ⟨40, ?_, by unfold WellFormed6; decide +kernel, ?_, 0, 1, 1, [], by decide +kernel⟩
  · rw [(walks st e).walked]; decide +kernel
  · intro error; cases error <;> simp only [Icmp6HasError, Icmp6ChecksumVerifies, ChecksumVerifies] <;> decide +kernel

/-! ## One host that has each bug

`neighbor` has the address `fe80::1`, and nothing happened yet when the packet arrives. So each theorem above speaks of a step that a
host can take. -/

open FinishWitness AuditR3Witnesses

/-- A run with no event is still at its start. -/
theorem at_rest {host st : IpEvolvedState} (run : ControlRun c₀ (· = host) [] st) : st = host := by
  generalize is : ([] : List IpNativeRoutedEv) = log at run
  cases run with
  | nil at_ => exact at_
  | next => simp at is

def neighbor : IpEvolvedState :=
  { FinishWitness.start with q := { FinishWitness.start.q with six := ⟨[], [(near, 64)], none, none⟩ } }

/-- The host says `ev` of the packet that arrives first. -/
def Reports (host : IpEvolvedState) (ev : Whole.Ev) (st : IpEvolvedState) : Prop :=
  ControlRun settings (· = host) [.evolved (.normal ev)] st

theorem echo_dropped : ¬ Reports neighbor (.recv6 echo true .none) st :=
  ipsec_dropped_refuted (log := []) rfl echo_sound.1 echo_sound.2 fun _ run => by
    rw [at_rest run]; unfold ToHost; decide +kernel

theorem ah_dropped : ¬ Reports neighbor (.recv6 ah false .none) st :=
  unrecognized_dropped_refuted (log := []) rfl ah_packet.1 ah_packet.2.1 (by decide) ah_packet.2.2 fun _ run => by
    rw [at_rest run]; unfold ToHost; decide +kernel

theorem ah_untold : ¬ Reports neighbor (.reject6 0 ah false (.nextHeaderUnrecognized 6) none) st :=
  unrecognized_untold_refuted (log := []) rfl (by decide) fun _ run => by
    rw [at_rest run]
    rintro ((forbidden | limit | no | no) | full)
    · rcases forbidden with ⟨_, upper, -⟩ | h
      · have next : _ = some nhIcmpv6 := congrArg (Option.map Prod.fst) upper
        revert next; decide +kernel
      · revert h; decide +kernel
    · exact limit fun _ _ => (List.length_filter_le ..).trans (Nat.le_add_right_of_le (by decide))
    · exact no ⟨_, .onLink (by decide +kernel)⟩
    · exact no ⟨addr6 near, by unfold nodeAddresses; decide +kernel⟩
    · revert full; decide

theorem node_local_taken {d : Received} : ¬ Reports neighbor (.recv6 nodeLocal true (.transport 17 d)) st :=
  interface_local_refuted (log := []) rfl local_packet fun _ run => by rw [at_rest run]; rfl

theorem padded_taken {d : Received} : ¬ Reports neighbor (.recv6 padded true (.transport 17 d)) st :=
  padded_refuted (log := []) rfl padded_packet

theorem echo_unanswered : ¬ Reports neighbor (.icmp6 0 echo true .none .discard []) st :=
  group_echo_refuted (log := []) rfl fun _ run => by
    rw [at_rest run]
    refine ⟨echo_packet _ _, ?_⟩
    rintro (full | unnamed | inside | no | ⟨-, no⟩ | ⟨long, -⟩)
    · revert full; decide
    · revert unnamed; decide +kernel
    · revert inside; decide +kernel
    · exact no ⟨_, .onLink (by decide +kernel)⟩
    · exact no ⟨addr6 near, by unfold nodeAddresses; decide +kernel⟩
    · revert long; decide +kernel

/-- It waits for the rest of two datagrams. -/
def waitsForTwo : IpEvolvedState :=
  { FinishWitness.start with
    q := { FinishWitness.start.q with slots := 2, reasm := [(Host.key4 icmp4Frag0, rIcmp4a), (Host.key4 frag4a, waiting)] } }

theorem newer_given_up : ¬ Reports waitsForTwo (.frag4 0 ecnFrag0 .unicast)
    { waitsForTwo with q := { waitsForTwo.q with reasm := [(Host.key4 icmp4Frag0, rIcmp4a)] } } :=
  newer_given_up_refuted (log := []) rfl ⟨rfl, rfl⟩ fun _ run => by
    rw [at_rest run]
    refine ⟨Host.key4 frag4a, waiting, by simp [waitsForTwo], by decide +kernel, by decide, ?_, ?_⟩
    · exact fun is => absurd (Prod.ext_iff.mp (Option.some.inj is)).1 (by decide +kernel)
    · exact fun mem => absurd (Prod.ext_iff.mp (List.mem_singleton.mp mem)).1 (by decide +kernel)

theorem given_up_with_a_free_place : ¬ Reports half (.frag4 0 ecnFrag0 .unicast) FinishWitness.start :=
  given_up_with_a_free_place_refuted (log := []) rfl ⟨rfl, rfl⟩ fun _ run => by
    rw [at_rest run]
    exact ⟨Host.key4 frag4a, waiting, List.mem_singleton_self _, by decide +kernel, by decide, by decide, List.not_mem_nil⟩

end StackAccept
