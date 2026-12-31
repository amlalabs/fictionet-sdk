import IpLayer.Top.Form.MarkedAddresses
import IpLayer.Top.Inside.NotOwed
import StackProofs.Acceptance.WholeStack
import StackProofs.Top.Accept.MessagesWire
import StackProofs.Top.Control.AnyStart

/-! # The addresses that a program gave

`run_addresses` says that the IPv4 addresses of IP's record are those it was given last, whichever run of its rules is looked at.

In the runs of the wrong stacks the program gives the interface at most the address 192.0.2.1, and all it sends goes to other hosts
(`Outward`). A TCP segment that went inside such a host is a transport's packet there (`Replay.tcp_sent_inside`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackAccept

noncomputable section

variable {s : Settings} {log : List IpNativeRoutedEv} {st st' : IpEvolvedState}

/-- The IPv4 addresses that IP was given last. -/
def givenLast (log : List IpNativeRoutedEv) : List fictionet_layer_ip.Cidr4 :=
  ((log.filterMap fun
    | .evolved (.commit change) => some change.addrs4
    | _ => none).getLast?).getD []

/-- Each of them stands in a change of the addresses that is on record. -/
private theorem given_of_last {cidr : fictionet_layer_ip.Cidr4} (held : cidr ∈ givenLast log) :
    ∃ change, .evolved (.commit change) ∈ log ∧ cidr ∈ change.addrs4 := by
  unfold givenLast at held
  cases last : (log.filterMap fun | .evolved (.commit change) => some change.addrs4 | _ => none).getLast? with
  | none => rw [last] at held; cases held
  | some addrs =>
    rw [last] at held
    obtain ⟨e, there, is⟩ := List.mem_filterMap.mp (List.mem_of_getLast? last)
    split at is <;> cases is
    exact ⟨_, there, held⟩

/-- A step sets the IPv4 addresses, and whether IP takes in others by its routes, only as it was told. -/
theorem step_settings {c₀ : fictionet_layer_ip.Config} {e : IpNativeRoutedEv} (step : IpNativeRoutedStep c₀ st e st') :
    st'.addrs4 = (match e with | .evolved (.commit change) => change.addrs4 | _ => st.addrs4) ∧
      st'.anyIp = match e with | .evolved (.setting (.anyIp on _)) => on | _ => st.anyIp := by
  cases e with
  | evolved e =>
    have moved : IpEvolvedMove c₀ st e st' := by
      have step := step.1
      cases e <;> first | exact step.1 | exact step.2 | exact step
    cases e with
    | normal => obtain ⟨-, _, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | routed => obtain ⟨-, -, -, -, -, _, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | taken => obtain ⟨-, -, -, -, -, -, _, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | routedWrap4 => obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | routedWrap6 => obtain ⟨_, _, _, _, -, -, -, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | commit => obtain ⟨-, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | setting ev =>
      cases ev with
      | anyIp => obtain ⟨-, rfl⟩ := moved; exact ⟨rfl, rfl⟩
      | group => obtain ⟨-, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
      | timeout => obtain ⟨_, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | configuredOut => obtain ⟨_, -, -, -, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | configuredOutUnsent => obtain ⟨_, -, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | groupOut => obtain ⟨_, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | groupOutUnsent => obtain ⟨_, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | configuredExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := moved; exact ⟨rfl, rfl⟩
    | configuredReconfig6 => obtain ⟨-, -, -, ⟨_, -, rfl⟩ | ⟨_, -, rfl⟩⟩ := moved <;> exact ⟨rfl, rfl⟩
  | inHost => obtain ⟨_, _, -, rfl⟩ := step.inside; exact ⟨rfl, rfl⟩
  | orderedExpire4 => obtain ⟨_, -, -, -, -, -, rfl⟩ := step; exact ⟨rfl, rfl⟩
  | routedRedirect4 now k =>
    cases k with
    | none => obtain ⟨-, -, -, -, -, _, _, -, -, -, rfl⟩ := step; exact ⟨rfl, rfl⟩
    | some k =>
      obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := step
      exact ⟨rfl, rfl⟩

theorem run_addresses (runs : IpNativeRoutedRuns s.ip [] [] [] noSix log st) : st.addrs4 = givenLast log := by
  induction runs with
  | nil made => exact made.2.1
  | @snoc _ _ _ e _ step ih =>
    rw [(step_settings step).1, ih]
    unfold givenLast
    rw [List.filterMap_append, List.getLast?_append]
    cases e with
    | evolved e => cases e <;> rfl
    | _ => rfl

/-- IP takes in no address by its routes while none told it to. -/
theorem run_plain (runs : IpNativeRoutedRuns s.ip [] [] [] noSix log st) (off : s.ip.any_ip = false)
    (kept : ∀ on reading, .evolved (.setting (.anyIp on reading)) ∉ log) : st.anyIp = false := by
  induction runs with
  | nil made => exact made.1.2.1.trans off
  | snoc _ step ih =>
    rw [(step_settings step).2]
    split
    · exact absurd (List.mem_append_right _ (.head _)) (kept _ _)
    · exact ih fun on reading inside => kept on reading (List.mem_append_left _ inside)

/-! ## A program with one address -/

/-- An IPv4 address that is not 192.0.2.1. -/
def Elsewhere (address : addresses.Address) : Prop := isV6 address = false ∧ valueOf address ≠ 3221225985

/-- The program gives the interface no address but 192.0.2.1, has it take in no others by its routes, waits for no connection, and
opens connections and sends datagrams only to other hosts over IPv4. -/
def OutwardCall : ProgramCall → Prop
  | .addresses asked _ => (∀ given ∈ askedOf asked false, given.1 = 3221225985) ∧ askedOf asked true = []
  | .tcpConnect _ remote _ _ => Elsewhere remote.address
  | .udpSend _ _ to_ _ | .udpRoom _ _ to_ _ => Elsewhere to_.remote.address
  | .anyIp _ | .tcpListen .. | .listenerOpen .. | .tcpAccept .. => False
  | _ => True

/-- Such a call, in which only IPv4 packets of other hosts come, each in a frame of that type. -/
def Outward (medium : fictionet_layer_link.Medium) (step : Step) : Prop :=
  OutwardCall step.call ∧ ∀ frame ∈ step.read, typeIs medium frame 2048 ∧ octet (packetIn medium frame) 0 / 16 = 4 ∧
    ((packetIn medium frame).drop 12).take 4 ≠ [192#u8, 0#u8, 2#u8, 1#u8]

theorem Outward.quiet {medium : fictionet_layer_link.Medium} {step : Step} {call : ProgramCall} (said : step.call = call)
    (quiet : step.read = [])
    (outward : OutwardCall call := by trivial) : Outward medium step :=
  ⟨said ▸ outward, by rw [quiet]; nofun⟩

/-- What is so of the program and of IP's record all the while. -/
private structure HoldsOne (g : Program) (r : Records) : Prop where
  four : ∀ held ∈ g.addrs false, held.1 = 3221225985
  six : g.addrs true = []
  given : ∀ change, .evolved (.commit change) ∈ r.ipLog →
    (∀ cidr ∈ change.addrs4, cidr.address.val = 3221225985) ∧ change.six.configured = []
  kept : ∀ on reading, .evolved (.setting (.anyIp on reading)) ∉ r.ipLog

variable {o : Offsets} {steps : List Step} {g : Program} {r : Records}

private theorem Replay.holds_one (replay : Replay o s steps g r) (each : ∀ step ∈ steps, Outward s.medium step) : HoldsOne g r := by
  induction replay with
  | nil => exact ⟨nofun, rfl, nofun, nofun⟩
  | @next steps g r before step more told _ hold shown _ _ ih =>
    have ih := ih fun step inside => each step (List.mem_append_left _ inside)
    have one := (each step (List.mem_append_right _ (.head _))).1
    have held : (∀ held ∈ heldBy step.addressing false, held.1 = 3221225985) ∧ heldBy step.addressing true = [] := by
      rw [shown.settings.addresses false, shown.settings.addresses true]
      generalize step.call = call at one
      cases call with
      | addresses asked answer =>
        cases answer with
        | false => exact ⟨ih.four, ih.six⟩
        | true => exact one
      | _ => exact ⟨ih.four, ih.six⟩
    refine ⟨held.1, held.2, fun change inside => ?_, fun on reading inside => ?_⟩ <;>
      rcases List.mem_append.mp (show _ ∈ r.ipLog ++ more.ipLog from inside) with old | new
    · exact ih.given change old
    · have asked := shown.settings.commits change new
      constructor
      · intro cidr there
        rw [asked.addrs4] at there
        exact held.1 _ (List.mem_map_of_mem (f := fun c : fictionet_layer_ip.Cidr4 => (c.address.val, c.«prefix».val)) there)
      · exact List.map_eq_nil_iff.mp (asked.configured6.trans (List.map_eq_nil_iff.mpr (List.map_eq_nil_iff.mp held.2)))
    · exact ih.kept on reading old
    · rw [shown.settings.anyIp on reading new] at one
      exact one

/-- **An event inside such a host is for 192.0.2.1.** IP owes no TCP segment there, and has no IPv6 address. -/
theorem Replay.inside_step (replay : Replay o s steps g r) (off : s.ip.any_ip = false)
    (each : ∀ step ∈ steps, Outward s.medium step)
    {now : Nat} {ev : Whole.Ev} {taken : TakenAddress} (inside : .inHost now ev taken ∈ r.ipLog) :
    ∃ st st', IpNativeRoutedStep s.ip st (.inHost now ev taken) st' ∧ (∀ f ∈ st.q.owed, NotTcp f.bytes) ∧ st.anyIp = false ∧
      st.q.six.held = [] ∧ ∀ address, st.ToSelf s.ip now address → address = natBytes 4 3221225985 := by
  have one := replay.holds_one each
  cases replay with
  | nil => cases inside
  | next _ _ _ _ _ hold =>
    obtain ⟨_, run, -⟩ := hold.control
    obtain ⟨before, after, split⟩ := List.append_of_mem inside
    have runs := runs_any_start run.runs
    rw [split, List.append_cons] at runs
    obtain ⟨_, runs⟩ := runs_prefix runs
    obtain ⟨st, early, step⟩ := ipNativeRoutedRuns_snoc_inv runs
    have among {e} (there : e ∈ before) : e ∈ _ := split ▸ List.mem_append_left _ there
    have plain := run_plain early off fun _ _ there => one.kept _ _ (among there)
    have none_ := held_none early ⟨rfl, rfl⟩ fun _ there => (one.given _ (among there)).2
    refine ⟨st, _, step, ipNativeRoutedRuns_notTcp early, plain, none_, fun address self => ?_⟩
    obtain ⟨own, held, rfl⟩ := self.held plain none_
    rw [run_addresses early] at held
    obtain ⟨_, there, is⟩ := given_of_last held
    rw [(one.given _ (among there)).1 own is]

/-- **A TCP segment that went inside the host is a transport's packet there.** -/
theorem Replay.tcp_sent_inside {d : Dial} {carries : List U8 → Prop} (replay : Replay o s steps g r)
    (off : s.ip.any_ip = false) (each : ∀ step ∈ steps, Outward s.medium step) (tcp : ∀ packet, carries packet → octet packet 9 = 6)
    (went : WentInside s r d carries) : ∃ e ∈ r.ipLog, SentInside e := by
  obtain ⟨_, inside, now, ev, taken, f, packet, rfl, -, down, wire_, carried⟩ := went
  refine ⟨_, inside, ?_⟩
  obtain ⟨_, _, step, owed, plain, none_, -⟩ := replay.inside_step off each inside
  cases ev with
  | send4 | send6 => exact fun none_ => by rw [none_] at down; cases down
  | out =>
    cases down
    refine absurd ?_ (tcp_not_owed step owed plain none_)
    rw [wire_]
    exact (byteAt_ipWire packet 9).trans (tcp packet carried)
  | _ => cases down

end

end StackAccept
