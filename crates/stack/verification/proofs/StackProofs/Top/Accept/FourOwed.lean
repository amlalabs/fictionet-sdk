import StackProofs.Acceptance.LastEvent
import StackProofs.Acceptance.Rules
import StackProofs.Top.Control.Answered4Witness

/-! # A neighbour asks again and again before anything leaves

The program gives the host on a link the address 192.0.2.2/24, and a neighbour sends the same Echo Request `n` times. The
record is one of the rules, and the host owes `n` messages after it. After no other run of this record does it owe more. -/

open Aeneas Aeneas.Std
open fictionet_layer_ip
open FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerTop StackGlue.Poll StackGlue.Poll.Echo4

set_option autoImplicit false

namespace StackAccept.FourOwed

/-- The program's call: one IPv4 address, and nothing else. -/
private def address : IpCommit where
  gateway4 := 0#u32
  gateway6 := 0#u128
  addrs4 := (host []).addrs4
  addrs6 := ⟨[], [], []⟩
  routes4 := []
  routes6 := []
  six := ⟨[], [], none, none⟩
  room := 4
  learned := none
  router4 := 0#u32
  now := 0#u64
  stored := 0#u64

/-- The address is given, and the neighbour asks `n` times. -/
def asked (out : Ipv4Datagram) (n : Nat) : List IpNativeRoutedEv := .evolved (.commit address) :: List.replicate n (asks out)

variable {s : Settings} {out : Ipv4Datagram}

private theorem asked_succ (n : Nat) : asked out (n + 1) = asked out n ++ [asks out] := by
  rw [asked, List.replicate_succ', ← List.cons_append]; rfl

/-- The host before the program's call. -/
private def bare : IpEvolvedState := { host [] with addrs4 := [] }

private theorem bare_start (ip : s.ip = built) (messages : s.messages = 16) : ipStart s bare := by
  rw [ipStart, ip, messages]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl,
    ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by decide, by decide, rfl, rfl, rfl, rfl⟩,
    ⟨rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

private theorem addressed : IpNativeRoutedStep built bare (.evolved (.commit address)) (host []) :=
  ⟨⟨⟨rfl, rfl, fun _ => rfl, rfl, nofun, rfl, rfl, rfl, nofun, nofun⟩, rfl⟩, rfl, trivial⟩

/-- The record can be: the host owes each answer. -/
theorem asked_run (ip : s.ip = built) (messages : s.messages = 16) : ∃ out, ∀ n,
    ControlRun s.ip (ipStart s) (asked out n) (host (List.replicate n reply)) := by
  obtain ⟨out, holds⟩ := echo4_holds
  refine ⟨out, fun n => ?_⟩
  induction n with
  | zero => exact .next (log := []) (.nil (bare_start ip messages)) (ip ▸ addressed) trivial (absurd rfl) trivial
  | succ n before =>
    rw [asked_succ, List.replicate_succ']
    obtain ⟨step, explained, routed, arrived⟩ := holds (asked out n) (List.replicate n reply)
    exact .next before (ip ▸ step) (ip ▸ explained) (ip ▸ routed) (ip ▸ arrived)

/-- No run of the record makes the host owe more than `n` messages. -/
theorem asked_owes {n : Nat} {st : IpEvolvedState} (run : ControlRun s.ip (ipStart s) (asked out n) st) : st.q.messages ≤ n := by
  refine (List.length_filter_le ..).trans ?_
  induction n generalizing st with
  | zero =>
    obtain ⟨_, first, ⟨⟨-, rfl⟩, -⟩, -⟩ := last_event (log := []) run
    generalize is : [] = log at first
    cases first with
    | nil made =>
      obtain ⟨-, -, -, -, -, -, ⟨-, owed, -⟩, -⟩ := made
      simp [IpCommit.state, owed, recheckAll]
    | next => simp at is
  | succ n before =>
    rw [asked_succ] at run
    obtain ⟨_, run, step, -⟩ := last_event run
    rw [icmp4_owes step]
    exact Nat.succ_le_succ (before run)

end StackAccept.FourOwed
