import StackProofs.Top.Control.Refused4
import StackProofs.Top.Glue.PollInitialIfaceReadback

/-! # A refused IPv4 datagram: a silence with a reason, and one without

A neighbour sends a UDP datagram to the host, and no transport takes it. The rules let the host be
silent about it every time. `Explained` lets it when the frame was to a link-layer group, and not when
it was to the host itself, which owes nothing and has sent no error. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop StackAccept
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

private def built : Config := initStackIpConfig 1500#usize false
private def host : IpEvolvedState := {
  anyIp := false, groups4 := [], groups6 := [], timeout4 := 30000#u64, gateway4 := 0#u32
  addrs4 := [⟨0xc0000202#u32, 24#u8⟩], routes4 := [], routes6 := [], places6 := 0, q := initialWholeState 4 4 }

/-- An empty UDP datagram of 192.0.2.1 to 192.0.2.2. -/
private def refused : List UInt8 :=
  [0x45, 0, 0, 28, 0, 0, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2, 0, 7, 0, 9, 0, 8, 0, 0]

private def silence (link : StackBoundary.LinkCast) : IpNativeRoutedEv :=
  .evolved (.normal (.handBack4 10 refused link .noPort []))

/-- The rules take the silence, whatever the frame was. -/
theorem refused4_silent_step (link : StackBoundary.LinkCast) : IpNativeRoutedStep built host (silence link) host :=
  ⟨IpEvolvedStep.normal (by not_sets_host) host.q (by simp [Whole.Ev.Reconfig]) ⟨.inl rfl, rfl⟩, IpEvolvedEv.noEnd4 rfl⟩

private theorem nothing_taken : host.takenFor4 10#u64 refused = {} := by
  have untaken : host.takes4 10#u64 (wireDestination4 refused) = false := by decide +kernel
  simp [IpEvolvedState.takenFor4, untaken]

/-- About a datagram in a frame to a group it is explained. -/
theorem refused4_group_holds : Explained built [] host (silence .multicast) ∧
    RoutedOwn built host host (silence .multicast) ∧ Arrived built host (silence .multicast) := by
  have answer : RefusalAnswer4 built host [] 10#u64 refused .multicast [] :=
    ⟨by decide +kernel, fun _ => .inr (.inr (.inl rfl)), .nil, fun _ none_ => by cases none_⟩
  have made := refused4_explained (why := .noPort) answer
  rw [nothing_taken] at made
  exact made

/-- About a datagram in a frame to the host itself it is refused. -/
theorem refused4_refuses_silence : ¬ Explained built [] host (silence .unicast) := by
  intro explained
  obtain ⟨-, reason⟩ := explained
  obtain ⟨at_, is_, quiet⟩ := reason rfl
  obtain rfl : at_ = 10#u64 := UScalar.eq_of_val_eq is_
  cases quiet with
  | forbidden h =>
    revert h
    rw [nothing_taken]
    unfold Icmp4ErrorForbidden errorContext4 hostAddresses v4IsMulticast v4IsClassE v4IsLimitedBroadcast
      v4IsThisNetwork v4IsLoopback
    dsimp only
    decide +kernel
  | gone h => revert h; rw [nothing_taken]; decide +kernel
  | groupFrame h => cases h
  | limit h =>
    apply h
    intro t w
    refine (List.length_filter_le _ _).trans ?_
    show 1 ≤ 9 + 1 * w
    omega
  | ring h => exact absurd h (by decide)
  | noHop h =>
    rw [nothing_taken] at h
    exact h ⟨_, .onLink (by decide +kernel)⟩
  | tooLong h => revert h; decide +kernel

#print axioms refused4_silent_step
#print axioms refused4_group_holds
#print axioms refused4_refuses_silence

end StackGlue.Poll
