import IpLayer.Top.InitialState
import IpLayer.Top.Routed.Reasons6
import StackProofs.Top.Glue.PollInitialIfaceReadback

/-! # The five reasons for no ICMPv6 error can hold and can fail

A UDP datagram from a node on the link reaches a host that owes nothing and has sent no error:
no reason holds, so silence about it is refused. With the ring of owed messages full, one does. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_stack fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerTop
open IpLayerBuild (initialWholeState)
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace StackGlue.Poll

/-- 2001:db8::1, the host. -/
private def here : U128 := 0x20010db8000000000000000000000001#u128
/-- 2001:db8::2, on its link. -/
private def there : U128 := 0x20010db8000000000000000000000002#u128

private def host : HostConfig := hostOf (initStackIpConfig 1500#usize false (Array.repeat 32#usize 0#u8)) [] ⟨[⟨here, 64#u8⟩], []⟩ [] []

/-- An empty UDP datagram from `there` to `here`. -/
private def datagram : List UInt8 :=
  [0x60, 0, 0, 0, 0, 8, 17, 64] ++ natBytes 16 there.val ++ natBytes 16 here.val ++
    [0, 7, 0, 9, 0, 8, 0, 0]

private def idle : Whole.State := initialWholeState 4 4

/-- A host that owes nothing may not be silent about the datagram. -/
theorem quietError6_refuses_silence (now : Nat) :
    ¬ QuietError6 host [] [] idle now datagram false := by
  rintro (forbidden | limit | ring | hop | address)
  · have upper : chainUpperBy true (v6NextHeader datagram) 40
        (slice datagram 40 (v6ErrorInspectLength datagram - 40)) = some (17, 40) := by
      rw [chainUpperBy, ite_eq_right (by decide), ite_eq_right (by decide)]
      exact congrArg (fun next => some (next, 40)) (by decide : v6NextHeader datagram = 17)
    rcases forbidden with ⟨_, carried, -⟩ | ⟨group, -⟩ | ⟨-, group | link⟩ | zero | group | any | ⟨-, one⟩
    · rw [upper] at carried
      injection carried with same
      exact absurd (congrArg Prod.fst same) (by decide : (17 : Nat) ≠ nhIcmpv6)
    all_goals exact absurd ‹_› (by decide)
  · apply limit
    intro t w
    refine (List.length_filter_le _ _).trans ?_
    show 1 ≤ 9 + 1 * w
    omega
  · exact absurd ring (by decide)
  · exact hop ⟨_, .onLink (by decide)⟩
  · exact address ⟨here.bv, (by decide : host.own6 (natBytes 16 here.val) = true)⟩

/-- With four messages owed and four places for them, the host may be silent. -/
theorem quietError6_full_ring (now : Nat) {f : StackBoundary.Frame} (whole : endsMessage f = true) :
    QuietError6 host [] [] { idle with owed := [f, f, f, f] } now datagram false :=
  .inr (.inr (.inl (by simp [State.messages, whole, idle, initialWholeState])))

end StackGlue.Poll
