import NetProofs.Acceptance.NetworkCalls
import IpLayer.Top.NoAddresses
import StackProofs.Effect.InterfaceStack
import StackProofs.Effect.Sockets.Unblocked
import StackProofs.Effect.Stack.LearnNeighbour4
import StackProofs.Top.Glue.PollNativeIpAdmissionStack
import StackProofs.Top.Glue.PollNetTraceOwnedLoopbackExchange
import StackProofs.Top.Glue.PollReturnsIp
import StackProofs.Top.Glue.PollReturnsNeighbour
import StackProofs.Top.Glue.PollReturnsTrace
import StackProofs.Top.Glue.PollNetTraceStartReached
import StackProofs.Top.Glue.PollPublicPollJoinSetAnyIp
import TcpLayer.Effect.Tcp.Constants
import TcpLayer.Top.CallForm.PrepareClosed
import UdpLayer.Effect.Holds

/-! # Wrong calls that `AddressesMeetTheirUse` and `NeighbourMeetsItsUse` refuse

* `refusesAll`: `set_ip_addrs` refuses every list. The clause `taken` refuses it.
* `homeless`: `set_ip_addrs` answers Ok and the host then holds no address. The clause `held` refuses it.
* `squats`: `set_ip_addrs` answers Ok and the host then holds an address that is not in the list. `leftOut` refuses it.
* `deafTcp`: `learn_neighbour4` tells the link and UDP, and not TCP. `waits` refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls

set_option autoImplicit false

namespace NetAccept

/-- `n`, whose host holds the first `count` addresses of `v4`, no IPv6 address, and none by `any_ip`. -/
def holding {p : PublicProfile} (n : NetOf p) (v4 : Std.Array fictionet_layer_ip.Cidr4 4#usize) (count : Usize) : NetOf p :=
  let stack := n.iface.core.stack
  let host := stack.ip.host
  withStack n { stack with ip := { stack.ip with
    host := { host with v4, v4_len := count, v6_len := 0#usize, config := { host.config with any_ip := false } } } }

def refusesAll : NetworkCalls := { nativeNetwork with setIpAddrs := fun _ n _ => ok (.Err .Address, n) }

def homeless : NetworkCalls :=
  { nativeNetwork with setIpAddrs := fun _ n _ => ok (.Ok (), holding n n.iface.core.stack.ip.host.v4 0#usize) }

/-- 1.1.1.1, in every place. -/
private def ones : Std.Array fictionet_layer_ip.Cidr4 4#usize := Array.repeat 4#usize ⟨16843009#u32, 32#u8⟩

def squats : NetworkCalls := { nativeNetwork with setIpAddrs := fun _ n _ => ok (.Ok (), holding n ones 1#usize) }

def deafTcp : NetworkCalls :=
  { nativeNetwork with
    learnNeighbour4 := fun p n address link => do
      let (stack, told) ← Stack.learn_neighbour4 (ofSockets p) n.iface.core.stack n.sockets (number4 address) link
      ok { withStack n stack with sockets := { n.sockets with udp := told.udp } } }

abbrev Lo := OwnedLoopbackNet
private def octet : Slice U8 := Slice.from [7#u8] (by scalar_tac)
private def zeros : Std.Array U8 32#usize := Array.repeat 32#usize 0#u8

theorem some_start : ∃ (iface0 : Lo.Iface) (ss : Lo.Sockets),
    Nonempty (PublicNetStart Lo (OwnedLoopbackExchange.initial iface0 ss)) := by
  obtain ⟨iface0, ss, start, _⟩ := owned_loopback_exchange_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨0#i64⟩ 0#u32 zeros zeros
    1000#u16 2000#u16 (by decide) (by decide) (by decide) octet octet (by simp [octet]) (by simp [octet]) (Nat.le_refl _)
  exact ⟨iface0, ss, ⟨start⟩⟩

/-- 1.1.1.1 is held exactly when it stands in a place that counts. -/
private theorem holding_ones {p : PublicProfile} (n : NetOf p) (v4 : Std.Array fictionet_layer_ip.Cidr4 4#usize)
    (count : Usize) (fits : count.val ≤ 4) :
    Stack.holds_source (holding n v4 count).iface.core.stack (.V4 (Array.repeat 4#usize 1#u8)) =
      ok ((v4.val.take count.val).any fun cidr => decide (cidr.address = 16843009#u32)) := by
  have view := ipAdmissionView_reads (holding n v4 count).iface.core.stack.ip.host fits (Nat.zero_le _)
  have number : core.num.U32.from_be_bytes (Array.repeat 4#usize 1#u8) = 16843009#u32 := by decide
  unfold Stack.holds_source fictionet_layer_ip.Ip.any_ip
  simp only [lift, Std.bind_ok, view.holds4_run, number]
  rw [UdpEffect.holds_eq (a := ⟨(Array.repeat 4#usize 0#u32).to_slice, (Array.repeat 4#usize 0#u128).to_slice, false⟩)
    ⟨rfl, rfl, rfl⟩]
  have none_ : UdpEffect.holdsOf 0#u32 0#u128
      ⟨(Array.repeat 4#usize 0#u32).to_slice, (Array.repeat 4#usize 0#u128).to_slice, false⟩
      (.V4 (Array.repeat 4#usize 1#u8)) = false := by decide
  rw [none_, Std.bind_ok, Bool.or_false]
  rfl

private def one_ : IpAddress := .Ipv4 { octets := Array.repeat 4#usize 1#u8 }

theorem refusesAll_refuted : ¬ AddressesMeetTheirUse refusesAll := by
  intro meets
  obtain ⟨iface0, ss, ⟨start⟩⟩ := some_start
  let nothing : Slice IpCidr := Slice.from [] (by scalar_tac)
  have may : HostMayHold nothing := by
    intro config groups4 groups6
    have empty : nothing.val.map givenCidr = [] := by simp [nothing]
    have none_ := (IpLayerHost.addrs_valid_taken (mem := StackEffect.Tx.ipMem 7172#usize 6000#usize)
      (addrs4 := Slice.from [] (by scalar_tac)) (addrs6 := Slice.from [] (by scalar_tac))
      (IpLayerTop.no_addresses_valid _ (Slice.from_val ..) (Slice.from_val ..)) config groups4 groups6).mp rfl
    simp only [empty, IpGiven.fours, IpGiven.sixes, List.filterMap_nil]
    simp only [Slice.from_val] at none_
    exact none_
  obtain ⟨_, ran⟩ := meets.taken Lo { iface := { core := iface0 }, sockets := ss } nothing ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩
    ⟨by simp [nothing], by simp [nothing], by simp [nothing], by rintro ⟨_, none_, _⟩; cases none_⟩ may
  cases Library.ok_inj ran

theorem homeless_refuted : ¬ AddressesMeetTheirUse homeless := by
  intro meets
  obtain ⟨iface0, ss, ⟨start⟩⟩ := some_start
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := ss }
  have usable := meets.held Lo n _ (Slice.from [⟨one_, 32#u8⟩] (by scalar_tac)) ⟨_, _, ⟨start⟩, .nil _, by show (0 : Nat) < 2 ^ 61; decide⟩ rfl
    ⟨one_, 32#u8⟩ (by simp) (.inl trivial)
  have none_ := holding_ones n n.iface.core.stack.ip.host.v4 0#usize (by decide)
  cases Library.ok_inj (usable.sends.symm.trans none_)

theorem squats_refuted : ¬ AddressesMeetTheirUse squats := by
  intro meets
  obtain ⟨iface0, ss, ⟨start⟩⟩ := some_start
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  -- `any_ip` is off, by a call.
  obtain ⟨stack, ran⟩ := first.setAnyIp_returns false
  let n : NetOf Lo := { iface := { core := { iface0 with stack } }, sockets := ss }
  have off : nativeNetwork.anyIp Lo n = ok false := by
    change fictionet_net.net.Net.any_ip Lo.tcp Lo.udp n = ok false
    simp only [fictionet_net.net.Net.any_ip, fictionet_net.iface.InterfaceOf.any_ip, StackEffect.interface_stack_eq,
      Std.bind_ok, Stack.any_ip, fictionet_layer_ip.Ip.any_ip, n]
    rw [(ipNativeUnifiedRel_any_ip (before := iface0.stack) first.lower.lower.ip ran).2.ip]
  have unusable := meets.leftOut Lo n _ (Slice.from [] (by scalar_tac))
    ⟨_, _, ⟨start⟩, .cons (.setAnyIp false stack ran) (.nil _), by show (1 + 0 : Nat) < 2 ^ 61; decide⟩ rfl off one_
    (fun zero => absurd (zero 1#u8 (by simp)) (by decide)) (by simp)
  have held := holding_ones n ones 1#usize (by decide)
  cases Library.ok_inj (unusable.sends.symm.trans held)

theorem deafTcp_refuted : ¬ NeighbourMeetsItsUse deafTcp := by
  intro meets
  obtain ⟨iface0, ss, ⟨start⟩⟩ := some_start
  obtain ⟨_, _, first⟩ := public_net_constructed_reached start
  let address : fictionet_net.core.net.ip_addr.Ipv4Addr := { octets := Array.repeat 4#usize 1#u8 }
  let link : fictionet_net.wire.EthernetAddress := Array.repeat 6#usize 2#u8
  obtain ⟨stack, told, ran⟩ := PublicAsk.learnNeighbour4_returns first (start.tablesKept first).link
    (number4 address) link
  obtain ⟨_, _, ip, learned, ipTold, told_, _⟩ := StackEffect.learn_neighbour4_ran ran
  obtain ⟨_, _, _, unblocks, _⟩ := StackEffect.socket_unblocked_ran told_
  -- The same network, with a segment put off.
  let waiting : Lo.Sockets := { ss with tcp := { ss.tcp with host := { ss.tcp.host with deferred_mask := fictionet_layer_tcp.DEFERRED_OWED } } }
  let n : NetOf Lo := { iface := { core := iface0 }, sockets := waiting }
  obtain ⟨_, heard⟩ : ∃ told, (ofSockets Lo).unblocked waiting = ok told := by
    change ∃ told, sockets.upper.SocketSet.unblocked_cold Lo.tcp Lo.udp waiting = ok told
    unfold sockets.upper.SocketSet.unblocked_cold sockets.tcp.TcpSockets.mark_input
    rw [Std.bind_ok]
    dsimp only
    rw [TcpLayerTop.unblocked_owed waiting.tcp.host rfl, Std.bind_ok, show sockets.udp.UdpSockets.unblock _ waiting.udp = _ from unblocks,
      Std.bind_ok]
    exact ⟨_, rfl⟩
  have again := StackEffect.learn_neighbour4_of (above := ofSockets Lo) (s := n.iface.core.stack) learned ipTold heard
  have none_ := (meets.waits Lo n _ address link (by simp only [deafTcp, again, Std.bind_ok, n]; rfl)).tcp
  change fictionet_layer_tcp.DEFERRED_OWED = 0#u8 at none_
  rw [fictionet_layer_tcp.DEFERRED_OWED_eq] at none_
  cases none_

#print axioms refusesAll_refuted
#print axioms homeless_refuted
#print axioms squats_refuted
#print axioms deafTcp_refuted

end NetAccept
