import StackProofs.Top.Glue.PollPublicInterfaceSettersReceive
import LinkLayer.Lemmas.ReadingPlaces
import LinkLayer.Top.Called.Lookup
import LinkLayer.Top.NewProbes
import NetProofs.Acceptance.NetworkCallsWrongUse
import StackProofs.Effect.InterfaceLists
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollInterfaceConstructor
import StackProofs.Top.Glue.PollLinkPlacesKept

/-! # Wrong calls on Ethernet that `AddressesMeetTheirUse` and `NeighbourMeetsItsUse` refuse

* `untested`: `set_ip_addrs` makes a new IPv6 address the host's at once, on a link that tests addresses. The clause
  `tested` refuses it.
* `knowsNothing`: `learn_neighbor` returns and the link knows no more than before. The clause `known` refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls IpLayerTop

set_option autoImplicit false

namespace NetAccept.NetworkWrong

/-- `n`, whose host holds the first IPv6 address of `cidrs`. -/
def holdingFirst {p : PublicProfile} (n : NetOf p) (cidrs : Slice Cidr) : NetOf p :=
  match cidrs.val with
  | ⟨.V6 a, len⟩ :: _ =>
    let stack := n.iface.core.stack
    let host := stack.ip.host
    withInterface n { n.iface.core with stack.ip := { stack.ip with
      host := { host with v6 := Array.repeat 4#usize ⟨core.num.U128.from_be_bytes a, len⟩, v4_len := 0#usize, v6_len := 1#usize } } }
  | _ => n

def untested : NetworkCalls := { nativeNetwork with setIpAddrs := fun _ n cidrs => ok (.Ok (), holdingFirst n cidrs) }

def knowsNothing : NetworkCalls := { nativeNetwork with learnNeighbor := fun _ n _ _ => ok n }

/-- A device of Ethernet that takes every frame and has none. -/
def quiet : device.Device Unit where
  capabilities := fun _ => ok ⟨.Ethernet, 1514#usize, false⟩
  receive := fun s _ => ok (none, s)
  release := fun s => ok s
  transmit := fun s _ _ => ok (none, fun _ => s)
  send := fun s => ok s

private abbrev Eth : PublicProfile := .owned .owned quiet .Off

private def station : Std.Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by decide)

/-- A network on it, as constructed: no address, no neighbour, one probe for each address. -/
private theorem fresh_ethernet : ∃ n : NetOf Eth, ReachedInStamps n (2 ^ 61) ∧ LinkLayerTop.LinkCalled .DEFAULT False n.iface.core.stack.link ∧
    n.iface.core.stack.ip.host.config.any_ip = false ∧ n.iface.core.stack.link.medium = .Ethernet ∧
    n.iface.core.stack.link.nd.dad_transmits = 1#u8 ∧ n.iface.core.stack.link.broadcasts_len = 0#usize ∧
    0 < n.iface.core.stack.link.neighbours.val.length ∧
    ∀ row ∈ n.iface.core.stack.link.neighbours.val, row = fictionet_layer_link.NO_NEIGHBOUR := by
  obtain ⟨iface0, ss, ⟨old⟩⟩ := some_start
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor StackEffect.sampleOwned_room StackEffect.sampleIp_room quiet () false station
    old.linkSources old.ports old.ipv4Ids old.now rfl (by decide)
  let limited : Eth.Iface := withReceiveLimit fresh 1514#usize
  let start : PublicNetStart Eth ⟨limited, (), ss⟩ :=
    { address := some station, linkSources := old.linkSources, ports := old.ports, ipv4Ids := old.ipv4Ids, device := (), now := old.now
      linkArenas := _, ipArenas := _, packetBytes := 1500#usize, waiting := StackEffect.sampleIp_waiting
      fresh, receiveLimit := 1514#usize, id := old.id, tcpCfg := old.tcpCfg, tcpArenas := old.tcpArenas, tcpKey := old.tcpKey
      cookieKey := old.cookieKey, tcpFresh := old.tcpFresh, tcpHost := old.tcpHost, tcpEntries := old.tcpEntries
      udpCfg := old.udpCfg, udpHost := old.udpHost, udpArenas := old.udpArenas, udp := old.udp
      udpEntries := old.udpEntries, ifaceNew := made
      limited := interface_set_receive_limit _ _
      tcpNew := old.tcpNew, installed := old.installed, udpNew := old.udpNew, socketsNew := old.socketsNew }
  obtain ⟨caps, medium, _, _, link0, _, _, _, capable, ⟨_, linked⟩, linkNew, link, _, _, _, _, _, _, _, _, config, _⟩ :=
    (iface_new_initial_facts _ _ _ _ _ _ _ _ _ made).readback
  obtain ⟨linkMedium, _, _, _, broadcasts, rows, _⟩ := link_new_initial_fields _ _ _ _ _ _ linkNew
  have ethernet : medium = .Ethernet := by
    obtain rfl := Library.ok_inj capable
    unfold iface.link_of station at linked
    simp only [lift, Std.bind_ok] at linked
    exact (congrArg Prod.fst (Option.some.inj (Library.ok_inj linked))).symm
  exact ⟨{ iface := { core := limited }, sockets := ss }, ⟨_, _, ⟨start⟩, .nil _, by show (0 : Nat) < 2 ^ 61; decide⟩,
    start.linkCalled, congrArg (·.any_ip) config, (LinkLayerTop.limited_medium ..).trans <| (congrArg (·.medium) link).trans
      (linkMedium.trans ethernet),
    by rw [LinkLayerTop.limited_nd, link]; exact (LinkLayerTop.link_new_probes_once linkNew :),
    (LinkReceiveLimit.limited_broadcasts_len ..).trans <| (congrArg (·.broadcasts_len) link).trans broadcasts,
    LinkLayerTop.reading_neighbours _ ▸ congrArg (·.neighbours) start.link_places ▸ (interface_new_some made).1.neighbours,
    fun row member => by
      rw [show limited.stack.link.neighbours = link0.neighbours from
        (LinkReceiveLimit.limited_neighbours ..).trans (congrArg (·.neighbours) link)] at member
      exact List.eq_of_mem_replicate ((congrArg (row ∈ ·) rows).mp member)⟩

/-- Nine IPv6 addresses, one of them on no list of eight. -/
private def candidate (i : Fin 9) : Std.Array U8 16#usize := Array.repeat 16#usize ⟨BitVec.ofNat 8 (i.val + 1)⟩

private theorem some_new (held : List addresses.Address) (short : held.length ≤ 8) : ∃ i, (.V6 (candidate i) : addresses.Address) ∉ held := by
  apply Classical.byContradiction
  intro none_
  have all : ∀ i, (.V6 (candidate i) : addresses.Address) ∈ held := fun i => Classical.byContradiction fun out => none_ ⟨i, out⟩
  have injective : Function.Injective fun i => (.V6 (candidate i) : addresses.Address) := by
    intro i j same
    have first := congrArg (fun a : addresses.Address => match a with
      | .V6 a => a.val.head?.map fun o : U8 => o.val
      | .V4 _ => none) same
    have firsts (i : Fin 9) : ((candidate i).val.head?.map fun o : U8 => o.val) = some (i.val + 1) := by revert i; decide
    have both := (firsts i).symm.trans (first.trans (firsts j))
    exact Fin.ext (by simpa using both)
  have least := List.Nodup.length_le_of_subset (List.nodup_ofFn.mpr injective)
    (fun x mem => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp mem; exact all i : List.ofFn _ ⊆ held)
  rw [List.length_ofFn] at least
  omega

theorem untested_refuted : ¬ NetworkCallsMeet untested := by
  intro meets
  obtain ⟨n, reached, _, off, ethernet, probes, _⟩ := fresh_ethernet
  obtain ⟨before, given, shown⟩ := meets.2.1.ipAddrs Eth n
  obtain ⟨i, new⟩ := some_new (before.val.map (·.address))
    (by rw [List.length_map]; exact StackEffect.interface_ip_addrs_within given)
  let mine : Slice Cidr := Slice.from [⟨.V6 (candidate i), 64#u8⟩] (by scalar_tac)
  have anyIp : nativeNetwork.anyIp Eth n = ok false := by
    change fictionet_net.net.Net.any_ip Eth.tcp Eth.udp Eth.link.mem Eth.ip.mem n = ok false
    simp only [fictionet_net.net.Net.any_ip, fictionet_net.iface.InterfaceOf.any_ip,
      iface.settings.InterfaceOf.any_ip, Stack.any_ip, fictionet_layer_ip.Ip.any_ip, off]
  have unusable := meets.2.2.2.2.1.tested Eth n _ mine before reached rfl anyIp ⟨ethernet, by rw [probes]; decide⟩ shown
    ⟨.V6 (candidate i), 64#u8⟩ (by simp [mine]) (fun four => four)
    (fun old mem same => new (List.mem_map.mpr ⟨old, mem, same⟩))
  have sends := unusable.sends
  have view := ipAdmissionView_reads (holdingFirst n mine).iface.core.stack.ip.host (Nat.zero_le _) (show 1 ≤ 4 by decide)
  unfold Stack.holds_source fictionet_layer_ip.Ip.any_ip at sends
  simp only [lift, Std.bind_ok, view.holds6_run] at sends
  have holds : (ipAdmissionView (holdingFirst n mine).iface.core.stack.ip.host).holds6
      (core.num.U128.from_be_bytes (candidate i)) = true := by
    change ((Array.repeat 4#usize (⟨core.num.U128.from_be_bytes (candidate i), 64#u8⟩ : fictionet_layer_ip.Cidr6)).val.take 1).any
      (fun cidr => decide (cidr.address = core.num.U128.from_be_bytes (candidate i))) = true
    simp
  rw [holds, ite_eq_left rfl] at sends
  cases Library.ok_inj sends

theorem knowsNothing_refuted : ¬ NeighbourMeetsItsUse knowsNothing := by
  intro meets
  obtain ⟨n, stamps, called, _, ethernet, _, broadcasts, places, empty⟩ := fresh_ethernet
  have reached := stamps.reached
  let address : fictionet_net.core.net.ip_addr.Ipv4Addr := { octets := Array.repeat 4#usize 1#u8 }
  have number : number4 address.octets = 16843009#u32 := by decide
  obtain ⟨row, member⟩ := List.exists_mem_of_length_pos places
  have none_ : linkOf n (number4 address.octets) = ok none :=
    called.knows_none (fun row mem => by rw [empty row mem]; unfold fictionet_layer_link.NO_NEIGHBOUR; rfl) _ _
  have knows := meets.known Eth n n address station reached rfl ethernet
    ⟨by rw [number]; decide, by rw [number]; decide, by rw [broadcasts]; simp⟩
    ⟨row, member, .inr (by rw [empty row member]; unfold fictionet_layer_link.NO_NEIGHBOUR; exact ⟨rfl, rfl⟩)⟩
    none_
  cases Library.ok_inj (none_.symm.trans knows)

#print axioms untested_refuted
#print axioms knowsNothing_refuted

end NetAccept.NetworkWrong
