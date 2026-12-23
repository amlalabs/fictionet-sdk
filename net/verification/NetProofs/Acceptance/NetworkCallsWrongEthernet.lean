import NetProofs.Acceptance.NetworkCallsWrongUse
import StackProofs.Effect.InterfaceLists
import StackProofs.Top.Glue.PollInitialIface
import StackProofs.Top.Glue.PollInterfaceConstructor

/-! # Wrong calls on Ethernet that `AddressesMeetTheirUse` and `NeighbourMeetsItsUse` refuse

* `untested`: `set_ip_addrs` makes a new IPv6 address the host's at once, on a link that tests addresses. The clause
  `tested` refuses it.
* `forgets`: `learn_neighbour4` returns and the link knows no more than before. The clause `known` refuses it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll NetCalls IpLayerTop

attribute [local instance] LinkLayerArp.instDecidableEqKept_linkLayer

set_option autoImplicit false

namespace NetAccept

/-- `n`, whose host holds the first IPv6 address of `cidrs`. -/
def holdingFirst {p : PublicProfile} (n : NetOf p) (cidrs : Slice IpCidr) : NetOf p :=
  match cidrs.val with
  | ⟨.Ipv6 a, len⟩ :: _ =>
    let stack := n.iface.core.stack
    let host := stack.ip.host
    withStack n { stack with ip := { stack.ip with
      host := { host with v6 := Array.repeat 4#usize ⟨core.num.U128.from_be_bytes a.octets, len⟩, v4_len := 0#usize, v6_len := 1#usize } } }
  | _ => n

def untested : NetworkCalls := { nativeNetwork with setIpAddrs := fun _ n cidrs => ok (.Ok (), holdingFirst n cidrs) }

def forgets : NetworkCalls := { nativeNetwork with learnNeighbour4 := fun _ n _ _ => ok n }

/-- A device of Ethernet that takes every frame and has none. -/
def quiet : device.Device Unit where
  capabilities := fun _ => ok ⟨.Ethernet, 1514#usize, false⟩
  receive := fun s _ => ok (none, s)
  release := fun s => ok s
  transmit := fun s _ _ => ok (none, fun _ => s)
  send := fun s => ok s

private abbrev Eth : PublicProfile := .owned 7172#usize 6000#usize quiet .Off

private def station : Std.Array U8 6#usize := Array.make 6#usize [2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8] (by decide)

/-- A network on it, as constructed: no address, no neighbour, one probe for each address. -/
private theorem fresh_ethernet : ∃ n : NetOf Eth, ReachedInStamps n (2 ^ 61) ∧ NeighbourTableReady n.iface.core.stack.link ∧
    n.iface.core.stack.ip.host.config.any_ip = false ∧ n.iface.core.stack.link.medium = .Ethernet ∧
    n.iface.core.stack.link.nd.dad_transmits = 1#u8 ∧ n.iface.core.stack.link.broadcasts_len = 0#usize ∧
    n.iface.core.stack.link.neighbour_hint = fictionet_layer_link.NeighbourHint.EMPTY ∧
    n.iface.core.stack.link.neighbours.val = List.replicate 8 fictionet_layer_link.NO_NEIGHBOUR := by
  obtain ⟨iface0, ss, ⟨old⟩⟩ := some_start
  obtain ⟨fresh, made, _⟩ := standard_ethernet_interface_constructor quiet () false station old.linkSources old.ports old.now
    rfl (by decide)
  let limited : Eth.Iface := { fresh with stack := { fresh.stack with
    link := { fresh.stack.link with receive_limit := 1514#usize } } }
  let start : PublicNetStart Eth ⟨limited, (), ss⟩ :=
    { address := some station, linkSources := old.linkSources, ports := old.ports, device := (), now := old.now, fresh
      receiveLimit := 1514#usize, id := old.id, tcpCfg := old.tcpCfg, tcpArenas := old.tcpArenas, tcpKey := old.tcpKey
      cookieKey := old.cookieKey, tcpFresh := old.tcpFresh, tcpHost := old.tcpHost, tcpEntries := old.tcpEntries
      udpCfg := old.udpCfg, udpHost := old.udpHost, udpArenas := old.udpArenas, udp := old.udp
      udpEntries := old.udpEntries, caps := old.caps, ifaceNew := made
      limited := by unfold Stack.set_receive_limit fictionet_layer_link.Link.set_receive_limit; rw [Std.bind_ok]
      iface := rfl, tcpNew := old.tcpNew, installed := old.installed, udpNew := old.udpNew, socketsNew := old.socketsNew }
  obtain ⟨caps, medium, _, _, _, link0, _, _, _, capable, ⟨_, linked⟩, _, linkNew, link, _, _, _, _, _, _, _, _, config, _⟩ :=
    (iface_new_initial_facts _ _ _ _ _ _ _ _ made).readback
  obtain ⟨_, _, _, _, broadcasts, rows, _⟩ := link_new_initial_fields _ _ _ _ _ _ linkNew
  have ethernet : medium = .Ethernet := by
    obtain rfl := Library.ok_inj capable
    unfold iface.link_of station at linked
    simp only [lift, Std.bind_ok] at linked
    exact (congrArg Prod.fst (Library.ok_inj linked)).symm
  match LinkEffect.link_new_to_run _ _ _ _ _ _ _ _ linkNew with
  | .created (ndCall := ndNew) (fields := fields) .. =>
    obtain ⟨_, nd⟩ := LinkEffect.nd_new_to_run _ _ _ _ _ _ _ _ _ ndNew
    refine ⟨{ iface := { core := limited }, sockets := ss }, ⟨_, _, ⟨start⟩, .nil _, by decide⟩, start.neighbours, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact congrArg (·.any_ip) config
    · exact (congrArg (·.medium) link).trans (fields.mediumEq.trans ethernet)
    · refine (congrArg (·.nd.dad_transmits) link).trans ?_
      change link0.nd.dad_transmits = _
      rw [fields.ndEq, nd.dadTransmitsEq]
      unfold fictionet_layer_link.nd.DUP_ADDR_DETECT_TRANSMITS
      rfl
    · exact (congrArg (·.broadcasts_len) link).trans broadcasts
    · exact (congrArg (·.neighbour_hint) link).trans fields.neighbourHintEq
    · exact (congrArg (·.neighbours.val) link).trans rows

/-- Nine IPv6 addresses, one of them on no list of eight. -/
private def candidate (i : Fin 9) : fictionet_net.core.net.ip_addr.Ipv6Addr :=
  { octets := Array.repeat 16#usize ⟨BitVec.ofNat 8 (i.val + 1)⟩ }

private theorem some_new (held : List IpAddress) (short : held.length ≤ 8) : ∃ i, (.Ipv6 (candidate i) : IpAddress) ∉ held := by
  apply Classical.byContradiction
  intro none_
  have all : ∀ i, (.Ipv6 (candidate i) : IpAddress) ∈ held := fun i => Classical.byContradiction fun out => none_ ⟨i, out⟩
  have injective : Function.Injective fun i => (.Ipv6 (candidate i) : IpAddress) := by
    intro i j same
    have first := congrArg (fun a : IpAddress => match a with
      | .Ipv6 a => a.octets.val.head?.map fun o : U8 => o.val
      | .Ipv4 _ => none) same
    have firsts (i : Fin 9) : ((candidate i).octets.val.head?.map fun o : U8 => o.val) = some (i.val + 1) := by revert i; decide
    have both := (firsts i).symm.trans (first.trans (firsts j))
    exact Fin.ext (by simpa using both)
  have least := List.Nodup.length_le_of_subset (List.nodup_ofFn.mpr injective)
    (fun x mem => by obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp mem; exact all i : List.ofFn _ ⊆ held)
  rw [List.length_ofFn] at least
  omega

theorem untested_refuted : ¬ NetworkCallsMeet untested := by
  intro meets
  obtain ⟨n, reached, _, off, ethernet, probes, _⟩ := fresh_ethernet
  obtain ⟨held, before, given, shown, same⟩ := meets.2.1.ipAddrs Eth n
  obtain ⟨i, new⟩ := some_new (before.val.map (·.address))
    (by rw [List.length_map, same, List.length_map]; exact StackEffect.interface_ip_addrs_within given)
  let mine : Slice IpCidr := Slice.from [⟨.Ipv6 (candidate i), 64#u8⟩] (by scalar_tac)
  have anyIp : nativeNetwork.anyIp Eth n = ok false := by
    change fictionet_net.net.Net.any_ip Eth.tcp Eth.udp n = ok false
    simp only [fictionet_net.net.Net.any_ip, fictionet_net.iface.InterfaceOf.any_ip, StackEffect.interface_stack_eq,
      Std.bind_ok, Stack.any_ip, fictionet_layer_ip.Ip.any_ip, off]
  have unusable := meets.2.2.2.2.1.tested Eth n _ mine before reached rfl anyIp ⟨ethernet, by rw [probes]; decide⟩ shown
    ⟨.Ipv6 (candidate i), 64#u8⟩ (by simp [mine]) (fun four => four)
    (fun old mem same => new (List.mem_map.mpr ⟨old, mem, same⟩))
  have sends := unusable.sends
  have view := ipAdmissionView_reads (holdingFirst n mine).iface.core.stack.ip.host (Nat.zero_le _) (show 1 ≤ 4 by decide)
  unfold Stack.holds_source fictionet_layer_ip.Ip.any_ip at sends
  simp only [givenAddress, lift, Std.bind_ok, view.holds6_run] at sends
  have holds : (ipAdmissionView (holdingFirst n mine).iface.core.stack.ip.host).holds6
      (core.num.U128.from_be_bytes (candidate i).octets) = true := by
    change ((Array.repeat 4#usize (⟨core.num.U128.from_be_bytes (candidate i).octets, 64#u8⟩ : fictionet_layer_ip.Cidr6)).val.take 1).any
      (fun cidr => decide (cidr.address = core.num.U128.from_be_bytes (candidate i).octets)) = true
    simp
  rw [holds] at sends
  obtain ⟨_, _, sends⟩ := Library.bind_ok_inv sends
  cases Library.ok_inj sends

theorem forgets_refuted : ¬ NeighbourMeetsItsUse forgets := by
  intro meets
  obtain ⟨n, stamps, ready, _, ethernet, _, broadcasts, hint, rows⟩ := fresh_ethernet
  have reached := stamps.reached
  let address : fictionet_net.core.net.ip_addr.Ipv4Addr := { octets := Array.repeat 4#usize 1#u8 }
  have number : number4 address = 16843009#u32 := by decide
  have empty : ∀ row ∈ n.iface.core.stack.link.neighbours.val, row = fictionet_layer_link.NO_NEIGHBOUR := by
    rw [rows]; exact fun _ mem => List.eq_of_mem_replicate mem
  have none_ : linkOf n (number4 address) = ok none := by
    obtain ⟨at_, found⟩ := neighbour_place ready (number4 address)
    unfold linkOf fictionet_layer_link.Link.lookup
    rw [LinkEffect.cached_link_eq, hint, ite_eq_right (by
      unfold fictionet_layer_link.NeighbourHint.EMPTY; rintro ⟨-, before⟩; exact absurd before (by scalar_tac)), Std.bind_ok]
    dsimp only
    unfold fictionet_layer_link.Link.lookup_slot
    rw [found.run, Std.bind_ok, LinkLayerArp.held_eq_spec]
    rcases there : n.iface.core.stack.link.neighbours.val[at_.val]? with _ | row
    · simp
    · obtain rfl := empty row (List.mem_of_getElem? there)
      unfold fictionet_layer_link.NO_NEIGHBOUR
      simp
  have knows := meets.known Eth n n address station reached rfl ethernet
    ⟨by rw [number]; decide, by rw [number]; decide, by rw [broadcasts]; simp⟩
    ⟨fictionet_layer_link.NO_NEIGHBOUR, by rw [rows]; simp, .inr (by unfold fictionet_layer_link.NO_NEIGHBOUR; exact ⟨rfl, rfl⟩)⟩
    none_
  cases Library.ok_inj (none_.symm.trans knows)

#print axioms untested_refuted
#print axioms forgets_refuted

end NetAccept
