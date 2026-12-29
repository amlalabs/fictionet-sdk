import LinkLayer.Effect.FailDueArp
import LinkLayer.Inv.State.Invariant

/-! # Bare IP (`Medium::Ip`) invariant and relation

`BareIpInv`, the state invariant for a a host's link running on
`Medium.Ip`, and `BareIpRel`, the top-level relation built on it. The
proofs about them are in `Inv.lean`; the frame lemma is in `Frame.lean`. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerBareIp

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 1: Invariant and relation -/

/-- With no open lookup, the ARP failure pass changes nothing. -/
theorem fail_due_arp_idle (s : lm.State) (t : U64)
    (idle : ∀ n ∈ s.neighbours.val, ¬ LinkEffect.isPending n.kept) : Link.fail_due_arp lm.mem s t = ok s :=
  fail_due_arp_stalled s t (.inr fun n member due => idle n member due.1)

/-- What `BareIpInv` says of each own address `o`, by name. -/
structure OwnAssignedFacts (o : nd.Own) : Prop where
  nonzero : o.address ≠ 0#u128
  not_loopback : o.address ≠ 1#u128
  not_multicast : o.address.val / 2 ^ 120 ≠ 0xff
  assigned : o.state = .Assigned
  deadline_max : o.deadline = core.num.U64.MAX

/-- State invariant for a a host's link running on `Medium.Ip` (`c.bareIp = true`). With `ahead` the rules'
clock may be ahead of the link's: time passed and the link was not told. -/
structure BareIpInv (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) (ahead : Prop := False) : Prop where
  bareIp_true : c.bareIp = true
  transmits_zero : c.transmits = 0
  maxAddrs4_eq : c.maxAddrs4 = some 4
  maxAddrs6_eq : c.maxAddrs6 = some 4
  maxOwedUp_eq : c.maxOwedUp = some s.upward_notices.val
  enough_places : EnoughPlaces s
  supportsLifetimes_eq : c.supportsLifetimes = false
  medium : s.medium = .Ip
  device_mtu_eq : c.deviceMtu = s.device_mtu.val ∧ c.station.deviceMtu = s.device_mtu.val
  device_mtu_le : s.device_mtu.val ≤ 65535
  station_broadcasts : ArpBroadcastsAgree s c.station
  clock : s.now.val ≤ q.arp.clock ∧ (ahead ∨ q.arp.clock = s.now.val)
  arp_table_nil : q.arp.table = []
  arp_owed_nil : q.arp.owed = []
  arp_asked_nil : q.arp.asked = []
  addrs4_len : s.addresses_len.val ≤ 4
  addrs4_nodup : (s.addresses.val.take s.addresses_len.val).Nodup
  addrs4_perm : q.addrs4.Perm ((s.addresses.val.take s.addresses_len.val).map
    fun a => (_root_.Link.Eth.etherTypeIPv4, bytes4 a))
  /-- No row is an open lookup: it is empty, or the user taught it. -/
  nb_idle : ∀ n ∈ s.neighbours.val, ¬ LinkEffect.isPending n.kept ∧ n.want = .No ∧ n.asked = .Never
  arp_due_max : s.arp_due = core.num.U64.MAX
  deferred_never : s.deferred = .Never
  keep_ms_pos : 0 < s.keep_ms.val
  nd_cache_none : ∀ a, q.nd.cache a = none
  nd_routers_none : ∀ a, q.nd.routers a = none
  nd_dest_none : ∀ a, q.nd.dest a = none
  nd_owedNa_nil : q.nd.owedNa = []
  nd_owedNs_nil : q.nd.owedNs = []
  nd_enabled_none : q.nd.enabled = none
  nd_rs_nil : q.nd.rs = []
  nd_ipv6_disabled : q.nd.ipv6Disabled = decide (s.device_mtu.val < 1280)
  nd_not_missed : q.nd.missedDeadline = false
  dups_nil : q.dups = []
  vars_mtu : q.nd.vars.linkMtu = s.device_mtu.val
  vars_hop : q.nd.vars.curHopLimit = 0
  s_mtu : s.nd.link_mtu = s.device_mtu
  s_hop : s.nd.cur_hop_limit = 0#u8
  s_retrans_pos : 0 < s.nd.retrans_ms.val
  s_reachable_pos : 0 < s.nd.reachable_ms.val
  own_len_le : s.nd.own_len.val ≤ 4
  own_nodup : ((s.nd.own.val.take s.nd.own_len.val).map (·.address)).Nodup
  own_assigned : ∀ i < s.nd.own_len.val, ∀ o, s.nd.own.val[i]? = some o → OwnAssignedFacts o
  own_eq : q.nd.own = (s.nd.own.val.take s.nd.own_len.val).map fun o =>
    ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
  cache_empty : ∀ n ∈ s.nd.cache.val, n.address = 0#u128
  routers_empty : ∀ r ∈ s.nd.routers.val, r.address = 0#u128
  router_next_zero : s.nd.router_next = 0#usize
  enabled_no : s.nd.enabled = .No
  solicit_at_max : s.nd.solicit_at = core.num.U64.MAX
  solicitations_zero : s.nd.solicitations = 0#u8
  due_max : s.due = core.num.U64.MAX
  owed_start_lt : s.owed_start.val < 8
  owed_len_zero : s.owed_len = 0#usize
  owed_up_start_lt : s.owed_up_start.val < s.owed_up.val.length
  owed_up_len_le : s.owed_up_len.val ≤ s.upward_notices.val
  owed_up_eq : q.nd.owedUp = (ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp

variable {ahead : Prop} {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}

theorem BareIpInv.clock_eq (inv : BareIpInv c s q) : q.arp.clock = s.now.val :=
  inv.clock.2.resolve_left id

theorem BareIpInv.to_ahead (inv : BareIpInv (ahead := ahead) c s q) : BareIpInv (ahead := True) c s q :=
  { inv with clock := ⟨inv.clock.1, .inl trivial⟩ }

/-- Top-level relation for `Medium.Ip`: `Runs` + `Kept` + `BareIpInv`, with the link told of all time that passed. -/
def BareIpRel (c : _root_.Link.Calls.Config) (s : lm.State)
    (l : List _root_.Link.Calls.Ev)
    (h : List (Machines.Calls.Ev (fictionet_interface_frames.Wire (Slice U8))
      (fictionet_interface_packets.ToIp (Slice U8))
      (fictionet_interface_packets.Frame U32)
      fictionet_interface_packets.Taken
      fictionet_interface_frames.Device
      fictionet_interface_frames.Device
      fictionet_interface_packets.LinkCall
      fictionet_interface_packets.LinkAnswer
      fictionet_interface_datagrams.SendRefusal)) : Prop :=
  ∃ q,
    Machines.Rfc.Runs (fun q₀ => q₀ = _root_.Link.Calls.State.initial c)
      (_root_.Link.Calls.Step c) l q ∧
    Machines.Calls.Kept (_root_.Link.Calls.rfc c) _root_.Link.Calls.linkReading l h ∧
    BareIpInv c s q

end LinkLayerBareIp
