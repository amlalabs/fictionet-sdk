import RouterAcceptance
import RouterAcceptance.Given
import RouterProofs.Top.BridgePlaces
import RouterProofs.Effect.Router.Basic
import RouterProofs.Effect.Queue.New
import RouterProofs.Effect.Table.FindExpiry
import FictionetRouter.Groups.router_Router_new
import FictionetRouterCounted.interface_Port_new
import FictionetRouterCounted.router_Router_new
import CodecMeaning.Checksum.Folding
import IpLayer.Top.HostAddresses
import IpLayer.Top.Routes.Lookup4Loop
import CidrFacts

/-! # Non-empty witness for `RouterAccept.router_answers`

Instantiates `RouterAccept.router_answers` on all five premises at once using
the public array and `Vec` containers, the no-op rule, and the wire device,
with one port (`10.0.0.1/24`), one route (`10.0.1.0/24` via `10.0.0.2`), and
two 1500-octet packet slots.

Proves both that `Router::new` succeeds with `some router` (`witness_makes_some`)
and that a concrete sequence of calls (`.counts 0`, `.setRoutes routes`, and
`.poll 0`) executes on that constructed router while instantiating `returns`,
`asked`, and `settles` from `witness_answers` (`witness_call_and_poll`). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.interface RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top.WitnessAnswers

/-- Bare-IP link capabilities of 1500 octets. -/
def facts : fictionet_stack.device.DeviceCapabilities := ⟨.Ip, 1500#usize, false⟩

/-- Fixed link secrets for the witness port. -/
def secrets : LinkSecrets := ⟨Array.repeat 32#usize 0#u8, Array.repeat 32#usize 0#u8⟩

/-- An IPv4 address from its four octets. -/
def ipv4 (a b c d : U8) : fictionet_core.addresses.Address := .V4 (Array.make 4#usize [a, b, c, d])

/-- One bare-IP port holding `10.0.0.1/24`. -/
def portSet : PortSet := ⟨facts, .Ip, secrets, [⟨ipv4 10#u8 0#u8 0#u8 1#u8, 24#u8⟩]⟩

/-- One port table entry. -/
def ports : List (NewPort (Option (Slice U8))) := [some (none, portSet)]

/-- One route to `10.0.1.0/24` via `10.0.0.2` on port `0`. -/
def routes : List RouteBy :=
  [(0#usize, ⟨⟨ipv4 10#u8 0#u8 1#u8 0#u8, 24#u8⟩, ipv4 10#u8 0#u8 0#u8 2#u8, none, none⟩)]

/-- An empty 1500-octet packet slot. -/
def emptySlot : memory.Slot 1500#usize :=
  ⟨Array.repeat 1500#usize 0#u8, 0#usize, .Host, ⟨0#i64⟩, false,
    ⟨false, ipv4 0#u8 0#u8 0#u8 0#u8, .Host, .Host, 0#usize, false⟩, 0#usize⟩

/-- Two 1500-octet packet slots in a fixed array. -/
def slots : Array (memory.Slot 1500#usize) 2#usize := Array.repeat 2#usize emptySlot

/-- The concrete witness router: one array port, a `Vec` of routes, two array slots. -/
abbrev witnessRouter : Router (Option (Slice U8)) Unit :=
  native (wire facts)
    (Array.Insts.Fictionet_routerRoomRoom (Port (Recorded (Option (Slice U8)))) 1#usize)
    (alloc.vec.Vec.Insts.Fictionet_routerRoomRoom RouteBy)
    (Array.Insts.Fictionet_routerRoomRoom (memory.Slot 1500#usize) 2#usize)
    (·.val) (·.val) slots Tuple.Insts.Fictionet_routerRulesRule

/-- All five premises of `router_answers` met simultaneously on the witness router. -/
theorem witness_answers :
    Answers witnessRouter (stepsOf slots.val.length 1500) (roundsOf slots.val.length) :=
  RouterAccept.router_answers slots
    (wire_works facts) no_rule_replies
    (array_keeps (Port (Recorded (Option (Slice U8)))) 1#usize)
    (vec_keeps RouteBy)
    (array_keeps (memory.Slot 1500#usize) 2#usize)

/-- The concrete non-empty tables (1 port, 1 route) fit the witness router. -/
theorem witness_fits : witnessRouter.Fits ports routes := by
  refine ⟨fun made hlen => ?_, ?_, ?_⟩
  · exact ⟨Array.from made (by rw [hlen]; rfl), Array.from_val _ _⟩
  · exact ⟨alloc.vec.Vec.from routes (by simp only [routes, List.length_cons, List.length_nil]; scalar_tac),
      alloc.vec.Vec.from_val _ _⟩
  · intro port hmem
    simp only [ports, List.mem_singleton] at hmem; subst hmem
    exact ⟨rfl, (by simp only [CanBe, portSet, List.length_cons, List.length_nil]; scalar_tac)⟩

private theorem witness_small : Small ⟨1, 1, 1⟩ ports routes := by
  refine ⟨le_rfl, le_rfl, fun port hmem => ?_⟩
  simp only [ports, List.mem_singleton] at hmem; subst hmem; exact le_rfl

private theorem u32_from_be_bytes_quad (a b c d : U8) :
    (core.num.U32.from_be_bytes (Array.make 4#usize [a, b, c, d])).val =
      a.val * 2 ^ 24 + b.val * 2 ^ 16 + c.val * 2 ^ 8 + d.val := by
  rw [CodecMeaning.u32_from_be_bytes]
  simp [Array.make, Array.from_val, Wire.beNat]; omega

private def witnessAddrs : Slice IpCidr :=
  (Array.make 1#usize [⟨ipv4 10#u8 0#u8 0#u8 1#u8, 24#u8⟩]).to_slice

private theorem witnessAddrs_val : witnessAddrs.val = portSet.addrs := by
  simp [witnessAddrs, portSet, Array.make, Array.from_val, Array.val_to_slice]

private def witnessCidr4 : fictionet_layer_ip.Cidr4 :=
  { address := core.num.U32.from_be_bytes (Array.make 4#usize [10#u8, 0#u8, 0#u8, 1#u8]), «prefix» := 24#u8 }

private theorem witness_may_hold (s2 : Slice fictionet_layer_ip.Cidr4)
    (s3 : Slice fictionet_layer_ip.Cidr6)
    (hs2 : s2.val = [witnessCidr4]) (hs3 : s3.val = []) : kinds.may_hold s2 s3 = ok true := by
  unfold kinds.may_hold
  obtain ⟨ans, hans, hfalse⟩ := IpLayerTop.addrs_valid_answers _ s2 s3
  cases ans with
  | true => exact hans
  | false =>
    exfalso
    have hbad := hfalse.mp rfl; rw [hs2, hs3] at hbad
    have hval : witnessCidr4.address.val = 167772161 := by
      unfold witnessCidr4; dsimp only; rw [u32_from_be_bytes_quad]; decide
    have hp24 : witnessCidr4.«prefix».val = 24 := rfl
    rcases hbad with ⟨c, hc, hnot⟩ | ⟨_, hc, _⟩
    · simp only [List.mem_singleton] at hc; subst hc
      unfold IpLayerTop.NotForHosts4 IpLayerTop.BroadcastOf4 at hnot; dsimp only at hnot
      rcases hnot with h1 | h2 | h3 | h4 | h5 | ⟨other, ho, h6⟩
      · rw [hp24] at h1; omega
      · rw [hval] at h2; omega
      · rw [hval] at h3; omega
      · rw [hval] at h4; omega
      · rw [hval, hp24] at h5; omega
      · simp only [List.mem_singleton] at ho; subst ho
        rw [hval, hp24] at h6; omega
    · cases hc

private theorem witness_used_set_ip_addrs_true {D : Type} (u0 : interface.Used D)
    (hinv : Effect.Interface.PlacesLinkInv u0.link) :
    ∃ used, interface.Used.set_ip_addrs u0 0#u64 witnessAddrs = ok (true, used) ∧
      used.device_mtu = u0.device_mtu := by
  obtain ⟨ok_, after, hrun, _, _, _, hmtu⟩ := places_used_set_ip_addrs_ok_inv u0 0#u64 witnessAddrs hinv
  have hlen : witnessAddrs.length ≤ 8 := by show witnessAddrs.val.length ≤ 8; rw [witnessAddrs_val]; decide
  obtain ⟨own, hown, _, hlist⟩ := (IpGiven.given_addrs_of_spec witnessAddrs).2 hlen
  obtain ⟨v4, n4, v6, n6, hsplit, hv4, _, hn4, hv6, _, hn6⟩ := IpGiven.given_addrs_split_spec own
  have hfours : IpGiven.fours own.list = [witnessCidr4] := by rw [hlist, witnessAddrs_val]; rfl
  have hsixes : IpGiven.sixes own.list = [] := by rw [hlist, witnessAddrs_val]; rfl
  have hn4val : n4.val = 1 := by rw [hn4, hfours]; rfl
  have hn6val : n6.val = 0 := by rw [hn6, hsixes]; rfl
  obtain ⟨s2, hs2, hs2val⟩ := IpGiven.index_to v4 n4 (by omega)
  obtain ⟨s3, hs3, hs3val⟩ := IpGiven.index_to v6 n6 (by omega)
  have hmay := witness_may_hold s2 s3 (by rw [hs2val, hv4, hfours]) (by rw [hs3val, hv6, hsixes])
  have hdis : ∃ dis, fictionet_layer_link.Link.ipv6_disabled Effect.Places.placesMem u0.link = ok dis := by
    unfold fictionet_layer_link.Link.ipv6_disabled; exact ⟨_, rfl⟩
  obtain ⟨dis, hdis⟩ := hdis
  have hbad : ¬ (((n4 > fictionet_layer_link.memory.Config.DEFAULT.addresses ||
        n6 > fictionet_layer_link.memory.Config.DEFAULT.addresses6) || (n6 > 0#usize && dis)) = true) := by
    simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.ADDRESSES,
      fictionet_layer_link.nd.ADDRESSES6, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rintro ((h1 | h2) | ⟨h3, _⟩) <;> scalar_tac
  have hok_true : ok_ = true := by
    have hrun' := hrun
    unfold interface.Used.set_ip_addrs at hrun'
    simp only [hown, hsplit, hdis, Std.bind_ok, Std.uncurry_apply_pair] at hrun'
    rw [ite_eq_right hbad] at hrun'
    simp only [hs2, hs3, hmay, Std.bind_ok, ↓reduceIte] at hrun'
    obtain ⟨_, _, hrun'⟩ := Library.bind_ok_inv hrun'
    obtain ⟨_, _, hrun'⟩ := Library.bind_ok_inv hrun'
    exact (Library.ok_pair_inj hrun').1.symm
  subst hok_true; exact ⟨after, hrun, hmtu⟩

private theorem witness_port_new_ok :
    ∃ (port : Port (Recorded (Option (Slice U8)))) (used : interface.Used (Recorded (Option (Slice U8))))
      (steps : Nat), port.used = some used ∧ used.device_mtu = 1500#usize ∧
      (Counted.interface.Port.new (recording (wire facts)) (.new none) .Ip secrets witnessAddrs).run =
        ok (.Ok port, steps) := by
  have hcap : (recording (wire facts)).capabilities (.new none) = ok facts := rfl
  have hst : fictionet_layer_link.station_allowed .Ip (Array.repeat 6#usize 0#u8) = ok true := rfl
  have him : fictionet_stack.device.DeviceCapabilities.ip_mtu ⟨.Ip, 1500#usize, false⟩ = ok 1500#usize := rfl
  obtain ⟨arenas, harenas⟩ := Effect.Places.places_empty_ok
  let srcs : fictionet_layer_link.Sources :=
    { nd := ⟨secrets.neighbor_times⟩, dad := ⟨secrets.duplicate_address_nonces⟩ }
  have hsrcs : interface.LinkSecrets.into_sources secrets = ok srcs :=
    Effect.Interface.link_secrets_into_sources_eq secrets
  have hmtu_cast : (UScalar.cast .U32 1500#usize).val = 1500 := by
    simp only [UScalar.cast_val_eq, UScalarTy.numBits]
    have h1500 : (1500#usize : Usize).val = 1500 := rfl; rw [h1500]; decide
  obtain ⟨made, hmade, hisSome⟩ :=
    Effect.Interface.link_new_places_ok arenas .Ip (Array.repeat 6#usize 0#u8) srcs (UScalar.cast .U32 1500#usize)
  have hsome : made.isSome = true := hisSome.mpr ⟨by omega, by omega, rfl⟩
  cases made with
  | none => cases hsome
  | some link1 =>
    have hlinv := (Effect.Interface.places_link_new_inv arenas .Ip (Array.repeat 6#usize 0#u8) srcs
      (UScalar.cast .U32 1500#usize) hmade).1
    have hlim : fictionet_layer_ip.icmp.Limit.new = ok ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩ := rfl
    obtain ⟨used, hset, hmtu⟩ := witness_used_set_ip_addrs_true
      ⟨Recorded.new (none : Option (Slice U8)), link1, 1500#usize, fictionet_layer_ip.given.GivenAddrs.NONE,
        ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, Counts.NONE, 0#usize, core.num.U64.MAX, false, false⟩ hlinv
    have hport_ok : interface.Port.new (recording (wire facts)) (.new none) .Ip secrets witnessAddrs =
        ok (.Ok { used := some used }) := by
      unfold interface.Port.new; rw [hcap, Std.bind_ok]; dsimp only [facts]
      simp only [hst, ↓reduceIte, him, Std.lift, Effect.Places.places_config_ok,
        harenas, hsrcs, hmade, hlim, hset, Std.bind_ok, Std.uncurry_apply_pair]
    obtain ⟨steps, hsteps⟩ := (Counted.interface.Port.new.erase (recording (wire facts))
      (.new none) .Ip secrets witnessAddrs (.Ok { used := some used })).mp hport_ok
    exact ⟨{ used := some used }, used, steps, rfl, hmtu, hsteps⟩

private theorem witness_are_sound_ok (sRoutes : Slice RouteBy)
    (sPorts : Slice (Port (Recorded (Option (Slice U8)))))
    (hsRoutes : sRoutes.val = routes) (hsPorts : sPorts.val.length = 1) :
    table.are_sound sRoutes (Slice.len sPorts) = ok (.Ok ()) := by
  have hrlen : sRoutes.length = 1 := by show sRoutes.val.length = 1; rw [hsRoutes]; rfl
  have hplen : (Slice.len sPorts).val = 1 := by rw [Slice.len_val]; exact hsPorts
  have hlt0 : 0#usize < Slice.len sRoutes := by
    show (0#usize : Usize).val < (Slice.len sRoutes).val; rw [Slice.len_val, hrlen]; decide
  have hidx : Slice.index_usize sRoutes 0#usize =
      ok (0#usize, ⟨⟨ipv4 10#u8 0#u8 1#u8 0#u8, 24#u8⟩, ipv4 10#u8 0#u8 0#u8 2#u8, none, none⟩) := by
    have h0 : (0#usize : Usize).val = 0 := rfl
    simp [Slice.index_usize, h0, hsRoutes, routes]
  have hnge : ¬ (0#usize ≥ Slice.len sPorts) := by
    show ¬ (0#usize : Usize).val ≥ (Slice.len sPorts).val; rw [hplen]; decide
  have hsame : kinds.same_family (ipv4 10#u8 0#u8 1#u8 0#u8) (ipv4 10#u8 0#u8 0#u8 2#u8) = ok true := rfl
  have hval2 : (core.num.U32.from_be_bytes (Array.make 4#usize [10#u8, 0#u8, 0#u8, 2#u8])).val = 167772162 := by
    rw [u32_from_be_bytes_quad]; decide
  have huni : kinds.is_unicast (ipv4 10#u8 0#u8 0#u8 2#u8) = ok true := by
    unfold kinds.is_unicast ipv4; simp only [Std.lift, Std.bind_ok]
    obtain ⟨b1, hb1, hb1_iff⟩ := Library.ok_of_spec
      (IpLayerRoutes.is_unicast4_spec (core.num.U32.from_be_bytes (Array.make 4#usize [10#u8, 0#u8, 0#u8, 2#u8])))
    have ht : b1 = true := hb1_iff.mpr (by
      unfold FictionetSpec.Ip.validUnicast4
      have hbv : (core.num.U32.from_be_bytes (Array.make 4#usize [10#u8, 0#u8, 0#u8, 2#u8])).bv.toNat =
          167772162 := hval2
      rw [hbv]; omega)
    rwa [ht] at hb1
  obtain ⟨b2, hb2⟩ := Effect.Kinds.is_group_ok (ipv4 10#u8 0#u8 1#u8 0#u8)
  have hnotbad : ¬ (((¬ true) || (¬ (true || b2))) = true) := by cases b2 <;> decide
  obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next 0#usize (Slice.len sRoutes) hlt0
  have hnlt1 : ¬ (at1 < Slice.len sRoutes) := by
    show ¬ at1.val < (Slice.len sRoutes).val; rw [Slice.len_val, hrlen, hat1v]
    have h0 : (0#usize : Usize).val = 0 := rfl; omega
  unfold table.are_sound; rw [table.are_sound_loop]
  simp only [hlt0, ↓reduceIte, hidx, Std.bind_ok, Std.uncurry_apply_pair]
  rw [ite_eq_right hnge, CidrFacts.address_eq, Std.bind_ok, hsame, Std.bind_ok,
    huni, Std.bind_ok, hb2, Std.bind_ok, ite_eq_right hnotbad, hat1, Std.bind_ok]
  rw [table.are_sound_loop]; simp only [hnlt1, ↓reduceIte]

private theorem router_new_ok_of {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (ports : Ports) (routes : Routes) (program : R) (slots : Slots)
    {sRoutes : Slice RouteBy} {sPorts : Slice (interface.Port D)} {sSlots : Slice (memory.Slot MTU)}
    {t' : table.Table Ports Routes} {q : queue.Queue Slots}
    (hRoutes : routeRoom.all routes = ok sRoutes)
    (hPorts : portRoom.all ports = ok sPorts)
    (hsound : table.are_sound sRoutes (Slice.len sPorts) = ok (.Ok ()))
    (hSlots : slotRoom.all slots = ok sSlots)
    (hnlt : ¬ Slice.len sSlots < 2#usize)
    (hfit : router.all_fit sPorts MTU = ok true)
    (hfind : table.Table.find_expiry portRoom routeRoom
      { ports, routes, now := { micros := 0#i64 }, expiry := core.num.I64.MAX,
        has_net := false, waiting := 0#usize,
        limit := { tokens := fictionet_layer_ip.icmp.BURST, last := 0#u64 },
        identification := 0#u16 } = ok t')
    (hqnew : queue.Queue.new slotRoom slots = ok q) :
    router.Router.new portRoom routeRoom slotRoom rule dev ports routes program slots =
      ok (.Ok { table := t', queue := q, rule := program, is_lent := false, read_by_net := none }) := by
  unfold router.Router.new
  simp only [hRoutes, hPorts, hsound, Std.bind_ok,
    core.result.Result.Insts.CoreOpsTry.branch, hSlots]
  rw [ite_eq_right hnlt]
  simp only [hfit, Std.bind_ok, ↓reduceIte, fictionet_stack.time.Instant.from_micros,
    fictionet_layer_ip.icmp.Limit.new, hfind, hqnew]

/-- Non-empty construction witness: `Router::new` returns `some router` for one
port (`10.0.0.1/24`), one route (`10.0.1.0/24` via `10.0.0.2`), and two
1500-octet packet slots, within the `stepsOf` bound. -/
theorem witness_makes_some :
    ports.length = 1 ∧ routes.length = 1 ∧ slots.val.length = 2 ∧
      ∃ router steps, witnessRouter.Made ports routes () (some router) steps ∧
        steps ≤ stepsOf slots.val.length 1500 ⟨1, 1, 1⟩ := by
  let pRoom := Array.Insts.Fictionet_routerRoomRoom (Port (Recorded (Option (Slice U8)))) 1#usize
  let rRoom := alloc.vec.Vec.Insts.Fictionet_routerRoomRoom RouteBy
  let sRoom := Array.Insts.Fictionet_routerRoomRoom (memory.Slot 1500#usize) 2#usize
  obtain ⟨port, used, steps_p, hused, hmtu, hport_run⟩ := witness_port_new_ok
  have hpm1 : PortMade (wire facts) (some (none, portSet)) (some port) steps_p :=
    PortMade.used (driver := wire facts) (device := none) (set := portSet)
      (addrs := witnessAddrs) (result := .Ok port) (steps := steps_p) rfl witnessAddrs_val hport_run
  have hpms : PortsMade (wire facts) ports (some [port]) (steps_p + 0) :=
    PortsMade.next hpm1 PortsMade.none
  let held : Std.Array (Port (Recorded (Option (Slice U8)))) 1#usize := Array.from [port] rfl
  let listed : alloc.vec.Vec RouteBy :=
    alloc.vec.Vec.from routes (by simp only [routes, List.length_cons, List.length_nil]; scalar_tac)
  have hheld_val : held.val = [port] := Array.from_val _ _
  have hlisted_val : listed.val = routes := alloc.vec.Vec.from_val _ _
  rw [← hheld_val] at hpms
  obtain ⟨sRoutes, hsRoutes, hsRoutes_val⟩ := (vec_keeps RouteBy).all listed
  obtain ⟨sPorts, hsPorts, hsPorts_val⟩ :=
    (array_keeps (Port (Recorded (Option (Slice U8)))) 1#usize).all held
  obtain ⟨sSlots, hsSlots, hsSlots_val⟩ := (array_keeps (memory.Slot 1500#usize) 2#usize).all slots
  have hsRoutes_eq : sRoutes.val = routes := hsRoutes_val.trans hlisted_val
  have hsPorts_eq : sPorts.val = [port] := hsPorts_val.trans hheld_val
  have hsound := witness_are_sound_ok sRoutes sPorts hsRoutes_eq (by rw [hsPorts_eq]; rfl)
  have hslots_nlt : ¬ (Slice.len sSlots < 2#usize) := by
    show ¬ (Slice.len sSlots).val < (2#usize : Usize).val
    rw [Slice.len_val, show sSlots.length = sSlots.val.length from rfl, hsSlots_val, slots.property]
    exact Nat.lt_irrefl _
  obtain ⟨bfit, hfit, hfit_iff⟩ := Effect.Router.all_fit_ok sPorts 1500#usize
  have hbfit : bfit = true := hfit_iff.mpr (by
    intro p hp u hu; rw [hsPorts_eq, List.mem_singleton] at hp; subst hp
    rw [hused] at hu; obtain rfl := Option.some.inj hu; rw [hmtu])
  rw [hbfit] at hfit
  obtain ⟨first, hfind⟩ := RouterProofs.Table.find_expiry_spec
    (Array.Insts.Fictionet_routerRoomRoom (Port (Recorded (Option (Slice U8)))) 1#usize) (vec_keeps RouteBy)
    { ports := held, routes := listed, now := { micros := 0#i64 }, expiry := core.num.I64.MAX,
      has_net := false, waiting := 0#usize,
      limit := ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, identification := 0#u16 }
  obtain ⟨q, _, hqnew, _, _⟩ :=
    RouterProofs.Queue.new_spec (array_keeps (memory.Slot 1500#usize) 2#usize) slots
      (by rw [slots.property]; decide)
  let t0 : table.Table (Std.Array (Port (Recorded (Option (Slice U8)))) 1#usize) (alloc.vec.Vec RouteBy) :=
    { ports := held, routes := listed, now := { micros := 0#i64 }, expiry := first,
      has_net := false, waiting := 0#usize,
      limit := ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩, identification := 0#u16 }
  let r0 : witnessRouter.State :=
    { table := t0, queue := q, rule := (), is_lent := false, read_by_net := none }
  have hrnew : router.Router.new pRoom rRoom sRoom Tuple.Insts.Fictionet_routerRulesRule
      (recording (wire facts)) held listed () slots = ok (.Ok r0) :=
    router_new_ok_of pRoom rRoom sRoom Tuple.Insts.Fictionet_routerRulesRule
      (recording (wire facts)) held listed () slots
      hsRoutes hsPorts hsound hsSlots hslots_nlt hfit hfind hqnew
  obtain ⟨more, hmore⟩ := (Counted.router.Router.new.erase pRoom rRoom sRoom
    Tuple.Insts.Fictionet_routerRulesRule (recording (wire facts)) held listed () slots (.Ok r0)).mp hrnew
  have hmade : witnessRouter.Made ports routes () (some r0) (steps_p + 0 + more) :=
    MadeSo.new (driver := wire facts) (portRoom := pRoom) (routeRoom := rRoom) (slotRoom := sRoom)
      (portsIn := (·.val)) (routesIn := (·.val)) (slots := slots)
      (rule := Tuple.Insts.Fictionet_routerRulesRule) hpms hlisted_val hmore
  exact ⟨rfl, rfl, slots.property, r0, steps_p + 0 + more, hmade,
    (witness_answers.makes witness_fits ()).2 (some r0) (steps_p + 0 + more) ⟨1, 1, 1⟩ hmade witness_small⟩

/-- Concrete execution witness on the constructed router: runs a query call
(`.counts 0`), a mutating call (`.setRoutes routes`), and a poll (`.poll 0`),
instantiating `returns`, `asked`, and `settles` from `witness_answers`. -/
theorem witness_call_and_poll :
    ∃ (router after1 after2 after3 : witnessRouter.State)
      (steps0 : Nat) (seen1 seen2 seen3 : Seen) (at2 at3 : Option Instant) (took2 took3 : Nat),
      witnessRouter.Made ports routes () (some router) steps0 ∧
      witnessRouter.Can router (.counts 0#usize) ∧
      witnessRouter.Does router (.counts 0#usize) seen1 after1 ∧
      seen1.steps ≤ stepsOf slots.val.length 1500 ⟨1, 1, 1⟩ ∧
      witnessRouter.Can after1 (.setRoutes routes) ∧
      witnessRouter.Does after1 (.setRoutes routes) seen2 after2 ∧
      seen2.steps ≤ stepsOf slots.val.length 1500 ⟨1, 1, 1⟩ ∧
      witnessRouter.PollAt after2 ⟨0#i64⟩ at2 took2 ∧
      took2 ≤ stepsOf slots.val.length 1500 ⟨1, 1, 1⟩ ∧
      witnessRouter.Can after2 (.poll ⟨0#i64⟩) ∧
      witnessRouter.Does after2 (.poll ⟨0#i64⟩) seen3 after3 ∧
      Runs witnessRouter router
        [(.counts 0#usize, seen1), (.setRoutes routes, seen2), (.poll ⟨0#i64⟩, seen3)] after3 ∧
      witnessRouter.PollAt after3 ⟨0#i64⟩ at3 took3 ∧
      ∀ {quiet last at_' took'},
        quiet.length = roundsOf slots.val.length →
        (∀ step ∈ quiet, Quiet ⟨0#i64⟩ step) →
        Runs witnessRouter after3 quiet last →
        witnessRouter.PollAt last ⟨0#i64⟩ at_' took' →
        ∀ time ∈ at_', (⟨0#i64⟩ : Instant).micros.val < time.micros.val := by
  obtain ⟨_, _, _, router, steps0, hmade, _⟩ := witness_makes_some
  have hwithin0 : Within ⟨1, 1, 1⟩ ([] : List (Call (Option (Slice U8)) Unit × Seen)) := fun _ h => nomatch h
  have hcan1 : witnessRouter.Can router (.counts 0#usize) := trivial
  obtain ⟨⟨seen1, after1, hdoes1⟩, hbound1⟩ :=
    witness_answers.returns hmade (.none router) (.counts 0#usize) hcan1
  have hseen1_came : ∀ p, seen1.came p = [] := by cases hdoes1 with | counts _ => intro _; rfl
  have hwithin1 : Within (D := Option (Slice U8)) (R := Unit) ⟨1, 1, 1⟩ [(.counts 0#usize, seen1)] := by
    intro step hmem; simp only [List.mem_singleton] at hmem; subst hmem
    refine ⟨trivial, fun p f hf => ?_⟩; rw [hseen1_came p] at hf; cases hf
  have hsteps1 := hbound1 seen1 after1 ⟨1, 1, 1⟩ hdoes1 witness_small hwithin0 hwithin1
  have hrun1 : Runs witnessRouter router [(.counts 0#usize, seen1)] after1 := .next hdoes1 (.none after1)
  have hcan2 : witnessRouter.Can after1 (.setRoutes routes) := witness_fits.2.1
  obtain ⟨⟨seen2, after2, hdoes2⟩, hbound2⟩ :=
    witness_answers.returns hmade hrun1 (.setRoutes routes) hcan2
  have hseen2_came : ∀ p, seen2.came p = [] := by
    generalize hcall2 : (Call.setRoutes routes : Call (Option (Slice U8)) Unit) = call2 at hdoes2
    cases hdoes2 with
    | setRoutes _ => intro _; rfl
    | _ => cases hcall2
  have hwithin2_step : Within (D := Option (Slice U8)) (R := Unit) ⟨1, 1, 1⟩ [(.setRoutes routes, seen2)] := by
    intro step hmem; simp only [List.mem_singleton] at hmem; subst hmem
    refine ⟨le_rfl, fun p f hf => ?_⟩; rw [hseen2_came p] at hf; cases hf
  have hsteps2 := hbound2 seen2 after2 ⟨1, 1, 1⟩ hdoes2 witness_small hwithin1 hwithin2_step
  have hrun2 : Runs witnessRouter router [(.counts 0#usize, seen1), (.setRoutes routes, seen2)] after2 :=
    .next hdoes1 (.next hdoes2 (.none after2))
  have hwithin12 : Within (D := Option (Slice U8)) (R := Unit) ⟨1, 1, 1⟩
      [(.counts 0#usize, seen1), (.setRoutes routes, seen2)] := by
    intro step hmem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl
    · exact hwithin1 _ (List.mem_singleton.mpr rfl)
    · exact hwithin2_step _ (List.mem_singleton.mpr rfl)
  obtain ⟨⟨at2, took2, hpollAt2⟩, hboundAt2⟩ := witness_answers.asked hmade hrun2 ⟨0#i64⟩
  have htook2 := hboundAt2 at2 took2 ⟨1, 1, 1⟩ hpollAt2 witness_small hwithin12
  have hcan3 : witnessRouter.Can after2 (.poll ⟨0#i64⟩) := trivial
  obtain ⟨⟨seen3, after3, hdoes3⟩, _⟩ := witness_answers.returns hmade hrun2 (.poll ⟨0#i64⟩) hcan3
  have hrun3 : Runs witnessRouter router
      [(.counts 0#usize, seen1), (.setRoutes routes, seen2), (.poll ⟨0#i64⟩, seen3)] after3 :=
    .next hdoes1 (.next hdoes2 (.next hdoes3 (.none after3)))
  obtain ⟨⟨at3, took3, hpollAt3⟩, _⟩ := witness_answers.asked hmade hrun3 ⟨0#i64⟩
  refine ⟨router, after1, after2, after3, steps0, seen1, seen2, seen3, at2, at3, took2, took3,
    hmade, hcan1, hdoes1, hsteps1, hcan2, hdoes2, hsteps2, hpollAt2, htook2,
    hcan3, hdoes3, hrun3, hpollAt3, ?_⟩
  intro quiet last at_' took' hqlen hq hqrun hpa
  exact witness_answers.settles hmade hrun3 hqlen hq hqrun hpa

end RouterProofs.Top.WitnessAnswers
