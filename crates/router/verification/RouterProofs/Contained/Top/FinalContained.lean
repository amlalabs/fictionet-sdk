import RouterAcceptance.Native
import RouterProofs.Contained.Top.Moves
import RouterProofs.Contained.Top.SimpleCalls
import RouterProofs.Top.Made
import RouterProofs.Contained.Top.Poll
import RouterProofs.Contained.Top.PassEnvFailProofs
import RouterProofs.Effect.Interface.Setup
import IpLayer.Top.HostAddresses
import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Split
import FictionetRouter.Groups.interface_Port_new
import FictionetRouter.Groups.interface_Used_set_ip_addrs
import FictionetRouter.Groups.interface_Used_replace_loop0
import FictionetRouter.Groups.interface_Used_answer_broadcasts_loop
import FictionetRouter.Groups.interface_Used_withdraw
import FictionetRouter.Groups.interface_Used_install
import FictionetRouter.Groups.kinds_may_hold
import FictionetRouter.Groups.router_Router_empty_loop
import FictionetRouter.Groups.router_Router_set_rule_loop
import CoreProofs.Lemmas.Loop.For

/-! # Top-level composition for `RouterAccept.Contained`
Composes `Moves.contained_of_invariant` across `MadeSo` and `DoesSo`. -/
open Aeneas Aeneas.Std Result fictionet_router RouterAccept
set_option autoImplicit false
namespace RouterProofs.Contained.Top

/-- Port creation and address-reconfiguration obligations linking `Port.new` and `Used.set_ip_addrs` to `PollOwnRel` and `LinkInv`. -/
structure PortConfigContract {D : Type} (driver : fictionet_stack.device.Device D) (LinkInv : RouterLinkInv) : Prop
    extends ConfigLinkSpec driver PollOwnRel where
  port_new_link : ∀ {R : Type} {p : Nat} {device : D} {set : PortSet} {addrs : Slice IpCidr}
      {port : interface.Port (Recorded D)} {used : interface.Used (Recorded D)} {v : View R},
    driver.capabilities device = ok set.device → addrs.val = set.addrs → v.At p set → Link.PortFresh p v →
    interface.Port.new (recording driver) (.new device) set.hardware set.random addrs = ok (.Ok port) →
    port.used = some used → LinkInv p set v used.link
  used_set_ip_addrs_link : ∀ {R : Type} {p : Usize} {set : PortSet} {v : View R}
      {used used1 : interface.Used (Recorded D)} {now : U64} {ipAddrs : Slice IpCidr},
    PollOwnRel used.own set.addrs → Link.NoUnreach4 used.link →
    LinkInv p.val set v used.link → now.val = v.ms → interface.Used.set_ip_addrs used now ipAddrs = ok (true, used1) →
    LinkInv p.val { set with addrs := ipAddrs.val } (v.set p (some { set with addrs := ipAddrs.val })) used1.link

abbrev PollInTimeObl {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D))) (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU)) (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    (portsIn : Ports → List (interface.Port (Recorded D))) (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU)) (LinkInv : RouterLinkInv) : Prop :=
  ∀ {s after : router.Router Ports Routes Slots R} {v v' : View R} {now : Instant} {steps : Nat} {came went : Nat → List Octets},
    PollStateRel portsIn routesIn slotsIn LinkInv s v →
    (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run = ok (after, steps) →
    (∀ p, recordAt (portsIn after.table.ports) p = ((recordAt (portsIn s.table.ports) p).1 ++ came p, (recordAt (portsIn s.table.ports) p).2 ++ went p)) →
    PollStateRel portsIn routesIn slotsIn LinkInv after v' →
    PortsUpCleanPoll (portsIn after.table.ports) v'.ms →
    ∃ v'', Moves rule v' [] v'' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v'' ∧
      v''.InTime ⟨true, came, went, none, false, fun p => refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p, steps⟩ (.poll now : Call D R)

structure PassAndHostContract {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (Recorded D))) (routeRoom : room.Room Routes RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU)) (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    (portsIn : Ports → List (interface.Port (Recorded D))) (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU)) (LinkInv : RouterLinkInv) (opts : RouterLinkOpts)
    (hmodes : PollModeBridge LinkInv opts) : Prop where
  pass_snap : ∀ port ks, PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn (hmodes.SnapInv port ks)
  pass_backed : PassStepContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn hmodes.BackedInv
  send_waiting : SendWaitingContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts
  device_send : ∀ {s after : router.Router Ports Routes Slots R} {v : View R} {steps : Nat},
    PollStateRel portsIn routesIn slotsIn LinkInv s v →
    Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule · s) after steps →
    ∃ v', Allows rule v (.send : Call D R) (.of true steps) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v'
  poll_in_time : PollInTimeObl portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv

/-- Construct `PassAndHostContract` directly from `PassComposed.PassEnv`, `PollModeBridge`, and `PollInTimeObl`. -/
theorem passAndHostContract_of_passEnv {Ports Routes Slots R D : Type} {MTU : Usize}
    {portRoom : room.Room Ports (interface.Port (Recorded D))} {routeRoom : room.Room Routes RouteBy}
    {slotRoom : room.Room Slots (memory.Slot MTU)} {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
    {portsIn : Ports → List (interface.Port (Recorded D))} {routesIn : Routes → List RouteBy}
    {slotsIn : Slots → List (memory.Slot MTU)} {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    (hmodes : PollModeBridge LinkInv opts)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    (htime : PollInTimeObl portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv) :
    PassAndHostContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts hmodes where
  pass_snap := fun port ks => passStepContract_of_env hPorts hRoutes hSlots ⟨hmodes.snap_contract port ks⟩
  pass_backed := passStepContract_of_env hPorts hRoutes hSlots ⟨hmodes.backed_contract⟩
  send_waiting := sendWaitingContract_of_env hPorts hSlots henv
  device_send := fun hrel hcalled => device_send_preserves hPorts hRoutes hSlots henv hrel hcalled
  poll_in_time := htime

/-! ## 2. Port-limit, IPv4-unicast, and drop-loop helpers -/

private theorem array_range_to_val {α : Type} {N : Usize} (a : Std.Array α N) (n : Usize) (hn : n.val ≤ N.val) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice α)) a { «end» := n } = ok s ∧ s.val = a.val.take n.val := by
  have hl : n.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
  simp [Array.to_slice, List.slice]

private theorem used_withdraw_limit {D : Type} {s a : interface.Used D} {now : U64} {addr : fictionet_core.addresses.Address}
    (h : interface.Used.withdraw s now addr = ok a) : a.limit = s.limit := by
  unfold interface.Used.withdraw at h; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2; obtain rfl := Library.ok_inj h2; rfl

private theorem used_install_limit {D : Type} {s a : interface.Used D} {now : U64} {addr : fictionet_core.addresses.Address} {any : Bool}
    (h : interface.Used.install s now addr any = ok a) : a.limit = s.limit := by
  unfold interface.Used.install at h; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨⟨_, _⟩, _, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2; obtain rfl := Library.ok_inj h2; rfl

private theorem used_replace_loop0_limit {D : Type} (now : U64) (old new : Slice IpCidr) :
    ∀ (k : Nat) (s a : interface.Used D) (at_ : Usize), Usize.max - at_.val = k →
      interface.Used.replace_loop0 s now old new at_ = ok a → a.limit = s.limit := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s a at_ hk hrun; subst hk; rw [interface.Used.replace_loop0.eq_def] at hrun; dsimp only at hrun
    by_cases hlt : at_ < Slice.len old
    · rw [ite_eq_left hlt] at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨s1, hs1, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨o, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s2, hs2, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len old) hlt; rw [hat1, bind_ok] at h6
      have hl1 : s1.limit = s.limit := by cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hs1; exact used_withdraw_limit hs1; rw [Library.ok_inj hs1]
      have hl2 : s2.limit = s1.limit := by
        cases o with
        | none => rw [Library.ok_inj hs2]
        | some _ => dsimp only at hs2; obtain ⟨b1, _, h7⟩ := Library.bind_ok_inv hs2; cases b1 with | true => simp only [↓reduceIte] at h7; rw [Library.ok_inj h7] | false => simp only [Bool.false_eq_true, ↓reduceIte] at h7; obtain ⟨b2, _, h8⟩ := Library.bind_ok_inv h7; cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h8; exact used_withdraw_limit h8; rw [Library.ok_inj h8]
      exact (ih (Usize.max - at1.val) (by scalar_tac) s2 a at1 rfl h6).trans (hl2.trans hl1)
    · rw [ite_eq_right hlt] at hrun; rw [Library.ok_inj hrun]

private theorem used_replace_loop1_limit {D : Type} (now : U64) (old new : Slice IpCidr) :
    ∀ (k : Nat) (s a : interface.Used D) (at_ : Usize), Usize.max - at_.val = k →
      interface.Used.replace_loop1 s now old new at_ = ok a → a.limit = s.limit := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro s a at_ hk hrun; subst hk; rw [interface.Used.replace_loop1.eq_def] at hrun; dsimp only at hrun
    by_cases hlt : at_ < Slice.len new
    · rw [ite_eq_left hlt] at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨b1, _, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s1, hs1, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨o, _, h7⟩ := Library.bind_ok_inv h6; obtain ⟨s2, hs2, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨at1, hat1, hat1v⟩ := Loop.loopIndex_next at_ (Slice.len new) hlt; rw [hat1, bind_ok] at h8
      have hl1 : s1.limit = s.limit := by cases hcond : ((¬ b) && (¬ b1)) <;> (rw [hcond] at hs1; simp only [Bool.false_eq_true, ↓reduceIte] at hs1); rw [Library.ok_inj hs1]; exact used_install_limit hs1
      have hl2 : s2.limit = s1.limit := by cases o with | none => rw [Library.ok_inj hs2] | some _ => dsimp only at hs2; obtain ⟨b2, _, h9⟩ := Library.bind_ok_inv hs2; cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte] at h9; exact used_install_limit h9; rw [Library.ok_inj h9]
      exact (ih (Usize.max - at1.val) (by scalar_tac) s2 a at1 rfl h8).trans (hl2.trans hl1)
    · rw [ite_eq_right hlt] at hrun; rw [Library.ok_inj hrun]

private theorem used_set_ip_addrs_limit_unicast {D : Type} {used used1 : interface.Used D} {now : U64} {ipAddrs : Slice IpCidr}
    (h : interface.Used.set_ip_addrs used now ipAddrs = ok (true, used1)) :
    used1.limit = used.limit ∧ ∀ c ∈ ipAddrs.val, (octetsOf c.address).length = 4 → Ways.IsUnicastOctets (octetsOf c.address) := by
  unfold interface.Used.set_ip_addrs at h
  by_cases hgt : 8 < ipAddrs.length
  · rw [(IpGiven.given_addrs_of_spec ipAddrs).1 hgt, bind_ok] at h; dsimp only at h; cases (Library.ok_pair_inj h).1
  · obtain ⟨own, hown, _, hlist⟩ := (IpGiven.given_addrs_of_spec ipAddrs).2 (by omega)
    obtain ⟨v4, n4, v6, n6, hsplit, hv4_take, _, _, _, _, _⟩ := IpGiven.given_addrs_split_spec own
    rw [hown, bind_ok] at h; dsimp only at h; rw [hsplit, bind_ok] at h; simp only [uncurry_apply_pair] at h; obtain ⟨dis, _, h1⟩ := Library.bind_ok_inv h
    by_cases hbad : ((n4 > fictionet_layer_link.memory.Config.DEFAULT.addresses || n6 > fictionet_layer_link.memory.Config.DEFAULT.addresses6) || (n6 > 0#usize && dis)) = true
    · rw [ite_eq_left hbad] at h1; cases (Library.ok_pair_inj h1).1
    · rw [ite_eq_right hbad] at h1
      have hn4 : n4.val ≤ 8 := by simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.ADDRESSES] at hbad; scalar_tac
      have hn6 : n6.val ≤ 8 := by simp only [fictionet_layer_link.memory.Config.DEFAULT, fictionet_layer_link.nd.ADDRESSES6] at hbad; scalar_tac
      obtain ⟨s4, hs4, hs4_val⟩ := array_range_to_val v4 n4 hn4; obtain ⟨s6, hs6, _⟩ := array_range_to_val v6 n6 hn6
      rw [hs4, bind_ok, hs6, bind_ok] at h1; obtain ⟨b1, hb1, h2⟩ := Library.bind_ok_inv h1
      cases b1 with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h2; cases (Library.ok_pair_inj h2).1
      | true =>
        simp only [↓reduceIte] at h2; obtain ⟨self1, hrep, h3⟩ := Library.bind_ok_inv h2; obtain ⟨self2, hbcast, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4
        have hlim_b : self2.limit = self1.limit := by
          unfold interface.Used.answer_broadcasts at hbcast; obtain ⟨⟨_, _⟩, _, hb2⟩ := Library.bind_ok_inv hbcast; simp only [uncurry_apply_pair] at hb2; obtain ⟨_, _, hb3⟩ := Library.bind_ok_inv hb2; obtain ⟨_, _, hb4⟩ := Library.bind_ok_inv hb3; obtain rfl := Library.ok_inj hb4; rfl
        have hlim_r : self1.limit = used.limit := by
          unfold interface.Used.replace at hrep; obtain ⟨old, _, hr1⟩ := Library.bind_ok_inv hrep; obtain ⟨new, _, hr2⟩ := Library.bind_ok_inv hr1; obtain ⟨u1, hu1, hr3⟩ := Library.bind_ok_inv hr2; obtain ⟨u2, hu2, hr4⟩ := Library.bind_ok_inv hr3; obtain rfl := Library.ok_inj hr4
          exact (used_replace_loop1_limit now old new _ u1 u2 0#usize rfl hu2).trans (used_replace_loop0_limit now old new _ used u1 0#usize rfl hu1)
        refine ⟨hlim_b.trans hlim_r, fun c hc hlen => ?_⟩
        unfold kinds.may_hold at hb1; obtain ⟨ans, hans, hiff⟩ := IpLayerTop.addrs_valid_answers _ s4 s6; obtain rfl := Library.ok_inj (hb1.symm.trans hans)
        have hnot : ¬ ((∃ x ∈ s4.val, IpLayerTop.NotForHosts4 s4.val x) ∨ ∃ x ∈ s6.val, IpLayerTop.NotForHosts6 x) := fun hb => by cases hiff.mpr hb
        cases haddr : c.address with
        | V6 o => rw [haddr] at hlen; dsimp only [octetsOf] at hlen; have ho16 : o.val.length = 16 := o.property; omega
        | V4 o =>
          have hmem : ({ address := core.num.U32.from_be_bytes o, «prefix» := c.length } : fictionet_layer_ip.Cidr4) ∈ s4.val := by rw [hs4_val, hv4_take]; exact List.mem_filterMap.mpr ⟨c, hlist.symm ▸ hc, by simp [haddr]⟩
          have hgood : ¬ IpLayerTop.NotForHosts4 s4.val { address := core.num.U32.from_be_bytes o, «prefix» := c.length } := fun hb => hnot (Or.inl ⟨_, hmem, hb⟩)
          have hval : (core.num.U32.from_be_bytes o).val = Wire.beNat o.val := CodecMeaning.u32_from_be_bytes o
          have hlt224 : ¬ (224 ≤ (core.num.U32.from_be_bytes o).val / 2 ^ 24) := fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inl h))))
          exact Or.inl ⟨o.property, by dsimp only [octetsOf]; rw [← hval]; exact fun h => hgood (Or.inr (Or.inl h)),
            by dsimp only [octetsOf]; rw [← hval]; exact fun h => hgood (Or.inr (Or.inr (Or.inl h))),
            by dsimp only [octetsOf]; rw [← hval]; omega,
            by dsimp only [octetsOf]; rw [← hval]; exact fun h => hgood (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))⟩

private theorem port_new_limit_unicast {D : Type} {driver : fictionet_stack.device.Device D} {device : D}
    {hw : fictionet_net.address.HardwareAddress} {secrets : interface.LinkSecrets} {addrs : Slice IpCidr}
    {port : interface.Port (Recorded D)} {used : interface.Used (Recorded D)}
    (h : interface.Port.new (recording driver) (.new device) hw secrets addrs = ok (.Ok port)) (hu : port.used = some used) :
    (Ways.LimitBound used.limit [] ∧ used.limit.last = 0#u64) ∧ ∀ c ∈ addrs.val, (octetsOf c.address).length = 4 → Ways.IsUnicastOctets (octetsOf c.address) := by
  obtain ⟨_, _, _, _, _, _, _, u1, _, _, _, _, _, _, _, hset, rfl⟩ := Effect.Interface.port_new_ok_inv h
  obtain rfl := Option.some.inj hu
  obtain ⟨hlim, huni⟩ := used_set_ip_addrs_limit_unicast hset
  obtain ⟨l0, hl0, hinv0⟩ := Messages.limitInv_new
  have hl0_eq : l0 = ⟨fictionet_layer_ip.icmp.BURST, 0#u64⟩ := by unfold fictionet_layer_ip.icmp.Limit.new at hl0; exact (Library.ok_inj hl0).symm
  exact ⟨⟨⟨[], List.Sublist.refl _, hlim.symm ▸ hl0_eq ▸ hinv0⟩, hlim.symm ▸ rfl⟩, huni⟩

section DropLimitEq
variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D)) (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
  {portsIn : Ports → List (interface.Port D)} (hPorts : Keeps portRoom portsIn) (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

include hPorts

private theorem drop_for_portsLimitEq_fc {s s' : router.Router Ports Routes Slots R} {place : queue.Place} {end_ : table.End} {next' : Option queue.Place}
    (h : router.Router.drop_for portRoom routeRoom slotRoom rule dev s place end_ = ok (next', s')) :
    PortsLimitEq (portsIn s.table.ports) (portsIn s'.table.ports) := by
  unfold router.Router.drop_for at h; obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t0, hlim0, hdp⟩ : ∃ t0, PortsLimitEq (portsIn s.table.ports) (portsIn t0.ports) ∧
      router.Router.drop_packet portRoom routeRoom slotRoom rule dev { s with table := t0 } place = ok (next', s') := by
    cases hmade : sl.held.is_made with
    | true => simp only [hmade, ↓reduceIte, bind_ok] at h1; exact ⟨s.table, portsLimitEq_refl _, h1⟩
    | false => simp only [hmade, Bool.false_eq_true, ↓reduceIte] at h1; obtain ⟨t0, hcnt, hdp⟩ := Library.bind_ok_inv h1; exact ⟨t0, table_count_portsLimitEq hPorts routeRoom s.table _ _ hcnt, hdp⟩
  unfold router.Router.drop_packet at hdp; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv hdp; obtain ⟨t1, hgoes, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4; obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj h5; exact portsLimitEq_trans hlim0 (table_one_goes_portsLimitEq hPorts routeRoom t0 _ hgoes)

private theorem empty_portsLimitEq {s after : router.Router Ports Routes Slots R} {port : Usize}
    (h : router.Router.empty portRoom routeRoom slotRoom rule dev s port = ok after) :
    PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hloop : ∀ (k : Nat) (next : Option queue.Place) (s0 : router.Router Ports Routes Slots R) (steps : Usize),
      Usize.max - steps.val = k → router.Router.empty_loop portRoom routeRoom slotRoom rule dev next s0 port steps = ok after →
      PortsLimitEq (portsIn s0.table.ports) (portsIn after.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next s0 steps hk hrun; subst hk; rw [router.Router.empty_loop.eq_def] at hrun
      cases next with
      | none => rw [Library.ok_inj hrun]; exact portsLimitEq_refl _
      | some _ =>
        dsimp only at hrun; obtain ⟨n, _, h1⟩ := Library.bind_ok_inv hrun
        by_cases hlt : steps < n
        · rw [ite_eq_left hlt] at h1; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨b, _, h3⟩ := Library.bind_ok_inv h2
          obtain ⟨⟨s1, next1⟩, hpair, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4
          obtain ⟨steps1, hs1, hs1v⟩ := Loop.loopIndex_next steps n hlt; rw [hs1, bind_ok] at h4
          have hlim1 : PortsLimitEq (portsIn s0.table.ports) (portsIn s1.table.ports) := by
            cases b with
            | true => simp only [↓reduceIte] at hpair; obtain ⟨⟨_, _⟩, hd, hok⟩ := Library.bind_ok_inv hpair; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact drop_for_portsLimitEq_fc portRoom routeRoom slotRoom hPorts rule dev hd
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at hpair; obtain ⟨b1, _, hp1⟩ := Library.bind_ok_inv hpair; cases b1 with | true => simp only [↓reduceIte] at hp1; obtain ⟨⟨_, _⟩, hd, hok⟩ := Library.bind_ok_inv hp1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact drop_for_portsLimitEq_fc portRoom routeRoom slotRoom hPorts rule dev hd | false => simp only [Bool.false_eq_true, ↓reduceIte] at hp1; obtain ⟨_, _, hok⟩ := Library.bind_ok_inv hp1; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hok; exact portsLimitEq_refl _
          exact portsLimitEq_trans hlim1 (ih (Usize.max - steps1.val) (by scalar_tac) next1 s1 steps1 rfl h4)
        · rw [ite_eq_right hlt] at h1; rw [Library.ok_inj h1]; exact portsLimitEq_refl _
  unfold router.Router.empty at h; obtain ⟨first, _, h1⟩ := Library.bind_ok_inv h; exact hloop _ first s 0#usize rfl h1

private theorem set_rule_portsLimitEq {s after : router.Router Ports Routes Slots R} {program : R}
    (h : router.Router.set_rule portRoom routeRoom slotRoom rule dev s program = ok after) :
    PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hloop : ∀ (k : Nat) (next : Option queue.Place) (s0 : router.Router Ports Routes Slots R) (steps : Usize),
      Usize.max - steps.val = k → router.Router.set_rule_loop portRoom routeRoom slotRoom rule dev next s0 steps = ok after →
      PortsLimitEq (portsIn s0.table.ports) (portsIn after.table.ports) := by
    intro k; induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro next s0 steps hk hrun; subst hk; rw [router.Router.set_rule_loop.eq_def] at hrun
      cases next with
      | none => rw [Library.ok_inj hrun]; exact portsLimitEq_refl _
      | some _ =>
        dsimp only at hrun; obtain ⟨n, _, h1⟩ := Library.bind_ok_inv hrun
        by_cases hlt : steps < n
        · rw [ite_eq_left hlt] at h1; obtain ⟨⟨next1, s1⟩, hd, h2⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at h2
          obtain ⟨steps1, hs1, hs1v⟩ := Loop.loopIndex_next steps n hlt; rw [hs1, bind_ok] at h2
          exact portsLimitEq_trans (drop_for_portsLimitEq_fc portRoom routeRoom slotRoom hPorts rule dev hd) (ih (Usize.max - steps1.val) (by scalar_tac) next1 s1 steps1 rfl h2)
        · rw [ite_eq_right hlt] at h1; rw [Library.ok_inj h1]; exact portsLimitEq_refl _
  unfold router.Router.set_rule at h; obtain ⟨first, _, h1⟩ := Library.bind_ok_inv h; exact hloop _ first { s with rule := program } 0#usize rfl h1

end DropLimitEq

/-! ## 3. Shared helpers for `PollStateRel` preservation -/

private theorem writtenRel_transfer {MTU : Usize} {slots0 slots1 : List (memory.Slot MTU)} {ah0 ah1 : Usize}
    (h0 : ah0.val < slots0.length) (h1 : ah1.val < slots1.length) {lent0 lent1 : Bool} {w : Option (Octets × Instant)}
    (hlent : lent1 = lent0) (hslot : SlotMetaEq (slots0[ah0.val]'h0) (slots1[ah1.val]'h1)) (hw : WrittenRel slots0 ah0 h0 lent0 w) :
    WrittenRel slots1 ah1 h1 lent1 w := by
  cases w with
  | none => exact hlent.trans hw
  | some pair => rcases pair with ⟨pkt, ts⟩; obtain ⟨hl, ho, ht, hs, hlen, hoct⟩ := hw; exact ⟨hlent.trans hl, hslot.origin.trans ho, hslot.time.trans ht, hslot.is_silent.trans hs, hslot.len ▸ hlen, by unfold slotOctets at hoct ⊢; rw [hslot.octets, hslot.len]; exact hoct⟩

private theorem poll_of_dropFrame {Ports Routes Slots R D : Type} {MTU : Usize}
    {portsIn : Ports → List (interface.Port (Recorded D))} {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    {s after : router.Router Ports Routes Slots R} {v0 : View R} {waiting' free' : List Nat} {silents : Nat → Prop} {held' : List Kept}
    (hf : RouterDropFrame portsIn slotsIn s after) (hlimEq : PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports))
    (hports : CorePortsRel PollOwnRel (portsIn s.table.ports) v0.ports) (hlinks : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn s.table.ports) v0)
    (hroutes : RouterProofs.Routes.RoutesIndexed v0.routes (routesIn s.table.routes) s.table.index) (hnow : s.table.now = v0.now)
    (hexp : ∀ r ∈ v0.routes, ∀ e : Instant, r.2.expires_at = some e → inForce v0.now r = true → s.table.expiry.val ≤ e.micros.val)
    (hrule : s.rule = v0.rule) (hid : s.table.identification.val = v0.numbered % 65536)
    (hlim : IpLayerQueue.LimitInv s.table.limit (Messages.pastTimes .Host v0.told))
    (hah0 : s.queue.at_hand.val < (slotsIn s.queue.slots).length) (hwr : WrittenRel (slotsIn s.queue.slots) s.queue.at_hand hah0 s.is_lent v0.written)
    (hqrel' : QueueViewRel slotsIn after.queue after.read_by_net waiting' free' silents held') (hsub : held'.Sublist v0.held)
    (hnodup : (v0.lookups.map Lookup.hop).Nodup) (hnn : 0 ≤ v0.now.micros.val) (hv4u : PollPortsV4Unicast v0)
    (hpl : PollPortLimits (portsIn s.table.ports) s.table.limit v0.now v0.told) (hready : PollWaitingReady { v0 with held := held' })
    (hbase : PollSlotsBaseReady { v0 with held := held' }) :
    PollStateRel portsIn routesIn slotsIn LinkInv after { v0 with held := held' } :=
  ⟨⟨corePortsRel_of_onlyMeta hports hf.ports_meta, by rw [hf.routes, hf.index]; exact hroutes, hf.now.trans hnow,
    by rw [hf.expiry]; exact hexp, hf.rule.trans hrule, by rw [hf.identification]; exact hid,
    hf.limit.symm ▸ hlim, hqrel'.valid.at_hand_lt, ⟨waiting', free', silents, hqrel'⟩,
    writtenRel_transfer hah0 hqrel'.valid.at_hand_lt hf.is_lent (hf.at_hand_slot hqrel'.valid.at_hand_lt hah0) hwr⟩,
   Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) (Link.portsLinkRel_of_frame hc hlinks (fun p => Link.portViewEq_with_held_sublist p v0 hsub)) hf.ports_meta,
   hnodup, hnn, hv4u, hf.limit.symm ▸ pollPortLimits_of_limitEq hpl hlimEq le_rfl, hready, hbase⟩

private theorem pastTimes_host_filter_not_port (p : Usize) (told : List (rules.Origin × Nat)) :
    Messages.pastTimes .Host (told.filter (!isPort p ·.1)) = Messages.pastTimes .Host told := by
  induction told with
  | nil => rfl
  | cons x xs ih => rcases x with ⟨orig, t⟩; cases orig with | Host => exact congrArg (t :: ·) ih | Port q => cases hq : (!isPort p (.Port q)) <;> simp only [List.filter_cons, hq, Bool.false_eq_true, ↓reduceIte] <;> exact ih

private theorem pastTimes_port_filter (p j : Usize) (told : List (rules.Origin × Nat)) :
    Messages.pastTimes (.Port j) (told.filter (!isPort p ·.1)) = if j = p then [] else Messages.pastTimes (.Port j) told := by
  induction told with
  | nil => split <;> rfl
  | cons x xs ih =>
    rcases x with ⟨orig, t⟩; cases orig with
    | Host => simp only [List.filter_cons, isPort, Bool.not_false, ↓reduceIte, Messages.pastTimes, List.filterMap_cons, Messages.originEq, Bool.false_eq_true]; exact ih
    | Port q =>
      by_cases hqp : q = p
      · subst hqp; have hf : (!isPort q (.Port q)) = false := by simp [isPort]
        simp only [List.filter_cons, hf, Bool.false_eq_true, ↓reduceIte]; rw [ih]; split
        · rfl
        · rename_i hne; have hne' : Messages.originEq (.Port q) (.Port j) = false := by cases h : Messages.originEq (.Port q) (.Port j) with | false => rfl | true => exact absurd (rules.Origin.Port.inj ((Messages.originEq_iff _ _).mp h)).symm hne
          simp only [Messages.pastTimes, List.filterMap_cons, hne', Bool.false_eq_true, ↓reduceIte]
      · have ht : (!isPort p (.Port q)) = true := by simp [isPort, hqp]
        simp only [List.filter_cons, ht, ↓reduceIte]
        by_cases hqj : q = j
        · subst hqj; rw [ite_eq_right hqp]; simp only [Messages.pastTimes, List.filterMap_cons, Messages.originEq_self, ↓reduceIte]; exact congrArg (t :: ·) (ih.trans (ite_eq_right hqp))
        · have hne' : Messages.originEq (.Port q) (.Port j) = false := by cases h : Messages.originEq (.Port q) (.Port j) with | false => rfl | true => exact absurd (rules.Origin.Port.inj ((Messages.originEq_iff _ _).mp h)) hqj
          simp only [Messages.pastTimes, List.filterMap_cons, hne', Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem portMade_rel {D R : Type} {driver : fictionet_stack.device.Device D} {LinkInv : RouterLinkInv}
    (hcfg : PortConfigContract driver LinkInv) {new : NewPort D} {oport : Option (interface.Port (Recorded D))} {steps : Nat}
    (hmade : PortMade driver new oport steps) :
    ∀ port, oport = some port →
      (match port.used, new.map (·.2) with | none, none => True | some used, some set => PollOwnRel used.own set.addrs | _, _ => False) ∧
      (∀ used, port.used = some used → Ways.LimitBound used.limit [] ∧ used.limit.last = 0#u64) ∧
      (∀ set, new.map (·.2) = some set → ∀ c ∈ set.addrs, (octetsOf c.address).length = 4 → Ways.IsUnicastOctets (octetsOf c.address)) ∧
      ∀ {p : Nat} {v : View R} {used : interface.Used (Recorded D)} {set : PortSet},
        v.ports[p]? = some (new.map (·.2)) → Link.PortFresh p v → port.used = some used → v.At p set → LinkInv p set v used.link := by
  cases hmade with
  | unused => intro port h; obtain rfl := Option.some.inj h; exact ⟨trivial, (fun _ hu => by cases hu), (fun _ hs => by cases hs), (fun _ _ hu _ => by cases hu)⟩
  | @used device set0 addrs result _ hfacts hsame hnew =>
    intro port h; cases result with
    | Err _ => cases h
    | Ok pt =>
      obtain rfl := Option.some.inj h
      have hrun : interface.Port.new (recording driver) (.new device) set0.hardware set0.random addrs = ok (.Ok pt) :=
        (Counted.interface.Port.new.erase (recording driver) (.new device) set0.hardware set0.random addrs (.Ok pt)).mpr ⟨steps, hnew⟩
      obtain ⟨u0, hu0, hown0⟩ := hcfg.toConfigLinkSpec.port_new hfacts hsame hrun
      obtain ⟨hlim0, huni0⟩ := port_new_limit_unicast hrun hu0
      refine ⟨(by simp only [Option.map_some, hu0]; exact hown0),
        (fun u hu => by obtain rfl := Option.some.inj (hu.symm.trans hu0); exact hlim0),
        (fun s hs => by obtain rfl := Option.some.inj hs; rw [← hsame]; exact huni0), fun hvp hfresh hu hat => ?_⟩
      obtain rfl := Option.some.inj (Option.some.inj (hat.symm.trans hvp))
      exact hcfg.port_new_link hfacts hsame hat hfresh hrun hu

private theorem portsLinkRel_at {D R : Type} {LinkInv : RouterLinkInv}
    (hLinkClock : ∀ {p : Nat} {set : PortSet} {v : View R} {l : Effect.Places.PLink} (now : Instant), LinkInv p set v l → LinkInv p set (v.at now) l)
    {ps : List (interface.Port D)} {v : View R} (now : Instant) (h : Link.PortsLinkRel LinkInv (fun u => u.link) ps v) :
    Link.PortsLinkRel LinkInv (fun u => u.link) ps (v.at now) := fun p u set hu hat => hLinkClock now (h p u set hu ((view_at_At v now p set).mp hat))
private theorem portFresh_without_set {R : Type} (v : View R) (p : Usize) (s : Option PortSet) :
    Link.PortFresh p.val ((v.without p).set p s) :=
  ⟨fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2, fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2,
   fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2, fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2,
   fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2,
   fun _ hx => of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2,
   fun _ hx => of_decide_eq_true (List.mem_filter.mp (List.mem_filter.mp hx).1).2,
   fun a ha => by
    have hown_empty : (v.without p).own p.val = [] := by
      unfold View.own View.without; dsimp only
      by_cases hlt : p.val < v.ports.length
      · rw [List.getElem?_set_self hlt]
      · rw [List.getElem?_eq_none (by rw [List.length_set]; omega)]
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨by simpa only [View.set, View.own] using ha, by rw [hown_empty]; simp⟩, rfl⟩)⟩
private theorem walkCursor_suf_nil {MTU : Usize} {slots : List (memory.Slot MTU)} {pre : List Nat} {next : Option queue.Place}
    (hw : WalkCursor slots pre [] next) : next = none := by cases hw; rfl

/-! ## 4. Initialization (`MadeSo`) -/

private theorem router_new_ports_limit {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D)) (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {routesIn : Routes → List RouteBy} (hRoutes : Keeps routeRoom routesIn) (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (ports : Ports) (routes : Routes) (program : R) (slots : Slots) {made : router.Router Ports Routes Slots R}
    (h : router.Router.new portRoom routeRoom slotRoom rule dev ports routes program slots = ok (.Ok made)) :
    made.table.ports = ports ∧ made.table.limit.last = 0#u64 := by
  unfold router.Router.new at h; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨cf, _, h4⟩ := Library.bind_ok_inv h3
  cases cf with
  | Break res => cases res with | Ok v => cases v | Err _ => simp only [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from, bind_tc_ok] at h4; cases Library.ok_inj h4
  | Continue _ =>
    obtain ⟨sSlots, _, h5⟩ := Library.bind_ok_inv h4; dsimp only at h5
    by_cases hlt : Slice.len sSlots < 2#usize
    · rw [ite_eq_left hlt] at h5; cases Library.ok_inj h5
    · rw [ite_eq_right hlt] at h5; obtain ⟨bfit, _, h6⟩ := Library.bind_ok_inv h5
      cases bfit with
      | false => simp only [Bool.false_eq_true, ↓reduceIte] at h6; cases Library.ok_inj h6
      | true =>
        simp only [↓reduceIte] at h6; obtain ⟨inst0, _, h7⟩ := Library.bind_ok_inv h6; obtain ⟨lim0, hlim0, h8⟩ := Library.bind_ok_inv h7
        obtain ⟨t1, ht1, h9⟩ := Library.bind_ok_inv h8; obtain ⟨t', ht', h10⟩ := Library.bind_ok_inv h9; obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain rfl := core.result.Result.Ok.inj (Library.ok_inj h11)
        obtain ⟨t1', ht1', hp1, _, _, _, _, hlim1', _, _⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes { ports, routes, index := order.RouteIndex.EMPTY, now := inst0, expiry := core.num.I64.MAX, has_net := false, waiting := 0#usize, limit := lim0, identification := 0#u16 }
        obtain rfl := Library.ok_inj (ht1.symm.trans ht1')
        obtain ⟨_, hfe0, _, _⟩ := Ways.find_expiry_exact portRoom hRoutes t1
        rw [Library.ok_inj (ht'.symm.trans hfe0)]; dsimp only; rw [hp1, hlim1']; unfold fictionet_layer_ip.icmp.Limit.new at hlim0; obtain rfl := Library.ok_inj hlim0; exact ⟨rfl, rfl⟩

private theorem portsMade_init_aux {D R : Type} {driver : fictionet_stack.device.Device D} {LinkInv : RouterLinkInv}
    (hcfg : PortConfigContract driver LinkInv) {v : View R} (hfresh : ∀ j, Link.PortFresh j v)
    {nps : List (NewPort D)} {ops : Option (List (interface.Port (Recorded D)))} {steps : Nat} (hmade : PortsMade driver nps ops steps) :
    ∀ (offset : Nat) (ps : List (interface.Port (Recorded D))), ops = some ps →
      (∀ j, j < nps.length → v.ports[offset + j]? = (nps[j]?).map (·.map (·.2))) →
      (∀ (j : Nat) (used : interface.Used (Recorded D)) (set : PortSet), (ps[j]?).bind (fun pt => pt.used) = some used → v.At (offset + j) set → LinkInv (offset + j) set v used.link) ∧
      (∀ (j : Nat) (used : interface.Used (Recorded D)), (ps[j]?).bind (fun pt => pt.used) = some used → Ways.LimitBound used.limit [] ∧ used.limit.last = 0#u64) ∧
      (∀ (j : Nat) (set : PortSet), (nps[j]?).map (·.map (·.2)) = some (some set) → ∀ c ∈ set.addrs, (octetsOf c.address).length = 4 → Ways.IsUnicastOctets (octetsOf c.address)) := by
  induction hmade with
  | none => intro _ ps h _; obtain rfl := Option.some.inj h; exact ⟨(fun _ _ _ hu => by simp at hu), (fun _ _ hu => by simp at hu), (fun _ _ hs => by simp at hs)⟩
  | @next np rest port ports' _ _ one _ ih =>
    intro offset ps h hv
    cases port with
    | none => cases h
    | some p0 =>
      cases ports' with
      | none => cases h
      | some ps' =>
        simp only [Option.bind_some, Option.map_some] at h; obtain rfl := Option.some.inj h
        have hone := portMade_rel (R := R) hcfg one p0 rfl
        obtain ⟨ihL, ihLim, ihU⟩ := ih (offset + 1) ps' rfl (fun k hk => by
          simpa only [List.getElem?_cons_succ, Nat.add_assoc, Nat.add_comm 1 k] using hv (k + 1) (by simp only [List.length_cons]; omega))
        refine ⟨fun j used set hu hat => ?_, fun j used hu => ?_, fun j set hs => ?_⟩
        · cases j with
          | zero => simp only [List.getElem?_cons_zero, Option.bind_some] at hu; exact hone.2.2.2 (by simpa only [List.getElem?_cons_zero, Option.map_some] using hv 0 (by simp)) (hfresh (offset + 0)) hu hat
          | succ j' => simp only [List.getElem?_cons_succ] at hu; simpa only [Nat.add_assoc, Nat.add_comm 1 j'] using ihL j' used set hu (by simpa only [Nat.add_assoc, Nat.add_comm 1 j'] using hat)
        · cases j with | zero => simp only [List.getElem?_cons_zero, Option.bind_some] at hu; exact hone.2.1 used hu | succ j' => simp only [List.getElem?_cons_succ] at hu; exact ihLim j' used hu
        · cases j with | zero => simp only [List.getElem?_cons_zero, Option.map_some] at hs; exact hone.2.2.1 set (Option.some.inj hs) | succ j' => simp only [List.getElem?_cons_succ] at hs; exact ihU j' set hs

private theorem new_init_pollStateRel {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D) (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    {portsIn : Ports → List (interface.Port (Recorded D))} {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
    (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn) {LinkInv : RouterLinkInv} (hcfg : PortConfigContract driver LinkInv)
    (rule : rules.Rule R) {ports : List (NewPort D)} {routes : List RouteBy} {program : R} {slots : Slots}
    {omade : Option (router.Router Ports Routes Slots R)} {steps : Nat}
    (hmade : MadeSo driver portRoom routeRoom slotRoom portsIn routesIn slots rule ports routes program omade steps) :
    ∀ made, omade = some made → PollStateRel portsIn routesIn slotsIn LinkInv made (View.start ports routes program) := by
  cases hmade with
  | noPort _ => intro _ h; cases h
  | @new held listed put result _ asked more hports hsame hset hcalled =>
    intro made h; cases result with
    | Err _ => cases h
    | Ok r =>
      obtain rfl := Option.some.inj h
      have hrun : router.Router.new portRoom routeRoom slotRoom rule (recording driver) held listed program slots = ok (.Ok r) :=
        RouterProofs.Top.new_of_built hset hcalled
      have hcore := new_init driver portRoom routeRoom slotRoom hRoutes hSlots hcfg.toConfigLinkSpec rule hports hsame hrun
      obtain ⟨hports_eq, hlim_last⟩ := router_new_ports_limit portRoom routeRoom slotRoom hRoutes rule (recording driver) held listed program slots hrun
      have hfresh : ∀ j, Link.PortFresh j (View.start ports routes program) := fun j => by
        refine ⟨by simp [View.start], by simp [View.start], by simp [View.start], by simp [View.start],
          by simp [View.start], by simp [View.start], by simp [View.start], fun a ha => ?_⟩
        unfold View.own View.start at ha; dsimp only at ha
        rw [List.getElem?_map] at ha
        cases hg : ports[j]? with
        | none => rw [hg] at ha; cases ha
        | some opt =>
          rw [hg] at ha
          cases opt with
          | none => cases ha
          | some pair =>
            simp only [Option.map_some] at ha
            obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
            have hjlt : j < ports.length := (List.getElem?_eq_some_iff.mp hg).1
            unfold View.start; dsimp only
            apply List.mem_flatMap.mpr
            refine ⟨(some pair, j), ?_, ?_⟩
            · have hz : ports.zipIdx[j]? = some (some pair, j) := by
                rw [List.getElem?_zipIdx, hg]; simp
              exact List.mem_of_getElem? hz
            · exact List.mem_map.mpr ⟨c, hc, rfl⟩
      obtain ⟨hL, hLim, hU⟩ := portsMade_init_aux hcfg hfresh hports 0 (portsIn held) rfl (fun j _ => by simp only [Nat.zero_add, View.start, List.getElem?_map])
      refine ⟨hcore, fun p used set hu hat => ?_, by rw [view_start_lookups]; exact List.nodup_nil,
        (by show (0 : Int) ≤ (0#i64).val; decide), ?_, ?_, (fun _ h => by cases h), (fun _ h => by cases h)⟩
      · rw [hports_eq] at hu; simpa only [Nat.zero_add] using hL p used set hu (by simpa only [Nat.zero_add] using hat)
      · intro p addr n ⟨set, hat, c, hc, ha, _⟩ hlen4; rw [← ha] at hlen4 ⊢
        exact hU p set (by simpa only [View.At, View.start, List.getElem?_map] using hat) c hc hlen4
      · refine ⟨by rw [hlim_last]; exact Nat.zero_le _, fun p used hu => ?_⟩
        rw [hports_eq] at hu; obtain ⟨hb, hl⟩ := hLim p.val used hu; exact ⟨hb, by rw [hl]; exact Nat.zero_le _⟩

/-! ## 5. Per-call `PollStateRel` preservation across all `DoesSo` constructors -/

private structure CallCtx {Ports Routes Slots R D : Type} {MTU : Usize}
    (driver : fictionet_stack.device.Device D) (portRoom : room.Room Ports (interface.Port (Recorded D)))
    (routeRoom : room.Room Routes RouteBy) (slotRoom : room.Room Slots (memory.Slot MTU))
    (portsIn : Ports → List (interface.Port (Recorded D))) (routesIn : Routes → List RouteBy)
    (slotsIn : Slots → List (memory.Slot MTU)) (rule : rules.Rule R) (LinkInv : RouterLinkInv)
    (opts : RouterLinkOpts) (hmodes : PollModeBridge LinkInv opts) : Prop where
  hPorts : Keeps portRoom portsIn
  hRoutes : Keeps routeRoom routesIn
  hSlots : Keeps slotRoom slotsIn
  hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts
  hLinkClock : ∀ {p : Nat} {set : PortSet} {v : View R} {l : Effect.Places.PLink} (now : Instant), LinkInv p set v l → LinkInv p set (v.at now) l
  hcfg : PortConfigContract driver LinkInv
  hph : PassAndHostContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts hmodes

section CallSteps

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {driver : fictionet_stack.device.Device D} {portRoom : room.Room Ports (interface.Port (Recorded D))}
  {routeRoom : room.Room Routes RouteBy} {slotRoom : room.Room Slots (memory.Slot MTU)}
  {portsIn : Ports → List (interface.Port (Recorded D))} {routesIn : Routes → List RouteBy}
  {slotsIn : Slots → List (memory.Slot MTU)} {rule : rules.Rule R} {LinkInv : RouterLinkInv}
  {opts : RouterLinkOpts} {hmodes : PollModeBridge LinkInv opts}

private theorem free_read_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hrun : router.Router.free_read portRoom routeRoom slotRoom rule (recording driver) s = ok after) :
    after.read_by_net = none ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v := by
  obtain ⟨hrb, hcore⟩ := free_read_preserves portRoom routeRoom slotRoom ctx.hSlots PollOwnRel rule (recording driver) hrel.core hrun
  have htbl : after.table = s.table := by
    cases h : s.read_by_net with
    | none => obtain ⟨_, hfr, _, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule (recording driver) s (fun _ ha => by rw [h] at ha; cases ha); rw [Library.ok_inj (hrun.symm.trans hfr)]
    | some r =>
      obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel; obtain ⟨q', hgb, _⟩ := queueViewRel_free_read ctx.hSlots s.queue r (h ▸ hqrel)
      obtain ⟨_, hfr, _, _⟩ := Effect.Router.free_read_ok portRoom routeRoom slotRoom rule (recording driver) s (fun _ ha => by rw [h] at ha; cases Option.some.inj ha; exact ⟨q', hgb⟩)
      rw [Library.ok_inj (hrun.symm.trans hfr)]
  exact ⟨hrb, ⟨hcore, by rw [htbl]; exact hrel.links, hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, by rw [htbl]; exact hrel.port_limits, hrel.waiting_ready, hrel.slots_base_ready⟩⟩

private theorem advance_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} (now : Instant) (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hrun : router.Router.advance portRoom routeRoom slotRoom rule (recording driver) s now = ok after) :
    after.read_by_net = s.read_by_net ∧ ∃ held', let v' := { v.at now with held := held' }
      held'.Sublist v.held ∧ Moves rule (v.at now) [] v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  obtain ⟨b, t, hadv, hfalse, htrue⟩ := Effect.Router.advance_post portRoom routeRoom slotRoom rule (recording driver) s now hrun
  obtain ⟨hb_eq, rfl⟩ := Library.ok_pair_inj (hadv.symm.trans (Ways.advance_matches_at portRoom routeRoom s.table v now hrel.core.now_eq))
  have hlinks_at := portsLinkRel_at ctx.hLinkClock now hrel.links
  have hnodup_at : ((v.at now).lookups.map Lookup.hop).Nodup := by rw [view_at_lookups]; exact hrel.lookups_nodup
  have hnum_at : (v.at now).numbered = v.numbered := by unfold View.at; split <;> rfl
  have hwr_at : (v.at now).written = v.written := by unfold View.at; split <;> rfl
  have hnow_ge := view_at_now_ge_left v now; have hnn_at : 0 ≤ (v.at now).now.micros.val := le_trans hrel.now_nonneg hnow_ge
  have hms_le : msOf v.now ≤ msOf (v.at now).now := by have hnn := hrel.now_nonneg; unfold msOf; omega
  have hv4u_at := pollPortsV4Unicast_of_ports_eq (view_at_ports v now).symm hrel.ports_v4_unicast
  have hpl_at : PollPortLimits (portsIn s.table.ports) s.table.limit (v.at now).now (v.at now).told := by rw [view_at_told]; exact pollPortLimits_of_limitEq hrel.port_limits (portsLimitEq_refl _) hms_le
  cases b with
  | false =>
    obtain rfl := hfalse rfl
    have hle_exp : (v.at now).now.micros.val ≤ s.table.expiry.val := by
      have hnd : ¬ (s.table.expiry < (v.at now).now.micros) := fun hlt => by rw [decide_eq_true hlt] at hb_eq; cases hb_eq
      scalar_tac
    have hinf_eq := Ways.inForce_preserved_before_expiry hnow_ge hle_exp hrel.core.expiry_le
    have hvEq : { v.at now with held := v.held } = v.at now := by unfold View.at; split <;> rfl
    exact ⟨rfl, v.held, List.Sublist.refl _, (by rw [hvEq]; exact Moves.none _),
      ⟨⟨by rw [view_at_ports]; exact hrel.core.ports_rel, by rw [view_at_routes]; exact hrel.core.routes_eq, rfl,
        (fun r hr e he hinf => by rw [view_at_routes] at hr; rw [hinf_eq r hr] at hinf; exact hrel.core.expiry_le r hr e he hinf),
        by rw [view_at_rule]; exact hrel.core.rule_eq, by rw [hnum_at]; exact hrel.core.id_eq, by rw [view_at_told]; exact hrel.core.host_limit, hrel.core.at_hand_lt, hrel.core.queue_rel, by rw [hwr_at]; exact hrel.core.written_rel⟩,
       by rw [hvEq]; exact hlinks_at, hnodup_at, hnn_at, hv4u_at, hpl_at,
       pollWaitingReady_congr (view_at_ports v now).symm (view_at_routes v now).symm (fun r hr => (hinf_eq r hr).symm) rfl hrel.waiting_ready,
       pollSlotsBaseReady_congr (view_at_ports v now).symm (view_at_routes v now).symm (fun r hr => (hinf_eq r hr).symm) rfl hrel.slots_base_ready⟩⟩
  | true =>
    obtain ⟨_, hfe, hdrop⟩ := htrue rfl
    obtain ⟨first, hfe0, hmin, _⟩ := Ways.find_expiry_exact portRoom ctx.hRoutes { s.table with now := (v.at now).now }
    obtain rfl := Library.ok_inj (hfe.symm.trans hfe0); obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
    obtain ⟨hf, hlimEq, _, _, held', hr', hsub, hready'⟩ :=
      drop_changed_ready_lim portRoom routeRoom slotRoom ctx.hPorts rule driver ctx.hRoutes ctx.hSlots
        (s := { s with table := { s.table with now := (v.at now).now, expiry := first } }) (v := v.at now)
        (by rw [view_at_ports]; exact hrel.core.ports_rel) (by rw [view_at_routes]; exact hrel.core.routes_eq) rfl (by rw [view_at_held]; exact hqrel)
        (fun k hk stop found gone asked hst => by rw [view_at_held] at hk; exact (hrel.waiting_ready k hk stop found .Host gone asked hst).1 rfl) hdrop
    exact ⟨hf.read_by_net, held', by rw [view_at_held] at hsub; exact hsub, moves_drop_sublist rule (v.at now) hsub,
      poll_of_dropFrame ctx.hc hf hlimEq (by rw [view_at_ports]; exact hrel.core.ports_rel) hlinks_at (by rw [view_at_routes]; exact hrel.core.routes_eq) rfl
        (fun r hr e he hinf => by rw [view_at_routes] at hr; exact hmin r ((hrel.core.routes_eq.mem_iff r).mpr hr) e he hinf)
        (by rw [view_at_rule]; exact hrel.core.rule_eq) (by rw [hnum_at]; exact hrel.core.id_eq) (by rw [view_at_told]; exact hrel.core.host_limit)
        hrel.core.at_hand_lt (by rw [hwr_at]; exact hrel.core.written_rel) hr' hsub hnodup_at hnn_at hv4u_at hpl_at hready'
        (pollSlotsBaseReady_of_sublist_way (v1 := v) (v2 := { v.at now with held := held' }) (view_at_ports v now).symm (by rw [view_at_held] at hsub; exact hsub)
          (fun k hk stop found hop gone asked hst => (hready' k hk stop found hop gone asked hst).2) hrel.slots_base_ready)⟩

private theorem deviceMut_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s : router.Router Ports Routes Slots R} {v : View R} {p : Usize} {device : D} {steps : Nat}
    {lent : Option (Recorded D)} {back : Option (Recorded D) → router.Router Ports Routes Slots R}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · s p) (lent, back) steps) :
    Allows rule v (.deviceMut p device) (.of lent.isSome steps) v ∧ PollStateRel portsIn routesIn slotsIn LinkInv (back (lent.map ({ · with device }))) v := by
  obtain ⟨hallows, hcore'⟩ := deviceMut_preserves driver portRoom routeRoom slotRoom PollOwnRel rule ctx.hPorts hrel.core hcalled
  have hdev : router.Router.device_mut portRoom routeRoom slotRoom rule (recording driver) s p = ok (lent, back) :=
    (Counted.router.Router.device_mut.erase portRoom routeRoom slotRoom rule (recording driver) s p (lent, back)).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ := Table.port_mut_frame ctx.hPorts routeRoom s.table p (fun ps => interface_at_mut_frame ps p)
  obtain ⟨rback, hdm, hrback⟩ := Effect.Router.device_mut_ok portRoom routeRoom slotRoom rule (recording driver) s p hpm
  obtain ⟨hlentEq, hbackEq⟩ := Library.ok_pair_inj (hdev.symm.trans hdm)
  refine ⟨hallows, ?_⟩; rw [hbackEq, hlentEq] at hcore' ⊢
  cases o with
  | none =>
    obtain ⟨_, hlen, hne, heq⟩ := hback none; simp only [Option.map_none] at hcore' ⊢
    have hrb := hrback (Recorded.new device); simp only [Option.map_none] at hrb; rw [hrb] at hcore' ⊢
    exact ⟨hcore', Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links (Table.portsOnlyMeta_of_write ho hlen hne heq (Or.inl rfl)),
      hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast,
      pollPortLimits_of_limitEq hrel.port_limits (portsLimitEq_of_write ho hne heq (fun _ _ h => by cases h)) le_rfl, hrel.waiting_ready, hrel.slots_base_ready⟩
  | some used =>
    obtain ⟨_, _, hne, heq⟩ := hback (some { used with device := { used.device with device } }); simp only [Option.map_some] at hcore' ⊢
    have hrb := hrback { used.device with device }; simp only [Option.map_some] at hrb; rw [hrb] at hcore' ⊢
    refine ⟨hcore', fun j u' set hu' hat => ?_, hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast,
      pollPortLimits_of_limitEq hrel.port_limits (portsLimitEq_of_write ho hne heq (fun u u' hu hu' => by obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; rfl)) le_rfl, hrel.waiting_ready, hrel.slots_base_ready⟩
    by_cases hj : j = p.val
    · subst hj; rw [heq] at hu'
      cases hcur : (portsIn s.table.ports)[p.val]? with
      | none => rw [hcur] at ho; cases ho
      | some pt =>
        rw [hcur, Option.bind_some] at ho; rw [hcur, Option.map_some, Option.bind_some] at hu'
        cases hpu : pt.used with
        | none => rw [hpu] at ho; cases ho
        | some u0 =>
          rw [hpu] at ho hu'; simp only [Option.getD_some] at hu'; obtain rfl := Option.some.inj ho; obtain rfl := Option.some.inj hu'
          exact hrel.links p.val used set (by rw [hcur, Option.bind_some, hpu]) hat
    · rw [hne j hj] at hu'; exact hrel.links j u' set hu' hat

private theorem setRoutes_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} {listed : Routes} {steps : Nat} {result : Answer Unit}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule · s listed) (result, after) steps) :
    ∃ v', Allows rule v (.setRoutes (routesIn listed) : Call D R) (.of (wasTaken result) steps) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  have hrun : router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed = ok (result, after) :=
    (Counted.router.Router.set_routes.erase portRoom routeRoom slotRoom rule (recording driver) s listed (result, after)).mpr ⟨steps, hcalled (recording driver)⟩
  rcases Effect.Router.set_routes_post portRoom routeRoom slotRoom rule (recording driver) s listed hrun with ⟨_, rfl, rfl⟩ | ⟨rfl, t0, t, hprep, hfe, hdrop⟩
  · exact ⟨v, allows_untaken rule v (.setRoutes (routesIn listed) : Call D R) (.of false steps) rfl (fun _ => rfl) rfl, hrel⟩
  · obtain ⟨t0', ht0', hp0, hnow0, _, _, _, hlim0, hid0, hidx0⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom ctx.hRoutes { s.table with routes := listed }
    obtain rfl := Library.ok_inj (hprep.symm.trans ht0')
    obtain ⟨first, hfe0, hmin, _⟩ := Ways.find_expiry_exact portRoom ctx.hRoutes t0
    obtain rfl := Library.ok_inj (hfe.symm.trans hfe0); let v0 : View R := { v with routes := routesIn listed }
    obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
    obtain ⟨hf, hlimEq, _, _, held', hr', hsub, hready'⟩ :=
      drop_changed_ready_lim portRoom routeRoom slotRoom ctx.hPorts rule driver ctx.hRoutes ctx.hSlots
        (s := { s with table := { t0 with expiry := first } }) (v := v0) (by dsimp only; rw [hp0]; exact hrel.core.ports_rel) hidx0 (hnow0.trans hrel.core.now_eq) hqrel
        (fun k hk stop found gone asked hst => (hrel.waiting_ready k hk stop found .Host gone asked hst).1 rfl) hdrop
    exact ⟨{ v0 with held := held' }, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (moves_drop_sublist rule v0 hsub) trivial,
      poll_of_dropFrame ctx.hc hf hlimEq (by dsimp only; rw [hp0]; exact hrel.core.ports_rel) (by dsimp only; rw [hp0]; exact Link.portsLinkRel_of_frame ctx.hc hrel.links (fun p => Link.portViewEq_with_routes p v (routesIn listed)))
        hidx0 (hnow0.trans hrel.core.now_eq) (fun r hr e he hinf => hmin r ((hidx0.mem_iff r).mpr hr) e he (by simpa only [hnow0, hrel.core.now_eq] using hinf)) hrel.core.rule_eq (by dsimp only; rw [hid0]; exact hrel.core.id_eq) (by dsimp only; rw [hlim0]; exact hrel.core.host_limit)
        hrel.core.at_hand_lt hrel.core.written_rel hr' hsub hrel.lookups_nodup hrel.now_nonneg hrel.ports_v4_unicast (by dsimp only; rw [hp0, hlim0]; exact hrel.port_limits) hready'
        (pollSlotsBaseReady_of_sublist_way (v1 := v) (v2 := { v0 with held := held' }) rfl hsub
          (fun k hk stop found hop gone asked hst => (hready' k hk stop found hop gone asked hst).2) hrel.slots_base_ready)⟩

private theorem setRule_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} {program : R} {steps : Nat} (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · s program) after steps) :
    let v' : View R := { v with rule := program, held := [] }
    Allows rule v (.setRule program : Call D R) (.of true steps) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  have hrun : router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program = ok after :=
    (Counted.router.Router.set_rule.erase portRoom routeRoom slotRoom rule (recording driver) s program after).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
  obtain ⟨hf, _, hr'⟩ := set_rule_rel portRoom routeRoom slotRoom ctx.hPorts ctx.hSlots rule (recording driver) s after program v hqrel hrun
  exact ⟨allows_trivial_no_send rule v (.setRule program : Call D R) (.of true steps) rfl (fun _ => rfl) rfl (fun _ h => by cases h),
    poll_of_dropFrame (v0 := { v with rule := program }) ctx.hc hf
      (set_rule_portsLimitEq portRoom routeRoom slotRoom ctx.hPorts rule (recording driver) hrun) hrel.core.ports_rel
      (Link.portsLinkRel_of_frame ctx.hc hrel.links (fun p => Link.portViewEq_with_rule p v program))
      hrel.core.routes_eq hrel.core.now_eq hrel.core.expiry_le rfl hrel.core.id_eq hrel.core.host_limit
      hrel.core.at_hand_lt hrel.core.written_rel hr' (List.nil_sublist _) hrel.lookups_nodup hrel.now_nonneg hrel.ports_v4_unicast hrel.port_limits (fun _ h => by cases h) (fun _ h => by cases h)⟩

private theorem setPort_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} {p : Usize} {new : NewPort D} {port : interface.Port (Recorded D)}
    {steps more : Nat} {result : Answer Unit} (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) (hmade : PortMade driver new (some port) steps)
    (hcalled : Alone (Counted.router.Router.set_port portRoom routeRoom slotRoom rule · s p port) (result, after) more) :
    ∃ v', Allows rule v (.setPort p new) (.of (wasTaken result) (steps + more)) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  have hrun : router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port = ok (result, after) :=
    (Counted.router.Router.set_port.erase portRoom routeRoom slotRoom rule (recording driver) s p port (result, after)).mpr ⟨more, hcalled (recording driver)⟩
  rcases Effect.Router.set_port_post portRoom routeRoom slotRoom rule (recording driver) s p port ctx.hPorts hrun with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hplt, _, self1, ports', hempty, hlen', hat', hne', hdrop⟩
  · exact ⟨v, allows_untaken rule v (.setPort p new) (.of false (steps + more)) rfl (fun _ => rfl) rfl, hrel⟩
  · exact ⟨v, allows_untaken rule v (.setPort p new) (.of false (steps + more)) rfl (fun _ => rfl) rfl, hrel⟩
  · obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
    obtain ⟨hf1, _, _, hqrel1⟩ := empty_rel portRoom routeRoom slotRoom ctx.hPorts ctx.hSlots rule (recording driver) s self1 p v hqrel hempty
    have hpl1 := pollPortLimits_of_limitEq hrel.port_limits (empty_portsLimitEq portRoom routeRoom slotRoom ctx.hPorts rule (recording driver) hempty) le_rfl
    let v0 : View R := (v.without p).set p (new.map (·.2))
    have hports1 := corePortsRel_of_onlyMeta hrel.core.ports_rel hf1.ports_meta
    have hlinks1 := Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hf1.ports_meta
    have hm := portMade_rel (R := R) ctx.hcfg hmade port rfl
    have hv0p : v0.ports[p.val]? = some (new.map (·.2)) := by simp only [v0, View.set, View.without]; exact List.getElem?_set_self (by rw [List.length_set]; exact hrel.core.ports_rel.1 ▸ hplt)
    have hports0 : CorePortsRel PollOwnRel (portsIn ports') v0.ports := by
      refine ⟨by rw [hlen', hports1.1]; simp only [v0, view_set_ports_length, view_without_ports_length], fun j => ?_⟩
      by_cases hj : j = p.val
      · subst hj; rw [hat', hv0p]; dsimp only; rcases port with ⟨u⟩; cases u <;> cases new <;> exact hm.1
      · rw [hne' j hj, show v0.ports[j]? = v.ports[j]? by simp only [v0, View.set, View.without]; rw [List.getElem?_set_ne (Ne.symm hj), List.getElem?_set_ne (Ne.symm hj)]]; exact hports1.2 j
    have hlinks0 : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn ports') v0 := fun j used set hu hat => by
      by_cases hj : j = p.val
      · subst hj; rw [hat', Option.bind_some] at hu; exact hm.2.2.2 hv0p (portFresh_without_set v p (new.map (·.2))) hu hat
      · rw [hne' j hj] at hu; have heq := Link.portViewEq_trans (Link.portViewEq_without_ne v (Ne.symm hj)) (Link.portViewEq_set_ne (v.without p) (new.map (·.2)) (Ne.symm hj))
        exact ctx.hc.frame (hlinks1 j used set hu (by unfold View.At at hat ⊢; rw [heq.port_eq]; exact hat)) heq
    have hv4u0 : PollPortsV4Unicast v0 := fun j addr n ⟨set, hat, c, hc, ha, _⟩ hlen4 => by
      rw [← ha] at hlen4 ⊢
      by_cases hj : j = p.val
      · subst hj; exact hm.2.2.1 set (Option.some.inj (hv0p.symm.trans hat)) c hc hlen4
      · exact hrel.ports_v4_unicast j (octetsOf c.address) c.length.val ⟨set, by unfold View.At at hat ⊢; simp only [v0, View.set, View.without, List.getElem?_set_ne (Ne.symm hj)] at hat; exact hat, c, hc, rfl, rfl⟩ hlen4
    have hpl0 : PollPortLimits (portsIn ports') self1.table.limit v0.now v0.told := by
      refine ⟨by rw [hf1.limit]; exact hpl1.1, fun j used hu => ?_⟩
      dsimp only [v0, View.set, View.without]; rw [pastTimes_port_filter p j v.told]
      by_cases hj : j = p
      · subst hj; rw [ite_eq_left rfl]; rw [hat', Option.bind_some] at hu; obtain ⟨hb, hl⟩ := hm.2.1 used hu; exact ⟨hb, by rw [hl]; exact Nat.zero_le _⟩
      · rw [ite_eq_right hj]; rw [hne' j.val (fun hv => hj (UScalar.eq_of_val_eq hv))] at hu; exact hpl1.2 j used hu
    obtain ⟨hf2, hlimEq2, _, _, held2, hqrel2, hsub2, hready2⟩ :=
      drop_changed_ready_lim portRoom routeRoom slotRoom ctx.hPorts rule driver ctx.hRoutes ctx.hSlots
        (s := { self1 with table := { self1.table with ports := ports' } }) (v := v0) hports0 (by rw [hf1.routes, hf1.index]; exact hrel.core.routes_eq)
        (hf1.now.trans hrel.core.now_eq) hqrel1 (fun k hk stop found gone asked hst => (hrel.waiting_ready k (List.mem_filter.mp hk).1 stop found .Host gone asked hst).1 rfl) hdrop
    exact ⟨{ v0 with held := held2 }, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (moves_drop_sublist rule v0 hsub2) trivial,
      poll_of_dropFrame ctx.hc hf2 hlimEq2 hports0 hlinks0 (by rw [hf1.routes, hf1.index]; exact hrel.core.routes_eq) (hf1.now.trans hrel.core.now_eq)
        (by rw [hf1.expiry]; exact hrel.core.expiry_le) (hf1.rule.trans hrel.core.rule_eq) (by rw [hf1.identification]; exact hrel.core.id_eq)
        (by dsimp only [v0, View.set, View.without]; rw [hf1.limit, pastTimes_host_filter_not_port p v.told]; exact hrel.core.host_limit)
        hqrel1.valid.at_hand_lt (writtenRel_transfer hrel.core.at_hand_lt hqrel1.valid.at_hand_lt hf1.is_lent (hf1.at_hand_slot hqrel1.valid.at_hand_lt hrel.core.at_hand_lt) hrel.core.written_rel)
        hqrel2 hsub2 (by show (v0.lookups.map Lookup.hop).Nodup; rw [view_set_lookups, view_without_lookups]; exact hrel.lookups_nodup.sublist (List.Sublist.map _ List.filter_sublist))
        hrel.now_nonneg hv4u0 hpl0 hready2
        (fun k hk stop found hop gone asked hst =>
          let ⟨hk_v, hnot_of⟩ := List.mem_filter.mp (hsub2.subset hk)
          let hb := hrel.slots_base_ready k hk_v stop found hop gone asked hst
          ⟨hb.whole, (hready2 k hk stop found hop gone asked hst).2, hb.options_framed, hb.hop_family, hb.sent_fit, hb.sent_pos,
           fun port' ip set' dm hhop hat' hmtu => by
             have hne_p : port' ≠ p := fun hqp => by subst hqp; simp [Kept.isOf, hst, hhop] at hnot_of
             have hne_v : port'.val ≠ p.val := fun hv => hne_p (UScalar.eq_of_val_eq hv)
             exact hb.may_cut_mtu port' ip set' dm hhop (by unfold View.At at hat' ⊢; dsimp only at hat'; simp only [v0, View.set, View.without, List.getElem?_set_ne (Ne.symm hne_v)] at hat'; exact hat') hmtu,
           fun port' ip hhop => by
             have hne_p : port' ≠ p := fun hqp => by subst hqp; simp [Kept.isOf, hst, hhop] at hnot_of
             have hne_v : port'.val ≠ p.val := fun hv => hne_p (UScalar.eq_of_val_eq hv)
             obtain ⟨set', hat'⟩ := hb.hop_port_active port' ip hhop
             exact ⟨set', by unfold View.At at hat' ⊢; dsimp only; simp only [v0, View.set, View.without, List.getElem?_set_ne (Ne.symm hne_v)]; exact hat'⟩⟩)⟩

private theorem setIpAddrs_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} {p : Usize} {addrs : Slice IpCidr} {steps : Nat} {result : Answer Unit}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hcalled : Alone (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule · s p addrs) (result, after) steps) :
    ∃ v', Allows rule v (.setIpAddrs p addrs.val : Call D R) (.of (wasTaken result) steps) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  have hrun : router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs = ok (result, after) :=
    (Counted.router.Router.set_ip_addrs.erase portRoom routeRoom slotRoom rule (recording driver) s p addrs (result, after)).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨now, o, _, hnow, hpm, hnone, hsome⟩ := Effect.Router.set_ip_addrs_post portRoom routeRoom slotRoom rule (recording driver) s p addrs hrun
  obtain ⟨_, all_back, _, at_back, _, _, _, ho0, hpm0, hback0⟩ := Table.port_mut_frame ctx.hPorts routeRoom s.table p (fun ps => interface_at_mut_frame ps p)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
  have hkeep : ∀ {ps'} (_ : Table.PortsOnlyMeta (portsIn s.table.ports) (portsIn ps')) (_ : PortsLimitEq (portsIn s.table.ports) (portsIn ps')),
      PollStateRel portsIn routesIn slotsIn LinkInv { s with table := { s.table with ports := ps' } } v := fun hmeta hlimEq =>
    ⟨⟨corePortsRel_of_onlyMeta hrel.core.ports_rel hmeta, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le, hrel.core.rule_eq,
      hrel.core.id_eq, hrel.core.host_limit, hrel.core.at_hand_lt, hrel.core.queue_rel, hrel.core.written_rel⟩,
     Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) hrel.links hmeta, hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast,
     pollPortLimits_of_limitEq hrel.port_limits hlimEq le_rfl, hrel.waiting_ready, hrel.slots_base_ready⟩
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := hnone rfl; obtain ⟨_, hlen, hne, heq⟩ := hback0 none
    exact ⟨v, allows_untaken rule v (.setIpAddrs p addrs.val : Call D R) (.of false steps) rfl (fun _ => rfl) rfl,
      hkeep (Table.portsOnlyMeta_of_write ho0 hlen hne heq (Or.inl rfl)) (portsLimitEq_of_write ho0 hne heq (fun _ _ h => by cases h))⟩
  | some used =>
    obtain ⟨b, used1, hset, hfalse, htrue⟩ := hsome used rfl; obtain ⟨hsetF, hsetT⟩ := ctx.hcfg.used_set_ip_addrs hset
    cases b with
    | false =>
      obtain ⟨rfl, rfl⟩ := hfalse rfl; obtain ⟨_, hlen, hne, heq⟩ := hback0 (some used1)
      exact ⟨v, allows_untaken rule v (.setIpAddrs p addrs.val : Call D R) (.of false steps) rfl (fun _ => rfl) rfl,
        hkeep (Table.portsOnlyMeta_of_write ho0 hlen hne heq (Or.inr ⟨used, used1, rfl, rfl, by rw [hsetF rfl]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩⟩))
          (portsLimitEq_of_write ho0 hne heq (fun u u' hu hu' => by obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; rw [hsetF rfl]))⟩
    | true =>
      obtain ⟨rfl, hdrop⟩ := htrue rfl; have hown1 := hsetT rfl; obtain ⟨_, hlen, hne, heq⟩ := hback0 (some used1)
      obtain ⟨hlim_u, huni_a⟩ := used_set_ip_addrs_limit_unicast hset
      let v0 : View R := v.set p ((v.ports[p.val]?).join.map ({ · with addrs := addrs.val }))
      have hslot_p : ∃ pt oldSet, (portsIn s.table.ports)[p.val]? = some pt ∧ pt.used = some used ∧ v.ports[p.val]? = some (some oldSet) ∧ p.val < v.ports.length := by
        cases hp : (portsIn s.table.ports)[p.val]? with
        | none => rw [hp] at ho0; cases ho0
        | some pt =>
          rw [hp, Option.bind_some] at ho0; have hrp := hrel.core.ports_rel.2 p.val; rw [hp] at hrp
          cases hv : v.ports[p.val]? with
          | none => rw [hv] at hrp; exact False.elim hrp
          | some vp =>
            rw [hv] at hrp; dsimp only at hrp
            cases hu : pt.used with
            | none => rw [hu] at ho0; cases ho0
            | some u0 =>
              rw [hu] at ho0 hrp; obtain rfl := Option.some.inj ho0
              cases vp with | none => exact False.elim hrp | some oldSet => exact ⟨pt, oldSet, rfl, hu, rfl, (List.getElem?_eq_some_iff.mp hv).1⟩
      obtain ⟨pt, oldSet, hp, hu, hv, hpv⟩ := hslot_p
      have hv0p : v0.ports[p.val]? = some (some { oldSet with addrs := addrs.val }) := by simp only [v0, View.set, hv, Option.join_some, Option.map_some]; exact List.getElem?_set_self hpv
      have hports0 : CorePortsRel PollOwnRel (portsIn (all_back (at_back (some used1)))) v0.ports := by
        refine ⟨by rw [hlen, hrel.core.ports_rel.1]; exact (view_set_ports_length v p _).symm, fun j => ?_⟩
        by_cases hj : j = p.val
        · subst hj; rw [heq, hp, hv0p]; simp only [Option.map_some, hu, Option.getD_some]; exact hown1
        · rw [hne j hj, show v0.ports[j]? = v.ports[j]? by simp only [v0, View.set]; exact List.getElem?_set_ne (Ne.symm hj)]; exact hrel.core.ports_rel.2 j
      have hlinks0 : Link.PortsLinkRel LinkInv (fun u => u.link) (portsIn (all_back (at_back (some used1)))) v0 := fun j u' set' hu' hat' => by
        by_cases hj : j = p.val
        · subst hj; rw [heq, hp, Option.map_some, Option.bind_some, hu] at hu'; simp only [Option.getD_some] at hu'
          obtain rfl := Option.some.inj hu'; obtain rfl := Option.some.inj (Option.some.inj (hat'.symm.trans hv0p))
          rw [show v0 = v.set p (some { oldSet with addrs := addrs.val }) by simp only [v0, hv, Option.join_some, Option.map_some]]
          have hown_old : PollOwnRel used.own oldSet.addrs := by
            have hrp := hrel.core.ports_rel.2 p.val; rw [hp, hv] at hrp; simpa only [hu] using hrp
          exact ctx.hcfg.used_set_ip_addrs_link hown_old (hnu4 p.val used (by rw [hp, Option.bind_some, hu])) (hrel.links p.val used oldSet (by rw [hp, Option.bind_some, hu]) hv) (now_ms_eq_view_ms portRoom routeRoom hrel.core.now_eq hnow) hset
        · rw [hne j hj] at hu'; have heq' := Link.portViewEq_set_ne v ((v.ports[p.val]?).join.map ({ · with addrs := addrs.val })) (Ne.symm hj)
          exact ctx.hc.frame (hrel.links j u' set' hu' (by unfold View.At at hat' ⊢; rw [heq'.port_eq]; exact hat')) heq'
      have hv4u0 : PollPortsV4Unicast v0 := fun j addr n ⟨set', hat', c, hc, ha, _⟩ hlen4 => by
        rw [← ha] at hlen4 ⊢
        by_cases hj : j = p.val
        · subst hj; obtain rfl := Option.some.inj (Option.some.inj (hat'.symm.trans hv0p)); exact huni_a c hc hlen4
        · exact hrel.ports_v4_unicast j (octetsOf c.address) c.length.val ⟨set', by unfold View.At at hat' ⊢; simp only [v0, View.set, List.getElem?_set_ne (Ne.symm hj)] at hat'; exact hat', c, hc, rfl, rfl⟩ hlen4
      have hpl0 : PollPortLimits (portsIn (all_back (at_back (some used1)))) s.table.limit v0.now v0.told :=
        pollPortLimits_of_limitEq hrel.port_limits (portsLimitEq_of_write ho0 hne heq (fun u u' hu hu' => by obtain rfl := Option.some.inj hu; obtain rfl := Option.some.inj hu'; exact hlim_u)) le_rfl
      obtain ⟨_, _, _, hqrel⟩ := hrel.core.queue_rel
      obtain ⟨hf, hlimEq2, _, _, held', hqrel', hsub, hready'⟩ :=
        drop_changed_ready_lim portRoom routeRoom slotRoom ctx.hPorts rule driver ctx.hRoutes ctx.hSlots
          (s := { s with table := { s.table with ports := all_back (at_back (some used1)) } }) (v := v0) hports0 hrel.core.routes_eq hrel.core.now_eq hqrel
          (fun k hk stop found gone asked hst => (hrel.waiting_ready k hk stop found .Host gone asked hst).1 rfl) hdrop
      exact ⟨{ v0 with held := held' }, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (moves_drop_sublist rule v0 hsub) trivial,
        poll_of_dropFrame ctx.hc hf hlimEq2 hports0 hlinks0 hrel.core.routes_eq hrel.core.now_eq hrel.core.expiry_le hrel.core.rule_eq hrel.core.id_eq hrel.core.host_limit
          hrel.core.at_hand_lt hrel.core.written_rel hqrel' hsub (by show (v0.lookups.map Lookup.hop).Nodup; rw [view_set_lookups]; exact hrel.lookups_nodup)
          hrel.now_nonneg hv4u0 hpl0 hready'
          (fun k hk stop found hop gone asked hst =>
            let hb := hrel.slots_base_ready k (hsub.subset hk) stop found hop gone asked hst
            ⟨hb.whole, (hready' k hk stop found hop gone asked hst).2, hb.options_framed, hb.hop_family, hb.sent_fit, hb.sent_pos,
             fun port' ip set' dm hhop hat' hm => by
               by_cases hj : port'.val = p.val
               · unfold View.At at hat'; dsimp only at hat'; rw [hj] at hat'
                 obtain rfl := Option.some.inj (Option.some.inj (hat'.symm.trans hv0p))
                 exact hb.may_cut_mtu port' ip oldSet dm hhop (by unfold View.At; rw [hj]; exact hv) hm
               · exact hb.may_cut_mtu port' ip set' dm hhop (by unfold View.At at hat' ⊢; dsimp only at hat'; simp only [v0, View.set, List.getElem?_set_ne (Ne.symm hj)] at hat'; exact hat') hm,
             fun port' ip hhop => by
               by_cases hj : port'.val = p.val
               · exact ⟨{ oldSet with addrs := addrs.val }, by unfold View.At; dsimp only; rw [hj]; exact hv0p⟩
               · obtain ⟨set', hat'⟩ := hb.hop_port_active port' ip hhop
                 exact ⟨set', by unfold View.At at hat' ⊢; dsimp only; simp only [v0, View.set, List.getElem?_set_ne (Ne.symm hj)]; exact hat'⟩⟩)⟩

private theorem transmit_noRoom_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s : router.Router Ports Routes Slots R} {v : View R} {now : Instant} {packet : Slice U8} {steps : Nat}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R} (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule · s now packet.len) (none, back) steps) :
    ∃ v', Allows rule v (.transmit now packet.val : Call D R) (.of true steps) v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv (back none) v' := by
  have hrun : router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule (recording driver) s now packet.len = ok (none, back) :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule (recording driver) s now packet.len (none, back)).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨s1, hadv, hnone, _⟩ := Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s now packet.len hrun
  obtain ⟨_, held', hsub, _, hrel1⟩ := advance_pollStateRel ctx now hrel hadv; let v0 := { v.at now with written := none }
  refine ⟨{ v0 with held := held' }, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (moves_drop_sublist rule v0 (by show held'.Sublist (v.at now).held; rw [view_at_held]; exact hsub)) trivial, ?_⟩
  rw [hnone rfl none]
  exact ⟨⟨hrel1.core.ports_rel, hrel1.core.routes_eq, hrel1.core.now_eq, hrel1.core.expiry_le, hrel1.core.rule_eq, hrel1.core.id_eq, hrel1.core.host_limit, hrel1.core.at_hand_lt, hrel1.core.queue_rel, rfl⟩,
    Link.portsLinkRel_of_frame ctx.hc hrel1.links (fun p => Link.portViewEq_with_written p _ none), hrel1.lookups_nodup, hrel1.now_nonneg, hrel1.ports_v4_unicast, hrel1.port_limits,
    pollWaitingReady_congr (v1 := { v.at now with held := held' }) (v2 := { v0 with held := held' }) rfl rfl (fun _ _ => rfl) rfl hrel1.waiting_ready,
    pollSlotsBaseReady_congr (v1 := { v.at now with held := held' }) (v2 := { v0 with held := held' }) rfl rfl (fun _ _ => rfl) rfl hrel1.slots_base_ready⟩

private theorem transmit_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s : router.Router Ports Routes Slots R} {v : View R} {now : Instant} {packet lent : Slice U8} {steps : Nat}
    {back : Option (Slice U8) → router.Router Ports Routes Slots R} (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule · s now packet.len) (some lent, back) steps) :
    ∃ v', Allows rule v (.transmit now packet.val : Call D R) { Seen.of true steps with room := true } v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv (back (some packet)) v' := by
  have hrun : router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule (recording driver) s now packet.len = ok (some lent, back) :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit.erase portRoom routeRoom slotRoom rule (recording driver) s now packet.len (some lent, back)).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨s1, hadv, _, hsome⟩ := Effect.Router.transmit_post portRoom routeRoom slotRoom rule (recording driver) s now packet.len hrun
  obtain ⟨_, held', hsub, _, hrel1⟩ := advance_pollStateRel ctx now hrel hadv; obtain ⟨waiting1, free1, silents1, hqrel1⟩ := hrel1.core.queue_rel
  obtain ⟨hle, slot, qback, slot1, rback, hqmut, hbeg, hroom, hback⟩ := hsome lent rfl
  obtain ⟨_, hqmut0, hqback0⟩ := queueViewRel_at_hand_mut ctx.hSlots s1.queue s1.read_by_net hqrel1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hqmut.symm.trans hqmut0)
  have hbegEq : slot1 = { slot with origin := .Host, time := s1.table.now, is_silent := false } := Library.ok_inj (hbeg.symm.trans (Effect.Memory.slot_begin_ok slot .Host s1.table.now))
  subst hbegEq; obtain ⟨_, rback0, hroom0, _, hrback0⟩ := Effect.Memory.slot_room_ok _ packet.len hle; obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hroom.symm.trans hroom0)
  obtain ⟨hoctEq, hlenEq, horigEq, htimeEq, hsilEq, _, _⟩ := hrback0 packet (Slice.len_val packet).symm; obtain ⟨hslots', hqrel'⟩ := hqback0 (rback packet)
  let v0 := { v.at now with written := some (packet.val, (v.at now).now) }
  refine ⟨{ v0 with held := held' }, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl (moves_drop_sublist rule v0 (by show held'.Sublist (v.at now).held; rw [view_at_held]; exact hsub)) trivial, ?_⟩
  rw [hback (some packet)]
  have hah_eq : (qback (rback packet)).at_hand = s1.queue.at_hand := by
    obtain ⟨_, hqmut1, hqback1⟩ := Queue.at_hand_mut_spec ctx.hSlots s1.queue hqrel1.valid.at_hand_lt; obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hqmut0.symm.trans hqmut1); exact (hqback1 (rback packet)).2.2.2.2
  have hget : (slotsIn (qback (rback packet)).slots)[(qback (rback packet)).at_hand.val]'hqrel'.valid.at_hand_lt = rback packet := by
    simp only [hslots', hah_eq, List.getElem_set_self (by simpa [List.length_set] using hqrel1.valid.at_hand_lt)]
  refine ⟨⟨hrel1.core.ports_rel, hrel1.core.routes_eq, hrel1.core.now_eq, hrel1.core.expiry_le, hrel1.core.rule_eq, hrel1.core.id_eq, hrel1.core.host_limit, hqrel'.valid.at_hand_lt, ⟨waiting1, free1, silents1, hqrel'⟩, rfl, ?_⟩,
    Link.portsLinkRel_of_frame ctx.hc hrel1.links (fun p => Link.portViewEq_with_written p _ _), hrel1.lookups_nodup, hrel1.now_nonneg, hrel1.ports_v4_unicast, hrel1.port_limits,
    pollWaitingReady_congr (v1 := { v.at now with held := held' }) (v2 := { v0 with held := held' }) rfl rfl (fun _ _ => rfl) rfl hrel1.waiting_ready,
    pollSlotsBaseReady_congr (v1 := { v.at now with held := held' }) (v2 := { v0 with held := held' }) rfl rfl (fun _ _ => rfl) rfl hrel1.slots_base_ready⟩
  dsimp only [Option.getD]; rw [hget]
  exact ⟨horigEq, htimeEq.trans hrel1.core.now_eq, hsilEq, by rw [hlenEq]; exact hle, by unfold slotOctets; rw [hlenEq]; exact hoctEq⟩

private theorem receive_pollStateRel (ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes)
    {s after : router.Router Ports Routes Slots R} {v : View R} {now : Instant} {steps : Nat} {packet : Option (Slice U8)}
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v)
    (hcalled : Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule · s now) (packet, after) steps) :
    ∃ v', Allows rule v (.receive now : Call D R) { Seen.of true steps with handed := packet.map (·.val) } v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' := by
  have hrun : router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule (recording driver) s now = ok (packet, after) :=
    (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive.erase portRoom routeRoom slotRoom rule (recording driver) s now (packet, after)).mpr ⟨steps, hcalled (recording driver)⟩
  obtain ⟨s1, s2, o, hfree, hadv, hfirst, hnone, hsome⟩ := Effect.Router.receive_post portRoom routeRoom slotRoom rule (recording driver) s now hrun
  have hrel0 : PollStateRel portsIn routesIn slotsIn LinkInv { s with table := { s.table with has_net := true } } v :=
    ⟨⟨hrel.core.ports_rel, hrel.core.routes_eq, hrel.core.now_eq, hrel.core.expiry_le, hrel.core.rule_eq, hrel.core.id_eq, hrel.core.host_limit, hrel.core.at_hand_lt, hrel.core.queue_rel, hrel.core.written_rel⟩,
     hrel.links, hrel.lookups_nodup, hrel.now_nonneg, hrel.ports_v4_unicast, hrel.port_limits, hrel.waiting_ready, hrel.slots_base_ready⟩
  obtain ⟨hs1_rb, hs1_rel⟩ := free_read_pollStateRel ctx hrel0 hfree; obtain ⟨hs2_rb', held2, _, hmv2, hrel2⟩ := advance_pollStateRel ctx now hs1_rel hadv
  have hs2_rb : s2.read_by_net = none := hs2_rb'.trans hs1_rb; let v2 : View R := { v.at now with held := held2 }
  cases o with
  | none => obtain ⟨rfl, rfl⟩ := hnone rfl; exact ⟨v2, allows_of_moves_no_send rule rfl (fun _ => rfl) rfl hmv2 trivial, hrel2⟩
  | some place =>
    obtain ⟨sl, t, q, _, sl1, octs, hsl, hgoes, hrem, hsl1, hocts, rfl, rfl⟩ := hsome place rfl; obtain ⟨waiting2, free2, silents2, hqrel2_raw⟩ := hrel2.core.queue_rel
    let ValidPlace : queue.Place → Prop := fun p => ∃ pre suf, waiting2 = pre ++ p.at.val :: suf ∧ WalkCursor (slotsIn s2.queue.slots) pre (p.at.val :: suf) (some p)
    obtain ⟨nQ, hlenQ, _⟩ := Queue.len_spec ctx.hSlots s2.queue
    have hwalk : Effect.Host.QueueWalkOk slotRoom s2.queue ValidPlace nQ :=
      { len := hlenQ
        slot := fun p ⟨pre, suf, hwEq, _⟩ => ⟨_, Queue.slot_spec ctx.hSlots s2.queue p.at (Queue.chain_lt hqrel2_raw.valid.wait_chain p.at.val (by rw [hwEq]; simp))⟩
        after := fun p ⟨pre, suf, hwEq, hwc⟩ => by
          obtain ⟨nxt, haft, hwc'⟩ := walkCursor_after ctx.hSlots s2.queue s2.read_by_net (hwEq ▸ hqrel2_raw.valid) hwc
          refine ⟨nxt, haft, fun p' hp' => ?_⟩; subst hp'
          cases suf with | nil => cases walkCursor_suf_nil hwc' | cons _ suf' => obtain ⟨rfl, _⟩ := walkCursor_placeIn hwc'; exact ⟨pre ++ [p.at.val], suf', (by rw [hwEq]; simp [List.append_assoc]), hwc'⟩ }
    have hfirstP : ∃ first, queue.Queue.impl.first slotRoom s2.queue = ok first ∧ ∀ p, first = some p → ValidPlace p := by
      obtain ⟨first, hf, hwc⟩ := walkCursor_first ctx.hSlots s2.queue s2.read_by_net hqrel2_raw.valid; refine ⟨first, hf, fun p hp => ?_⟩; subst hp
      cases hw' : waiting2 with | nil => rw [hw'] at hwc; cases walkCursor_suf_nil hwc | cons _ suf => rw [hw'] at hwc; obtain ⟨rfl, _⟩ := walkCursor_placeIn hwc; exact ⟨[], suf, hw', hwc⟩
    obtain ⟨⟨pre, suf, hwEq, hwc⟩, sl0, hsl0, hhop0⟩ := Effect.Host.first_for_host_post portRoom routeRoom slotRoom rule (recording driver) s2 ValidPlace nQ hwalk hfirstP hfirst
    obtain rfl := Library.ok_inj (hsl.symm.trans hsl0)
    have hqrel2 : QueueViewRel slotsIn s2.queue none (pre ++ place.at.val :: suf) free2 silents2 v2.held := by simpa only [hwEq, hs2_rb] using hqrel2_raw
    obtain ⟨_, q0, hrem0, hlen0, hah0, hmeta0, hsplit, hqrel3⟩ := queueViewRel_remove_to_read ctx.hSlots s2.queue hqrel2 hwc; obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hrem.symm.trans hrem0)
    have hat2 : place.at.val < (slotsIn s2.queue.slots).length := Queue.chain_lt hqrel2.valid.wait_chain place.at.val (by simp); have hat3 : place.at.val < (slotsIn q.slots).length := hlen0.symm ▸ hat2
    have hsl_eq : sl = (slotsIn s2.queue.slots)[place.at.val]'hat2 := Library.ok_inj (hsl.symm.trans (Queue.slot_spec ctx.hSlots s2.queue place.at hat2))
    have hsl1_eq : sl1 = (slotsIn q.slots)[place.at.val]'hat3 := Library.ok_inj (hsl1.symm.trans (Queue.slot_spec ctx.hSlots q place.at hat3))
    have hsame_at := hmeta0 place.at.val hat3 hat2
    obtain ⟨octs0, hocts0, hoctsv, _⟩ := Effect.Memory.slot_octets_ok sl1 (by rw [hsl1_eq, hsame_at.len]; exact hqrel2.len_le place.at.val (by simp) hat2); obtain rfl := Library.ok_inj (hocts.symm.trans hocts0)
    let k := slotAtKept (slotsIn s2.queue.slots) silents2 place.at.val
    have hk_eq : k = slotKept sl (silents2 place.at.val) := by simp only [k, slotAtKept_of_lt hat2, hsl_eq]
    have hk_oct : octs.val = k.octets := by rw [hoctsv, hk_eq, hsl1_eq, hsl_eq]; simp only [slotKept, slotOctets, hsame_at.octets, hsame_at.len]
    have hk_stage : k.stage = .waits (Packets.addrOctets sl.held.stop) sl.held.found .Host sl.held.sent.val sl.held.is_asked := by rw [hk_eq]; simp only [slotKept, hhop0]
    obtain ⟨hgone0_imp, hway⟩ := hrel2.waiting_ready k (by rw [hsplit]; simp [k]) (Packets.addrOctets sl.held.stop) sl.held.found .Host sl.held.sent.val sl.held.is_asked hk_stage
    let held3 := heldOfChain (slotsIn s2.queue.slots) silents2 pre ++ heldOfChain (slotsIn s2.queue.slots) silents2 suf
    obtain ⟨t0, hgoes0, hpm, hrt, hnow, hexp, _, hlim, hid⟩ := Table.one_goes_frame ctx.hPorts routeRoom s2.table sl.origin (fun ps p => let ⟨n, hn, _⟩ := Effect.Interface.waiting_ok ps p; ⟨n, hn⟩) (fun ps p => interface_at_mut_frame ps p)
    obtain rfl := Library.ok_inj (hgoes.symm.trans hgoes0); have hsub3 : held3.Sublist v2.held := by rw [hsplit]; exact List.Sublist.append_left (List.sublist_cons_self _ _) _
    exact ⟨{ v2 with held := held3 }, allows_of_moves (sent := [.handed k.octets]) rule rfl (fun _ => rfl) (by change [octs.val] = [k.octets]; rw [hk_oct])
        (moves_trans rule hmv2 (by simpa only [List.append_nil] using moves_of_packet rule hsplit (Step.hands (hgone0_imp rfl ▸ hk_stage) hway))) trivial,
      ⟨⟨corePortsRel_of_onlyMeta hrel2.core.ports_rel hpm, by rw [hrt, Effect.Router.table_one_goes_index hgoes]; exact hrel2.core.routes_eq, hnow.trans hrel2.core.now_eq, by rw [hexp]; exact hrel2.core.expiry_le, hrel2.core.rule_eq,
        by rw [hid]; exact hrel2.core.id_eq, hlim.symm ▸ hrel2.core.host_limit, hqrel3.valid.at_hand_lt, ⟨pre ++ suf, free2, silents2, hqrel3⟩,
        writtenRel_transfer hrel2.core.at_hand_lt hqrel3.valid.at_hand_lt rfl (by have hm := hmeta0 s2.queue.at_hand.val (by rw [← hah0]; exact hqrel3.valid.at_hand_lt) hrel2.core.at_hand_lt; simpa only [hah0] using hm) hrel2.core.written_rel⟩,
       Link.portsLinkRel_of_onlyMeta (fun _ _ h => h) (Link.portsLinkRel_of_frame ctx.hc hrel2.links (fun p => Link.portViewEq_with_held_sublist p v2 hsub3)) hpm,
       hrel2.lookups_nodup, hrel2.now_nonneg, hrel2.ports_v4_unicast,
       hlim.symm ▸ pollPortLimits_of_limitEq hrel2.port_limits (table_one_goes_portsLimitEq ctx.hPorts routeRoom s2.table sl.origin hgoes) le_rfl,
       fun kp hkp stop found hop gone asked hst => let ⟨hg, hw⟩ := hrel2.waiting_ready kp (hsub3.subset hkp) stop found hop gone asked hst
         ⟨hg, pollWay_congr (v1 := v2) (v2 := { v2 with held := held3 }) rfl rfl (fun _ _ => rfl) hw⟩,
       pollSlotsBaseReady_of_sublist_way (v1 := v2) (v2 := { v2 with held := held3 }) rfl hsub3
         (fun kp hkp stop found hop gone asked hst => pollWay_congr (v1 := v2) (v2 := { v2 with held := held3 }) rfl rfl (fun _ _ => rfl) (hrel2.waiting_ready kp (hsub3.subset hkp) stop found hop gone asked hst).2)
         hrel2.slots_base_ready⟩⟩

end CallSteps

/-! ## 6. Single-call dispatcher and top-level containment theorems -/

section TopTheorems

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  {portRoom : room.Room Ports (interface.Port (Recorded D))} {routeRoom : room.Room Routes RouteBy} {slotRoom : room.Room Slots (memory.Slot MTU)}
  {portsIn : Ports → List (interface.Port (Recorded D))} {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}

theorem doesSo_pollStateRel (driver : fictionet_stack.device.Device D) (rule : rules.Rule R)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    (hmodes : PollModeBridge LinkInv opts)
    (hlink : ∀ {R' : Type} {p : Nat} {set : PortSet} {v : View R'} {l : Effect.Places.PLink}, LinkInv p set v l → Link.PlacesLinkStateRel p set v l ∧ l.now.val ≤ v.ms)
    (hLinkClock : ∀ {p : Nat} {set : PortSet} {v : View R} {l : Effect.Places.PLink} (now : Instant), LinkInv p set v l → LinkInv p set (v.at now) l)
    (hcfg : PortConfigContract driver LinkInv)
    (hph : PassAndHostContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts hmodes)
    (s : router.Router Ports Routes Slots R) (v : View R) (call : Call D R) (seen : Seen) (after : router.Router Ports Routes Slots R)
    (hrel : PollStateRel portsIn routesIn slotsIn LinkInv s v) (hnu4 : PortsNoUnreach4 (portsIn s.table.ports))
    (hdoes : DoesSo driver portRoom routeRoom slotRoom portsIn routesIn rule s call seen after) :
    ∃ v', AllowsPerm rule v call seen v' ∧ PollStateRel portsIn routesIn slotsIn LinkInv after v' ∧ PortsNoUnreach4 (portsIn after.table.ports) := by
  let ctx : CallCtx driver portRoom routeRoom slotRoom portsIn routesIn slotsIn rule LinkInv opts hmodes := ⟨hPorts, hRoutes, hSlots, hc, hLinkClock, hcfg, hph⟩
  cases hdoes with
  | noPort _ => exact ⟨v, allowsPerm_of_allows (allows_untaken rule v (.setPort _ _) (.of false _) rfl (fun _ => rfl) rfl), hrel, hnu4⟩
  | setPort hmade hcalled => let ⟨v', ha, hr⟩ := setPort_pollStateRel ctx hrel hmade hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, setPort_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hmade hcalled⟩
  | setIpAddrs hcalled => let ⟨v', ha, hr⟩ := setIpAddrs_pollStateRel ctx hrel hnu4 hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, setIpAddrs_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver (portsLinkPred_mono (fun _ h => h.1) (portsLinkReady_of_pollStateRel hlink hrel)) hnu4 hcalled⟩
  | setRoutes hcalled => let ⟨v', ha, hr⟩ := setRoutes_pollStateRel ctx hrel hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, setRoutes_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hcalled⟩
  | setRule hcalled => let ⟨ha, hr⟩ := setRule_pollStateRel ctx hrel hcalled; exact ⟨_, allowsPerm_of_allows ha, hr, setRule_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hcalled⟩
  | deviceMut hcalled => obtain ⟨ha, hr⟩ := deviceMut_pollStateRel ctx hrel hcalled; exact ⟨v, allowsPerm_of_allows ha, hr, deviceMut_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hcalled⟩
  | @poll now steps _ came went hcalled hpassed =>
    have hrun := (Counted.router.Router.poll.erase portRoom routeRoom slotRoom rule (recording driver) s now after).mpr ⟨steps, hcalled⟩
    obtain ⟨hpr, hup⟩ := poll_moves portRoom routeRoom slotRoom hPorts rule driver hc hRoutes hSlots hmodes hlink hLinkClock hph.pass_snap hph.pass_backed hph.send_waiting hrel hrun
    obtain ⟨v', sent, _, hst⟩ := hpr (fun _ => [])
    have hv'_ms : v'.ms = (v.at now).ms := by show msOf v'.now = msOf (v.at now).now; rw [(movesPerm_preserves_static hst.moves).2.2.1]
    obtain ⟨v'', hmv'', hrel'', hinT⟩ := hph.poll_in_time hrel hcalled hpassed hst.rel (hv'_ms.symm ▸ hup)
    have hcd : cameDiff portsIn s after = came := funext fun p => cameDiff_eq_of_append (congrArg Prod.fst (hpassed p))
    have hbegin : { { v.at now with written := none } with coming := fun p => cameDiff portsIn s after p ++ [] } = v.begin ⟨true, came, went, none, false, fun p => refusalsAt (portsIn s.table.ports) p < refusalsAt (portsIn after.table.ports) p, steps⟩ (.poll now : Call D R) := by simp only [View.begin, show (fun p => cameDiff portsIn s after p ++ []) = came from funext fun p => by rw [List.append_nil, congrFun hcd p]]
    exact ⟨v'', allowsPerm_of_movesPerm rule rfl (fun p => List.append_cancel_left ((congrArg Prod.snd (hpassed p)).symm.trans (hst.went_eq p))) hst.no_hand.symm (by simpa only [List.append_nil] using movesPerm_trans rule (hbegin ▸ hst.moves) (movesPerm_of_moves hmv'')) hinT, hrel'', portsLinkPred_mono (fun _ h => Link.noUnreach4_of_noUnreach h.1) hup⟩
  | receive hcalled => let ⟨v', ha, hr⟩ := receive_pollStateRel ctx hrel hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, receive_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hcalled⟩
  | release hcalled => have hrun := (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.erase portRoom routeRoom slotRoom rule (recording driver) s after).mpr ⟨_, hcalled (recording driver)⟩; exact ⟨v, allowsPerm_of_allows (allows_trivial_no_send rule v (.release : Call D R) (.of true _) rfl (fun _ => rfl) rfl (fun _ h => by cases h)), (free_read_pollStateRel ctx hrel hrun).2, (free_read_pres portRoom routeRoom slotRoom rule driver hnu4 hrun).2⟩
  | noRoom hcalled => let ⟨v', ha, hr⟩ := transmit_noRoom_pollStateRel ctx hrel hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, transmit_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hcalled none⟩
  | transmit _ hcalled => let ⟨v', ha, hr⟩ := transmit_pollStateRel ctx hrel hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, transmit_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver hnu4 hcalled _⟩
  | send hcalled => let ⟨v', ha, hr⟩ := hph.device_send hrel hcalled; exact ⟨v', allowsPerm_of_allows ha, hr, send_noUnreach4 portRoom routeRoom slotRoom hPorts rule driver (by have hn := hrel.core.now_eq; have hnn := hrel.now_nonneg; unfold View.ms msOf; rw [hn]; omega) (portsLinkReady_of_pollStateRel hlink hrel) hnu4 ((Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send.erase portRoom routeRoom slotRoom rule (recording driver) s after).mpr ⟨_, hcalled (recording driver)⟩)⟩
  | counts _ => exact ⟨v, allowsPerm_of_allows (counts_preserves PollOwnRel rule hrel.core).1, hrel, hnu4⟩
  | addresses _ => exact ⟨v, allowsPerm_of_allows (addresses_preserves PollOwnRel rule hrel.core).1, hrel, hnu4⟩

theorem contained_from_contracts (driver : fictionet_stack.device.Device D) (rule : rules.Rule R) (slots : Slots)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract Effect.Places.placesMem LinkInv opts)
    (hmodes : PollModeBridge LinkInv opts)
    (hlink : ∀ {R' : Type} {p : Nat} {set : PortSet} {v : View R'} {l : Effect.Places.PLink}, LinkInv p set v l → Link.PlacesLinkStateRel p set v l ∧ l.now.val ≤ v.ms)
    (hLinkClock : ∀ {p : Nat} {set : PortSet} {v : View R} {l : Effect.Places.PLink} (now : Instant), LinkInv p set v l → LinkInv p set (v.at now) l)
    (hcfg : PortConfigContract driver LinkInv)
    (hph : PassAndHostContract portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts hmodes) :
    Contained rule (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule) :=
  contained_of_invariant_perm rule (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule)
    (fun s v => PollStateRel portsIn routesIn slotsIn LinkInv s v ∧ PortsNoUnreach4 (portsIn s.table.ports))
    (fun _ _ _ made _ hmade => ⟨new_init_pollStateRel driver portRoom routeRoom slotRoom hRoutes hSlots hcfg rule hmade made rfl, portsMade_noUnreach4 (routeRoom := routeRoom) (routesIn := routesIn) driver rule slots hmade⟩)
    (fun s v call seen after ⟨hrel, hnu4⟩ hdoes => doesSo_pollStateRel driver rule hPorts hRoutes hSlots hc hmodes hlink hLinkClock hcfg hph s v call seen after hrel hnu4 hdoes)

theorem contained_from_passEnv (driver : fictionet_stack.device.Device D) (rule : rules.Rule R) (slots : Slots)
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {LinkInv : RouterLinkInv} {opts : RouterLinkOpts}
    (hmodes : PollModeBridge LinkInv opts)
    (hlink : ∀ {R' : Type} {p : Nat} {set : PortSet} {v : View R'} {l : Effect.Places.PLink}, LinkInv p set v l → Link.PlacesLinkStateRel p set v l ∧ l.now.val ≤ v.ms)
    (hLinkClock : ∀ {p : Nat} {set : PortSet} {v : View R} {l : Effect.Places.PLink} (now : Instant), LinkInv p set v l → LinkInv p set (v.at now) l)
    (hcfg : PortConfigContract driver LinkInv)
    (henv : PassEnv portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv opts)
    (htime : PollInTimeObl portRoom routeRoom slotRoom rule driver portsIn routesIn slotsIn LinkInv) :
    Contained rule (native driver portRoom routeRoom slotRoom portsIn routesIn slots rule) :=
  contained_from_contracts driver rule slots hPorts hRoutes hSlots henv.link_contract hmodes hlink hLinkClock hcfg (passAndHostContract_of_passEnv hPorts hRoutes hSlots hmodes henv htime)

end TopTheorems
end RouterProofs.Contained.Top
