import LinkAddress
import Queue

open Aeneas Aeneas.Std Result fictionet_engine_link

namespace LinkInitial

def allNodes : Array U8 16#usize := Array.make 16#usize
  [255#u8, 2#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8,
   0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 1#u8]

def event : InitialEvent → LinkEngineSpec.Output
  | .Listen a => .listen (LinkAddress.address a)
  | .Join a => .join (LinkAddress.address a)
  | .Assigned a => .assigned (LinkAddress.address a)

def mac (a : Array U8 6#usize) : LinkEngineSpec.Mac :=
  ⟨a.val.toArray.map LinkAddress.byte, by simp⟩

theorem mac_injective : Function.Injective mac := by
  intro a b same
  apply (Array.eq_iff a b).mpr
  have bytes := congrArg (fun value : LinkEngineSpec.Mac => value.toArray.toList.map Link.toWire) same
  simpa [mac, List.map_map, Function.comp_def, Link.toWire, LinkAddress.byte] using bytes

def specConfig (c : InitialConfig) : LinkEngineSpec.Config :=
  { mac := mac c.mac
    ipv4 := c.ipv4.val.map (fun a => a.val.map LinkAddress.byte)
    arpTimeout := c.arp_timeout.val
    arpAging := match c.arp_aging with
      | .Timeout => .timeout
      | .Poll attempts => .poll attempts.val
      | .Advice => .advice
    arpRequestInterval := c.arp_request_interval.val
    arpPollInterval := c.arp_poll_interval.val
    arpQueueCapacity := c.arp_queue_capacity.val
    arpRequestHardware := mac c.arp_request_hardware
    interfaceId := LinkAddress.interfaceId c.interface_id
    hardwareDerivedId := c.hardware_derived_id
    dupAddrDetectTransmits := c.dad_transmits.val
    multicastLoopback := c.multicast_loopback
    autoconfigure := c.autoconfigure
    defaultHopLimit := c.default_hop_limit.val
    queueCapacity := c.queue_capacity.val
    rsLimit := c.rs_limit.val
    routerCapacity := c.router_capacity.val
    prefixCapacity := c.prefix_capacity.val
    slaacCapacity := c.slaac_capacity.val
    workCapacity := c.work_capacity.val
    outputCapacity := c.output_capacity.val
    manualMtu := c.manual_mtu.map UScalar.val
    idleRetention := c.idle_retention.val }

def boundedDraw (value bound : Nat) : Fin (bound + 1) :=
  ⟨min value bound, by omega⟩

def choices (draws : InitialDraws) : LinkEngineSpec.Choices where
  sample draw bound :=
    if draw = 0 then boundedDraw draws.reachable.val bound
    else if draw = 1 then boundedDraw draws.router_solicitation.val bound
    else boundedDraw draws.dad.val bound

theorem reachable_choice (draws : InitialDraws) :
    LinkEngineSpec.reachableSample (choices draws) 30000 =
      15000 + min draws.reachable.val 30000 := by
  simp [LinkEngineSpec.reachableSample, choices, boundedDraw]

theorem rs_choice (draws : InitialDraws) :
    ((choices draws).sample 1 1000).val = min draws.router_solicitation.val 1000 := by
  simp [choices, boundedDraw]

theorem dad_choice (draws : InitialDraws) (index : Nat) (h : 2 ≤ index) :
    ((choices draws).sample index 1000).val = min draws.dad.val 1000 := by
  simp [choices, boundedDraw, show index ≠ 0 by omega, show index ≠ 1 by omega]

private theorem reachable_time_spec (draw : U16) :
    ∃ time : U32,
      (do
        let wide ← lift (UScalar.cast .U32 draw)
        15000#u32 + wide) = ok time ∧
      time.val = 15000 + draw.val := by
  obtain ⟨wide, hw, hwv⟩ := Library.ok_of_spec
    (UScalar.cast_inBounds_spec .U32 draw (by scalar_tac))
  have castValue : (UScalar.cast .U32 draw).val = draw.val := by
    have : wide = UScalar.cast .U32 draw := by simpa [lift] using hw.symm
    rw [this] at hwv
    exact hwv
  obtain ⟨time, ht, htv⟩ := Library.ok_of_spec
    (U32.add_spec (x := 15000#u32) (y := UScalar.cast .U32 draw) (by scalar_tac))
  refine ⟨time, ?_, ?_⟩
  · simpa [lift, bind_ok] using ht
  · rw [htv, castValue]
    rfl

private def cap (x bound : U16) : U16 := if x ≤ bound then x else bound

private theorem cap_result (x bound : U16) :
    (if x ≤ bound then ok x else ok bound) = ok (cap x bound) := by
  unfold cap
  split_ifs <;> rfl

private theorem cap_value (x bound : U16) :
    (cap x bound).val = min x.val bound.val := by
  unfold cap
  by_cases h : x ≤ bound
  · have hv := (UScalar.le_equiv _ _).mp h
    simp [h, Nat.min_eq_left hv]
  · have hv : bound.val ≤ x.val := by
      have hn : ¬ x.val ≤ bound.val := fun hx => h ((UScalar.le_equiv _ _).mpr hx)
      omega
    simp [h, Nat.min_eq_right hv]

theorem allNodes_address : LinkAddress.address allNodes = Link.Nd.allNodes := by
  ext i
  rcases LinkAddress.index_cases i (by omega) with h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h <;> subst i <;>
    simp [allNodes, LinkAddress.address, Link.Nd.allNodes] <;> decide

private theorem push (q : fictionet_core.queue.Queue InitialEvent 5#usize)
    (xs : List InitialEvent) (h : QueueProofs.Holds q xs) (room : xs.length < 5)
    (item : InitialEvent) :
    ∃ q', fictionet_core.queue.Queue.push q item = ok (.Ok (), q') ∧
      QueueProofs.Holds q' (xs ++ [item]) := by
  obtain ⟨r, q', hp, hc⟩ := QueueProofs.push_spec q xs h item
  rcases hc with hg | hf
  · exact ⟨q', by simpa [hg.2.1] using hp, hg.2.2⟩
  · have : (5#usize).val = 5 := rfl
    omega

def expected (localIp group : Array U8 16#usize) (dad : Bool) : List InitialEvent :=
  [.Listen allNodes, .Join allNodes, .Listen group] ++
    if dad then [] else [.Join group, .Assigned localIp]

def queued (q : fictionet_core.queue.Queue InitialEvent 5#usize) : List InitialEvent :=
  (List.range q.len.val).map fun k =>
    (q.slots.val[QueueProofs.pos 5 q.head.val k]?).join.getD (.Listen allNodes)

theorem queued_of_holds (q : fictionet_core.queue.Queue InitialEvent 5#usize)
    (xs : List InitialEvent) (h : QueueProofs.Holds q xs) : queued q = xs := by
  apply List.ext_getElem
  · simp [queued, h.1]
  · intro k hk hx
    have hv := h.2.2.2 k hx
    have hv' : q.slots.val[QueueProofs.pos 5 q.head.val k]? = some (some xs[k]) := by
      simpa using hv
    simp [queued, hv']

def localAddress (s : Initial) : LinkEngineSpec.LocalAddress :=
  { address := LinkAddress.address s.link_local
    status := if s.dad_pending then .tentative else .preferred
    autoconfigured := true
    hardwareDerived := s.config.hardware_derived_id
    prefixLength := 64
    dadDue := s.dad_due.val
    joined := !s.dad_pending }

def viewInitial (s : Initial) : LinkEngineSpec.State :=
  { config := specConfig s.config
    addresses := [localAddress s]
    linkMtu := s.link_mtu.val
    curHopLimit := s.hop_limit.val
    reachableTime := s.reachable_time.val
    rsDue := s.rs_due.val
    out := (queued s.events).map event }

private theorem local_eq (s : LinkEngineSpec.State) :
    LinkEngineSpec.linkLocalAddress s =
      LinkEngineSpec.linkLocalAddress { config := s.config } := by
  rfl

private theorem local_not_multicast (config : InitialConfig) :
    Link.Nd.isMulticast
      (LinkEngineSpec.linkLocalAddress { config := specConfig config }) = false := by
  simp [Link.Nd.isMulticast, LinkEngineSpec.linkLocalAddress,
    LinkEngineSpec.makeAddress]

private theorem local_ne_unspecified (config : InitialConfig) :
    LinkEngineSpec.linkLocalAddress { config := specConfig config } ≠
      LinkEngineSpec.unspecified := by
  intro h
  have first := congrArg (fun x : LinkEngineSpec.Ip6 => x[0]) h
  simp [LinkEngineSpec.linkLocalAddress, LinkEngineSpec.makeAddress,
    LinkEngineSpec.unspecified] at first

theorem initial_spec (config : InitialConfig) (draws : InitialDraws) :
    ∃ s, fictionet_engine_link.initial config draws = ok s ∧
      s.config = config ∧
      LinkAddress.address s.link_local =
        LinkEngineSpec.linkLocalAddress { config := specConfig config } ∧
      s.dad_pending = (config.dad_transmits != 0#u32) ∧
      s.hop_limit = config.default_hop_limit ∧
      s.link_mtu = config.manual_mtu.getD 1500#u16 ∧
      s.reachable_time.val = 15000 + min draws.reachable.val 30000 ∧
      s.rs_due.val = min draws.router_solicitation.val 1000 ∧
      s.dad_due.val = (if config.dad_transmits != 0#u32
        then min draws.dad.val 1000 else 0) ∧
      ∃ xs, QueueProofs.Holds s.events xs ∧
        xs.map event =
          [.listen Link.Nd.allNodes, .join Link.Nd.allNodes,
           .listen (Link.Nd.solicitedNode (LinkAddress.address s.link_local))] ++
          if s.dad_pending then [] else
            [.join (Link.Nd.solicitedNode (LinkAddress.address s.link_local)),
             .assigned (LinkAddress.address s.link_local)] := by
  obtain ⟨localIp, hlocal, haddr⟩ := LinkAddress.link_local_address_spec config.interface_id
  obtain ⟨group, hgroup, hgroupAddr⟩ := LinkAddress.solicited_node_spec localIp
  have hlocalSpec : LinkAddress.address localIp =
      LinkEngineSpec.linkLocalAddress { config := specConfig config } := by
    rw [haddr]
    rfl
  obtain ⟨q0, hq0, he0⟩ := QueueProofs.new_spec InitialEvent 5#usize
  obtain ⟨q1, hq1, he1⟩ := push q0 [] he0 (by decide) (.Listen allNodes)
  obtain ⟨q2, hq2, he2⟩ := push q1 [.Listen allNodes] he1 (by decide) (.Join allNodes)
  obtain ⟨q3, hq3, he3⟩ :=
    push q2 [.Listen allNodes, .Join allNodes] he2 (by simp) (.Listen group)
  simp only [allNodes] at hq1 hq2
  let reachable := cap draws.reachable 30000#u16
  let routerDue := cap draws.router_solicitation 1000#u16
  let dadDue := cap draws.dad 1000#u16
  have hreach := cap_result draws.reachable 30000#u16
  have hrouter := cap_result draws.router_solicitation 1000#u16
  have hdue := cap_result draws.dad 1000#u16
  have hreachNat :
      (if draws.reachable.val ≤ 30000 then ok draws.reachable else ok 30000#u16) =
        ok reachable := by simpa [UScalar.le_equiv] using hreach
  have hrouterNat :
      (if draws.router_solicitation.val ≤ 1000 then ok draws.router_solicitation
       else ok 1000#u16) = ok routerDue := by
    simpa [UScalar.le_equiv] using hrouter
  have hdueNat :
      (if draws.dad.val ≤ 1000 then ok draws.dad else ok 1000#u16) =
        ok dadDue := by simpa [UScalar.le_equiv] using hdue
  obtain ⟨time, htime, htimeValue⟩ := reachable_time_spec reachable
  have hsum : 15000#u32 + UScalar.cast .U32 reachable = ok time := by
    simpa [lift] using htime
  by_cases hdad : config.dad_transmits != 0#u32
  · simp [fictionet_engine_link.initial, hlocal, hgroup, hq0, hq1, hq2, hq3,
      hdad, hreachNat, hrouterNat, hdueNat, hsum, lift]
    cases hm : config.manual_mtu <;> simp
    all_goals
      simp [hlocalSpec, htimeValue, cap_value, reachable, routerDue, dadDue]
    all_goals
      constructor
      · cases config
        simp_all
      · refine ⟨[.Listen allNodes, .Join allNodes, .Listen group], by simpa using he3, ?_⟩
        simp [event, allNodes_address, hgroupAddr, hlocalSpec]
  · obtain ⟨q4, hq4, he4⟩ :=
      push q3 [.Listen allNodes, .Join allNodes, .Listen group] he3 (by simp) (.Join group)
    obtain ⟨q5, hq5, he5⟩ :=
      push q4 [.Listen allNodes, .Join allNodes, .Listen group, .Join group]
        he4 (by simp) (.Assigned localIp)
    simp [fictionet_engine_link.initial, hlocal, hgroup, hq0, hq1, hq2, hq3,
      hq4, hq5, hdad, hreachNat, hrouterNat, hsum, lift]
    cases hm : config.manual_mtu <;> simp
    all_goals
      simp [hlocalSpec, htimeValue, cap_value, reachable, routerDue]
    all_goals
      constructor
      · cases config
        simp_all
      · refine ⟨[.Listen allNodes, .Join allNodes, .Listen group,
                 .Join group, .Assigned localIp], by simpa using he5, ?_⟩
        simp [event, allNodes_address, hgroupAddr, hlocalSpec]

theorem initial_view_spec (config : InitialConfig) (draws : InitialDraws) :
    ∃ s, fictionet_engine_link.initial config draws = ok s ∧
      viewInitial s = LinkEngineSpec.initial (specConfig config) (choices draws) := by
  obtain ⟨s, hs, hconfig, haddress, hdad, hhop, hmtu, hreach, hrs, hdue,
    xs, hqueue, hevents⟩ := initial_spec config draws
  refine ⟨s, hs, ?_⟩
  have hqueued := queued_of_holds s.events xs hqueue
  simp [viewInitial, localAddress, hqueued, hevents, hconfig, haddress,
    hdad, hhop, hmtu, hreach, hrs, hdue,
    LinkEngineSpec.initial, LinkEngineSpec.installAddress,
    local_eq, LinkEngineSpec.alive,
    reachable_choice, rs_choice, dad_choice]
  have hdup : (specConfig config).dupAddrDetectTransmits = config.dad_transmits.val := rfl
  have hmanual : (specConfig config).manualMtu.getD 1500 =
      (config.manual_mtu.getD 1500#u16).val := by
    cases h : config.manual_mtu <;> simp [specConfig, h]
  by_cases hz : config.dad_transmits = 0#u32
  · simp [local_not_multicast, local_ne_unspecified, hdup, hmanual, hz,
      LinkEngineSpec.emit, LinkEngineSpec.reportAssigned]
    simp [specConfig, hz]
  · have hv : config.dad_transmits.val ≠ 0 := by
      intro h
      exact hz (UScalar.eq_of_val_eq (by simpa using h))
    have hbool : (config.dad_transmits != 0#u32) =
        (config.dad_transmits.val != 0) :=
      (bne_iff_ne.mpr hz).trans (bne_iff_ne.mpr hv).symm
    simp [local_not_multicast, local_ne_unspecified, hdup, hmanual, hv,
      LinkEngineSpec.emit]
    simp [specConfig, hbool]

end LinkInitial

#print axioms LinkInitial.initial_spec
#print axioms LinkInitial.initial_view_spec
