import RfcFormLinkCalls.Events

/-! # Step relation, initial state, and `Rfc` for `RfcFormLinkCalls` -/

open Machines Aeneas.Std

namespace Link
namespace Calls

open Link.Eth Link.Nd Link.Nd.Host

/-- One event, over the host's state, by the rules of `rfc/link`. -/
def Step (c : Config) (q : State) : Ev → State → Prop
  | .station e, q' => ∃ arp' m, Station.Step (q.station c) q.arp e arp' ∧
      (match e with
       | .arp _ _ t _ _ | .request t _ _ _ _ | .flush t _ _ => missedAt c q.nd t m
       | _ => m = q.nd.missedDeadline) ∧
      q' = { q with
        arp := arp'
        nd := { q.nd with missedDeadline := m }
        -- An address whose pair is learned is no longer one whose lookup failed.
        failed4 := match e with
          | .arp _ _ t _ p =>
            if q.arp.learns p.spa t arp'.table then q.failed4.filter (fun row => row.1 != p.spa) else q.failed4
          | _ => q.failed4 } ∧
      (∀ b f out, e = .ip b f out →
        ¬ (c.station.recog.Recognizes f.dst ∧ ∃ ip icmp, CarriesNd b f ip icmp) ∧
        (q.nd.ipv6Disabled = false ∨ ¬ ∃ data, f.payload = .typed etherTypeIPv6 data)) ∧
      (e = .taken ∨ c.bareIp = false) ∧
      -- "The link layer MUST NOT report a Destination Unreachable error to IP solely because there is no ARP cache entry
      -- for a destination" (RFC 1122 section 2.4). IP knows a failure by its address alone, so it would take one told
      -- after a new request for that of the packets that wait for the new lookup.
      (∀ t target p r w, e = .request t target p r w → ∀ silent, Up.unreachable target silent ∉ q.nd.owedUp)
  | .ipv6DisabledDrop b f, q' => c.bareIp = false ∧ q.nd.ipv6Disabled = true ∧
      Eth.Receives b (.ok f) ∧ (∃ data, f.payload = .typed etherTypeIPv6 data) ∧ q' = q
  | .tick t, q' => q.arp.clock ≤ t ∧ ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with missedDeadline := m } }
  | .arpResolutionFailed nextHop, q' =>
      c.bareIp = false ∧ nextHop.length = 4 ∧ nextHop ≠ [255, 255, 255, 255] ∧
      byteAt nextHop 0 / 16 ≠ 14 ∧ ¬ q.ArpCoolingDown nextHop ∧
      q.ArpRetriesExhausted nextHop ∧
      (¬ ∃ ea ∈ q.arp.table, ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = nextHop) ∧
      ¬ c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length) ∧
      q' = { q with
        failed4 := (nextHop, min (2 ^ 64 - 1) (q.arp.clock + c.unreachableMs)) ::
          q.failed4.filter (fun row => row.1 != nextHop)
        nd := { q.nd with owedUp := q.nd.owedUp ++ [.unreachable nextHop true] } }
  /-
  RFC 4291, verbatim:

  2.5.3.  The Loopback Address

     The loopback address must not be used as the source address in IPv6
     packets that are sent outside of a single node.  An IPv6 packet with
     a destination address of loopback must never be sent outside of a
     single node and must never be forwarded by an IPv6 router.  A packet
     received on an interface with a destination address of loopback must
     be dropped.

  2.7.  Multicast Addresses

     Multicast addresses must not be used as source addresses in IPv6
     packets or appear in any Routing header.
  -/
  | .nd b f t ip icmp out disableIpv6 declined router, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ CarriesNd b f ip icmp ∧
      c.station.recog.Recognizes f.dst ∧
      (if q.nd.ipv6Disabled = false ∧ Identifies q.nd.own (fun _ => false) ip.dst ∧
          isLoopback ip.src = false ∧ isMulticast ip.src = false then
          if c.configuredMtuBound || c.enhancedDad then
            Nd.ReceivesConfiguredFor c.enhancedDad (q.nd.rx c t) ip icmp out
          else
            Nd.Receives (q.nd.rx c t) ip icmp out
        else out = .discard) ∧
      ∃ m, missedAt c q.nd t m ∧
      match out with
      | .discard => if declined then False else
          disableIpv6 = false ∧ q' = { q.at t with nd := { q.nd with missedDeadline := m } }
      | .accept body os => ∃ n', Accepts c q.nd t ip icmp body os n' declined router ∧
          n'.ipv6Disabled = (q.nd.ipv6Disabled || disableIpv6) ∧
          let newDups := match body with
            | .ns target | .na _ _ _ target =>
              if q.nd.tentative target && !n'.tentative target && !n'.assigned target then
                let dis := n'.ipv6Disabled && c.hardwareLinkLocal target
                if q.dups.any (fun p => p.1 == target) then q.dups else q.dups ++ [(target, dis)]
              else q.dups
            | _ => q.dups
          q' = { q.at t with nd := { n' with missedDeadline := n'.missedDeadline || m }, dups := newDups }
      | .routerRedirect => False
  | .na t s reply opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      NaAnswers c q.nd s t reply ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) (.answers s.ip s.icmp)
        (.na reply.router reply.solicited reply.override reply.target) opts ip icmp r w ∧
      ip.dst = reply.destination ∧
      NaUnicastDstOk c q.nd s ip r ∧
      hasOption opts optTargetLinkAddr = reply.tlla.isSome ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .dropUnresolvedNa t s, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      isUnspecified s.ip.src = false ∧ (q.nd.cache s.ip.src).all (·.reach == .incomplete) ∧
      (∃ s' ∈ pre ++ post, isUnspecified s'.ip.src = false ∧
        (q.nd.cache s'.ip.src).all (·.reach == .incomplete)) ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .expireUnresolvedAnycastNa t s, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post m, q.nd.owedNa = pre ++ s :: post ∧ missedAt c q.nd t m ∧
      (q.nd.own.any fun o => o.address == s.target && o.anycast) = true ∧
      s.received + maxAnycastDelayTime < t ∧
      isUnspecified s.ip.src = false ∧ (q.nd.cache s.ip.src).all (·.reach == .incomplete) ∧
      q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }
  | .retargetNa s mac, q' => c.answerOnlyKnownNs = true ∧ q.nd.ipv6Disabled = false ∧
      ∃ pre post, q.nd.owedNa = pre ++ s :: post ∧
      isUnspecified s.ip.src = false ∧
      (∃ en, q.nd.cache s.ip.src = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some mac) ∧
      q' = { q with nd := { q.nd with
        owedNa := pre ++ { s with replyMac := some mac } :: post } }
  | .ns t target act opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      (target, act) ∈ q.nd.owedNs ∧
      NsAddressed q.nd target act ip r ∧
      NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes target).getLast?.toList ++ [t]) ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.solicitationSender c) .none (.ns target) opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        owedNs := q.nd.owedNs.erase (target, act)
        nsTimes := fun x => if x = target then q.nd.nsTimes x ++ [t] else q.nd.nsTimes x
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }
  | .nsUnsendable t target act, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      (target, act) ∈ q.nd.owedNs ∧
      q.nd.AwaitsTest ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }
  /-
  The early end of a lookup. RFC 4861 section 7.2.2 ends one after
  MAX_MULTICAST_SOLICIT solicitations. With no unicast address assigned and none
  tested the next one cannot go, so the entry goes when that one is due. Even
  while an address is tested, if no solicitation could go for
  MAX_MULTICAST_SOLICIT * RetransTimer in a row, the entry also goes. An entry
  being resolved tells IP; the failure is not remembered, so a later packet
  starts a new lookup with all its solicitations. An entry in PROBE goes
  without a word, as it does when its probes had no answer (section 7.3.3).
  Linux v6.12 does it another way: `neigh_probe` (net/core/neighbour.c) counts a
  probe also when `ndisc_send_ns` (net/ipv6/ndisc.c) had no address to send it
  from, and `ipv6_del_addr` (net/ipv6/addrconf.c) leaves the neighbor table
  alone, so a lookup under way ends after its three tries.
  -/
  | .nsEnds t target, q' => q.arp.clock ≤ t ∧ q.nd.ipv6Disabled = false ∧
      (∃ act, (target, act) ∈ q.nd.owedNs) ∧
      (¬ ∃ a, q.nd.assignedUnicast a = true) ∧
      ((¬ ∃ a, q.nd.tentative a = true) ∨
        q.nd.unsendableBase target + maxMulticastSolicit * q.nd.vars.retransTimer ≤ t) ∧
      (∀ last ∈ (q.nd.nsTimes target).getLast?, last + q.nd.vars.retransTimer ≤ t) ∧
      ∃ m, missedAt c q.nd t m ∧ ∃ en, q.nd.cache target = some en ∧
      let gone := q.nd.setEntry t target none false
      (en.reach = .incomplete ∧ !(c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)) ∧
          q' = { q.at t with nd := { gone with
            owedUp := gone.owedUp ++ [Up.unreachable target.toList false]
            missedDeadline := m } } ∨
        en.reach ≠ .incomplete ∧ q' = { q.at t with nd := { gone with missedDeadline := m } })
  | .dadNs t a opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      ∃ d, q.nd.test a = some d ∧
      d.sent < c.transmits ∧
      let due := max (match (q.nd.dadTimes a).getLast? with
        | none => q.nd.started a
        | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt a)
      due ≤ t ∧
      ip.src = unspecified ∧ ip.dst = solicitedNode a ∧
      (c.enhancedDad = true → opts = dadNonceOptions (q.nd.dadNonce a)) ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns a) opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd.setTest a { d with sent := d.sent + 1 } with
        dadTimes := fun x => if x = a then q.nd.dadTimes x ++ [t] else q.nd.dadTimes x
        dadRefused := fun x => if x = a then none else q.nd.dadRefused x
        missedDeadline := m } }
  | .dadEnd t a, q' => q.arp.clock ≤ t ∧ ∃ d, q.nd.test a = some d ∧
      dadDone c.transmits q.nd.vars.retransTimer ((q.nd.dadTimes a).getLast?.getD 0) t d = .unique ∧
      ∃ n' m, q.nd.Ends c a .unique n' ∧ missedAt c q.nd t m ∧
      q' = { q.at t with nd := { n' with
        dadFinished := n'.dadFinished ++ [t]
        missedDeadline := n'.missedDeadline || m } }
  | .rs t opts ip icmp r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      (∃ e, (q.nd.enabled = some e ∨ e ∈ q.nd.dadFinished) ∧
        RsTimes e (q.nd.rs ++ [t]) q.nd.ras) ∧ ip.dst = allRouters ∧
      EncodesInEthernetUpTo c.deviceMtu (q.nd.solicitationSender c) .none .rs opts ip icmp r w ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with rs := q.nd.rs ++ [t], missedDeadline := m } }
  /-
  A timer's event (tagged `rfc_trigger timer Ev.nud` on
  `delay_retrans_refused`). `retransTimeout` is the timer of an entry that
  sends solicitations (INCOMPLETE, section 7.2.2; PROBE, section 7.3.3); a
  DELAY or REACHABLE entry has no RetransTimer, so it cannot restart that
  entry's timer (a DELAY entry must become PROBE after
  DELAY_FIRST_PROBE_TIME).
  -/
  /-

  RFC 4861, verbatim:

  7.3.3.  Node Behavior

     If the entry is still in
     the DELAY state when the timer expires, the entry's state changes to
     PROBE.

     While in the PROBE state, a node retransmits Neighbor
     Solicitation messages every RetransTimer milliseconds until
     reachability confirmation is obtained.
  -/
  | .nud t a ev router, q' => q.arp.clock ≤ t ∧
      (ev = .reachableTimeout ∨ ev = .delayTimeout ∨
        (ev = .retransTimeout (q.nd.sent a) ∧
          (q.nd.cache a).any (fun en => en.reach == .incomplete || en.reach == .probe) = true ∧
          (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs)) ∧
      TimerAfter q.nd.vars.reachableTime q.nd.vars.retransTimer (q.nd.since a) ev t ∧
      ∃ m, missedAt c q.nd t m ∧
      (q.nd.passesRouter c.resolutionOwedUp a ev = true → (q.nd.passedNud c t a ev).DefaultRouter router) ∧
      q' = { q.at t with nd := { q.nd.afterNud c t a ev router with missedDeadline := m } }
  | .resolve t a, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧
      q.nd.cache a = none ∧ ¬ q.nd.CoolingDown a t ∧ (∀ silent, Up.unreachable a.toList silent ∉ q.nd.owedUp) ∧
      isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false ∧
      ∃ m, missedAt c q.nd t m ∧
      let r := nudStep none (.send (q.nd.routers a).isSome)
      q' = { q.at t with nd := { (q.nd.setEntry t a r.1 false).act a r.2 with missedDeadline := m } }
  /-
  A send never finds a REACHABLE entry whose ReachableTime has passed: its
  timer (`.nud … .reachableTimeout`) runs first, so the send moves the STALE
  entry to DELAY. The RFC lets the change wait until the send, not past it.
  -/
  /-
  RFC 4861, verbatim:

  7.3.3.  Node Behavior

     When ReachableTime milliseconds have passed since receipt of the last
     reachability confirmation for a neighbor, the Neighbor Cache entry's
     state changes from REACHABLE to STALE.

        Note: An implementation may actually defer changing the state from
        REACHABLE to STALE until a packet is sent to the neighbor, i.e.,
        there need not be an explicit timeout event associated with the
        expiration of ReachableTime.
  -/
  | .send6 t f hop r w, q' => q.arp.clock ≤ t ∧ c.bareIp = false ∧ q.nd.ipv6Disabled = false ∧ hop.toList = f.nextHop ∧
      (∀ en, q.nd.cache hop = some en → en.reach = .reachable →
        t < q.nd.since hop + q.nd.vars.reachableTime) ∧
      r.src = c.station.recog.station ∧ r.tag = none ∧
      Ipv6EncodesUpTo c.deviceMtu q.nd.vars.linkMtu hop f.bytes r w ∧
      ∃ m, missedAt c q.nd t m ∧
      let dst := ip6At f.bytes 24
      let qt := { q.at t with nd := { q.nd with missedDeadline := m } }
      let q₁ := if isMulticast hop || isMulticast dst || isUnspecified dst then qt
        else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
      if isMulticast hop then q' = q₁ else
      ∃ en m', q.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧
        r.dst = m' ∧
        let s := nudStep (some en) (.send en.isRouter)
        q' = { q₁ with nd := (q₁.nd.setEntry t hop s.1 false).act hop s.2 }
  | .collect t a, q' => q.arp.clock ≤ t ∧ (q.nd.routers a).isNone = true ∧
      ∃ en m, q.nd.cache a = some en ∧ en.reach ≠ .incomplete ∧
      missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }
  | .evict t claim a, q' => q.arp.clock ≤ t ∧ c.allowClaimEviction = true ∧
      ((q.nd.routers a).isNone = true ∨ q.nd.cache a = none) ∧ claim.Allowed q.nd a ∧
      ∃ m, missedAt c q.nd t m ∧
      claim.Removes c q t a m q'
  | .collectDest d, q' => q' = { q with nd := { q.nd with dest := q.nd.dest.collect d } }
  | .collectRouter t a router, q' => q.arp.clock ≤ t ∧
      (∃ r₁ r₂, r₁ ≠ r₂ ∧ r₁ ≠ a ∧ r₂ ≠ a ∧
        (q.nd.routers r₁).any (t < ·) = true ∧ (q.nd.routers r₂).any (t < ·) = true) ∧
      ∃ m, missedAt c q.nd t m ∧ ∃ n',
      ({ q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m } : NdState).RoutersChanged c.maxOwedUp router n' ∧
      q' = { q.at t with nd := n' }
  | .routerExpires t a router, q' => q.arp.clock ≤ t ∧ ∃ d, q.nd.routers a = some d ∧
      d ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧ ∃ n',
      ({ q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m } : NdState).RoutersChanged c.maxOwedUp router n' ∧
      q' = { q.at t with nd := n' }
  | .age t own' reports, q' => q.arp.clock ≤ t ∧ Ages t q.nd.own own' reports ∧
      ∃ m, missedAt c q.nd t m ∧
      q' = { q.at t with nd := { q.nd with
        own := own'
        owedNa := filterAssignedNa own' q.nd.owedNa
        owedUp := pushOwedUp c.maxOwedUp q.nd.owedUp (reports.map Up.report)
        missedDeadline := m } }
  | .address4 rq, q' =>
      match rq with
      | .install a =>
        q' = if a.length = 4 ∧ ¬ ((etherTypeIPv4, a) ∈ q.addrs4) ∧
            !(c.maxAddrs4.any (· ≤ q.addrs4.length)) then
          { q with addrs4 := q.addrs4 ++ [(etherTypeIPv4, a)] }
        else q
      /-
      A withdrawn address is no local protocol address any more, so the
      replies still queued for it do not go.

      RFC 826, Packet Reception, verbatim:

         Swap hardware and protocol fields, putting the local
             hardware and protocol addresses in the sender fields.
      -/
      | .withdraw a =>
        q' = { q with
          addrs4 := q.addrs4.filter (fun p => p != (etherTypeIPv4, a))
          arp := { q.arp with owed := q.arp.owed.filter (fun o => o.reply.packet.spa != a) } }
  | .request t rq own' reports, q' => q.arp.clock ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧
      (((match rq with
         | .install a _ pref val =>
             q.nd.ipv6Disabled = true ∨
             (¬ ∃ addr : Ip6, addr.toList = a ∧
               isUnspecified addr = false ∧ isLoopback addr = false ∧ isMulticast addr = false) ∨
             (c.supportsLifetimes = false ∧ (pref.isSome ∨ val.isSome)) ∨
             (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = true ∧
              !(q.nd.own.any fun o => o.address.toList == a) ∧
              !(q.dups.any fun d => d.1.toList == a))
         | .withdraw _ => False) ∧
        own' = q.nd.own ∧ reports = [] ∧
        q' = { q.at t with nd := { q.nd with missedDeadline := m } }) ∨
       (AddressRequestAllowed c.transmits t q.nd.own rq own' reports ∧
        (match rq with
         | .install a _ pref val =>
             q.nd.ipv6Disabled = false ∧
             (∃ addr : Ip6, addr.toList = a ∧
               isUnspecified addr = false ∧ isLoopback addr = false ∧ isMulticast addr = false) ∧
             (c.supportsLifetimes = true ∨ (pref.isNone ∧ val.isNone)) ∧
             (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
              (q.nd.own.any fun o => o.address.toList == a) = true ∨
              (q.dups.any fun d => d.1.toList == a) = true)
         | .withdraw _ => True) ∧
        ∃ nonce : Option Nat,
          (∀ v, nonce = some v → 0 < v ∧ v < 2 ^ 48) ∧
          (c.enhancedDad = false → nonce = none) ∧
          q' = { q.at t with
            dups := match rq with
              | .install a .. | .withdraw a => q.dups.filter (fun d => d.1.toList != a)
            nd := { q.nd with
              own := own'
              owedNa := filterAssignedNa own' (match rq with
                | .install a anycast .. =>
                    q.nd.owedNa.filter fun s =>
                      if s.target.toList == a then
                        q.nd.own.any fun o => o.address == s.target && o.anycast == anycast &&
                          match o.status with | .assigned _ => true | .tentative _ => false
                      else true
                | .withdraw _ => q.nd.owedNa)
              owedUp := if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
                else q.nd.owedUp ++ reports.map Up.report
              started := match rq with
                | .install a .. => fun x => if x.toList = a then t else q.nd.started x
                | .withdraw _ => q.nd.started
              dadTimes := match rq with
                | .install a .. => fun x => if x.toList = a then [] else q.nd.dadTimes x
                | .withdraw _ => q.nd.dadTimes
              dadRefused := match rq with
                | .install a .. => fun x => if x.toList = a then none else q.nd.dadRefused x
                | .withdraw _ => q.nd.dadRefused
              dadNonce := match rq with
                | .install a .. => fun x => if x.toList = a then nonce else q.nd.dadNonce x
                | .withdraw _ => q.nd.dadNonce
              enabled := match rq, q.nd.enabled with
                | .install .., none => if c.bareIp then none else some t
                | _, e => e
              missedDeadline := m } }))
  | .confirm t cf, q' => q.arp.clock ≤ t ∧
      ∃ m, missedAt c q.nd t m ∧
      ((∃ a : Ip6, a.toList = cf.neighbor ∧
        let r := nudStep (q.nd.cache a) (Confirm.event cf)
        q' = { q.at t with nd := { (q.nd.setObservedEntry t a r.1 (r.1.any (·.reach == .reachable))).act a r.2 with missedDeadline := m } }) ∨
       ((¬ ∃ a : Ip6, a.toList = cf.neighbor) ∧ q' = { q.at t with nd := { q.nd with missedDeadline := m } }))
  | .queryReport a rep, q' => rep = q.reportOf a ∧ q' = q
  | .queryParameters p, q' => (∃ d, q.nd.DefaultRouter d ∧ p = q.nd.vars.parameters d) ∧ q' = q
  | .sendRefused nextHop bytes f, q' => SendRefusable c q nextHop bytes f ∧ q' = q
  | .deviceRefusedSend _ _ _, q' => q' = q
  | .deviceRefusedOwn _ dropped, q' => StepOwn c q dropped q'
  | .deferred t, q' => q.arp.clock ≤ t ∧ ∃ m, missedAt c q.nd t m ∧
      ∃ src : Bool, (src = true ↔ ∃ a, q.nd.assignedUnicast a = true) ∧
      q' = { q.at t with nd := { q.nd.withDeferral t src with missedDeadline := m } }
  | .up u selected, q' => ∃ pre post, q.nd.owedUp = pre ++ u :: post ∧
      let popped := { q.nd with owedUp := pre ++ post }
      if c.bareIp = false ∧ c.maxOwedUp = some q.nd.owedUp.length then
        q.nd.DefaultRouter selected ∧
          q' = { q with nd :=
            if selected = q.nd.routerTold then popped else popped.tell c.maxOwedUp selected }
      else q' = { q with nd := popped }
  | .bareIpIn b out, q' => c.bareIp = true ∧ q' = q ∧
      out = match b with
        | b0 :: _ =>
          if b0.toNat / 16 = 4 then some (.ipv4 b .unicast)
          else if b0.toNat / 16 = 6 then
            if q.nd.ipv6Disabled then none else some (.ipv6 b false)
          else none
        | [] => none
  | .bareIpOut f, q' => c.bareIp = true ∧ q' = q ∧
      ((f.nextHop.length = 4 ∧ f.bytes.length ≤ c.deviceMtu) ∨
       (f.nextHop.length = 16 ∧ q.nd.ipv6Disabled = false ∧ f.bytes.length ≤ q.nd.vars.linkMtu))

/-- Nothing owed (`Finished`). When IPv6 operation has been disabled on the
interface (RFC 4862 section 5.4.5), IPv4 station obligations and owed upward
reports still apply while IPv6 transmission/resolution timers do not block
quiescence. A listed default router is a timer still running (RFC 4861
section 6.3.5): nothing is owed only once the Default Router List is empty. -/
def Done (c : Config) (q : State) : Prop :=
  Station.Done (q.station c) q.arp ∧ q.nd.owedUp = [] ∧ q.nd.missedDeadline = false ∧
  (q.nd.ipv6Disabled = false →
    q.nd.owedNa = [] ∧ q.nd.owedNs = [] ∧
    (∀ o ∈ q.nd.own, ∀ d, o.status ≠ .tentative d) ∧
    (∀ a en, q.nd.cache a = some en → en.reach = .reachable ∨ en.reach = .stale) ∧
    (∀ a, q.nd.routers a = none) ∧
    Ages q.arp.clock q.nd.own q.nd.own [])

/-- The state the host starts in: nothing learned, no address, the
configured variables. -/
def State.initial (c : Config) : State where
  arp := ⟨[], [], [], 0, []⟩
  addrs4 := c.station.st.addrs
  dups := []
  nd :=
    { cache := fun _ => none
      since := fun _ => 0
      sent := fun _ => 0
      own := []
      started := fun _ => 0
      dadTimes := fun _ => []
      routers := fun _ => none
      routerPlaces := List.replicate (c.maxRouters.getD 0) none
      dest := fun _ => none
      vars := c.vars₀
      owedNa := []
      owedNs := []
      nsTimes := fun _ => []
      rs := []
      ras := []
      enabled := none
      owedUp := []
      ipv6Disabled := decide (c.deviceMtu < minLinkMtu) }

/-- The first Router Solicitation is owed at `t` (`RsOwed`, RFC 4861 6.3.7): IPv6 is
on, and the layer below did not answer "later" at this very time. -/
def State.SolicitationOwed (q : State) (t : Nat) : Prop :=
  q.nd.ipv6Disabled = false ∧ (∃ e, q.nd.enabled = some e ∧ RsOwed e q.nd.rs q.nd.ras t) ∧
  q.nd.deferrals t = none

/-- The host rules of `rfc/link` for a layer of calls. What is `Due` is the first
Router Solicitation (`State.SolicitationOwed`). -/
def rfc (c : Config) : Rfc Ev Below Up Above Down :=
  Rfc.ofSteps (fun q => q = State.initial c) (Step c) (Done c)
    (fun
      | .station (.bad b _) | .station (.ip b _ _) | .station (.arp b _ _ _ _)
      | .station (.arpBad b _ _) | .station (.arpIgnored b _) | .ipv6DisabledDrop b _
      | .nd b .. | .bareIpIn b _ => [.frame b]
      | .deviceRefusedSend _ _ f | .deviceRefusedOwn f _ => [.deviceRefused f]
      | .deferred _ => [.later]
      | _ => [])
    (fun
      | .station (.send f _) | .send6 _ f .. | .bareIpOut f => [.send f]
      | .sendRefused h n _ | .deviceRefusedSend h n _ => [.sendRequest h n]
      | .station .taken => [.taken]
      | .address4 rq => [.address4 rq]
      | .request _ rq .. => [.request rq]
      | .confirm _ cf => [.confirm cf]
      | .queryReport a _ => [.queryReport a]
      | .queryParameters _ => [.queryParameters]
      | _ => [])
    (fun
      | .station (.ip _ _ out) | .bareIpIn _ out => out.toList.map Up.ip
      | .address4 _ | .request .. | .confirm .. => [.answerDone]
      | .queryReport _ rep => [.answerReport rep]
      | .queryParameters p => [.answerParameters p]
      | .sendRefused _ _ f | .deviceRefusedSend _ _ f => [.sendRefused f]
      | .up u _ => [u]
      | _ => [])
    (fun
      | .station (.reply _ w) | .station (.request _ _ _ _ w) | .station (.send _ w) => [.frame w]
      | .na _ _ _ _ _ _ _ w | .ns _ _ _ _ _ _ _ w | .dadNs _ _ _ _ _ _ w | .rs _ _ _ _ _ w
      | .send6 _ _ _ _ w => [.frame w]
      | .bareIpOut f => [.frame f.bytes]
      | .deviceRefusedSend .. | .deviceRefusedOwn _ _ => [.deviceRequest]
      | _ => [])
    (fun
      | .station (.arp _ _ t _ _) | .station (.request t _ _ _ _) | .station (.flush t _ _) => some t
      | .tick t | .nd _ _ t .. | .na t .. | .dropUnresolvedNa t _ | .expireUnresolvedAnycastNa t _
      | .ns t .. | .nsUnsendable t .. | .nsEnds t _ | .dadNs t ..
      | .dadEnd t _ | .rs t .. | .nud t .. | .resolve t _ | .send6 t ..
      | .collect t _ | .evict t _ _ | .collectRouter t .. | .routerExpires t .. | .age t _ _ | .request t .. | .confirm t _
      | .deferred t =>
        some t
      | .deviceRefusedOwn _ dropped => dropped.time
      | _ => none)
    (controlOnly := fun _ b => match b with
      | .frame raw =>
          (∃ f, Eth.Receives raw (.ok f) ∧ (Arp.ofFrame f).isSome) ∨
          (∃ f ip icmp, CarriesNd raw f ip icmp)
      | .deviceRefused _ | .later => False)
    (Defers := fun e => ∃ t, e = .deferred t)
    (Waits := fun d e => match d, e with
      | .deferred c, .ns t .. | .deferred c, .dadNs t .. | .deferred c, .na t .. => t = c
      | _, _ => False)
    (Due := fun log t => ∃ q, Rfc.Runs (fun q => q = State.initial c) (Step c) log q ∧
      q.SolicitationOwed t)

/-- The empty log is recoverable at time `0`: `State.initial c` is already `Done`. -/
theorem rfc_recoverable_empty (c : Config) : (rfc c).Recoverable [] 0 := by
  refine ⟨[], (fun _ h => by cases h), (fun _ h => by cases h), ?_⟩
  refine ⟨State.initial c, .nil rfl, ?_⟩
  refine ⟨⟨rfl, fun _ h => by cases h⟩, rfl, rfl, fun _ => ?_⟩
  refine ⟨rfl, rfl, (fun _ h => by cases h), ?_, ?_, ⟨rfl, rfl⟩⟩
  · intro _ _ h; simp [State.initial] at h
  · intro _; rfl

/-- Map a non-`.keep` `OwnRefused` payload to the corresponding own-output
`Ev`; a refused Duplicate Address Detection solicitation has none (its step
counts nothing, `StepOwn`). -/
def OwnRefused.toEv : OwnRefused → Option Ev
  | .keep => none
  | .reply r w => some (.station (.reply r w))
  | .request t target req r w => some (.station (.request t target req r w))
  | .na t s rep opts ip icmp r w => some (.na t s rep opts ip icmp r w)
  | .ns t target act opts ip icmp r w => some (.ns t target act opts ip icmp r w)
  | .dadNs _ _ => none
  | .rs t opts ip icmp r w => some (.rs t opts ip icmp r w)

/-- Every non-`.keep` `OwnRefused` step other than a refused Duplicate Address
Detection solicitation has the exact same state transition as its underlying
own-output event. -/
theorem stepOwn_iff_step (c : Config) (q : State) (d : OwnRefused) (q' : State)
    (hd : ∀ t a, d ≠ .dadNs t a) :
    StepOwn c q d q' ↔
      match d.toEv with
      | none => q' = q
      | some e => Step c q e q' := by
  cases d with
  | keep | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | rs _ _ _ _ _ _ => rfl
  | dadNs t a => exact absurd rfl (hd t a)
  | reply r w =>
    simp only [StepOwn, OwnRefused.toEv, Step]
    constructor
    · rintro ⟨arp', m, hs, hm, hq, hb⟩
      exact ⟨arp', m, hs, hm, hq, (fun _ _ _ h => by cases h), Or.inr hb, nofun⟩
    · rintro ⟨arp', m, hs, hm, hq, -, hb, -⟩
      exact ⟨arp', m, hs, hm, hq, hb.resolve_left (by intro h; cases h)⟩
  | request t target req r w =>
    simp only [StepOwn, OwnRefused.toEv, Step]
    constructor
    · rintro ⟨arp', m, hs, hm, hq, hb, told⟩
      exact ⟨arp', m, hs, hm, hq, (fun _ _ _ h => by cases h), Or.inr hb, fun | _, _, _, _, _, rfl => told⟩
    · rintro ⟨arp', m, hs, hm, hq, -, hb, told⟩
      exact ⟨arp', m, hs, hm, hq, hb.resolve_left (by intro h; cases h), told _ _ _ _ _ rfl⟩

/-- Every `OwnRefused` timestamp other than a refused Duplicate Address
Detection solicitation's matches its underlying own-output event. -/
theorem ownRefused_time_eq (c : Config) (d : OwnRefused) (hd : ∀ t a, d ≠ .dadNs t a) :
    d.time = match d.toEv with
      | none => none
      | some e => (rfc c).time e := by
  cases d with
  | dadNs t a => exact absurd rfl (hd t a)
  | _ => rfl


end Calls
end Link
