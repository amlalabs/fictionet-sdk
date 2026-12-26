import RfcFormLinkCalls
import RfcFormLinkCalls.Routers

/-! # The clauses of `Link.Calls.Step`, by name

For each event whose clause in `rfc-form/RfcFormLinkCalls.lean` holds more
than four facts and witnesses, a structure names the facts and
`<event>_iff` turns the clause into the structure and back (the witnesses
first, then the structure). Proofs read a step's facts by field
(`(na_iff.mp h)`, then `.owed_split`, `.missed`, `.next`) and build a step
from a structure, so a fact added to or moved in a clause changes this file
and the proofs that use that fact, not every proof that reads a step. The
spec is unchanged. -/

set_option autoImplicit false

open Machines Aeneas.Std
open Link Link.Calls Link.Eth Link.Nd Link.Nd.Host

namespace LinkStep

/-- The facts of `Link.Calls.Step` at `.station`, by name. -/
structure StationEvent (c : Link.Calls.Config) (q : Link.Calls.State) (e : Station.Ev) (arp' : Station.State) (m : Bool) (q' : Link.Calls.State) : Prop where
  station : Station.Step (q.station c) q.arp e arp'
  missed :
    (match (generalizing := false) e, m with
       | .arp _ _ t _ _, m | .request t _ _ _ _, m | .flush t _ _, m => missedAt c q.nd t m
       | _, m => m = q.nd.missedDeadline)
  next : q' = { q with
    arp := arp'
    nd := { q.nd with missedDeadline := m }
    failed4 := match (generalizing := false) e with
      | .arp _ _ t _ p =>
        if q.arp.learns p.spa t arp'.table then q.failed4.filter (fun row => row.1 != p.spa) else q.failed4
      | _ => q.failed4 }
  ip_not_nd :
    (∀ b f out, e = .ip b f out →
        ¬ (c.station.recog.Recognizes f.dst ∧ ∃ ip icmp, CarriesNd b f ip icmp) ∧
        (q.nd.ipv6Disabled = false ∨ ¬ ∃ data, f.payload = .typed etherTypeIPv6 data))
  medium : (e = .taken ∨ c.bareIp = false)

theorem station_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {e : Station.Ev} :
    Link.Calls.Step c q (.station e) q' ↔ ∃ arp' m, StationEvent c q e arp' m q' := by
  constructor
  · rintro ⟨arp', m, h0, h1, h2, h3, h4⟩
    exact ⟨arp', m, ⟨h0, h1, h2, h3, h4⟩⟩
  · rintro ⟨arp', m, ⟨h0, h1, h2, h3, h4⟩⟩
    exact ⟨arp', m, h0, h1, h2, h3, h4⟩

/-- The facts of `Link.Calls.Step` at `.ipv6DisabledDrop`, by name. -/
structure Ipv6DisabledDrop (c : Link.Calls.Config) (q : Link.Calls.State) (b : Bytes) (f : Frame)  (q' : Link.Calls.State) : Prop where
  ethernet : c.bareIp = false
  ipv6_off : q.nd.ipv6Disabled = true
  receives : Eth.Receives b (.ok f)
  ipv6_payload : (∃ data, f.payload = .typed etherTypeIPv6 data)
  next : q' = q

theorem ipv6DisabledDrop_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {b : Bytes} {f : Frame} :
    Link.Calls.Step c q (.ipv6DisabledDrop b f) q' ↔ Ipv6DisabledDrop c q b f q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    exact ⟨h0, h1, h2, h3, h4⟩

/-- The facts of `Link.Calls.Step` at `.arpResolutionFailed`, by name. -/
structure ArpResolutionFailed (c : Link.Calls.Config) (q : Link.Calls.State) (nextHop : Bytes)  (q' : Link.Calls.State) : Prop where
  ethernet : c.bareIp = false
  ipv4_hop : nextHop.length = 4
  not_broadcast : nextHop ≠ [255, 255, 255, 255]
  not_multicast : byteAt nextHop 0 / 16 ≠ 14
  not_cooling : ¬ q.ArpCoolingDown nextHop
  exhausted : q.ArpRetriesExhausted nextHop
  unresolved : (¬ ∃ ea ∈ q.arp.table, ea.1.pro = etherTypeIPv4 ∧ ea.1.spa = nextHop)
  room : ¬ c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length)
  next :
    q' = { q with
        failed4 := (nextHop, min (2 ^ 64 - 1) (q.arp.clock + c.unreachableMs)) ::
          q.failed4.filter (fun row => row.1 != nextHop)
        nd := { q.nd with owedUp := q.nd.owedUp ++ [.unreachable nextHop] } }

theorem arpResolutionFailed_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {nextHop : Bytes} :
    Link.Calls.Step c q (.arpResolutionFailed nextHop) q' ↔ ArpResolutionFailed c q nextHop q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- The facts of `Link.Calls.Step` at `.nd`, by name. -/
structure Nd (c : Link.Calls.Config) (q : Link.Calls.State) (b : Bytes) (f : Frame) (t : Nat) (ip : IpFields) (icmp : Bytes) (out : Outcome) (disableIpv6 declined : Bool) (router : Option Ip6) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  carries : CarriesNd b f ip icmp
  recognized : c.station.recog.Recognizes f.dst
  receives :
    (if q.nd.ipv6Disabled = false ∧ Identifies q.nd.own (fun _ => false) ip.dst ∧
          isLoopback ip.src = false ∧ isMulticast ip.src = false then
          if c.configuredMtuBound || c.enhancedDad then
            Nd.ReceivesConfiguredFor c.enhancedDad (q.nd.rx c t) ip icmp out
          else
            Nd.Receives (q.nd.rx c t) ip icmp out
        else out = .discard)
  missed : missedAt c q.nd t m
  outcome :
    match (generalizing := false) out with
      | .discard => if declined then False else
          disableIpv6 = false ∧ q' = { q.at t with nd := { q.nd with missedDeadline := m } }
      | .accept body os => ∃ n', Accepts c q.nd t ip icmp body os n' declined router ∧
          n'.ipv6Disabled = (q.nd.ipv6Disabled || disableIpv6) ∧
          let newDups := match (generalizing := false) body with
            | .ns target | .na _ _ _ target =>
              if q.nd.tentative target && !n'.tentative target && !n'.assigned target then
                let dis := n'.ipv6Disabled && c.hardwareLinkLocal target
                if q.dups.any (fun p => p.1 == target) then q.dups else q.dups ++ [(target, dis)]
              else q.dups
            | _ => q.dups
          q' = { q.at t with nd := { n' with missedDeadline := n'.missedDeadline || m }, dups := newDups }
      | .routerRedirect => False

theorem nd_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {b : Bytes} {f : Frame} {t : Nat} {ip : IpFields} {icmp : Bytes} {out : Outcome} {disableIpv6 declined : Bool}
    {router : Option Ip6} :
    Link.Calls.Step c q (.nd b f t ip icmp out disableIpv6 declined router) q' ↔
      ∃ m, Nd c q b f t ip icmp out disableIpv6 declined router m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, m, h5, h6⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6⟩⟩
    exact ⟨h0, h1, h2, h3, h4, m, h5, h6⟩

theorem Nd.discard_next {c : Link.Calls.Config} {q q' : Link.Calls.State}
    {b : Bytes} {f : Frame} {t : Nat} {ip : IpFields} {icmp : Bytes}
    {disableIpv6 declined m : Bool} {router : Option Ip6}
    (step : Nd c q b f t ip icmp .discard disableIpv6 declined router m q') :
    q' = { q.at t with nd := { q.nd with missedDeadline := m } } := by
  cases declined
  · exact step.outcome.2
  · exact False.elim step.outcome

/-- The facts of `Link.Calls.Step` at `.na`, by name. -/
structure Na (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (s : Solicited) (reply : Reply) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (pre : List Solicited) (post : List Solicited) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  owed_split : q.nd.owedNa = pre ++ s :: post
  missed : missedAt c q.nd t m
  answers : NaAnswers c q.nd s t reply
  encodes :
    EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) (.answers s.ip s.icmp)
        (.na reply.router reply.solicited reply.override reply.target) opts ip icmp r w
  dst_eq : ip.dst = reply.destination
  unicast_resolved : NaUnicastDstOk c q.nd s ip r
  tlla : hasOption opts optTargetLinkAddr = reply.tlla.isSome
  next : q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }

theorem na_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {s : Solicited} {reply : Reply} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.Step c q (.na t s reply opts ip icmp r w) q' ↔ ∃ pre post m, Na c q t s reply opts ip icmp r w pre post m q' := by
  constructor
  · rintro ⟨h0, h1, h2, pre, post, m, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
  · rintro ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
    exact ⟨h0, h1, h2, pre, post, m, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The facts of `Link.Calls.Step` at `.dropUnresolvedNa`, by name. -/
structure DropUnresolvedNa (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (s : Solicited) (pre : List Solicited) (post : List Solicited) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ipv6_on : q.nd.ipv6Disabled = false
  owed_split : q.nd.owedNa = pre ++ s :: post
  missed : missedAt c q.nd t m
  src_specified : isUnspecified s.ip.src = false
  src_unresolved : (q.nd.cache s.ip.src).all (·.reach == .incomplete)
  other_unresolved :
    (∃ s' ∈ pre ++ post, isUnspecified s'.ip.src = false ∧
        (q.nd.cache s'.ip.src).all (·.reach == .incomplete))
  next : q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }

theorem dropUnresolvedNa_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {s : Solicited} :
    Link.Calls.Step c q (.dropUnresolvedNa t s) q' ↔ ∃ pre post m, DropUnresolvedNa c q t s pre post m q' := by
  constructor
  · rintro ⟨h0, h1, pre, post, m, h2, h3, h4, h5, h6, h7⟩
    exact ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
  · rintro ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
    exact ⟨h0, h1, pre, post, m, h2, h3, h4, h5, h6, h7⟩

/-- The facts of `Link.Calls.Step` at `.expireUnresolvedAnycastNa`, by name. -/
structure ExpireUnresolvedAnycastNa (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (s : Solicited) (pre : List Solicited) (post : List Solicited) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ipv6_on : q.nd.ipv6Disabled = false
  owed_split : q.nd.owedNa = pre ++ s :: post
  missed : missedAt c q.nd t m
  anycast : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true
  delay_passed : s.received + maxAnycastDelayTime < t
  src_specified : isUnspecified s.ip.src = false
  src_unresolved : (q.nd.cache s.ip.src).all (·.reach == .incomplete)
  next : q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }

theorem expireUnresolvedAnycastNa_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {s : Solicited} :
    Link.Calls.Step c q (.expireUnresolvedAnycastNa t s) q' ↔ ∃ pre post m, ExpireUnresolvedAnycastNa c q t s pre post m q' := by
  constructor
  · rintro ⟨h0, h1, pre, post, m, h2, h3, h4, h5, h6, h7, h8⟩
    exact ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · rintro ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    exact ⟨h0, h1, pre, post, m, h2, h3, h4, h5, h6, h7, h8⟩

/-- The facts of `Link.Calls.Step` at `.ns`, by name. -/
structure Ns (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (target : Ip6) (act : Action) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  owed : (target, act) ∈ q.nd.owedNs
  addressed : NsAddressed q.nd target act ip r
  spacing : NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes target).getLast?.toList ++ [t])
  encodes : EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns target) opts ip icmp r w
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { q.nd with
        owedNs := q.nd.owedNs.erase (target, act)
        nsTimes := fun x => if x = target then q.nd.nsTimes x ++ [t] else q.nd.nsTimes x
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }

theorem ns_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {target : Ip6} {act : Action} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.Step c q (.ns t target act opts ip icmp r w) q' ↔ ∃ m, Ns c q t target act opts ip icmp r w m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, m, h7, h8⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, m, h7, h8⟩

/-- The facts of `Link.Calls.Step` at `.nsUnsendable`, by name. -/
structure NsUnsendable (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (target : Ip6) (act : Action) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ipv6_on : q.nd.ipv6Disabled = false
  owed : (target, act) ∈ q.nd.owedNs
  awaits : q.nd.AwaitsTest
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { q.nd with
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }

theorem nsUnsendable_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {target : Ip6} {act : Action} :
    Link.Calls.Step c q (.nsUnsendable t target act) q' ↔ ∃ m, NsUnsendable c q t target act m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, m, h4, h5⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5⟩⟩
    exact ⟨h0, h1, h2, h3, m, h4, h5⟩

/-- The facts of `Link.Calls.Step` at `.nsEnds`, by name. -/
structure NsEnds (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (target : Ip6) (m : Bool) (en : Entry) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ipv6_on : q.nd.ipv6Disabled = false
  owed : ∃ act, (target, act) ∈ q.nd.owedNs
  unassigned : ¬ ∃ a, q.nd.assigned a = true
  untested : ¬ ∃ a, q.nd.tentative a = true
  due : ∀ last ∈ (q.nd.nsTimes target).getLast?, last + q.nd.vars.retransTimer ≤ t
  missed : missedAt c q.nd t m
  found : q.nd.cache target = some en
  room : en.reach = .incomplete → !(c.resolutionOwedUp.any (· ≤ q.nd.owedUp.length))
  next :
    q' = { q.at t with nd := { q.nd.setEntry t target none false with
        owedUp := q.nd.owedUp ++ if en.reach = .incomplete then [Up.unreachable target.toList] else []
        missedDeadline := m } }

theorem nsEnds_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {target : Ip6} :
    Link.Calls.Step c q (.nsEnds t target) q' ↔ ∃ m en, NsEnds c q t target m en q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, m, h6, en, h7, ⟨resolving, room, next⟩ | ⟨probing, next⟩⟩
    · exact ⟨m, en, h0, h1, h2, h3, h4, h5, h6, h7, fun _ => room, by rw [next, ite_eq_left resolving]; rfl⟩
    · exact ⟨m, en, h0, h1, h2, h3, h4, h5, h6, h7, fun resolving => absurd resolving probing,
        by rw [next, ite_eq_right probing, List.append_nil]; rfl⟩
  · rintro ⟨m, en, h0, h1, h2, h3, h4, h5, h6, h7, room, next⟩
    refine ⟨h0, h1, h2, h3, h4, h5, m, h6, en, h7, ?_⟩
    by_cases resolving : en.reach = .incomplete
    · exact .inl ⟨resolving, room resolving, by rw [next, ite_eq_left resolving]; rfl⟩
    · exact .inr ⟨resolving, by rw [next, ite_eq_right resolving, List.append_nil]; rfl⟩

/-- The facts of `Link.Calls.Step` at `.dadNs`, by name. -/
structure DadNs (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (d : Dad) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  test_eq : q.nd.test a = some d
  sent_lt : d.sent < c.transmits
  due_le :
    let due := max (match (generalizing := false) (q.nd.dadTimes a).getLast? with
    | none => q.nd.started a
    | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt a); due ≤ t
  src_eq : ip.src = unspecified
  dst_eq : ip.dst = solicitedNode a
  enhanced_opts :
    c.enhancedDad = true → opts = dadNonceOptions (q.nd.dadNonce a)
  encodes : EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none (.ns a) opts ip icmp r w
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { q.nd.setTest a { d with sent := d.sent + 1 } with
        dadTimes := fun x => if x = a then q.nd.dadTimes x ++ [t] else q.nd.dadTimes x
        dadRefused := fun x => if x = a then none else q.nd.dadRefused x
        missedDeadline := m } }

theorem dadNs_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.Step c q (.dadNs t a opts ip icmp r w) q' ↔ ∃ d m, DadNs c q t a opts ip icmp r w d m q' := by
  constructor
  · rintro ⟨h0, h1, h2, d, h3, h4, h5, h6, h7, hopt, h8, m, h9, h10⟩
    exact ⟨d, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hopt, h8, h9, h10⟩⟩
  · rintro ⟨d, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, hopt, h8, h9, h10⟩⟩
    exact ⟨h0, h1, h2, d, h3, h4, h5, h6, h7, hopt, h8, m, h9, h10⟩

/-- The facts of `Link.Calls.Step` at `.dadEnd`, by name. -/
structure DadEnd (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (d : Dad) (n' : NdState) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  test_eq : q.nd.test a = some d
  done : dadDone c.transmits q.nd.vars.retransTimer ((q.nd.dadTimes a).getLast?.getD 0) t d = .unique
  ends : q.nd.Ends c a .unique n'
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { n' with
        dadFinished := n'.dadFinished ++ [t]
        missedDeadline := n'.missedDeadline || m } }

theorem dadEnd_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6} :
    Link.Calls.Step c q (.dadEnd t a) q' ↔ ∃ d n' m, DadEnd c q t a d n' m q' := by
  constructor
  · rintro ⟨h0, d, h1, h2, n', m, h3, h4, h5⟩
    exact ⟨d, n', m, ⟨h0, h1, h2, h3, h4, h5⟩⟩
  · rintro ⟨d, n', m, ⟨h0, h1, h2, h3, h4, h5⟩⟩
    exact ⟨h0, d, h1, h2, n', m, h3, h4, h5⟩

/-- The facts of `Link.Calls.Step` at `.rs`, by name. -/
structure Rs (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  rs_times :
    (∃ e, (q.nd.enabled = some e ∨ e ∈ q.nd.dadFinished) ∧
        RsTimes e (q.nd.rs ++ [t]) q.nd.ras)
  dst_eq : ip.dst = allRouters
  encodes : EncodesInEthernetUpTo c.deviceMtu (q.nd.sender c) .none .rs opts ip icmp r w
  missed : missedAt c q.nd t m
  next : q' = { q.at t with nd := { q.nd with rs := q.nd.rs ++ [t], missedDeadline := m } }

theorem rs_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.Step c q (.rs t opts ip icmp r w) q' ↔ ∃ m, Rs c q t opts ip icmp r w m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, m, h6, h7⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h5, m, h6, h7⟩

/-- The facts of `Link.Calls.Step` at `.nud`, by name. -/
structure Nud (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (ev : Event)
    (router : Option Ip6) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  kind :
    (ev = .reachableTimeout ∨ ev = .delayTimeout ∨
        (ev = .retransTimeout (q.nd.sent a) ∧
          (q.nd.cache a).any (fun en => en.reach == .incomplete || en.reach == .probe) = true ∧
          (a, .multicastNs) ∉ q.nd.owedNs ∧ (a, .unicastNs) ∉ q.nd.owedNs))
  timer : TimerAfter q.nd.vars.reachableTime q.nd.vars.retransTimer (q.nd.since a) ev t
  missed : missedAt c q.nd t m
  selects : q.nd.passesRouter c.resolutionOwedUp a ev = true →
    (q.nd.passedNud c t a ev).DefaultRouter router
  next : q' = { q.at t with nd := { q.nd.afterNud c t a ev router with missedDeadline := m } }

/-- The state after a neighbor timer: `applyNud`'s, with at most where
selection in turn starts, what is owed to IP and the router IP was told of
changed. -/
theorem Nud.next_applyNud {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6}
    {ev : Event} {router : Option Ip6} {m : Bool} (h : Nud c q t a ev router m q') :
    ∃ k o r, q' = { q.at t with nd :=
      { q.nd.applyNud c.resolutionOwedUp c.unreachableMs t a ev with
        routerNext := k, owedUp := o, routerTold := r, missedDeadline := m } } := by
  obtain ⟨k, o, r, e⟩ := q.nd.afterNud_eq c t a ev router
  exact ⟨k, o, r, by rw [h.next, e]⟩

/-- The state after a neighbor timer that passes over no router. -/
theorem Nud.next_of_not_passes {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6}
    {ev : Event} {router : Option Ip6} {m : Bool} (h : Nud c q t a ev router m q')
    (np : q.nd.passesRouter c.resolutionOwedUp a ev = false) :
    q' = { q.at t with nd :=
      { q.nd.applyNud c.resolutionOwedUp c.unreachableMs t a ev with missedDeadline := m } } := by
  rw [h.next, Link.Calls.NdState.afterNud_of_not_passes _ np]

theorem nud_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6} {ev : Event}
    {router : Option Ip6} :
    Link.Calls.Step c q (.nud t a ev router) q' ↔ ∃ m, Nud c q t a ev router m q' := by
  constructor
  · rintro ⟨h0, h1, h2, m, h3, h4, h5⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5⟩⟩
    exact ⟨h0, h1, h2, m, h3, h4, h5⟩

/-- The facts of `Link.Calls.Step` at `.resolve`, by name. -/
structure Resolve (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  uncached : q.nd.cache a = none
  not_cooling : ¬ q.nd.CoolingDown a t
  resolution_room : q.nd.resolutionSerial < 2 ^ 64 - 1
  specified : isUnspecified a = false
  not_loopback : isLoopback a = false
  not_multicast : isMulticast a = false
  missed : missedAt c q.nd t m
  next :
    let r := nudStep none (.send (q.nd.routers a).isSome)
    q' = { q.at t with nd := { (q.nd.setEntry t a r.1 false).act a r.2 with missedDeadline := m } }

theorem resolve_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6} :
    Link.Calls.Step c q (.resolve t a) q' ↔ ∃ m, Resolve c q t a m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, room, h5, h6, h7, m, h8, h9⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, room, h5, h6, h7, h8, h9⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, room, h5, h6, h7, h8, h9⟩⟩
    exact ⟨h0, h1, h2, h3, h4, room, h5, h6, h7, m, h8, h9⟩

/-- The facts of `Link.Calls.Step` at `.send6`, by name. -/
structure Send6 (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (f : StackBoundary.Frame) (hop : Ip6) (r : Request) (w : Bytes) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  hop_eq : hop.toList = f.nextHop
  reach_fresh :
    (∀ en, q.nd.cache hop = some en → en.reach = .reachable →
        t < q.nd.since hop + q.nd.vars.reachableTime)
  src_eq : r.src = c.station.recog.station
  untagged : r.tag = none
  encodes : Ipv6EncodesUpTo c.deviceMtu q.nd.vars.linkMtu hop f.bytes r w
  missed : missedAt c q.nd t m
  next :
    let dst := ip6At f.bytes 24
    let qt := { q.at t with nd := { q.nd with missedDeadline := m } }
    let q₁ := if isMulticast hop || isMulticast dst || isUnspecified dst then qt
      else { qt with nd := { qt.nd with dest := qt.nd.dest.sent dst hop } }
    if isMulticast hop then q' = q₁ else
    ∃ en m', q.nd.cache hop = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some m' ∧
      r.dst = m' ∧
      let s := nudStep (some en) (.send en.isRouter)
      q' = { q₁ with nd := (q₁.nd.setEntry t hop s.1 false).act hop s.2 }

theorem send6_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {f : StackBoundary.Frame} {hop : Ip6} {r : Request} {w : Bytes} :
    Link.Calls.Step c q (.send6 t f hop r w) q' ↔ ∃ m, Send6 c q t f hop r w m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, m, h8, h9⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, m, h8, h9⟩

/-- The facts of `Link.Calls.Step` at `.collect`, by name. -/
structure Collect (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (en : Entry) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  not_router : (q.nd.routers a).isNone = true
  cache_eq : q.nd.cache a = some en
  collectable : en.reach ≠ .incomplete
  missed : missedAt c q.nd t m
  next : q' = { q.at t with nd := { q.nd.setEntry t a none false with missedDeadline := m } }

theorem collect_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6} :
    Link.Calls.Step c q (.collect t a) q' ↔ ∃ en m, Collect c q t a en m q' := by
  constructor
  · rintro ⟨h0, hRouter, en, m, h1, h2, h3, h4⟩
    exact ⟨en, m, ⟨h0, hRouter, h1, h2, h3, h4⟩⟩
  · rintro ⟨en, m, ⟨h0, hRouter, h1, h2, h3, h4⟩⟩
    exact ⟨h0, hRouter, en, m, h1, h2, h3, h4⟩

/-- The facts of `Link.Calls.Step` at `.retargetNa`, by name. -/
structure RetargetNa (c : Link.Calls.Config) (q : Link.Calls.State) (s : Solicited) (mac : Mac)
    (pre post : List Solicited) (q' : Link.Calls.State) : Prop where
  known_only : c.answerOnlyKnownNs = true
  ipv6_on : q.nd.ipv6Disabled = false
  owed_split : q.nd.owedNa = pre ++ s :: post
  specified : isUnspecified s.ip.src = false
  resolved : ∃ en, q.nd.cache s.ip.src = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some mac
  next : q' = { q with nd := { q.nd with
      owedNa := pre ++ { s with replyMac := some mac } :: post } }

theorem retargetNa_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {s : Solicited} {mac : Mac} :
    Link.Calls.Step c q (.retargetNa s mac) q' ↔ ∃ pre post, RetargetNa c q s mac pre post q' := by
  constructor
  · rintro ⟨h1, h2, pre, post, h3, h5, h6, h7⟩
    exact ⟨pre, post, ⟨h1, h2, h3, h5, h6, h7⟩⟩
  · rintro ⟨pre, post, ⟨h1, h2, h3, h5, h6, h7⟩⟩
    exact ⟨h1, h2, pre, post, h3, h5, h6, h7⟩

/-- The facts of `Link.Calls.Step` at `.evict`, by name. -/
structure Evict (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (claim : EvictClaim) (a : Ip6)
    (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  enabled : c.allowClaimEviction = true
  not_router : (q.nd.routers a).isNone = true
  claim_allowed : claim.Allowed q.nd a
  missed : missedAt c q.nd t m
  body : claim.Removes c q t a m q'

theorem evict_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {claim : EvictClaim} {a : Ip6} :
    Link.Calls.Step c q (.evict t claim a) q' ↔ ∃ m, Evict c q t claim a m q' := by
  constructor
  · rintro ⟨clock, enabled, unlisted, claimAllowed, m, missed, body⟩
    exact ⟨m, ⟨clock, enabled, unlisted, claimAllowed, missed, body⟩⟩
  · rintro ⟨m, ⟨clock, enabled, unlisted, claimAllowed, missed, body⟩⟩
    exact ⟨clock, enabled, unlisted, claimAllowed, m, missed, body⟩

/-- Eviction advances the clock and preserves IPv4 failures and DAD nonces. -/
theorem Evict.frame {c : Config} {q q' : State} {t : Nat} {claim : EvictClaim}
    {a : Ip6} {m : Bool} (h : Evict c q t claim a m q') :
    q'.arp.clock = t ∧ q'.failed4 = q.failed4 ∧ q'.nd.dadNonce = q.nd.dadNonce ∧
      q'.nd.deferrals = q.nd.deferrals := by
  have body := h.body
  cases claim with
  | peer => rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | send =>
    rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩
  | router =>
    rcases body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl⟩

/-- Evicting an entry leaves the next resolution serial intact. -/
theorem Evict.keeps_resolution_serial {c : Config} {q q' : State} {t : Nat}
    {claim : EvictClaim} {a : Ip6} {m : Bool} (h : Evict c q t claim a m q') :
    q'.nd.resolutionSerial = q.nd.resolutionSerial := by
  have body := h.body
  cases claim with
  | peer => rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [NdState.setEntry]
  | send =>
    rcases body with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [NdState.setEntry]
  | router =>
    rcases body with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
      simp [NdState.setEntry]

/-- The facts of `Link.Calls.Step` at `.collectRouter`, by name. -/
structure CollectRouter (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (router : Option Ip6) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  others_live :
    (∃ r₁ r₂, r₁ ≠ r₂ ∧ r₁ ≠ a ∧ r₂ ≠ a ∧
        (q.nd.routers r₁).any (t < ·) = true ∧ (q.nd.routers r₂).any (t < ·) = true)
  missed : missedAt c q.nd t m
  next : ∃ n',
    ({ q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := Link.Calls.unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m } : Link.Calls.NdState).RoutersChanged c.maxOwedUp router n' ∧
    q' = { q.at t with nd := n' }

/-- The state after `CollectRouter`: the router taken off, and only what is owed
to IP and the router IP was told of changed besides. -/
theorem CollectRouter.next_eq {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6}
    {router : Option Ip6} {m : Bool} (h : CollectRouter c q t a router m q') : ∃ o r, q' = { q.at t with nd := { q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := Link.Calls.unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m
        owedUp := o
        routerTold := r } } := by
  obtain ⟨n', hn', rfl⟩ := h.next
  obtain ⟨o, r, rfl⟩ := hn'.eq
  exact ⟨o, r, rfl⟩

theorem collectRouter_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6}
    {router : Option Ip6} :
    Link.Calls.Step c q (.collectRouter t a router) q' ↔ ∃ m, CollectRouter c q t a router m q' := by
  constructor
  · rintro ⟨h0, h1, m, h2, h3⟩
    exact ⟨m, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨h0, h1, m, h2, h3⟩

/-- The facts of `Link.Calls.Step` at `.routerExpires`, by name. -/
structure RouterExpires (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (router : Option Ip6) (d : Nat) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  router_eq : q.nd.routers a = some d
  expired : d ≤ t
  missed : missedAt c q.nd t m
  next : ∃ n',
    ({ q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := Link.Calls.unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m } : Link.Calls.NdState).RoutersChanged c.maxOwedUp router n' ∧
    q' = { q.at t with nd := n' }

/-- The state after `RouterExpires`: the router taken off, and only what is owed
to IP and the router IP was told of changed besides. -/
theorem RouterExpires.next_eq {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6}
    {router : Option Ip6} {d : Nat} {m : Bool} (h : RouterExpires c q t a router d m q') : ∃ o r, q' = { q.at t with nd := { q.nd with
        routers := fun x => if x = a then none else q.nd.routers x
        routerPlaces := Link.Calls.unlistRouter q.nd.routerPlaces a
        dest := q.nd.dest.dropRouter a
        missedDeadline := m
        owedUp := o
        routerTold := r } } := by
  obtain ⟨n', hn', rfl⟩ := h.next
  obtain ⟨o, r, rfl⟩ := hn'.eq
  exact ⟨o, r, rfl⟩

theorem routerExpires_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6}
    {router : Option Ip6} :
    Link.Calls.Step c q (.routerExpires t a router) q' ↔ ∃ d m, RouterExpires c q t a router d m q' := by
  constructor
  · rintro ⟨h0, d, h1, h2, m, h3, h4⟩
    exact ⟨d, m, ⟨h0, h1, h2, h3, h4⟩⟩
  · rintro ⟨d, m, ⟨h0, h1, h2, h3, h4⟩⟩
    exact ⟨h0, d, h1, h2, m, h3, h4⟩

/-- The facts of `Link.Calls.Step` at `.age`, by name. -/
structure Age (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (own' : List OwnAddress) (reports : List StackBoundary.AddressReport) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ages : Ages t q.nd.own own' reports
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { q.nd with
        own := own'
        owedNa := filterAssignedNa own' q.nd.owedNa
        owedUp := pushOwedUp c.maxOwedUp q.nd.owedUp (reports.map Up.report)
        missedDeadline := m } }

theorem age_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {own' : List OwnAddress} {reports : List StackBoundary.AddressReport} :
    Link.Calls.Step c q (.age t own' reports) q' ↔ ∃ m, Age c q t own' reports m q' := by
  constructor
  · rintro ⟨h0, h1, m, h2, h3⟩
    exact ⟨m, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨h0, h1, m, h2, h3⟩


end LinkStep
