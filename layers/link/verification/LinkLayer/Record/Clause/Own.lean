import RfcFormLinkCalls

/-! # The clauses of `Link.Calls.StepOwn`, by name

As `LinkStep` (`Record/Clause/Calls.lean`), for the link's own frames the
layer below refused: one structure per clause with more than four facts and
witnesses, and `<clause>_iff`. -/

set_option autoImplicit false

open Machines Aeneas.Std
open Link Link.Calls Link.Eth Link.Nd Link.Nd.Host

namespace LinkStepOwn

/-- The facts of `Link.Calls.StepOwn` at `.reply`, by name. -/
structure ArpReply (c : Link.Calls.Config) (q : Link.Calls.State) (r : Request) (w : Bytes) (arp' : Station.State) (m : Bool) (q' : Link.Calls.State) : Prop where
  station : Station.Step (q.station c) q.arp (.reply r w) arp'
  missed_kept : m = q.nd.missedDeadline
  next : q' = { q with arp := arp', nd := { q.nd with missedDeadline := m } }
  ethernet : c.bareIp = false

theorem reply_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {r : Request} {w : Bytes} :
    Link.Calls.StepOwn c q (.reply r w) q' ↔ ∃ arp' m, ArpReply c q r w arp' m q' := by
  constructor
  · rintro ⟨arp', m, h0, h1, h2, h3⟩
    exact ⟨arp', m, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨arp', m, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨arp', m, h0, h1, h2, h3⟩

/-- The facts of `Link.Calls.StepOwn` at `.request`, by name. -/
structure ArpRequest (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (target : Bytes) (req : Arp.Packet) (r : Request) (w : Bytes) (arp' : Station.State) (m : Bool) (q' : Link.Calls.State) : Prop where
  station : Station.Step (q.station c) q.arp (.request t target req r w) arp'
  missed : missedAt c q.nd t m
  next : q' = { q with arp := arp', nd := { q.nd with missedDeadline := m } }
  ethernet : c.bareIp = false

theorem request_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {target : Bytes} {req : Arp.Packet} {r : Request} {w : Bytes} :
    Link.Calls.StepOwn c q (.request t target req r w) q' ↔ ∃ arp' m, ArpRequest c q t target req r w arp' m q' := by
  constructor
  · rintro ⟨arp', m, h0, h1, h2, h3⟩
    exact ⟨arp', m, ⟨h0, h1, h2, h3⟩⟩
  · rintro ⟨arp', m, ⟨h0, h1, h2, h3⟩⟩
    exact ⟨arp', m, h0, h1, h2, h3⟩

/-- The facts of `Link.Calls.StepOwn` at `.na`, by name. -/
structure Na (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (s : Solicited) (reply : Reply) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (pre : List Solicited) (post : List Solicited) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  owed_split : q.nd.owedNa = pre ++ s :: post
  missed : missedAt c q.nd t m
  answers :
    Answers false c.station.recog.station (fun a => q.nd.own.any fun o => o.address == a && o.anycast)
        (fun _ => false) [(s.received, s.ip.src, s.ip.dst, s.target)] [(t, reply)]
  encodes :
    EncodesInEthernet (q.nd.sender c) (.answers s.ip s.icmp)
        (.na reply.router reply.solicited reply.override reply.target) opts ip icmp r w
  dst_eq : ip.dst = reply.destination
  unicast_resolved :
    (isMulticast ip.dst = false → ∃ en m, q.nd.cache ip.dst = some en ∧
        en.reach ≠ .incomplete ∧ en.linkAddr = some m ∧ r.dst = m)
  tlla : hasOption opts optTargetLinkAddr = reply.tlla.isSome
  next : q' = { q.at t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := m } }

theorem na_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {s : Solicited} {reply : Reply} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.StepOwn c q (.na t s reply opts ip icmp r w) q' ↔ ∃ pre post m, Na c q t s reply opts ip icmp r w pre post m q' := by
  constructor
  · rintro ⟨h0, h1, h2, pre, post, m, h3, h4, h5, h6, h7, h8, h9, h10⟩
    exact ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
  · rintro ⟨pre, post, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩⟩
    exact ⟨h0, h1, h2, pre, post, m, h3, h4, h5, h6, h7, h8, h9, h10⟩

/-- The facts of `Link.Calls.StepOwn` at `.ns`, by name. -/
structure Ns (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (target : Ip6) (act : Action) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  owed : (target, act) ∈ q.nd.owedNs
  addressed : NsAddressed q.nd target act ip r
  spacing : NsSpacing q.nd.vars.retransTimer ((q.nd.nsTimes target).getLast?.toList ++ [t])
  encodes : EncodesInEthernet (q.nd.sender c) .none (.ns target) opts ip icmp r w
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { q.nd with
        owedNs := q.nd.owedNs.erase (target, act)
        nsTimes := fun x => if x = target then q.nd.nsTimes x ++ [t] else q.nd.nsTimes x
        sent := fun x => if x = target then q.nd.sent x + 1 else q.nd.sent x
        since := fun x => if x = target then t else q.nd.since x
        missedDeadline := m } }

theorem ns_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {target : Ip6} {act : Action} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.StepOwn c q (.ns t target act opts ip icmp r w) q' ↔ ∃ m, Ns c q t target act opts ip icmp r w m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, m, h7, h8⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h5, h6, m, h7, h8⟩

/-- The facts of `Link.Calls.StepOwn` at `.dadNs`, by name. -/
structure DadNs (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (a : Ip6) (d : Dad) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  test_eq : q.nd.test a = some d
  sent_lt : d.sent < c.transmits
  due_le :
    let due := max (match (generalizing := false) (q.nd.dadTimes a).getLast? with
    | none => q.nd.started a
    | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt a); due ≤ t
  missed : missedAt c q.nd t m
  next :
    q' = { q.at t with nd := { q.nd with
        dadRefused := fun x => if x = a then some t else q.nd.dadRefused x
        missedDeadline := m } }

theorem dadNs_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {a : Ip6} :
    Link.Calls.StepOwn c q (.dadNs t a) q' ↔ ∃ d m, DadNs c q t a d m q' := by
  constructor
  · rintro ⟨h0, h1, h2, d, h3, h4, h5, m, h6, h7⟩
    exact ⟨d, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
  · rintro ⟨d, m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
    exact ⟨h0, h1, h2, d, h3, h4, h5, m, h6, h7⟩

/-- The facts of `Link.Calls.StepOwn` at `.rs`, by name. -/
structure Rs (c : Link.Calls.Config) (q : Link.Calls.State) (t : Nat) (opts : List RawOption) (ip : IpFields) (icmp : Bytes) (r : Request) (w : Bytes) (m : Bool) (q' : Link.Calls.State) : Prop where
  clock_le : q.arp.clock ≤ t
  ethernet : c.bareIp = false
  ipv6_on : q.nd.ipv6Disabled = false
  rs_times :
    (∃ e, (q.nd.enabled = some e ∨ e ∈ q.nd.dadFinished) ∧
        RsTimes e (q.nd.rs ++ [t]) q.nd.ras)
  dst_eq : ip.dst = allRouters
  encodes : EncodesInEthernet (q.nd.sender c) .none .rs opts ip icmp r w
  missed : missedAt c q.nd t m
  next : q' = { q.at t with nd := { q.nd with rs := q.nd.rs ++ [t], missedDeadline := m } }

theorem rs_iff {c : Link.Calls.Config} {q q' : Link.Calls.State} {t : Nat} {opts : List RawOption} {ip : IpFields} {icmp : Bytes} {r : Request} {w : Bytes} :
    Link.Calls.StepOwn c q (.rs t opts ip icmp r w) q' ↔ ∃ m, Rs c q t opts ip icmp r w m q' := by
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, m, h6, h7⟩
    exact ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
  · rintro ⟨m, ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩⟩
    exact ⟨h0, h1, h2, h3, h4, h5, m, h6, h7⟩


end LinkStepOwn
