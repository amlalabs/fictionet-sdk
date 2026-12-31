import RfcFormIpHost
import IpLayer.Lemmas.SpecFields.HostPaths
import IpLayer.Lemmas.SpecFields.MaySend

/-! # Named views of `Whole.Step`: sending events

One view per clause of `Whole.Step` for `send4`, `send4Unsent`, `send4Refused`,
`send6`, `send6Unsent`, `send6Refused`, `out`, `outUnsent` and `outTooBig`: `Step<Event>Facts`, with
`step_<event>_facts` and `Step<Event>Facts.step`. Each view is a structure
with one named field per conjunct of the spec's definition, in the spec's
order and with the spec's text, and the two theorems between them; proofs read
the facts by name. -/

set_option autoImplicit false

open Machines

namespace FictionetSpec.Ip.Host.Whole

open FictionetSpec.Ip (Ipv4Datagram Icmp4Action Icmp6Action Icmp4ErrorContext Ipv4Arrival
  Ipv6Arrival Icmp4ErrorResponse Icmp6ReportFor Icmp6RejectionReport Icmp4AllowedAction
  Icmp6AllowedAction Icmp4Cause Icmp6Cause Ipv4Encodes Ipv6Encodes Ipv6Error ipv4Meaning
  icmp4Meaning Ipv4IdentificationUniqueEach Ipv6IdentificationCounted Ipv6Split
  Ipv6Fragmentation Ipv6Parts natBytes)

/-- The facts of a `send4` step (RFC 791 3.2, RFC 1122 3.3, RFC 6864), by name. -/
structure StepSend4Facts (cfg : HostConfig) (q : State) (now clockMs : Nat) (req : Send)
    (r : Ipv4SendResult) (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult)
    (q' : State) (paths : HostPaths) : Prop where
  not_local_error : r ≠ .localError
  send : SendAtCachedLimit4 cfg q.paths q.pmtu4 now clockMs req r paths
  hands_link : HandsLink4 cfg r frames
  result_up : SendResultUp4 cfg q.paths clockMs req r u
  ident_unique :
    let added := match (generalizing := false) r with
      | .sent _ (d0 :: _) => [(now, cfg.mdl, d0)]
      | _ => []
    let sent4' := q.sent4 ++ added
    Ipv4IdentificationUniqueEach sent4'
  state_eq :
    let added := match (generalizing := false) r with
      | .sent _ (d0 :: _) => [(now, cfg.mdl, d0)]
      | _ => []
    let sent4' := q.sent4 ++ added
    q' = { q with paths := paths, sent4 := sent4' }

/-- `Step` on `.send4`, read by name. -/
theorem step_send4_facts {cfg : HostConfig} {ch : Choices} {q : State} {now clockMs : Nat}
    {req : Send} {r : Ipv4SendResult} {frames : List StackBoundary.Frame}
    {u : StackBoundary.SendResult} {q' : State}
    (hview : Step cfg ch q (.send4 now clockMs req r frames u) q') :
    ∃ (paths : HostPaths), StepSend4Facts cfg q now clockMs req r frames u q' paths := by
  obtain ⟨x_not_local_error, x_paths, x_send, x_hands_link, x_result_up, x_ident_unique,
      x_state_eq⟩ := hview
  exact ⟨x_paths, x_not_local_error, x_send, x_hands_link, x_result_up, x_ident_unique, x_state_eq⟩

/-- `Step` on `.send4`, from its named facts. -/
theorem StepSend4Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now clockMs : Nat}
    {req : Send} {r : Ipv4SendResult} {frames : List StackBoundary.Frame}
    {u : StackBoundary.SendResult} {q' : State} {paths : HostPaths}
    (hview : StepSend4Facts cfg q now clockMs req r frames u q' paths) :
    Step cfg ch q (.send4 now clockMs req r frames u) q' := by
  obtain ⟨x_not_local_error, x_send, x_hands_link, x_result_up, x_ident_unique, x_state_eq⟩ := hview
  exact ⟨x_not_local_error, paths, x_send, x_hands_link, x_result_up, x_ident_unique, x_state_eq⟩

/-- The facts of a `send4Unsent` step (RFC 1122 3.2.2), by name: for every
payload of the request's length. -/
structure StepSend4UnsentFacts (cfg : HostConfig) (q : State) (now clockMs : Nat)
    (req : SendRequest) (nextHop : List UInt8) (bytes tos : Nat) (q' : State) : Prop where
  every_payload : ∀ payload : List UInt8, payload.length = req.length →
    let req := req.send payload
    Ipv4Send cfg q.paths now clockMs req .localError q.paths ∧
    SendResultUp4 cfg q.paths clockMs req .localError (.refused .localNetwork) ∧
    FirstHop cfg q.paths (sendKey req) nextHop ∧
    (∃ d, Ipv4Built cfg clockMs req d ∧ bytes = d.header.totalLength.toNat ∧ tos = req.tos)
  within : bytes ≤ cfg.mtu4
  state_eq : q' = q

/-- `Step` on `.send4Unsent`, read by name. -/
theorem step_send4_unsent_facts {cfg : HostConfig} {ch : Choices} {q : State} {now clockMs : Nat}
    {req : SendRequest} {why : StackBoundary.SendRefusal} {nextHop : List UInt8} {bytes tos : Nat}
    {q' : State}
    (hview : Step cfg ch q (.send4Unsent now clockMs req why nextHop bytes tos) q') :
    StepSend4UnsentFacts cfg q now clockMs req nextHop bytes tos q' := by
  obtain ⟨x_every_payload, x_within, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_within, x_state_eq⟩

/-- `Step` on `.send4Unsent`, from its named facts. -/
theorem StepSend4UnsentFacts.step {cfg : HostConfig} {ch : Choices} {q : State}
    {now clockMs : Nat} {req : SendRequest} {why : StackBoundary.SendRefusal} {nextHop : List UInt8}
    {bytes tos : Nat} {q' : State}
    (hview : StepSend4UnsentFacts cfg q now clockMs req nextHop bytes tos q') :
    Step cfg ch q (.send4Unsent now clockMs req why nextHop bytes tos) q' := by
  obtain ⟨x_every_payload, x_within, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_within, x_state_eq⟩

/-- The facts of a `send4Refused` step (RFC 791 3.3, RFC 1122 3.4), by name: for
every payload of the request's length. -/
structure StepSend4RefusedFacts (cfg : HostConfig) (q : State) (now clockMs : Nat)
    (req : SendRequest) (why : StackBoundary.SendRefusal) (q' : State) : Prop where
  every_payload : ∀ payload : List UInt8, payload.length = req.length →
    let req := req.send payload
    SendAtCachedLimit4 cfg q.paths q.pmtu4 now clockMs req .refused q.paths ∧
    SendResultUp4 cfg q.paths clockMs req .refused (.refused why)
  ident_unique : Ipv4IdentificationUniqueEach q.sent4
  state_eq : q' = q

/-- `Step` on `.send4Refused`, read by name. -/
theorem step_send4_refused_facts {cfg : HostConfig} {ch : Choices} {q : State}
    {now clockMs : Nat} {req : SendRequest} {why : StackBoundary.SendRefusal} {q' : State}
    (hview : Step cfg ch q (.send4Refused now clockMs req why) q') :
    StepSend4RefusedFacts cfg q now clockMs req why q' := by
  obtain ⟨x_every_payload, x_ident_unique, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_ident_unique, x_state_eq⟩

/-- `Step` on `.send4Refused`, from its named facts. -/
theorem StepSend4RefusedFacts.step {cfg : HostConfig} {ch : Choices} {q : State}
    {now clockMs : Nat} {req : SendRequest} {why : StackBoundary.SendRefusal} {q' : State}
    (hview : StepSend4RefusedFacts cfg q now clockMs req why q') :
    Step cfg ch q (.send4Refused now clockMs req why) q' := by
  obtain ⟨x_every_payload, x_ident_unique, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_ident_unique, x_state_eq⟩

/-- The facts of a `send6` step (RFC 8200 3, 4.5, 5; RFC 6980 5), by name. -/
structure StepSend6Facts (cfg : HostConfig) (q : State) (now : Nat) (req : Send)
    (frames : List StackBoundary.Frame) (u : StackBoundary.SendResult) (q' : State)
    (paths : HostPaths)
    (sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)) : Prop where
  ipv6 : req.ipv6 = true
  not_local_refused : u ≠ .refused .localNetwork
  result_up : SendResultUp6 (q.cfg6 cfg) q.paths req frames u
  df_honored : Ipv6DontFragmentHonored req frames u
  nd_no_fragment : Ipv6NdNoFragment req frames
  frames_sent : ((frames = [] ∧ paths = q.paths ∧ sent6Frag' = q.sent6Frag) ∨
                 (∃ f, frames = [f] ∧ Sends6 cfg req f ∧ HandsLink6 (q.cfg6 cfg) q.paths now f paths ∧
                   sent6Frag' = q.sent6Frag) ∨
                 (req.dontFragment = false ∧ neighborMessage6 req = false ∧
                   ∃ (f0 : StackBoundary.Frame) (ident : BitVec 32) (upperLen : Nat)
                     (parts : Ipv6Parts) (pkts : List FictionetSpec.Ip.Bytes),
                     Sends6 cfg req f0 ∧
                     Ipv6Split (protocolConfig6 cfg) upperLen f0.bytes parts ∧
                     Ipv6Fragmentation (min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (sendKey req)))
                       ident parts pkts ∧
                     frames.length = pkts.length ∧
                     (∀ p ∈ pkts.zip frames, p.2.bytes = p.1 ∧ p.2.tos = trafficClass6 p.1 ∧
                       HandsLink6 (q.cfg6 cfg) q.paths now p.2 paths) ∧
                     sent6Frag' = q.sent6Frag ++
                       [(now, addr6 req.source, addr6 req.destination, ident, f0.bytes)] ∧
                     Ipv6IdentificationCounted cfg.mdl sent6Frag'))
  state_eq :
    let added := frames.map (fun f => (source6 f.bytes, destination6 f.bytes))
    q' = { q with paths := paths, sent6 := q.sent6 ++ added, sent6Frag := sent6Frag' }

/-- `Step` on `.send6`, read by name. -/
theorem step_send6_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat} {req : Send}
    {frames : List StackBoundary.Frame} {u : StackBoundary.SendResult} {q' : State}
    (hview : Step cfg ch q (.send6 now req frames u) q') :
    ∃ (paths : HostPaths)
        (sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)),
        StepSend6Facts cfg q now req frames u q' paths sent6Frag' := by
  obtain ⟨x_ipv6, x_not_local_refused, x_result_up, x_df_honored, x_nd_no_fragment, x_paths,
      x_sent6Frag', x_frames_sent, x_state_eq⟩ := hview
  exact ⟨x_paths, x_sent6Frag', x_ipv6, x_not_local_refused, x_result_up, x_df_honored,
      x_nd_no_fragment, x_frames_sent, x_state_eq⟩

/-- `Step` on `.send6`, from its named facts. -/
theorem StepSend6Facts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat} {req : Send}
    {frames : List StackBoundary.Frame} {u : StackBoundary.SendResult} {q' : State}
    {paths : HostPaths}
    {sent6Frag' : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × FictionetSpec.Ip.Bytes)}
    (hview : StepSend6Facts cfg q now req frames u q' paths sent6Frag') :
    Step cfg ch q (.send6 now req frames u) q' := by
  obtain ⟨x_ipv6, x_not_local_refused, x_result_up, x_df_honored, x_nd_no_fragment, x_frames_sent,
      x_state_eq⟩ := hview
  exact ⟨x_ipv6, x_not_local_refused, x_result_up, x_df_honored, x_nd_no_fragment, paths,
      sent6Frag', x_frames_sent, x_state_eq⟩

/-- The facts of a `send6Unsent` step, by name: for every payload of the
request's length. -/
structure StepSend6UnsentFacts (cfg : HostConfig) (q : State) (req : SendRequest)
    (nextHop : List UInt8) (bytes tos : Nat) (q' : State) : Prop where
  every_payload : ∀ payload : List UInt8, payload.length = req.length →
    let req := req.send payload
    req.ipv6 = true ∧
      SendResultUp6 (q.cfg6 cfg) q.paths req [] (.refused .localNetwork) ∧
      Ipv6DontFragmentHonored req [] (.refused .localNetwork) ∧
      FirstHop cfg q.paths (sendKey req) nextHop ∧
      (∃ f, Ipv6Built cfg req f ∧ bytes = f.bytes.length ∧ tos = req.tos)
  within : bytes ≤ (q.cfg6 cfg).mtu6
  state_eq : q' = q

/-- `Step` on `.send6Unsent`, read by name. -/
theorem step_send6_unsent_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {req : SendRequest} {why : StackBoundary.SendRefusal} {nextHop : List UInt8} {bytes tos : Nat}
    {q' : State}
    (hview : Step cfg ch q (.send6Unsent now req why nextHop bytes tos) q') :
    StepSend6UnsentFacts cfg q req nextHop bytes tos q' := by
  obtain ⟨x_every_payload, x_within, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_within, x_state_eq⟩

/-- `Step` on `.send6Unsent`, from its named facts. -/
theorem StepSend6UnsentFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {req : SendRequest} {why : StackBoundary.SendRefusal} {nextHop : List UInt8} {bytes tos : Nat}
    {q' : State}
    (hview : StepSend6UnsentFacts cfg q req nextHop bytes tos q') :
    Step cfg ch q (.send6Unsent now req why nextHop bytes tos) q' := by
  obtain ⟨x_every_payload, x_within, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_within, x_state_eq⟩

/-- The facts of a `send6Refused` step (RFC 8200 3, 4.5; RFC 6980 5), by name:
for every payload of the request's length. -/
structure StepSend6RefusedFacts (cfg : HostConfig) (q : State) (req : SendRequest)
    (why : StackBoundary.SendRefusal) (q' : State) : Prop where
  every_payload : ∀ payload : List UInt8, payload.length = req.length →
    let req := req.send payload
    req.ipv6 = true ∧ why ≠ .localNetwork ∧
      SendResultUp6 (q.cfg6 cfg) q.paths req [] (.refused why) ∧
      Ipv6DontFragmentHonored req [] (.refused why) ∧ Ipv6NdNoFragment req []
  state_eq : q' = q

/-- `Step` on `.send6Refused`, read by name. -/
theorem step_send6_refused_facts {cfg : HostConfig} {ch : Choices} {q : State}
    {req : SendRequest} {why : StackBoundary.SendRefusal} {q' : State}
    (hview : Step cfg ch q (.send6Refused req why) q') :
    StepSend6RefusedFacts cfg q req why q' := by
  obtain ⟨x_every_payload, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_state_eq⟩

/-- `Step` on `.send6Refused`, from its named facts. -/
theorem StepSend6RefusedFacts.step {cfg : HostConfig} {ch : Choices} {q : State}
    {req : SendRequest} {why : StackBoundary.SendRefusal} {q' : State}
    (hview : StepSend6RefusedFacts cfg q req why q') :
    Step cfg ch q (.send6Refused req why) q' := by
  obtain ⟨x_every_payload, x_state_eq⟩ := hview
  exact ⟨x_every_payload, x_state_eq⟩

/-- The facts of an `out` step (RFC 791 3.2, RFC 1122 3.3.1, RFC 8201 1), by name. -/
structure StepOutFacts (cfg : HostConfig) (ch : Choices) (q : State) (now : Nat)
    (f : StackBoundary.Frame) (q' : State) (rest : List StackBoundary.Frame)
    (paths : HostPaths) : Prop where
  owed_head : q.owed = f :: rest
  fits_link :
    let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
    f.bytes.length ≤ (if is6 then (q.cfg6 cfg).mtu6 else cfg.mtu4)
  fits_path :
    let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
    let k := if is6 then key6 f.bytes else key4 f.bytes
    f.bytes.length ≤ q.paths.sendLimit (q.cfg6 cfg) k
  first_hop :
    let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
    let k := if is6 then key6 f.bytes else key4 f.bytes
    OwedHop cfg (FirstHop cfg q.paths k) (laterFragment f) f f.nextHop
  same_way : SameWay q.owed
  cache :
    let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
    let k := if is6 then key6 f.bytes else key4 f.bytes
    if laterFragment f then paths = q.paths else CacheAfterSend cfg q.paths k f.nextHop paths
  next_state :
    let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
    if is6 then
      q' = { q with owed := rest, paths := paths,
                    sent6 := q.sent6 ++ [(source6 f.bytes, destination6 f.bytes)] }
    else
      ∃ d, ipv4Meaning f.bytes false ch.timestampOption = some d ∧
        let added := if d.header.fragmentOffset.toNat = 0 then [(now, cfg.mdl, d)] else []
        let sent4' := q.sent4 ++ added
        Ipv4IdentificationUniqueEach sent4' ∧
        q' = { q with owed := rest, paths := paths, sent4 := sent4' }

/-- `Step` on `.out`, read by name. -/
theorem step_out_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {f : StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.out now f) q') :
    ∃ (rest : List StackBoundary.Frame) (paths : HostPaths),
        StepOutFacts cfg ch q now f q' rest paths := by
  obtain ⟨x_rest, x_paths, x_owed_head, x_fits_link, x_fits_path, x_first_hop, x_same_way, x_cache,
      x_next_state⟩ := hview
  exact ⟨x_rest, x_paths, x_owed_head, x_fits_link, x_fits_path, x_first_hop, x_same_way, x_cache, x_next_state⟩

/-- `Step` on `.out`, from its named facts. -/
theorem StepOutFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {f : StackBoundary.Frame} {q' : State} {rest : List StackBoundary.Frame} {paths : HostPaths}
    (hview : StepOutFacts cfg ch q now f q' rest paths) :
    Step cfg ch q (.out now f) q' := by
  obtain ⟨x_owed_head, x_fits_link, x_fits_path, x_first_hop, x_same_way, x_cache, x_next_state⟩ := hview
  exact ⟨rest, paths, x_owed_head, x_fits_link, x_fits_path, x_first_hop, x_same_way, x_cache, x_next_state⟩

/-- The facts of an `outUnsent` step (RFC 1122 3.2.2), by name. -/
structure StepOutUnsentFacts (cfg : HostConfig) (q : State) (f : StackBoundary.Frame) (q' : State)
    (rest : List StackBoundary.Frame) : Prop where
  owed_head : q.owed = f :: rest
  first_hop :
    let is6 := decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6)
    let k := if is6 then key6 f.bytes else key4 f.bytes
    OwedHop cfg (FirstHop cfg q.paths k) (laterFragment f) f f.nextHop
  state_eq : q' = { q with owed := rest.dropWhile laterFragment }

/-- `Step` on `.outUnsent`, read by name. -/
theorem step_out_unsent_facts {cfg : HostConfig} {ch : Choices} {q : State}
    {f : StackBoundary.Frame} {why : StackBoundary.SendRefusal} {q' : State}
    (hview : Step cfg ch q (.outUnsent f why) q') :
    ∃ (rest : List StackBoundary.Frame), StepOutUnsentFacts cfg q f q' rest := by
  obtain ⟨x_rest, x_owed_head, x_first_hop, x_state_eq⟩ := hview
  exact ⟨x_rest, x_owed_head, x_first_hop, x_state_eq⟩

/-- `Step` on `.outUnsent`, from its named facts. -/
theorem StepOutUnsentFacts.step {cfg : HostConfig} {ch : Choices} {q : State}
    {f : StackBoundary.Frame} {why : StackBoundary.SendRefusal} {q' : State}
    {rest : List StackBoundary.Frame}
    (hview : StepOutUnsentFacts cfg q f q' rest) :
    Step cfg ch q (.outUnsent f why) q' := by
  obtain ⟨x_owed_head, x_first_hop, x_state_eq⟩ := hview
  exact ⟨rest, x_owed_head, x_first_hop, x_state_eq⟩

/-- The facts of an `outTooBig` step (RFC 8201 4, 5.4), by name. -/
structure StepOutTooBigFacts (cfg : HostConfig) (q : State) (f : StackBoundary.Frame) (q' : State)
    (rest : List StackBoundary.Frame) : Prop where
  owed_head : q.owed = f :: rest
  is_ipv6 : decide (f.bytes.length ≥ 40 ∧ FictionetSpec.Ip.byteAt f.bytes 0 / 16 = 6) = true
  too_big : min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (key6 f.bytes)) < f.bytes.length
  state_eq : q' = { q with owed := rest.dropWhile laterFragment }

/-- `Step` on `.outTooBig`, read by name. -/
theorem step_out_too_big_facts {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {f : StackBoundary.Frame} {q' : State}
    (hview : Step cfg ch q (.outTooBig now f) q') :
    ∃ (rest : List StackBoundary.Frame), StepOutTooBigFacts cfg q f q' rest := by
  obtain ⟨x_rest, x_owed_head, x_is_ipv6, x_too_big, x_state_eq⟩ := hview
  exact ⟨x_rest, x_owed_head, x_is_ipv6, x_too_big, x_state_eq⟩

/-- `Step` on `.outTooBig`, from its named facts. -/
theorem StepOutTooBigFacts.step {cfg : HostConfig} {ch : Choices} {q : State} {now : Nat}
    {f : StackBoundary.Frame} {q' : State} {rest : List StackBoundary.Frame}
    (hview : StepOutTooBigFacts cfg q f q' rest) :
    Step cfg ch q (.outTooBig now f) q' := by
  obtain ⟨x_owed_head, x_is_ipv6, x_too_big, x_state_eq⟩ := hview
  exact ⟨rest, x_owed_head, x_is_ipv6, x_too_big, x_state_eq⟩

/-- A successful send reads the restriction from the datagram built for
this exact request, including the sole zero-source initialization case. -/
theorem step_send4_source_readback {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now clockMs : Nat} {req : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame}
    (step : Step cfg ch q (.send4 now clockMs req (.sent hop wire) frames .sent) q') :
    (¬ (hostAddresses cfg).directedBroadcast (addr4 req.source)) ∨
    (req.initializing = true ∧ (addr4 req.source).toNat = 0 ∧
      v4IsLimitedBroadcast (addr4 req.destination) ∧ req.protocol = 17) := by
  obtain ⟨paths, facts⟩ := step_send4_facts step
  obtain ⟨keep, _, sent⟩ := facts.send
  obtain ⟨d, admissible, _⟩ := sent
  have fields := admissible.1.fields
  rcases fields.may_send.fields.source_ok with
    ⟨_, _, _, directed, _⟩ | ⟨initializing, zero, limited, protocol⟩
  · exact .inl (fields.src_eq ▸ directed)
  · exact .inr ⟨initializing, fields.src_eq ▸ zero, fields.dst_eq ▸ limited,
      fields.protocol_eq ▸ protocol⟩

/-- A nonzero source in a successful send cannot be a directed broadcast. -/
theorem step_send4_nonzero_source_not_directed {cfg : HostConfig} {ch : Choices} {q q' : State}
    {now clockMs : Nat} {req : Send} {hop : List UInt8} {wire : List Ipv4Datagram}
    {frames : List StackBoundary.Frame}
    (step : Step cfg ch q (.send4 now clockMs req (.sent hop wire) frames .sent) q')
    (nonzero : (addr4 req.source).toNat ≠ 0) :
    ¬ (hostAddresses cfg).directedBroadcast (addr4 req.source) :=
  (step_send4_source_readback step).elim id (fun init => False.elim (nonzero init.2.1))

#print axioms step_send4_source_readback
#print axioms step_send4_nonzero_source_not_directed

end FictionetSpec.Ip.Host.Whole
