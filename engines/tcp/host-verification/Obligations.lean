import Commands
import IpSteps

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_engine_tcp

namespace TcpHostProofs

variable {P B W : Type} {N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER : Usize}

variable {E : Env B W} {issSource : TcpSpec.IssSource}


/-- Host routing and service obligations. Concrete connection steps remain separate. -/
structure Obligations (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World W B)
    (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) : Prop where
  locate : ∀ m, ConnRel s h.protocol m → ∀ pair,
    ∃ cache, host.TcpHost.locate ip asRef asMut clone world s pair =
      ok (m.row pair, { s with located := cache }) ∧
      ConnRel { s with located := cache } h.protocol m
  find : ∀ m, ConnRel s h.protocol m → ∀ pair,
    ∃ cache, host.TcpHost.find ip asRef asMut clone world s pair =
      ok (liveRow s m pair, { s with located := cache }) ∧
      ConnRel { s with located := cache } h.protocol m ∧
      ∀ i : TcpSpec.Incoming, i.pair = pairOf pair →
        (liveRow s m pair).isSome = (h.protocol.connectionFor i).isSome
  listener : ∀ i : host.Incoming B,
    ∃ found, endpoints.Endpoints.lookup s.listeners i.destination i.destination_port = ok found ∧
      (found.bind (listenerKey s)).map bindingOf =
        (h.protocol.listenerFor (incomingOf view i)).map (·.binding) ∧
      host.TcpHost.listener_for ip asRef asMut clone world s i.destination i.destination_port =
        ok (found.filter (fun r => (listenerValue s r).any
          (fun l => decide (l.half_open.val < l.backlog.val)))) ∧
      ∀ r, found = some r → ∃ key l,
        listenerKey s r = some key ∧ listenerValue s r = some l
  receive : ∀ {S : Type} (env : TcpEngineRefines.World B S), Rel ip E issSource env.view s h →
    ∀ now i, ip.is_local s.ip i.destination = ok true →
    TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = true →
    ∃ (m : Map) (cache : Option (host.SocketPair × Usize)) (listener : Option Usize),
      ConnRel s h.protocol m ∧
      (listener.bind (listenerKey s)).map bindingOf =
        (h.protocol.listenerFor (incomingOf env.view i)).map (·.binding) ∧
      host.TcpHost.receive ip asRef asMut clone world s now i =
        if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s else
        match liveRow s m ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ with
        | some r => do
          let (accepted, s') ← host.TcpHost.below ip asRef asMut clone world
            { s with located := cache } r now (some (.Segment (normalized i).arrival))
          if accepted then ok s' else host.TcpHost.drop ip asRef asMut clone world s' .Full
        | none =>
          match listener.filter (fun r => (listenerValue s r).any
            (fun l => decide (l.half_open.val < l.backlog.val))) with
          | some r => host.TcpHost.listen_segment ip asRef asMut clone world
              { s with located := cache } now r (normalized i)
          | none => host.TcpHost.closed ip asRef asMut clone world
              { s with located := cache } (normalized i)
  nonlocal : ∀ now i, ip.is_local s.ip i.destination = ok false →
    host.TcpHost.receive ip asRef asMut clone world s now i =
      if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s
      else host.TcpHost.drop ip asRef asMut clone world s .NotLocal
  invalid : ∀ {S : Type} (env : TcpEngineRefines.World B S), Rel ip E issSource env.view s h →
    ∀ now i, ip.is_local s.ip i.destination = ok true →
    TcpSpec.validEnvelope (incomingOf env.view (normalized i)).arrival = false →
    host.TcpHost.receive ip asRef asMut clone world s now i =
      if h.protocol.quietUntil.any (fun deadline => decide (now.val < deadline)) then ok s
      else host.TcpHost.drop ip asRef asMut clone world s .Invalid
  closed : ∀ {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B),
    TcpEngineRefines.PayloadExact env.view i.arrival.segment.payload →
    (∀ l r t, ∃ receive send, ip.max_sizes s.ip l r t = ok (receive, send)) →
    ∀ s', host.TcpHost.closed ip env.asRef asMut clone world s i = ok s' →
      s'.report = s.report ∨ ∃ out,
        s'.report = some (.Send
          ⟨⟨i.destination, i.destination_port⟩, ⟨i.source, i.source_port⟩⟩ (.Send out)
          0#u8 host.RECEIVER_DEFAULT) ∧
        [TcpEngineRefines.effect env.view (.Segment out.segment)] =
          TcpSpec.resetReply (TcpEngineRefines.segment env.view i.arrival.segment)
  reset : ∀ {S : Type} (env : TcpEngineRefines.World B S) (i : host.Incoming B),
    TcpEngineRefines.PayloadExact env.view i.arrival.segment.payload →
    i.arrival.segment.flags.val.testBit 2 = true →
    host.TcpHost.closed ip env.asRef asMut clone world s i = ok s
  listenControl : ∀ (now : Time) (r : Usize) (i : host.Incoming B),
    (i.arrival.segment.flags.val.testBit 2 = true →
      host.TcpHost.listen_segment ip asRef asMut clone world s now r i =
        host.TcpHost.drop ip asRef asMut clone world s .Ignored) ∧
    (i.arrival.segment.flags.val.testBit 2 = false →
      i.arrival.segment.flags.val.testBit 4 = true →
      host.TcpHost.listen_segment ip asRef asMut clone world s now r i =
        host.TcpHost.closed ip asRef asMut clone world s i) ∧
    (i.arrival.segment.flags.val.testBit 2 = false →
      i.arrival.segment.flags.val.testBit 4 = false →
      i.arrival.segment.flags.val.testBit 1 = false →
      host.TcpHost.listen_segment ip asRef asMut clone world s now r i =
        host.TcpHost.drop ip asRef asMut clone world s .Ignored)
  drop : ∀ r,
    host.TcpHost.drop ip asRef asMut clone world s r = ok
      { s with drops := (s.drops.set (dropIndex r)
        (core.num.U64.wrapping_add
          (s.drops.val[(dropIndex r).val]'(by simpa using dropIndex_bound r)) 1#u64)) }
  bind : ∀ (isLocal : net.header.Address → Bool),
    (∀ a, ip.is_local s.ip a = ok (isLocal a)) → ∀ address port backlog,
    ∃ chosen result listeners,
      host.TcpHost.bind ip asRef asMut clone world s address port backlog =
        ok { s with listeners, answer := some (.Bound address port result) } ∧
      BindAllocation s.listeners address port (address.any (fun a => !(isLocal a)))
        ⟨s.config.ephemeral_low, s.config.ephemeral_high⟩ chosen ∧
      match chosen with
      | .Err e => result = .Err e ∧ listeners = s.listeners
      | .Ok b =>
        match s.listeners.table.rows.val.findIdx? Option.isNone with
        | none => result = .Err .NoRoom ∧ listeners = s.listeners
        | some n => result = .Ok b ∧ listeners.table.rows.val =
            s.listeners.table.rows.val.set n (some (b, ⟨backlog, 0#u16⟩))
  bindSafe : ∀ (isLocal : net.header.Address → Bool),
    (∀ a, ip.is_local s.ip a = ok (isLocal a)) → ∀ address port backlog,
    ∃ s', host.TcpHost.bind ip asRef asMut clone world s address port backlog = ok s' ∧
      ∀ listeners : List TcpSpec.Listener,
        (listenerRows s').map (fun r => bindingOf r.1) = listeners.map (·.binding) →
        TcpHostSpec.ListenersOk listeners
  unbind : ∀ (now : Time) binding,
    ∃ found : Option Usize,
      found.map (·.val) = s.listeners.table.rows.val.findIdx?
        (TableProofs.hit (fun k => decide (k = binding))) ∧
      match found with
      | none => host.TcpHost.unbind ip asRef asMut clone world s now binding = ok (true, s)
      | some r =>
          host.TcpHost.unbind ip asRef asMut clone world s now binding =
            (host.TcpHost.unbind_loop ip asRef asMut clone world s now binding true 0#usize >>=
              fun p => if p.2 then
                endpoints.Endpoints.remove p.1.listeners r >>=
                  fun q => ok (p.2, { p.1 with listeners := q.2 })
              else ok (p.2, p.1)) ∧
          ∀ s₁ done,
            host.TcpHost.unbind_loop ip asRef asMut clone world s now binding true 0#usize =
              ok (s₁, done) →
            ∃ listeners : endpoints.Endpoints host.Listener N,
              listeners.table.rows.val = s₁.listeners.table.rows.val.set r.val none ∧
              host.TcpHost.unbind ip asRef asMut clone world s now binding =
                ok (done, if done then { s₁ with listeners } else s₁)
  embryonic : ∀ r b, host.TcpHost.embryonic ip asRef asMut clone world s r b =
    ok (match rowAt s r with
      | none => false
      | some row => decide (row.origin = some b) &&
          (row.engine.tcb.state matches .SynReceived))
  connectPort : ∀ m, ConnRel s h.protocol m → ∀ key range
      (ordered : range.low.val ≤ range.high.val) offset next,
    ∃ p, endpoints.select_port
        (host.TcpHost.Insts.Fictionet_coreEndpointsSuitableOutbound N M H SLOTS SENT SACK_WORDS
          RECV RECV_WORDS IPQ USERQ DEFER ip asRef asMut clone world)
        range offset next s key = ok p ∧
      p.1.map (·.val) = (EntropySpec.alg3 (EndpointsProofs.range range ordered)
        (outboundSuitable s m key) offset.val (EndpointsProofs.range range ordered).count next.val).1 ∧
      p.2.val = (EntropySpec.alg3 (EndpointsProofs.range range ordered)
        (outboundSuitable s m key) offset.val (EndpointsProofs.range range ordered).count next.val).2
  connectNamed : ∀ m, ConnRel s h.protocol m → ∀ (isLocal : net.header.Address → Bool),
    (∀ a, ip.is_local s.ip a = ok (isLocal a)) → ∀ source directed address port remote,
    port ≠ 0#u16 → ip.source s.ip remote.address 0#u8 = ok source →
    ip.directed_broadcast s.ip remote.address = ok directed →
    host.TcpHost.local_for ip asRef asMut clone world s address port remote =
      ok (namedLocalResult s m isLocal source directed address port remote, s)
  source : ∀ now remote tos result,
    ip.source s.ip remote tos = ok result →
    host.TcpHost.command ip asRef asMut clone world s now (.SourceAddress remote tos) =
      ok { s with answer := some (.Source remote tos result) } ∧
    Rel ip E issSource view { s with answer := some (.Source remote tos result) }
      { h with answer := some (.source (addressOf remote) tos.val (result.map addressOf)) }
  maxSizes : ∀ now localAddress remote tos receive send,
    ip.max_sizes s.ip localAddress remote tos = ok (receive, send) →
    host.TcpHost.command ip asRef asMut clone world s now (.MaxSizes localAddress remote tos) =
      ok { s with answer := some (.MaxSizes localAddress remote tos receive send) } ∧
    Rel ip E issSource view { s with answer := some (.MaxSizes localAddress remote tos receive send) }
      { h with answer := some (.maxSizes (addressOf localAddress) (addressOf remote)
        tos.val receive.val send.val) }
  advise : ∀ now a,
    host.TcpHost.command ip asRef asMut clone world s now (.Advise a) =
      ok { s with pending := some a, answer := some (.Advised a) } ∧
    Rel ip E issSource view { s with pending := some a, answer := some (.Advised a) }
      { h with pending := some (adviceOf a), answer := some (.advised (adviceOf a)) }
  iss : ∀ services now,
    ∃ iss, host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world services now =
      ok (iss, services) ∧ iss.val = (now.val * 250 + services.offset.val) % 2 ^ 32
  hashedIss : ∀ pair value now,
    (do
      let offset ← host.TcpHost.iss_offset ip asRef asMut clone world s pair
      let (iss, _) ← host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world
        (⟨value, offset⟩ : host.Keyed W) now
      ok iss.val) =
    (do
      let offset ← endpoints.isn_hash entropy.ChaCha20.Insts.Fictionet_coreEntropyGenerator ()
        s.isn_key pair.local.address pair.local.port pair.remote.address pair.remote.port
      ok ((now.val * 250 + offset.val) % 2 ^ 32))
  wireIss : ∀ (keyed : Nat → Nat → U32) (key : Nat) (pair : TcpSpec.SocketPair) (value : W) (now : U64),
    let source : TcpSpec.IssSource := ⟨key, 0, fun k p => (keyed k p : U32).val⟩
    let services : host.Keyed W := ⟨value, keyed key pair.key⟩
    ∃ iss, host.Keyed.Insts.Fictionet_engine_tcpTypesServices.iss world services now =
      ok (iss, services) ∧ TcpEngineRefines.seq iss =
        TcpSpec.wireSeq ((source.forPair pair).at now.val)

/-- The translated host discharges the routing and service obligations on its abstraction. -/
theorem host_obligations (ip : endpoints.Ip P) (asRef : core.convert.AsRef B (Slice U8))
    (asMut : core.convert.AsMut B (Slice U8)) (clone : core.clone.Clone B) (world : host.World W B)
    (view : B → Slice U8)
    (s : State P B W N M H SLOTS SENT SACK_WORDS RECV RECV_WORDS IPQ USERQ DEFER)
    (h : HostView) (rel : Rel ip E issSource view s h) :
    Obligations (E := E) (issSource := issSource) ip asRef asMut clone world view s h where
  locate := locate_spec ip asRef asMut clone world s h.protocol
  find := find_spec ip asRef asMut clone world s h.protocol
  listener := listener_for_inventory_spec ip asRef asMut clone world s h rel.listeners view
  receive := fun env rel => receive_inventory_route ip asRef asMut clone world s env h rel
  nonlocal := receive_nonlocal ip asRef asMut clone world s view h rel
  invalid := fun env rel => receive_invalid ip asRef asMut clone world s env h rel
  closed := fun env => closed_report ip asMut clone world s env
  reset := fun env => closed_ignores_reset ip asMut clone world s env
  listenControl := listen_control_spec ip asRef asMut clone world s
  drop := drop_spec ip asRef asMut clone world s
  bind := bind_spec ip asRef asMut clone world s
  bindSafe := bind_listeners_ok ip asRef asMut clone world s h rel.listeners
  unbind := unbind_spec ip asRef asMut clone world s
  embryonic := embryonic_spec ip asRef asMut clone world s
  connectPort := connect_port_spec ip asRef asMut clone world s h.protocol
  connectNamed := local_for_named_spec ip asRef asMut clone world s h.protocol
  source := source_address_spec ip asRef asMut clone world s view h rel
  maxSizes := max_sizes_spec ip asRef asMut clone world s view h rel
  advise := advise_spec ip asRef asMut clone world s view h rel
  iss := iss_spec world
  hashedIss := iss_hash_spec ip asRef asMut clone world s
  wireIss := iss_source_spec world

#print axioms host_obligations

end TcpHostProofs
