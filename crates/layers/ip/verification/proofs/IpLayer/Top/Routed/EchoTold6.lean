import IpLayer.Lemmas.SpecFields.ProtoReply
import IpLayer.Lemmas.V6.Icmp.V6EchoSource
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Lemmas.V6.Send.V6SentCarries
import IpLayer.Top.Admission.Arrive6
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Routed.TakenHop6
import LayerIpAcceptance.Runs.Arrive6
import IpLayer.Lemmas.Queue.Grown

/-! # The answer to an ICMPv6 Echo Request (`v6.echo`, RFC 4443 4.2), with any static routes

`v6_echo_told`: the Echo Reply the rules ask for is owed, or nothing is, for one of the reasons `EchoDrop6` lists. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV6 IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
  {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State} {taken : TakenAddress}

/-- The host the rules answer an Echo Request to `source` with: it goes by the router IP picks, and has the address
the host takes in. -/
abbrev echoHost (c : Config) (e4 : List Cidr4) (e6 : Addresses6) (r6 : List routes.Route6) (g4 : List U32)
    (g6 : List U128) (taken : TakenAddress) (source : U128) (now : U64) : HostConfig :=
  hostConfigTaking (hostConfigWithStatic (hostOf c e4 e6 g4 g6) none (selectRoute6 r6 source now)) taken

/-- A packet from `own` to `source` with the reply to the request `m` is the Echo Reply of the rules. -/
private theorem reply_for {cfg : HostConfig} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {source destination own : U128}
    (from_ : EchoSource mem host cfg source destination own) (anycast : ∀ a, cfg.anycast6 a = false)
    (specified : source.val ≠ 0) (unicast : v6IsMulticast source.val = false) (outside : source.val ≠ 1)
    {m out data : Bytes} {code : BitVec 8} {id seq : BitVec 16}
    (request : icmp6Meaning m = some (.echoRequest code id seq data)) {pk : Ipv6Packet} {offset : Nat}
    (encodes : Ipv6Encodes (protocolConfig6 cfg) pk out) (src : v6Src out = own.val) (dst : v6Dst out = source.val)
    (pkSrc : pk.header.src = own.bv) (pkDst : pk.header.dst = source.bv) (tail : pk.tail = .upper nhIcmpv6 offset)
    (body : Icmp6Encodes own.bv source.bv (.echoReply 0 id seq data) pk.body) :
    Icmp6EchoReplyFor (protocolConfig6 cfg) (nodeAddresses cfg) source.bv destination.bv m out false := by
  have own_ : BitVec.ofNat 128 (v6Src out) = own.bv := by rw [src]; exact BitVec.ofNat_toNat ..
  have to_ : BitVec.ofNat 128 (v6Dst out) = source.bv := by rw [dst]; exact BitVec.ofNat_toNat ..
  have never : ∀ a, ¬ (nodeAddresses cfg).ownAnycast a := fun a => by simp [nodeAddresses, anycast]
  have group : multicast6 (natBytes 16 destination.val) = v6IsMulticast destination.val := multicast6_natBytes _ (u128_lt _)
  refine Icmp6EchoReplyForFields.spec
    { src_specified := specified, src_not_multicast := unicast, src_not_loopback := fun _ => outside, request
      reply_encodes := ⟨pk, offset, encodes, ?_, tail, by rw [own_]; exact body⟩, dst_eq := to_
      src_for_group := fun many => by
        rw [own_]
        exact ⟨from_.held, from_.held, never _, from_.specified (group.trans (many.resolve_right (never _))), from_.not_group⟩
      src_for_unicast := fun one => by
        rw [own_, (from_.run.resolve_left fun many => one (.inl (group ▸ many.1))).2] }
  unfold Ipv6NodeMaySend
  dsimp only
  rw [pkSrc, pkDst]
  exact ⟨.inl from_.held, from_.not_group, fun zero => specified zero,
    fun many => Bool.noConfusion (unicast.symm.trans many.1),
    fun _ => ⟨from_.not_loopback, outside, fun many => Bool.noConfusion (unicast.symm.trans many.1)⟩⟩

/-- What the reasons of `EchoDrop6` need: the headers end at the message, and a host with static routes has no IPv6 entry in
its records. -/
structure EchoAsked6 (cfg : HostConfig) (r6 : List routes.Route6) (q : Whole.State) (p : List UInt8) (offset : Nat) :
    Prop where
  walk : walked cfg p = .upper 58 offset
  entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false

/-- What `v6.echo` leaves for the request `p`, whose ICMPv6 message is at `offset`: the host `host`, the answer `act`
of the rules, the frames `owe` it owes for it, and the packets `fragmented` it has sent in fragments with this answer. A
full ring takes no answer. -/
structure Echoed6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (taken : TakenAddress)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (header : fictionet_proto_ip.ipv6.Packet)
    (offset : Usize) (echo : fictionet_proto_ip.icmp.Echo) (p : Slice U8) (fragments : Bool)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (act : Icmp6Action) (owe : List StackBoundary.Frame)
    (fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)) : Prop where
  run : v6.echo mem s.host header offset echo p = ok host
  core : HostSameCore { s.host with ident6 := host.ident6 } host
  kept : host = withOwed s.host (hostOwed host)
  limit : host.limit = s.host.limit
  owes : Owes mem host.icmp (q.owed ++ owe)
  count : host.icmp.count = s.host.icmp.count
  size : host.icmp.size = s.host.icmp.size
  counts : IpLayerId6.Counts6 host.ident6 fragmented
  silence : owe = [] → fragmented = q.sent6Frag
  answer : q.messages < q.ring →
    let cfg := echoHost c e4 e6 r6 g4 g6 taken header.source s.host.now
    Answer6 (q.cfg6 cfg) ipChoices s.host.now.val q.paths q.sent6 q.sent6Frag (room6 cfg q)
        (wire p.val) offset.val act owe
      fragmented q.paths fragments q.pmtu6Slots
  alone : ∀ protocol message, act ≠ .toUpperLayer protocol message
  sent : ∀ f ∈ owe, f.bytes.length ≤ c.mtu.val ∧ Goes6 (hop6Of (router6 c r6 header.source s.host.now) e6 header.source)
      header.source f
  silent : let cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) taken
    EchoAsked6 cfg r6 q (wire p.val) offset.val →
      (owe = [] ↔ EchoDrop6 cfg q (∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths s.host.now.val
        ⟨true, destination6 (wire p.val), source6 (wire p.val), 0⟩ hop) (wire p.val))

/-- A full ring takes no message. -/
private theorem RoutedInv.owes_nothing (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    {ring : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {owe : List StackBoundary.Frame}
    (owes : Owes mem ring (q.owed ++ owe))
    (count : ring.count = s.host.icmp.count) (full : ¬ q.messages < q.ring) : owe = [] := by
  have after := owes.messages
  have most := owes.len_le
  have frozen := inv.ringFrozen
  rw [count] at most
  rw [List.filter_append, List.length_append] at after
  rw [Whole.State.messages] at full
  exact owes.suffix_nil (by omega)

/-- A full ring takes no answer. -/
theorem Echoed6.full {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {taken : TakenAddress} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize} {echo : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    {fragments : Bool} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    {fragmented : List (Nat × BitVec 128 × BitVec 128 × BitVec 32 × Bytes)}
    (told : Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe fragmented)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (room : ¬ q.messages < q.ring) :
    owe = [] ∧ s.host.icmp.len.val = s.host.icmp.count.val := by
  have most := inv.owed.len_le
  have before := inv.messages
  have ring := inv.ringFrozen
  exact ⟨inv.owes_nothing told.owes told.count room, by omega⟩

/-- **An Echo Request is answered as the rules say**, or no answer goes out for a reason they list. A host that takes an
address in has one of its own. -/
theorem v6_echo_told (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) (some6 : taken.v6 ≠ none → e6.held ≠ []) {header : fictionet_proto_ip.ipv6.Packet}
    {offset : Usize} {echo : fictionet_proto_ip.icmp.Echo} {p : Slice U8} (message : Placed6 p header offset)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (clean : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)) e) {code : BitVec 8}
    (means : icmp6Meaning (slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)) =
      some (.echoRequest code (BitVec.ofNat 16 echo.identifier.val) (BitVec.ofNat 16 echo.sequence.val)
        ((slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)).drop 8))) (fragments : Bool) :
    ∃ host act owe fragmented,
      Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe fragmented := by
  set m := slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val) with m_
  set cfg := echoHost c e4 e6 r6 g4 g6 taken header.source s.host.now with cfg_
  have from_ : source6 (wire p.val) = natBytes 16 header.source.val := by
    rw [source6_eq _ (by simpa [wire_length] using message.long), message.source]
  have to_ : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]
  obtain ⟨type, eight⟩ := type_of_meaning means
  have size : m.length = limit6 (wire p.val) - offset.val := by
    have : p.val.length = p.length := rfl
    have := message.inside
    simp only [m_, slice, List.length_take, List.length_drop, wire_length, ← message.limit]
    omega
  obtain ⟨loop, ours, one, near, _⟩ := addressed
  rw [from_] at one near
  rw [to_] at loop ours
  rw [multicast6_natBytes _ (u128_lt _)] at one
  have outside : header.source.val ≠ 1 := fun is => by rw [is] at near; revert near; decide
  -- What the rules allow the host to do about the request.
  have allowed : ∀ {act owe fragmented}, ((∃ out, act = .reply out ∧ Icmp6EchoReplyFor (protocolConfig6 cfg)
          (nodeAddresses cfg) header.source.bv header.destination.bv m out false ∧
          ((owe = [] ∧ fragmented = q.sent6Frag ∧ ((¬ ∃ hop, FirstHop (q.cfg6 cfg) q.paths (Whole.key6 out) hop) ∨
              (q.cfg6 cfg).mtu6 < limit6 (wire p.val) ∧ room6 cfg q < m.length)) ∨
            ∃ identification, Carries6Reply (q.cfg6 cfg)
                (min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 out))) out owe identification ∧
              fragmented = q.sent6Frag ++ (match identification with
                | none => []
                | some taken => [(s.host.now.val, addr6 (source6 out), addr6 (destination6 out), taken, out)]) ∧
              Ipv6IdentificationCounted (q.cfg6 cfg).mdl fragmented)) ∨
        (act = .discard ∧ owe = [] ∧ fragmented = q.sent6Frag ∧
          (v6IsMulticast header.destination.val = true ∨ header.source.val = 0))) →
      Answer6 (q.cfg6 cfg) ipChoices s.host.now.val q.paths q.sent6 q.sent6Frag (room6 cfg q) (wire p.val) offset.val act
        owe fragmented q.paths fragments q.pmtu6Slots := by
    intro act owe fragmented why
    refine ⟨fun _ => ⟨_, false, means, nofun, ⟨means, ?_⟩, ?_⟩, fun ⟨e, has⟩ => absurd has (clean e)⟩
    · rw [ite_eq_right (by rw [← m_, type]; exact fun both => absurd both.2 (by decide)), from_, to_, addr6_natBytes, addr6_natBytes]
      rcases why with ⟨out, rfl, reply, _⟩ | ⟨rfl, _, _, many | zero⟩
      · exact .inl ⟨out, rfl, reply⟩
      · exact .inr ⟨rfl, .inl many⟩
      · exact .inr ⟨rfl, .inr (.inr (.inl zero))⟩
    · rcases why with ⟨out, rfl, _, ⟨rfl, same, none_⟩ | ⟨identification, carries, more, counted⟩⟩ | ⟨rfl, rfl, same, _⟩
      · exact ⟨.inr ⟨rfl, same, none_.imp_right .inr⟩, rfl⟩
      · exact ⟨.inl ⟨identification, carries, more, fun _ => counted⟩, rfl⟩
      · exact ⟨rfl, same, rfl⟩
  have quiet : v6.echo mem s.host header offset echo p = ok s.host →
      (v6IsMulticast header.destination.val = true ∧ e6.held = []) ∨ header.source.val = 0 →
      ∃ host act owe fragmented,
        Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe fragmented :=
    fun run why => by
    refine ⟨s.host, .discard, [], q.sent6Frag, {
      run, core := hostSameCore_refl _, kept := rfl, limit := rfl, owes := by simpa using inv.owed, count := rfl, size := rfl
      counts := inv.counts6, silence := fun _ => rfl
      answer := fun _ => allowed (.inr ⟨rfl, rfl, rfl, why.imp_left (·.1)⟩), alone := nofun, sent := by simp
      silent := fun asked => iff_of_true rfl ?_ }⟩
    rcases why with ⟨many, none_⟩ | zero
    case inr => exact .inr (.inl (by rw [from_, zero]; decide))
    refine .inr (.inr (.inr (.inr (.inl ⟨by rwa [to_, multicast6_natBytes _ (u128_lt _)], ?_⟩))))
    rintro ⟨a, held⟩
    have named := (Bool.or_eq_true_iff.mp held).resolve_left fun own => no_own_unicast6 c e4 none_ g4 g6 ⟨a, own⟩
    obtain ⟨d, some_, -⟩ := (Option.any_eq_true ..).mp named
    exact some6 (by simp [some_]) none_
  by_cases zero : header.source.val = 0
  · exact quiet (v6_echo_silent mem s.host header offset echo p (.inl (by
      rw [show header.source = 0#u128 from UScalar.eq_of_val_eq zero]; rfl))) (.inr zero)
  rcases echo_source_spec inv.cfgOk inv.addr6 inv.sixLen
      (fun is => by rw [is] at loop; revert loop; decide) header.source (by
      intro one; rw [one] at ours; simpa using ours) with ⟨own, source⟩ | ⟨none_, many, empty_⟩
  case inr =>
    exact quiet (v6_echo_silent mem s.host header offset echo p (.inr ⟨many, none_⟩))
      (.inl ⟨by rwa [multicast6_natBytes _ (u128_lt _)] at many, empty_⟩)
  have outside_ : ((header.source = 0#u128) || (header.source = 1#u128)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]
    exact ⟨fun is => zero (by rw [is]; rfl), fun is => outside (by rw [is]; rfl)⟩
  have specified : source6 (wire p.val) ≠ List.replicate 16 0 := fun is => by
    have := congrArg addr6 is
    rw [from_, addr6_natBytes] at this
    exact zero (congrArg BitVec.toNat this)
  -- The host has an address, so IPv6 runs on its link.
  have held : e6.held ≠ [] := fun none_ => by
    rcases Bool.or_eq_true_iff.mp source.held with own_ | named
    · exact no_own_unicast6 c e4 none_ g4 g6 ⟨_, own_⟩
    · obtain ⟨d, some_, -⟩ := (Option.any_eq_true ..).mp named
      exact some6 (by simp [some_]) none_
  have least := inv.cfgOk.mtu6 held
  -- What the path to the requester takes, from any source.
  obtain ⟨limit, limited, most⟩ := payload_max6_read mem c e4 e6 g4 g6 s q inv.pmtu inv.pmax (by omega) s.host.now
    (fun _ => aged) header.source (natBytes 16 own.val) 0
  have wide : 1240 ≤ limit.val := by
    obtain ⟨_, again, wide⟩ := path6_least inv.pmtu inv.pmax least header.source
    cases Library.ok_inj (limited.symm.trans again)
    exact wide
  have limitOf : ∀ out : Bytes, 40 ≤ out.length → v6Src out = own.val → v6Dst out = header.source.val →
      trafficClass6 out = 0 → min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 out)) = limit.val + 40 := by
    intro out whole src dst class_
    rw [show Whole.key6 out = ⟨true, natBytes 16 own.val, natBytes 16 header.source.val, 0⟩ by
      unfold Whole.key6; rw [source6_eq out whole, destination6_eq out whole, src, dst, class_]]
    have := inv.cfgOk.mtu_le
    have := inv.pmax.mtu6_le
    change min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) _) = _
    omega
  obtain ⟨data, data_, end_, run⟩ :=
    v6_echo_sends mem s.host header offset echo p (by have := message.limit; omega) message.inside outside_ source.run
  let empty : Slice U8 := Array.to_slice (Std.Array.empty U8)
  have nothing : empty.length = 0 := rfl
  obtain ⟨host, owe, sent⟩ := v6_send_spec_3 mem c (hop6Of (router6 c r6 header.source s.host.now) e6 header.source) s.host q.owed
      inv.memLaws
    inv.cfgEq inv.owed inv.icmpCountHalf header.source own (inv.next_hop6 _)
    (.V6EchoReply echo) (.echoReply 0 echo.identifier.bv echo.sequence.bv (wire data.val)) data empty empty
    (by have := message.after; have := header.end.hBounds; rw [nothing]; scalar_tac) limited (by omega)
    (by simp [empty, Std.Array.empty, Array.to_slice]) nofun
  have run := run host sent.send_ok
  have carried : wire data.val = m.drop 8 := by
    rw [data_]
    simp only [m_, slice, List.slice, wire]
    rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
    congr 1
    exact congrArg (· - offset.val - 8) message.limit
  have count_ : m.length = 8 + data.length := by
    have := congrArg List.length carried
    rw [wire_length, List.length_drop] at this
    show m.length = 8 + data.val.length
    omega
  have means : icmp6Meaning m = some (.echoRequest code echo.identifier.bv echo.sequence.bv (wire data.val)) := by
    have same : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
    rw [carried, ← same, ← same]; exact means
  have hop := fun entries => inv.paths.first_hop6 entries (selectRoute6_longest r6 header.source s.host.now) e4 e6 r4 g4 g6
    (destination6 (wire p.val)) 0
  have made : ∀ {act owe fragmented}, Owes mem host.icmp (q.owed ++ owe) → _ → _ → _ → _ → _ → _ →
      ∃ host act owe fragmented,
        Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe fragmented :=
    fun {act owe fragmented} owes counts silence answer alone sent_ silent => ⟨host, act, owe, fragmented, {
      run, core := sent.core, kept := IpLayerTop.kept_of_owed (IpLayerMoves.v6_echo_owed ..) run, limit := sent.limit
      owes, count := sent.icmp_count, size := sent.icmp_size, counts, silence, answer, alone, sent := sent_, silent }⟩
  -- A reply too long for its place answers a packet that the host need not take.
  have place := inv.icmpSizeData
  have link : c.mtu.val ≤ s.reasm.data_max.val + 20 := (le_min (le_max_right _ _) inv.cfgOk.mtu_le).trans inv.dataRoom.1
  have room_ (cfg : HostConfig) : room6 cfg q = min s.reasm.data_max.val 65535 := by rw [room6, inv.reassemblyData4]; rfl
  cases owe with
  | some message_ =>
    have sent_ : V6SentMessage _ _ _ _ _ _ _ _ _ _ _ message_ := sent.outcome
    have frame := sent_.frame
    have fits := sent.fits message_ rfl
    rw [nothing] at fits
    obtain ⟨pk, packet⟩ := frame.packet
    have some_ : message_.frames ≠ [] := by
      obtain ⟨before, f, is_, -⟩ := sent_.sound.last
      simp [is_]
    have owes : Owes mem host.icmp (q.owed ++ message_.frames) := by simpa using sent.owes
    obtain ⟨identification, carries, counts⟩ := sent_.carries (cfg := q.cfg6 cfg) wide inv.counts6 s.host.now.val
    refine made (act := .reply message_.bytes) owes counts (fun none_ => absurd none_ some_)
      (fun _ => allowed (.inl ⟨_, rfl, reply_for source (fun _ => rfl) zero one
        outside means (packet.encodes _) frame.src_eq frame.goes.destination packet.src_eq packet.dst_eq packet.tail
        packet.body_encodes, .inr ⟨identification, ?_, ?_, counts.counted (hostOf_mdl_pos c e4 e6 g4 g6)⟩⟩)) nofun
      (fun f member => ?_) fun asked => iff_of_false some_ ?_
    · rwa [limitOf _ frame.goes.length_ge frame.src_eq frame.goes.destination frame.goes.traffic_class]
    · rw [source6_eq _ frame.goes.length_ge, destination6_eq _ frame.goes.length_ge, frame.src_eq, frame.goes.destination,
        addr6_natBytes, addr6_natBytes]
      cases identification <;> rfl
    · obtain ⟨goes, fits⟩ := sent_.goes (by omega) f member
      have := inv.pmax.mtu6_le
      exact ⟨by omega, goes⟩
    · rintro (full | unspecified | looped | none_ | ⟨-, nobody_⟩ | ⟨-, position, at_, long⟩)
      · exact some_ (inv.owes_nothing owes sent.icmp_count full.not_gt)
      · exact specified unspecified
      · rw [from_, near] at looped; cases looped
      · obtain ⟨next, found, -⟩ := frame.goes.next_hop
        have hop := hop asked.entries
        rw [found, ← from_] at hop
        exact none_ ⟨_, (ordered_first_hop6_taking rfl).mpr hop⟩
      · exact nobody_ ⟨_, source.held⟩
      · rw [asked.walk] at at_
        cases at_
        rw [room_, ← size, count_] at long
        omega
  | none =>
    have why := sent.outcome.2
    have owes : Owes mem host.icmp (q.owed ++ []) := by simpa using sent.owes
    have counts : IpLayerId6.Counts6 host.ident6 q.sent6Frag := by rw [sent.outcome.1]; exact inv.counts6
    rcases why with long | none_ | full
    case inr.inr =>
      have full : q.ring ≤ q.messages := by
        rw [inv.ringFrozen, inv.messages]; exact full.ge
      exact made (act := .discard) owes counts (fun _ => rfl) (fun room => absurd room (by omega)) nofun (by simp)
        fun _ => iff_of_true rfl (.inl full)
    all_goals
      obtain ⟨out, pk, position, built⟩ := v6_build_echo_reply_witness c.hop_limit header.source own echo data
        (by have := header.end.hBounds; scalar_tac) (by have := message.after; have := message.bound; simp only [U32.max, U32.numBits, UScalarTy.numBits] at this; omega)
      have reply := reply_for source (fun _ => rfl) zero one outside means (built.encodes _) built.source
        built.destination built.pk_source built.pk_destination built.pk_tail built.icmp_encodes
    · have long : c.mtu.val < limit6 (wire p.val) ∧ min s.reasm.data_max.val 65535 < m.length := by
        have := message.after
        have := inv.cfgOk.mtu_le
        rw [nothing] at long
        omega
      refine made (act := .reply out) owes counts (fun _ => rfl) (fun _ => allowed (.inl ⟨out, rfl, reply, .inl
        ⟨rfl, rfl, .inr ⟨inv.pmax.mtu6_le.trans_lt long.1, by rw [room_]; exact long.2⟩⟩⟩)) nofun (by simp)
        fun asked => iff_of_true rfl (.inr (.inr (.inr (.inr (.inr
          ⟨long.1, offset.val, asked.walk, by rw [room_, ← size]; exact long.2⟩)))))
    · have key : Whole.key6 out = ⟨true, natBytes 16 own.val, natBytes 16 header.source.val, 0⟩ := by
        have whole := built.length_ge
        unfold Whole.key6
        rw [source6_eq out (by omega), destination6_eq out (by omega), built.source, built.destination,
          built.traffic_class]
      have no : ¬ ∃ hop, FirstHop cfg q.paths (Whole.key6 out) hop := by
        rw [key]
        simp only [cfg_, firstHop6_taking (k := ⟨true, _, _, _⟩) rfl]
        exact inv.paths.no_first_hop6 none_ e4 g4 g6 _ 0
      refine made (act := .reply out) owes counts (fun _ => rfl)
        (fun _ => allowed (.inl ⟨out, rfl, reply, .inl ⟨rfl, rfl, .inl (by simpa only [firstHop_cfg6] using no)⟩⟩))
        nofun (by simp) fun asked => iff_of_true rfl (.inr (.inr (.inr (.inl ?_))))
      have hop := hop asked.entries
      rw [none_] at hop
      rw [from_]
      exact fun ⟨next, first⟩ => hop ⟨next, (ordered_first_hop6_taking rfl).mp first⟩

end IpLayerTop
