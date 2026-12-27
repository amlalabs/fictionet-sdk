import IpLayer.Lemmas.SpecFields.ProtoReply
import IpLayer.Lemmas.V6.Icmp.V6EchoSource
import IpLayer.Lemmas.V6.Icmp.V6Told
import IpLayer.Lemmas.V6.Send.V6SendSpec3
import IpLayer.Top.Admission.Arrive6
import IpLayer.Top.Join.RefusedOwedOnly
import IpLayer.Top.Join.RoomMade
import IpLayer.Top.Routed.TakenHop6
import LayerIpAcceptance.Runs.Arrive6

/-! # The answer to an ICMPv6 Echo Request (`v6.echo`, RFC 4443 4.2), with any static routes

`v6_echo_told`: the Echo Reply the rules ask for is owed, or nothing is, for one of the reasons `EchoDrop6` lists. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerQueue IpLayerSend IpLayerV6 IpLayerAcceptance.Runs
open IpLayerFrontFitting (NoReplyFits)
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

/-- What the reasons of `EchoDrop6` need: the headers end at the message, a host with static routes has no IPv6 entry in
its records, and an address the host takes in is the packet's destination, a unicast address. -/
structure EchoAsked6 (cfg : HostConfig) (r6 : List routes.Route6) (taken : TakenAddress) (q : Whole.State)
    (p : List UInt8) (destination : U128) (offset : Nat) : Prop where
  walk : walked cfg p = .upper 58 offset
  entries : r6 ≠ [] → ∀ e ∈ q.paths.routes, e.key.ipv6 = false
  taken : ∀ d, taken.v6 = some d → d = destination ∧ unicastSource6 d = true

/-- The longest packet the path back to the sender of `p` takes. -/
abbrev pathBack6 (cfg : HostConfig) (q : Whole.State) (p : List UInt8) : Nat :=
  min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) ⟨true, destination6 p, source6 p, 0⟩)

/-- What `v6.echo` leaves for the request `p`, whose ICMPv6 message is at `offset`: the host `host`, the answer `act`
of the rules and the messages `owe` it owes for it. A full ring takes no answer. -/
structure Echoed6 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (taken : TakenAddress)
    (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (q : Whole.State) (header : fictionet_proto_ip.ipv6.Packet)
    (offset : Usize) (echo : fictionet_proto_ip.icmp.Echo) (p : Slice U8) (fragments : Bool)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (act : Icmp6Action) (owe : List StackBoundary.Frame) : Prop where
  run : v6.echo mem s.host header offset echo p = ok host
  core : HostSameCore s.host host
  kept : host = withOwed s.host (hostOwed host)
  limit : host.limit = s.host.limit
  owes : Owes mem host.icmp (q.owed ++ owe)
  count : host.icmp.count = s.host.icmp.count
  size : host.icmp.size = s.host.icmp.size
  answer : ∀ now, q.owed.length < q.ring →
    Answer6 (q.cfg6 (echoHost c e4 e6 r6 g4 g6 taken header.source s.host.now)) ipChoices now q.paths q.sent6
      q.sent6Frag (wire p.val) offset.val act owe q.sent6Frag q.paths fragments q.pmtu6Slots
  alone : ∀ protocol message, act ≠ .toUpperLayer protocol message
  sent : ∀ f ∈ owe, act = .reply f.bytes ∧ owe = [f] ∧ f.bytes.length ≤ c.mtu.val ∧
    Goes6 e6 (router6 c r6 header.source s.host.now) header.source f ∧
    40 + (limit6 (wire p.val) - offset.val) ≤ pathBack6 (hostOf c e4 e6 g4 g6) q (wire p.val)
  discarded : act = .discard → q.ring ≤ q.owed.length ∨ source6 (wire p.val) = List.replicate 16 0 ∨
    (multicast6 (destination6 (wire p.val)) = true ∧ e6.held = [])
  replied : ∀ out, act = .reply out → source6 (wire p.val) ≠ List.replicate 16 0
  unsent : ∀ out, act = .reply out → owe = [] →
    hop6Of (router6 c r6 header.source s.host.now) e6 header.source = none ∨
      pathBack6 (hostOf c e4 e6 g4 g6) q (wire p.val) < 40 + (limit6 (wire p.val) - offset.val)
  refused : ∀ out, act = .reply out → owe = [] →
    NoReplyFits (echoHost c e4 e6 r6 g4 g6 taken header.source s.host.now) q (wire p.val) out offset.val
  silent : let cfg := hostConfigTaking (hostOf c e4 e6 g4 g6) taken
    EchoAsked6 cfg r6 taken q (wire p.val) header.destination offset.val →
      (owe = [] ↔ EchoDrop6 cfg q (∃ hop, OrderedFirstHopWithStatic cfg r4 r6 q.paths s.host.now.val
        ⟨true, destination6 (wire p.val), source6 (wire p.val), 0⟩ hop) (pathBack6 cfg q (wire p.val)) (wire p.val))

/-- A full ring takes no answer. -/
theorem Echoed6.full {c : Config} {e4 : List Cidr4} {e6 : Addresses6} {r4 : List routes.Route4} {r6 : List routes.Route6}
    {g4 : List U32} {g6 : List U128} {taken : TakenAddress} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {q : Whole.State}
    {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize} {echo : fictionet_proto_ip.icmp.Echo} {p : Slice U8}
    {fragments : Bool} {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {act : Icmp6Action} {owe : List StackBoundary.Frame}
    (told : Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe)
    (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (room : ¬ q.owed.length < q.ring) :
    owe = [] ∧ s.host.icmp.len.val = s.host.icmp.count.val := by
  have after := told.owes.frames_len
  have most := told.owes.len_le
  have before := inv.owed.frames_len
  have most_ := inv.owed.len_le
  have ring := inv.ringFrozen
  rw [told.count] at most
  rw [List.length_append] at after
  exact ⟨List.length_eq_zero_iff.mp (by omega), by omega⟩

/-- **An Echo Request is answered as the rules say**, or no answer goes out for a reason they list. -/
theorem v6_echo_told (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q)
    (aged : q.aged = s.host.now.val) {header : fictionet_proto_ip.ipv6.Packet} {offset : Usize}
    {echo : fictionet_proto_ip.icmp.Echo} {p : Slice U8} (message : Placed6 p header offset)
    (addressed : Addressed6 (hostConfigTaking (hostOf c e4 e6 g4 g6) taken) (wire p.val))
    (clean : ∀ e, ¬ Icmp6HasError (addr6 (source6 (wire p.val))) (addr6 (destination6 (wire p.val)))
      (slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)) e) {code : BitVec 8}
    (means : icmp6Meaning (slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)) =
      some (.echoRequest code (BitVec.ofNat 16 echo.identifier.val) (BitVec.ofNat 16 echo.sequence.val)
        ((slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val)).drop 8))) (fragments : Bool) :
    ∃ host act owe, Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe := by
  set m := slice (wire p.val) offset.val (limit6 (wire p.val) - offset.val) with m_
  set cfg := echoHost c e4 e6 r6 g4 g6 taken header.source s.host.now with cfg_
  have from_ : source6 (wire p.val) = natBytes 16 header.source.val := by
    rw [source6_eq _ (by simpa [wire_length] using message.long), message.source]
  have to_ : destination6 (wire p.val) = natBytes 16 header.destination.val := by
    rw [destination6_eq _ (by simpa [wire_length] using message.long), message.destination]
  obtain ⟨type, eight⟩ := type_of_meaning means
  have size : m.length = header.end.val - offset.val := by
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
  have allowed : ∀ {act owe} (now : Nat), ((∃ out, act = .reply out ∧ Icmp6EchoReplyFor (protocolConfig6 cfg) (nodeAddresses cfg)
          header.source.bv header.destination.bv m out false ∧
          ((owe = [] ∧ ((¬ ∃ hop, FirstHop (q.cfg6 cfg) q.paths (Whole.key6 out) hop) ∨
              min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 out)) < out.length)) ∨
            Carries6Reply (q.cfg6 cfg) (min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 out))) out owe none)) ∨
        (act = .discard ∧ owe = [] ∧ (v6IsMulticast header.destination.val = true ∨ header.source.val = 0))) →
      Answer6 (q.cfg6 cfg) ipChoices now q.paths q.sent6 q.sent6Frag (wire p.val) offset.val act owe
        q.sent6Frag q.paths fragments q.pmtu6Slots := by
    intro act owe now why
    refine ⟨fun _ => ⟨_, false, means, nofun, ⟨means, ?_⟩, ?_⟩, fun ⟨e, has⟩ => absurd has (clean e)⟩
    · rw [ite_eq_right (by rw [← m_, type]; exact fun both => absurd both.2 (by decide)), from_, to_, addr6_natBytes, addr6_natBytes]
      rcases why with ⟨out, rfl, reply, _⟩ | ⟨rfl, _, many | zero⟩
      · exact .inl ⟨out, rfl, reply⟩
      · exact .inr ⟨rfl, .inl many⟩
      · exact .inr ⟨rfl, .inr (.inr (.inl zero))⟩
    · rcases why with ⟨out, rfl, _, ⟨rfl, none_⟩ | carries⟩ | ⟨rfl, rfl, _⟩
      · exact ⟨.inr ⟨rfl, rfl, none_.imp_right fun long => ⟨rfl, long⟩⟩, rfl⟩
      · exact ⟨.inl ⟨none, carries, by simp, nofun⟩, rfl⟩
      · exact ⟨rfl, rfl, rfl⟩
  have quiet : v6.echo mem s.host header offset echo p = ok s.host →
      (v6IsMulticast header.destination.val = true ∧ e6.held = []) ∨ header.source.val = 0 →
      ∃ host act owe, Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe :=
    fun run why => by
    have reason : source6 (wire p.val) = List.replicate 16 0 ∨ (multicast6 (destination6 (wire p.val)) = true ∧ e6.held = []) :=
      why.symm.imp (fun zero => by rw [from_, zero]; decide) fun group =>
        ⟨by rw [to_, multicast6_natBytes _ (u128_lt _)]; exact group.1, group.2⟩
    refine ⟨s.host, .discard, [], {
      run, core := hostSameCore_refl _, kept := rfl, limit := rfl, owes := by simpa using inv.owed, count := rfl, size := rfl
      answer := fun now _ => allowed now (.inr ⟨rfl, rfl, why.imp_left (·.1)⟩), alone := nofun, sent := by simp
      discarded := fun _ => .inr reason, replied := nofun, unsent := nofun, refused := nofun
      silent := fun asked => iff_of_true rfl ?_ }⟩
    rcases reason with zero | ⟨many, none_⟩
    case inl => exact .inr (.inl zero)
    refine .inr (.inr (.inr (.inr (.inr ⟨many, ?_⟩))))
    rintro ⟨a, held⟩
    have named := (Bool.or_eq_true_iff.mp held).resolve_left fun own => no_own_unicast6 c e4 none_ g4 g6 ⟨a, own⟩
    obtain ⟨d, some_, -⟩ := (Option.any_eq_true ..).mp named
    obtain ⟨rfl, takes⟩ := asked.taken d some_
    simp only [unicastSource6, Bool.and_eq_true, bne_iff_ne, ne_eq] at takes
    rw [to_, multicast6_natBytes _ (u128_lt _)] at many
    simp only [decide_eq_true_eq] at many
    exact takes.2 many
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
  have least : 68 ≤ c.mtu.val := by have := inv.cfgOk.mtu_ge; split_ifs at this <;> omega
  have below := inv.pmax.mtu6_le
  have specified : source6 (wire p.val) ≠ List.replicate 16 0 := fun is => by
    have := congrArg addr6 is
    rw [from_, addr6_natBytes] at this
    exact zero (congrArg BitVec.toNat this)
  -- What the path to the requester takes, from any source.
  obtain ⟨limit, limited, most⟩ := payload_max6_read mem c e4 e6 g4 g6 s q inv.pmtu inv.pmax least s.host.now
    (fun _ => aged) header.source (natBytes 16 own.val) 0
  have back : pathBack6 (hostOf c e4 e6 g4 g6) q (wire p.val) = limit.val + 40 := by
    obtain ⟨again, ran, most⟩ := payload_max6_read mem c e4 e6 g4 g6 s q inv.pmtu inv.pmax least s.host.now
      (fun _ => aged) header.source (destination6 (wire p.val)) 0
    cases Library.ok_inj (limited.symm.trans ran)
    rw [← from_] at most
    unfold pathBack6
    have := inv.cfgOk.mtu_le
    omega
  have limitOf : ∀ out : Bytes, 40 ≤ out.length → v6Src out = own.val → v6Dst out = header.source.val →
      trafficClass6 out = 0 → min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 out)) = limit.val + 40 := by
    intro out whole src dst class_
    rw [show Whole.key6 out = ⟨true, natBytes 16 own.val, natBytes 16 header.source.val, 0⟩ by
      unfold Whole.key6; rw [source6_eq out whole, destination6_eq out whole, src, dst, class_]]
    have := inv.cfgOk.mtu_le
    change min (q.cfg6 (hostOf c e4 e6 g4 g6)).mtu6 (q.paths.sendLimit (q.cfg6 (hostOf c e4 e6 g4 g6)) _) = _
    omega
  have floor := fitsCurrentLink6 (q := q) (k := ⟨true, natBytes 16 own.val, natBytes 16 header.source.val, 0⟩) rfl
    inv.paths.learned (n := 68) (by omega) inv.pmax.mtu6_floor below
  obtain ⟨data, room, data_, end_, room_, run⟩ :=
    v6_echo_sends mem s.host header offset echo p (by omega) message.inside outside_ source.run limited
  let empty : Slice U8 := Array.to_slice (Std.Array.empty U8)
  obtain ⟨host, owe, sent⟩ := v6_send_spec_3 mem c e6 (router6 c r6 header.source s.host.now) s.host q inv.memLaws
    inv.cfgEq inv.cfgOk.mtu_le inv.owed inv.icmpSizeMtu inv.icmpCountHalf header.source own (inv.next_hop6 _)
    (.V6EchoReply echo) (.echoReply 0 echo.identifier.bv echo.sequence.bv (wire data.val)) data empty empty room
    (by omega) (by simp [empty, Std.Array.empty, Array.to_slice])
  have run := run host sent.send_ok
  have carried : wire data.val = m.drop 8 := by
    rw [data_]
    simp only [m_, slice, List.slice, wire]
    rw [List.map_take, List.map_drop, List.drop_take, List.drop_drop]
    congr 1
    exact congrArg (· - offset.val - 8) message.limit
  have means : icmp6Meaning m = some (.echoRequest code echo.identifier.bv echo.sequence.bv (wire data.val)) := by
    have same : ∀ u : U16, BitVec.ofNat 16 u.val = u.bv := fun u => BitVec.eq_of_toNat_eq (by simp)
    rw [carried, ← same, ← same]; exact means
  have hop := fun entries => inv.paths.first_hop6 entries (selectRoute6_longest r6 header.source s.host.now) e4 e6 r4 g4 g6
    (destination6 (wire p.val)) 0
  have made : ∀ {act owe}, Owes mem host.icmp (q.owed ++ owe) → _ → _ → _ → _ → _ → _ → _ →
      ∃ host act owe, Echoed6 mem c e4 e6 r4 r6 g4 g6 taken s q header offset echo p fragments host act owe :=
    fun {act owe} owes answer alone sent_ discarded unsent refused silent => ⟨host, act, owe, {
      run, core := sent.core, kept := IpLayerTop.kept_of_owed (IpLayerMoves.v6_echo_owed ..) run, limit := sent.limit
      owes, count := sent.icmp_count, size := sent.icmp_size, answer, alone, sent := sent_, discarded
      replied := fun _ _ => specified, unsent, refused, silent }⟩
  cases owe with
  | some f =>
    have frame := sent.outcome
    obtain ⟨pk, packet⟩ := frame.packet
    have length : f.bytes.length = 48 + data.length := by have := frame.length_eq; simpa [empty] using this
    have fits := frame.length_le
    refine made (act := .reply f.bytes) sent.owes (fun now _ => allowed now (.inl ⟨_, rfl, reply_for source (fun _ => rfl) zero one
      outside means (packet.encodes _) frame.src_eq frame.goes.destination packet.src_eq packet.dst_eq packet.tail_eq
      packet.body_encodes, .inr (.inl ⟨rfl, f, rfl, rfl, ?_, by rw [frame.goes.tos, frame.goes.traffic_class]⟩)⟩)) nofun
      (by rintro g member; cases List.mem_singleton.mp member; exact ⟨rfl, rfl, by omega, frame.goes, by rw [back, ← message.limit]; omega⟩)
      nofun nofun nofun fun asked => iff_of_false (by simp) ?_
    · rw [limitOf _ frame.goes.length_ge frame.src_eq frame.goes.destination frame.goes.traffic_class]
      omega
    · rintro (full | unspecified | looped | none_ | ⟨position, at_, long⟩ | ⟨-, nobody_⟩)
      · have := sent.owes.frames_len
        have := sent.owes.len_le
        have := congrArg UScalar.val sent.icmp_count
        have := inv.ringFrozen
        simp at *
        omega
      · exact specified unspecified
      · rw [from_, near] at looped; cases looped
      · obtain ⟨next, found, -⟩ := frame.goes.next_hop
        have hop := hop asked.entries
        rw [found, ← from_] at hop
        exact none_ ⟨_, (ordered_first_hop6_taking rfl).mpr hop⟩
      · rw [asked.walk] at at_
        cases at_
        change pathBack6 (hostOf c e4 e6 g4 g6) q _ < _ at long
        rw [back, ← message.limit] at long
        omega
      · exact nobody_ ⟨_, source.held⟩
  | none =>
    have why := sent.outcome
    rcases why with long | none_ | full
    case inr.inr =>
      have full : q.ring ≤ q.owed.length := by
        rw [inv.ringFrozen, inv.owed.frames_len]; exact full.ge
      exact made (act := .discard) sent.owes (fun _ room => absurd room (by omega)) nofun (by simp)
        (fun _ => .inl full) nofun nofun fun _ => iff_of_true rfl (.inl full)
    all_goals
      obtain ⟨out, pk, position, built⟩ := v6_build_echo_reply_witness c.hop_limit header.source own echo data
        (by have := header.end.hBounds; scalar_tac) (by have := message.after; have := message.bound; simp only [U32.max, U32.numBits, UScalarTy.numBits] at this; omega)
      have whole := built.length_ge
      have key : Whole.key6 out = ⟨true, natBytes 16 own.val, natBytes 16 header.source.val, 0⟩ := by
        unfold Whole.key6
        rw [source6_eq out (by omega), destination6_eq out (by omega), built.source, built.destination,
          built.traffic_class]
      have reply := reply_for source (fun _ => rfl) zero one outside means (built.encodes _) built.source
        built.destination built.pk_source built.pk_destination built.pk_tail built.icmp_encodes
    · have long : room.val < data.length := by simpa [empty] using long
      have over : min (q.cfg6 cfg).mtu6 (q.paths.sendLimit (q.cfg6 cfg) (Whole.key6 out)) = limit.val + 40 :=
        limitOf out (by omega) built.source built.destination built.traffic_class
      have short : pathBack6 (hostOf c e4 e6 g4 g6) q (wire p.val) < 40 + (limit6 (wire p.val) - offset.val) := by
        rw [back, ← message.limit]
        omega
      refine made (act := .reply out) sent.owes (fun now _ => allowed now (.inl ⟨out, rfl, reply, .inl ⟨rfl, .inr ?_⟩⟩))
        nofun (by simp) nofun (fun _ _ _ => .inr short) (by rintro _ ⟨⟩ -; exact .inr (by rw [over, ← message.limit]; omega))
        fun asked => iff_of_true rfl (.inr (.inr (.inr (.inr (.inl ⟨offset.val, asked.walk, short⟩)))))
      rw [over]
      omega
    · have no : ¬ ∃ hop, FirstHop cfg q.paths (Whole.key6 out) hop := by
        rw [key]
        simp only [cfg_, firstHop6_taking (k := ⟨true, _, _, _⟩) rfl]
        exact inv.paths.no_first_hop6 none_ e4 g4 g6 _ 0
      refine made (act := .reply out) sent.owes
        (fun now _ => allowed now (.inl ⟨out, rfl, reply, .inl ⟨rfl, .inl (by simpa only [firstHop_cfg6] using no)⟩⟩))
        nofun (by simp) nofun (fun _ _ _ => .inl none_) (by rintro _ ⟨⟩ -; exact .inl no)
        fun asked => iff_of_true rfl (.inr (.inr (.inr (.inl ?_))))
      have hop := hop asked.entries
      rw [none_] at hop
      rw [from_]
      exact fun ⟨next, first⟩ => hop ⟨next, (ordered_first_hop6_taking rfl).mp first⟩

end IpLayerTop
