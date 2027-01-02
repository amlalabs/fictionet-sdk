import IpLayer.Lemmas.V4.Echo.EchoAsks4
import IpLayer.Top.Routed.Echo4

/-! # The reply to an Echo Request put together from IPv4 fragments

`RoutedInv.replies4`: `v4.reassembled` makes room for the reply and then answers, as `v4.deliver` does, but the clock is the one of
the call already. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerFrontFitting
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- What a host that owes `q` makes of the Echo Request `w`, whose reply has at most `most` octets. It keeps silent behind a full ring,
its memory refused the octets, or it answers; `host` is what is left. -/
inductive EchoReplied4 (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Config) (e4 : List Cidr4) (e6 : Addresses6)
    (r4 : List routes.Route4) (r6 : List routes.Route6) (g4 : List U32) (g6 : List U128) (s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (q : Whole.State) (source : U32) (taking : TakenAddress) (w : List UInt8) (link : StackBoundary.LinkCast) (t most : Nat)
    (host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) : Prop
  | full (full : q.ring ≤ q.messages) (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } q)
      (ids : IpLayerId4.hostIds host = IpLayerId4.hostIds s.host)
  | refused {no} (asks : q.Asks most ∧ q.MayAsk (q.kept + most) no)
      (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } { q with refused := q.refused ++ [no] })
      (ids : IpLayerId4.hostIds host = IpLayerId4.hostIds s.host)
  | answered {act owe}
      (answer : Answer4 (askedHost c e4 e6 r4 g4 g6 s.host.now source taking) ipChoices t q.paths q.pmtu4
        (emtu4Of (askedHost c e4 e6 r4 g4 g6 s.host.now source taking) q.reassembly_data4 - 20) w link act owe q.paths)
      (ids : IpLayerId4.IdsOwe c q.owed (IpLayerId4.hostIds s.host) owe (IpLayerId4.hostIds host))
      (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 { s with host } { q with owed := q.owed ++ owe })
      (hops : ∀ f ∈ owe, byteAt f.bytes 0 / 16 = 4 ∧ taking.OnlySelf4 f.bytes ∧
        OrderedFirstHopWithStatic (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) r4 r6 q.paths s.host.now.val
          (Whole.key4 f.bytes) f.nextHop)

variable {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {c : Config} {e4 : List Cidr4} {e6 : Addresses6}
  {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128} {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q : Whole.State} {p : Slice U8} {h : fictionet_proto_ip.ipv4.Header} {now : U64}

/-- **The reply to an Echo Request put together from fragments**, whose ICMP message is `message`. The messages `drops` go first, when
the ring is full and they fit their paths no more, and `left` stay. -/
theorem RoutedInv.replies4 (inv : RoutedInv mem c e4 e6 r4 r6 g4 g6 s q) (clock : now = s.host.now)
    (fresh : r4 = [] ∨ NoStaleRoute4 (redirOf s.host) q.paths) (aged : q.aged = s.host.now.val)
    {link : StackBoundary.LinkCast} {request : fictionet_proto_ip.icmp.Echo} {taking : TakenAddress}
    (takes : taking = (hostView c e4 e6 r4 r6 s.host).arrivesFor4 h.source h.destination)
    (asked : EchoAsked (hostConfigTaking (hostOf c e4 e6 g4 g6) taking) e4 (wire p.val) link h request)
    {message : Slice U8} (is : (payload4 (wire p.val)).length = message.length)
    (short : 20 + message.length ≤ s.reasm.data_max.val + 40) {most : Nat} (within : 20 + message.length ≤ most) (t : Nat) :
    ∃ host drops left,
      (do let len ← v4.HEADER + Slice.len message
          let (room, host) ← Host.room_for_answer mem s.host now len
          if room then v4.echo mem host h request p else ok host) = ok host ∧
      host = { s.host with icmp := host.icmp, ident4 := host.ident4 } ∧
      RoomMade (hostOf c e4 e6 g4 g6) now.val c.path_mtu_expiry_ms.2 q drops left
        (q.ring ≤ ({ q with owed := left } : Whole.State).messages) ∧
      EchoReplied4 mem c e4 e6 r4 r6 g4 g6 s { q with owed := left } h.source taking (wire p.val) link t most host := by
  obtain ⟨len, octets⟩ := echo_octets p
  rw [is] at octets
  rw [echo_reply_length octets]
  obtain ⟨ring, drops, left, places, kept, room⟩ := inv.echo_room clock
  rcases RoutedInv.answer_room places kept (octets.trans_le short) rfl with ⟨full, run⟩ | ⟨free, _, ring, _, run, had⟩
  · exact ⟨_, drops, left, by rw [bind_ok, run, bind_ok]; rfl, rfl, room, .full full kept rfl⟩
  have kept := kept.asked had
  cases had with
  | refused _ _ lost =>
    exact ⟨_, drops, left, by rw [bind_ok, run, bind_ok]; rfl, rfl, room, .refused
      ⟨lost.late.mono (octets.trans_le within), lost.may.mono (Nat.add_le_add_left (octets.trans_le within) _)⟩ kept rfl⟩
  | room _ room_ =>
    rw [List.append_nil] at kept
    obtain ⟨host, echoed, same, _, _, answer, ids, after, hops⟩ :=
      kept.echo4 free fresh aged takes asked (by rw [is, ← octets]; exact room_) t
    exact ⟨host, drops, left, by rw [bind_ok, run, bind_ok]; exact echoed, same, room, .answered answer ids after hops⟩

end IpLayerTop
