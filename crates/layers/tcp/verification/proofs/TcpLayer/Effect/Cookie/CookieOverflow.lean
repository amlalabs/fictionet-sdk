import FictionetLayerTcp.Groups.cookie_Tcp_cookie_of
import TcpLayer.Effect.Cookie.SynAck
import TcpLayer.Effect.Arrive.Constants
import TcpLayer.Effect.Tcp.PersistentListenerSlot
import FictionetLayerTcp.Groups.cookie_Tcp_cookie_overflow

/-! # `Tcp::cookie_overflow`, the one place proofs read it

`cookie_overflow` is what `take` does with a segment that no row takes, on a
host with a cookie key (RFC 4987 3.6). When some row still keeps the
segment's destination port from its passive OPEN (`persistent_listener_slot`):

- a segment that is not a bare `<SYN>` (`synOnly`) is dropped, with nothing
  sent and the host unchanged, when it is a valid cookie confirmation
  (`cookie_of` answers an MSS); otherwise it goes on to the CLOSED path;
- a bare `<SYN>` on a route with room for at least 4 octets of MSS gets the
  cookie `<SYN,ACK>` of `syn_ack`, advertising the route's MSS capped at
  65,535 (`advertisedOf`) and reading the peer's MSS option or the RFC 9293
  default (`peerMssOf`), with the listener's type of service; it is queued on the owed ring (`cookieOwed`) and the
  call answers `Cookie`, or `Untaken` when the ring is full. A peer MSS
  below the table gets no cookie and goes on to the CLOSED path.

Without a key, or with no row keeping the port, the call answers `none` and
leaves the host as it was: the ordinary CLOSED path.

`cookie_overflow_effect` states a run as `CookieOverflowRun` (`noKey`,
`unbound`, `held`, `stray`, `noRoute`, `noBucket`, `queued`, `full`). It is
the only proof that unfolds `cookie.Tcp.cookie_overflow`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Cookie

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

/-- The SYN, ACK, RST and FIN bits of a segment's flags. -/
def synOnly (seg : arrive.Seg) : U8 :=
  seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)

/-- The peer MSS RFC 9293 3.7.1 assumes without the option: 536 on IPv4,
1220 on IPv6. -/
def defaultPeerMss : fictionet_proto_tcp.segment.Network → U16
  | .V4 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V4
  | .V6 _ _ => UScalar.cast .U16 conn.DEFAULT_MSS_V6

/-- The peer's MSS: its option, or the default. -/
def peerMssOf (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) : U16 :=
  core.option.Option.unwrap_or decoded.options.mss (defaultPeerMss network)

/-- The MSS the cookie advertises: the route's, capped at 65,535. -/
def advertisedOf (route : U64) : U16 :=
  UScalar.cast .U16 (core.cmp.impls.OrdU64.min route (core.convert.num.FromU64U16.from core.num.U16.MAX))

/-- The owed entry a cookie `<SYN,ACK>` is queued as, with the type of service `tos`. -/
def cookieOwed (ends : conn.Ends) (reply : fictionet_proto_tcp.segment.Outgoing) (mss : U16) (tos : U8) : Owed :=
  { NO_RESET with
    ends,
    seq := reply.sequence,
    ack := reply.acknowledgment,
    flags := reply.flags,
    syn_mss := mss,
    tos }

/-- A run of `Tcp::cookie_overflow`, one constructor per outcome. -/
inductive CookieOverflowRun (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (now : U64) (mtu : U32) :
    Option Arrived × Tcp M Bf Rn Rw Ow → Prop
  /-- No cookie key. -/
  | noKey (noCodec : s.cookies = none) :
      CookieOverflowRun s network decoded seg now mtu (none, s)
  /-- No row keeps the destination port. -/
  | unbound {codec : cookie.CookieCodec} (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port = ok none) :
      CookieOverflowRun s network decoded seg now mtu (none, s)
  /-- A valid cookie confirmation with no row in LISTEN: dropped. -/
  | held {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends} {mss : U16} {isn : U32}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (notSyn : synOnly seg ≠ arrive.SYN)
      (cookie : cookie.Tcp.cookie_of mem s ends seg now = ok (some (mss, isn))) :
      CookieOverflowRun s network decoded seg now mtu (some .Dropped, s)
  /-- Not a bare `<SYN>` and not a valid confirmation: the CLOSED path. -/
  | stray {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (notSyn : synOnly seg ≠ arrive.SYN)
      (cookie : cookie.Tcp.cookie_of mem s ends seg now = ok none) :
      CookieOverflowRun s network decoded seg now mtu (none, s)
  /-- A bare `<SYN>` from an IPv4-mapped IPv6 source: dropped with no reply. -/
  | mapped {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (syn : synOnly seg = arrive.SYN)
      (isMapped : mapped_source network = ok true) :
      CookieOverflowRun s network decoded seg now mtu (some .Dropped, s)
  /-- A bare `<SYN>` on a route without room for an MSS: the CLOSED path. -/
  | noRoute {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends} {route : U64}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (syn : synOnly seg = arrive.SYN)
      (deviceMss : conn.device_mss network mtu = ok route) (small : route < 4#u64)
      (unmapped : mapped_source network = ok false) :
      CookieOverflowRun s network decoded seg now mtu (none, s)
  /-- A bare `<SYN>` whose MSS is below the table: the CLOSED path. -/
  | noBucket {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends} {route : U64}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (syn : synOnly seg = arrive.SYN)
      (deviceMss : conn.device_mss network mtu = ok route) (room : ¬ route < 4#u64)
      (synAck : cookie.CookieCodec.syn_ack codec ends seg.seq (peerMssOf network decoded)
        (advertisedOf route) now = ok none)
      (unmapped : mapped_source network = ok false) :
      CookieOverflowRun s network decoded seg now mtu (none, s)
  /-- The cookie `<SYN,ACK>` is queued. -/
  | queued {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends} {route : U64}
      {reply : fictionet_proto_tcp.segment.Outgoing} {listener : conn.Conn Bf Rn} {s1 : Tcp M Bf Rn Rw Ow}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (syn : synOnly seg = arrive.SYN)
      (deviceMss : conn.device_mss network mtu = ok route) (room : ¬ route < 4#u64)
      (synAck : cookie.CookieCodec.syn_ack codec ends seg.seq (peerMssOf network decoded)
        (advertisedOf route) now = ok (some reply))
      (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some listener))
      (queue : Tcp.queue_owed mem s
        (cookieOwed ends reply (advertisedOf route) listener.settings.listener_tos) = ok (true, s1))
      (unmapped : mapped_source network = ok false) :
      CookieOverflowRun s network decoded seg now mtu (some .Cookie, s1)
  /-- The owed ring is full: the `<SYN>` is not taken. -/
  | full {codec : cookie.CookieCodec} {at_ : Usize} {ends : conn.Ends} {route : U64}
      {reply : fictionet_proto_tcp.segment.Outgoing} {listener : conn.Conn Bf Rn} {s1 : Tcp M Bf Rn Rw Ow}
      (keyed : s.cookies = some codec)
      (slot : Tcp.persistent_listener_slot mem s network decoded.fields.destination_port =
        ok (some at_))
      (endsOf : ends_of network decoded.fields.source_port decoded.fields.destination_port = ok ends)
      (syn : synOnly seg = arrive.SYN)
      (deviceMss : conn.device_mss network mtu = ok route) (room : ¬ route < 4#u64)
      (synAck : cookie.CookieCodec.syn_ack codec ends seg.seq (peerMssOf network decoded)
        (advertisedOf route) now = ok (some reply))
      (row : mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows at_ = ok (some listener))
      (queue : Tcp.queue_owed mem s
        (cookieOwed ends reply (advertisedOf route) listener.settings.listener_tos) = ok (false, s1))
      (unmapped : mapped_source network = ok false) :
      CookieOverflowRun s network decoded seg now mtu (some .Untaken, s1)

private theorem bne_false {a b : U8} (h : a = b) : (a != b) = false := by simp [h]

private theorem bne_true {a b : U8} (h : a ≠ b) : (a != b) = true := by simp [h]

/-- The MSS a cookie reply carries is the one it advertises. -/
private theorem reply_mss {codec : cookie.CookieCodec} {ends : conn.Ends} {isn : U32}
    {peerMss advertised : U16} {now : U64} {reply : fictionet_proto_tcp.segment.Outgoing}
    (synAck : cookie.CookieCodec.syn_ack codec ends isn peerMss advertised now = ok (some reply)) :
    reply.options.mss = some advertised := by
  cases (syn_ack_effect codec ends isn peerMss advertised now _).mp synAck with
  | reply _ _ => rfl

/-- The effect lemma of `Tcp::cookie_overflow`. -/
theorem cookie_overflow_effect (s : Tcp M Bf Rn Rw Ow) (network : fictionet_proto_tcp.segment.Network)
    (decoded : fictionet_proto_tcp.segment.Decoded) (seg : arrive.Seg) (now : U64) (mtu : U32)
    (r : Option Arrived × Tcp M Bf Rn Rw Ow) :
    cookie.Tcp.cookie_overflow mem s network decoded seg now mtu = ok r ↔
      CookieOverflowRun mem s network decoded seg now mtu r := by
  unfold cookie.Tcp.cookie_overflow
  constructor
  · intro run
    cases keyed : s.cookies with
    | none =>
      simp only [keyed] at run
      cases Library.ok_inj run
      exact .noKey keyed
    | some codec =>
      simp only [keyed] at run
      obtain ⟨o, slot, run⟩ := Library.bind_ok_inv run
      cases o with
      | none =>
        simp only at run
        cases Library.ok_inj run
        exact .unbound keyed slot
      | some at_ =>
        simp only at run
        obtain ⟨ends, endsOf, run⟩ := Library.bind_ok_inv run
        simp only [lift, bind_ok] at run
        by_cases syn : synOnly seg = arrive.SYN
        · simp only [show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
              != arrive.SYN) = false from bne_false syn, Bool.false_eq_true, ↓reduceIte] at run
          obtain ⟨isMapped, mappedOk, run⟩ := Library.bind_ok_inv run
          cases isMapped with
          | true =>
            simp only [↓reduceIte] at run
            cases Library.ok_inj run
            exact .mapped keyed slot endsOf syn mappedOk
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨route, deviceMss, run⟩ := Library.bind_ok_inv run
            by_cases small : route < 4#u64
            · simp only [small, ↓reduceIte] at run
              cases Library.ok_inj run
              exact .noRoute keyed slot endsOf syn deviceMss small mappedOk
            · simp only [small, ↓reduceIte] at run
              obtain ⟨d, dflt, run⟩ := Library.bind_ok_inv run
              have dd : d = defaultPeerMss network := by
                cases network <;> exact (Library.ok_inj dflt).symm
              subst dd
              obtain ⟨o1, synAck, run⟩ := Library.bind_ok_inv run
              cases o1 with
              | none =>
                cases Library.ok_inj run
                exact .noBucket keyed slot endsOf syn deviceMss small synAck mappedOk
              | some reply =>
                simp only [reply_mss synAck] at run
                obtain ⟨_, row, run⟩ := Library.bind_ok_inv run
                obtain ⟨_, listener, _, _, hit, _⟩ := persistent_listener_slot_first mem _ _ slot
                cases Library.ok_inj (row.symm.trans hit.read)
                obtain ⟨b1, s1, queue, run⟩ := Library.bind_pair_ok_inv run
                cases b1 with
                | true =>
                  simp only [↓reduceIte] at run
                  cases Library.ok_inj run
                  exact .queued keyed slot endsOf syn deviceMss small synAck row queue mappedOk
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at run
                  cases Library.ok_inj run
                  exact .full keyed slot endsOf syn deviceMss small synAck row queue mappedOk
        · simp only [show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
              != arrive.SYN) = true from bne_true syn, ↓reduceIte] at run
          obtain ⟨o1, cookie, run⟩ := Library.bind_ok_inv run
          cases o1 with
          | none =>
            simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true,
              ↓reduceIte] at run
            cases Library.ok_inj run
            exact .stray keyed slot endsOf syn cookie
          | some mss =>
            simp only [core.option.Option.is_some, Option.isSome_some, ↓reduceIte] at run
            cases Library.ok_inj run
            exact .held keyed slot endsOf syn cookie
  · intro run
    cases run with
    | noKey noCodec => simp only [noCodec]
    | unbound keyed slot =>
      simp only [keyed, slot, bind_ok]
    | held keyed slot endsOf notSyn cookie =>
      simp only [keyed, slot, bind_ok, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = true from bne_true notSyn, cookie, core.option.Option.is_some,
        Option.isSome_some]
    | stray keyed slot endsOf notSyn cookie =>
      simp only [keyed, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = true from bne_true notSyn, cookie, core.option.Option.is_some,
        Option.isSome_none]
    | mapped keyed slot endsOf syn isMapped =>
      simp only [keyed, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = false from bne_false syn, isMapped]
    | noRoute keyed slot endsOf syn deviceMss small unmapped =>
      simp only [keyed, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = false from bne_false syn, unmapped, deviceMss, small]
    | noBucket keyed slot endsOf syn deviceMss room synAck unmapped =>
      simp only [peerMssOf, advertisedOf] at synAck
      simp only [keyed, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = false from bne_false syn, unmapped, deviceMss, room]
      cases network <;> simp only [defaultPeerMss] at synAck <;> simp only [bind_ok, synAck]
    | queued keyed slot endsOf syn deviceMss room synAck row queue unmapped =>
      have mss := reply_mss synAck
      simp only [peerMssOf, advertisedOf] at synAck
      simp only [cookieOwed] at queue
      simp only [keyed, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = false from bne_false syn, unmapped, deviceMss, room]
      cases network <;> simp only [defaultPeerMss] at synAck <;>
        simp only [bind_ok, synAck, mss, row] <;> rw [queue, Library.bind_ok_pair] <;>
        simp only [↓reduceIte]
    | full keyed slot endsOf syn deviceMss room synAck row queue unmapped =>
      have mss := reply_mss synAck
      simp only [peerMssOf, advertisedOf] at synAck
      simp only [cookieOwed] at queue
      simp only [keyed, slot, bind_ok, Bool.false_eq_true, ↓reduceIte, endsOf, lift,
        show (seg.flags &&& (arrive.SYN ||| arrive.ACK ||| arrive.RST ||| arrive.FIN)
          != arrive.SYN) = false from bne_false syn, unmapped, deviceMss, room]
      cases network <;> simp only [defaultPeerMss] at synAck <;>
        simp only [bind_ok, synAck, mss, row] <;> rw [queue, Library.bind_ok_pair] <;>
        simp only [Bool.false_eq_true, ↓reduceIte]

end TcpEffect.Cookie
