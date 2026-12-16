import StackProofs.Top.Glue.PollTcpRetryOperations
import StackProofs.Top.Glue.PollNativeTransportRetryCache
import StackProofs.Top.Glue.PollNativeLowerQuietCache

/-! # What a native TCP `.Retry` changes below TCP

The five native branches and the stack each one returns. A refusal changes
only whose turn it is. An IP wait arms IP's wake. A Link wait stores Link's
answer to `want`, which asks for the next hop, and the cached deadline. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_interface_datagrams (IpSend SendRefusal)
open fictionet_interface_packets (Frame)
open fictionet_layer_link (Link)
open StackDriven.Prepare (ipLayer linkTakes)
open StackEffect.Tx (linkMem)
open StackGlue (tcpLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {D TM UM TE UE B G C O U P Rows Addr : Type}

/-- The stack `s'` that a TCP `.Retry` returned from `s` for the request `rq`,
with the Link or IP answer that caused it. -/
inductive TcpRetryEffect (s s' : Stack R MB) (rq : IpSend U32 Unit) : Prop where
  /-- IP cannot send yet. Only its two wake times are written, and the same
  request still has to wait. -/
  | ipWait {wantWake identWake : U64}
      (later : (ipLayer R MB).header s.ip rq = ok (.Later, s.ip))
      (wanted : (ipLayer R MB).want s.ip s.last_now rq = ok s'.ip)
      (still : (ipLayer R MB).header s'.ip rq = ok (.Later, s'.ip))
      (stack : s' = { s with
        ip := { s.ip with host := { s.ip.host with want_wake := wantWake, ident4_wake := identWake } }
        turn := .Second })
  /-- IP refuses the request. -/
  | ipRefused {why : SendRefusal}
      (never : (ipLayer R MB).header s.ip rq = ok (.Never why, s.ip))
      (stack : s' = { s with turn := .Second })
  /-- IP has a header, but Link does not carry this address family. -/
  | familyDisabled {hop : layer.Header (Frame U32)}
      (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
      (notCarried : Link.supports_family linkMem s.link rq.destination = ok false)
      (stack : s' = { s with turn := .Second })
  /-- Link has no address for the next hop yet and now asks for it. -/
  | linkWait {hop : layer.Header (Frame U32)}
      (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
      (later : linkTakes.LayerInst.header s.link hop.requested = ok (.Later, s.link))
      (wanted : linkTakes.LayerInst.want s.link s.last_now hop.requested = ok s'.link)
      (stack : s' = { s with
        link := s'.link
        turn := .Second
        link_due := if s'.link.due < s'.link.arp_due then s'.link.due else s'.link.arp_due })
  /-- Link refuses the next hop. -/
  | linkRefused {hop : layer.Header (Frame U32)} {why : SendRefusal}
      (ready : (ipLayer R MB).header s.ip rq = ok (.Now hop, s.ip))
      (never : linkTakes.LayerInst.header s.link hop.requested = ok (.Never why, s.link))
      (stack : s' = { s with turn := .Second })

/-- Link's state is as it was, or it is the answer to one `want`. -/
def TcpRetryLinkWrite (s s' : Stack R MB) : Prop :=
  s'.link = s.link ∨ ∃ hop, linkTakes.LayerInst.want s.link s.last_now hop = ok s'.link

/-- Every native TCP `.Retry` is one of the five, for the request TCP prepared. -/
theorem TcpRetryOps.effect {isIp : Bool} {driver : device.Device D}
    {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    {s s' : iface.InterfaceOf R MB} {ts : time.Instant} {dev dev' : D}
    {set set' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (ops : TcpRetryOps driver tcp udp isIp s s' ts dev dev' set set') :
    ∃ unit offered, (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).prepare set.tcp.host
        s.stack.last_now = ok (some unit, offered) ∧
      TcpRetryEffect s.stack s'.stack unit.requested ∧
      (isIp = true → s'.stack.link = s.stack.link) := by
  cases ops with
  | ipWait prepared later wanted _ iface _ _ _ _ =>
    subst iface
    obtain ⟨wantWake, identWake, rfl⟩ := ip_want_wake_fields wanted
    exact ⟨_, _, prepared, .ipWait later wanted (ip_want_later_header later wanted) rfl, fun _ => rfl⟩
  | ipRefused prepared never _ iface _ _ _ _ =>
    subst iface
    exact ⟨_, _, prepared, .ipRefused never rfl, fun _ => rfl⟩
  | familyDisabled prepared notCarried _ _ ready _ _ iface _ _ _ _ =>
    subst iface
    exact ⟨_, _, prepared, .familyDisabled ready notCarried rfl, fun _ => rfl⟩
  | ethLinkWait prepared _ ready _ _ later wanted _ _ _ iface _ _ _ _ =>
    subst iface
    exact ⟨_, _, prepared, .linkWait ready later wanted rfl, fun bare => by cases bare⟩
  | ethLinkRefused prepared _ ready _ _ never _ _ iface _ _ _ _ =>
    subst iface
    exact ⟨_, _, prepared, .linkRefused ready never rfl, fun bare => by cases bare⟩

theorem TcpRetryEffect.linkWrite {s s' : Stack R MB} {rq : IpSend U32 Unit}
    (effect : TcpRetryEffect s s' rq) : TcpRetryLinkWrite s s' := by
  cases effect with
  | ipWait _ _ _ stack | ipRefused _ stack | familyDisabled _ _ stack | linkRefused _ _ stack =>
    exact .inl ((congrArg (fun t : Stack R MB => t.link) stack :))
  | linkWait _ _ wanted _ => exact .inr ⟨_, wanted⟩

/-- The clock, the IPv6 route table and the cached route of IP are kept, so
the next header read sees the same cache at the same time. -/
theorem TcpRetryEffect.cache {s s' : Stack R MB} {rq : IpSend U32 Unit}
    (effect : TcpRetryEffect s s' rq) :
    s'.last_now = s.last_now ∧ s'.turn = .Second ∧ s'.ip.host.now = s.ip.host.now ∧
      liveRoutes6 s'.ip = liveRoutes6 s.ip ∧ s'.ip.host.last6 = s.ip.host.last6 ∧
      s'.ip.host.last6_until = s.ip.host.last6_until ∧
      s'.sources = s.sources ∧ s'.addresses = s.addresses ∧
      (IpLast6FreshAtPollClock s → IpLast6FreshAtPollClock s') := by
  have kept : s'.last_now = s.last_now ∧ s'.turn = .Second ∧ s'.sources = s.sources ∧
      s'.addresses = s.addresses ∧ ∃ wantWake identWake, s'.ip =
        { s.ip with host := { s.ip.host with want_wake := wantWake, ident4_wake := identWake } } := by
    cases effect with
    | ipWait _ _ _ stack =>
      exact ⟨(congrArg (fun t : Stack R MB => t.last_now) stack :), (congrArg (fun t : Stack R MB => t.turn) stack :), (congrArg (fun t : Stack R MB => t.sources) stack :),
        (congrArg (fun t : Stack R MB => t.addresses) stack :), _, _, (congrArg (fun t : Stack R MB => t.ip) stack :)⟩
    | ipRefused _ stack | familyDisabled _ _ stack | linkRefused _ _ stack | linkWait _ _ _ stack =>
      exact ⟨(congrArg (fun t : Stack R MB => t.last_now) stack :), (congrArg (fun t : Stack R MB => t.turn) stack :), (congrArg (fun t : Stack R MB => t.sources) stack :),
        (congrArg (fun t : Stack R MB => t.addresses) stack :), s.ip.host.want_wake, s.ip.host.ident4_wake, (congrArg (fun t : Stack R MB => t.ip) stack :)⟩
  obtain ⟨clock, turn, sources, addresses, _, _, ip⟩ := kept
  refine ⟨clock, turn, by rw [ip], by rw [ip]; rfl, by rw [ip], by rw [ip], sources, addresses, fun fresh => ?_⟩
  unfold IpLast6FreshAtPollClock at fresh ⊢
  rw [clock, ip]
  exact fresh

#print axioms TcpRetryOps.effect
#print axioms TcpRetryEffect.linkWrite
#print axioms TcpRetryEffect.cache

end StackGlue.Poll
