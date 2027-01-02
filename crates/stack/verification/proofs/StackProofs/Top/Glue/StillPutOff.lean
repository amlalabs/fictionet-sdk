import IpLayer.Top.Inside.ForeignSource
import LinkLayer.Top.LacksHop
import StackProofs.Top.Glue.PollPublicLinkPrepared
import StackProofs.Top.Glue.PollPublicPollJoinInsideSendIp
import StackProofs.Top.Glue.PollReplyReoffer
import StackProofs.Top.Glue.Settles
import StackProofs.Top.Glue.TransportProtocolNumbers
import TcpLayer.Top.Wake.PutOffOnly

/-! # What the layers below put off once, they put off again

TCP asks for the same packet each time it offers a reset it owes, and drops the reset on any refusal. So a reset still owed
was answered `Later` when it was put off. And no segment between the ends of one that was put off can stay inside the host
(`StaysOut`). Nothing that these answers read has changed since, or TCP was told (`StillPutOff.untold`), so they are the same
again (`StillPutOff.now`). And where Link answered for a reset, it still has no link address for the hop that IP picks
(`StillPutOff.lacks`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {lm : _root_.Link.Calls.LinkMemory}

section

variable {im : IpMemory} {s : stackOn! lm im} {network : fictionet_proto_tcp.segment.Network}
    {source destination : addresses.Address}

/-- A packet between these addresses is for another host, or its source is no address of this one. -/
def Apart (s : stackOn! lm im) (source destination : addresses.Address) : Prop :=
  tx.Stack.turns_back lm.mem im.mem s destination = ok false ∨
    fictionet_layer_ip.Host.takes_local (ipMem im) s.ip.host source = ok false

/-- No segment between the addresses of `network` can stay inside the host. -/
def StaysOut (s : stackOn! lm im) : fictionet_proto_tcp.segment.Network → Prop
  | .V4 source destination =>
    Apart s (.V4 (core.num.U32.to_be_bytes source)) (.V4 (core.num.U32.to_be_bytes destination))
  | .V6 source destination =>
    Apart s (.V6 (core.num.U128.to_be_bytes source)) (.V6 (core.num.U128.to_be_bytes destination))

variable {who : Option fictionet_layer_tcp.Owed} {tos : U8} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}

theorem stays_out_iff (asks : TcpTop.AsksFor who network tos rq) : StaysOut s network ↔ Apart s rq.source rq.destination := by
  cases network with
  | V4 => rw [(asks.four rfl).1, (asks.four rfl).2]; rfl
  | V6 => rw [(asks.six rfl).1, (asks.six rfl).2]; rfl

theorem StaysOut.apart (out : StaysOut s network) (ends : fictionet_layer_tcp.addresses_of network = ok (source, destination)) :
    Apart s source destination := by
  cases network <;> first | rw [TcpEffect.addresses_of_v4] at ends | rw [TcpEffect.addresses_of_v6] at ends
  all_goals obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ends; exact out

/-- **No packet between such addresses gets a header inside the host.** -/
theorem Apart.no_header (apart : Apart s rq.source rq.destination) (protocol : rq.protocol = fictionet_layer_tcp.PROTOCOL)
    {outside header} : ¬ StackEffect.Tx.HeaderFound s rq outside true (.Now header) := by
  rintro (_ | ⟨headed, home⟩)
  rcases apart with away | foreign
  · cases Library.ok_inj (away.symm.trans home)
  · refine IpLayerTop.foreign_no_header foreign ?_ headed
    rw [protocol, tcp_protocol_number, fictionet_layer_ip.UDP]
    decide

end

variable {p : PublicProfile} {start a b : stackOn! p.link p.ip} {who : Option fictionet_layer_tcp.Owed}
  {network : fictionet_proto_tcp.segment.Network}

/-- **A segment that waits in IP, or is refused there for its addresses, has a foreign source.** -/
theorem LowerAt.foreign_source {m : PublicModel p} (at_ : LowerAt m (unlimitedStack a)) {tos : U8}
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (asks : TcpTop.AsksFor who network tos rq)
    (refused : (∃ next, (ipTakes p.ip).LayerInst.header a.ip rq = ok (.Later, next)) ∨
      tx.Stack.turns_back p.link.mem p.ip.mem a rq.destination = ok true ∧
        fictionet_layer_ip.Ip.header_inside (ipMem p.ip) a.ip rq = ok (.Never .Arguments)) :
    fictionet_layer_ip.Host.takes_local (ipMem p.ip) a.ip.host rq.source = ok false := by
  obtain ⟨_, _, _, _, _, _, atSt⟩ := at_.ip
  have routed := atSt.routedAt
  rcases refused with ⟨_, later⟩ | ⟨home, never⟩
  · obtain ⟨-, _, inside⟩ := routed.inv.inside_answers rq
    cases IpLayerTop.header_inside_later (IpLayerTop.header_ready.mp later).1 inside
    exact routed.inv.reads.later_source inside
  · refine routed.refused_source
      (IpLayerTop.ipAddrOf_eq _ ▸ turns_back_self routed ((turns_back_at_any_limit ..).trans home)) ?_ asks.lives ?_ never
    · cases network with
      | V4 => exact iff_of_true ⟨_, (asks.four rfl).1⟩ ⟨_, (asks.four rfl).2⟩
      | V6 =>
        exact iff_of_false (fun ⟨_, is⟩ => nomatch (asks.six rfl).1.symm.trans is) fun ⟨_, is⟩ =>
            nomatch (asks.six rfl).2.symm.trans is
    · refine not_or.mpr ⟨not_not.mpr asks.bare, ?_⟩
      rw [asks.protocol, tcp_protocol_number, IpEffect.extensionProtocol6]; decide

/-- It stays so while the routing does. -/
theorem StaysOut.kept {c₀ c₁ e4₀ e4₁ g4 g4₁ g6 g6₁ six₀ six₁ ctor ctor₁ l h l' h'} (out : StaysOut a network)
    (before : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h) (after : IpNativeUnifiedRel c₁ e4₁ g4₁ g6₁ six₁ ctor₁ b.ip l' h')
    (oldTime : IpRoutesNow a) (newTime : IpRoutesNow b) (clock : b.last_now = a.last_now) (hops : HopsKept a.ip b.ip)
    (medium : b.link.medium = a.link.medium) : StaysOut b network := by
  have turned := turns_back_kept before after oldTime newTime clock hops medium
  have taken := takes_local_still before after oldTime newTime clock hops
  cases network <;> exact out.imp (turned _).trans (taken _).trans

/-- The layers below put off a segment between the addresses `network` at `start`: the reset `who`, or a connection's. -/
structure PutOffBelow (start : stackOn! p.link p.ip) (who : Option fictionet_layer_tcp.Owed)
    (network : fictionet_proto_tcp.segment.Network) : Prop where
  lower : ∃ m : PublicModel p, LowerAt m (unlimitedStack start)
  routes : IpRoutesNow start
  called : ∃ config defers, LinkLayerTop.LinkCalled config defers start.link
  out : StaysOut start network
  waits : ∀ owed ∈ who, ∃ request, TcpTop.OwedRequest owed request ∧ ReplyWaitsBelow start request

/-- They put it off, and TCP was told nothing since. And nothing below ended; or Link has yet to tell IP what ended, and then TCP
hears of it. -/
def StillPutOff (a : stackOn! p.link p.ip) (who : Option fictionet_layer_tcp.Owed) (network : fictionet_proto_tcp.segment.Network) :
    Prop :=
  ∃ start, PutOffBelow start who network ∧ Untold start a ∧ (0 < a.link.owed_up_len.val ∨ Settles start a)

theorem StillPutOff.untold (waits : StillPutOff a who network) (untold : Untold a b) : StillPutOff b who network :=
  have ⟨start, put, since, held⟩ := waits
  ⟨start, put, since.trans untold, held.imp untold.link.notices untold.settles⟩

/-- What was put off is put off again while nothing below ends. -/
theorem PutOffBelow.kept {n : PublicModel p} (put : PutOffBelow start who network) (held : Settles start a)
    (lower : LowerAt n (unlimitedStack a)) (routes : IpRoutesNow a)
    (called : ∃ config defers, LinkLayerTop.LinkCalled config defers a.link) : PutOffBelow a who network := by
  obtain ⟨⟨_, before⟩, old, -, out, waits⟩ := put
  refine ⟨⟨n, lower⟩, routes, called, out.kept before.ip lower.ip old routes held.clock held.hops held.medium, fun owed is => ?_⟩
  obtain ⟨request, asks, waits⟩ := waits owed is
  exact ⟨request, asks, before.reoffer_waiting_reply lower old routes held.clock held.hops held.six held.medium held.family
      held.later
    asks.short asks.plain waits⟩

/-- **Once Link has told IP all**, the layers below put it off again. -/
theorem StillPutOff.now {n : PublicModel p} (waits : StillPutOff a who network) (told : a.link.owed_up_len.val = 0)
    (lower : LowerAt n (unlimitedStack a)) (routes : IpRoutesNow a)
    (called : ∃ config defers, LinkLayerTop.LinkCalled config defers a.link) : PutOffBelow a who network := by
  obtain ⟨start, put, -, owes | held⟩ := waits
  · exact absurd told owes.ne'
  · exact put.kept held lower routes called

/-- **While TCP is told nothing**, IP answers a reset `Later`, or on Ethernet `Now` for a hop that Link has no link address for. -/
theorem StillPutOff.lacks {n : PublicModel p} {owed} (waits : StillPutOff a (some owed) network)
    (after : IpNativeUnifiedRel n.base.ipCfg [] [] [] publicInitialSix n.base.ipStart a.ip n.ipLog n.ipEvents)
    (routes : IpRoutesNow a) :
    ∃ request, TcpTop.OwedRequest owed request ∧ ((ipTakes p.ip).LayerInst.header a.ip request = ok (.Later, a.ip) ∨
        ∃ header, (ipTakes p.ip).LayerInst.header a.ip request = ok (.Now header, a.ip) ∧
          a.link.medium = .Ethernet ∧ LinkLayerTop.LacksHop a.link header.requested.next_hop) := by
  obtain ⟨start, ⟨⟨m, before⟩, old, ⟨_, _, called⟩, -, waits⟩, untold, -⟩ := waits
  obtain ⟨request, asks, waits⟩ := waits owed rfl
  have again {answer} (first : (ipTakes p.ip).LayerInst.header start.ip request = ok (answer, start.ip)) :=
    reoffer_short_reply before.ip after old routes untold.clock untold.ip untold.six asks.short asks.plain first
  refine ⟨request, asks, waits.imp (again · nofun) fun ⟨header, _, first, ethernet, _, later, _⟩ => ⟨header, again first nofun, ?_, ?_⟩⟩
  · exact untold.link.medium.trans ethernet
  · have related : LinkRelated m.base (unlimitedStack start).link := ⟨_, _, before.link⟩
    have medium := related.medium.symm.trans ((LinkLayerTop.limited_medium ..).trans ethernet)
    exact (LinkLayerTop.LacksHop.of_later (a := start.link) (.of_limited (related.ethernet medium)) called.ready.2.1 later).kept untold.link

/-- And the segment does not stay inside the host. -/
theorem StillPutOff.out {c₀ e4₀ g4 g6 six₀ ctor l h} (waits : StillPutOff a who network)
    (after : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor a.ip l h) (routes : IpRoutesNow a) : StaysOut a network := by
  obtain ⟨start, ⟨⟨_, before⟩, old, -, out, -⟩, untold, -⟩ := waits
  exact out.kept before.ip after old routes untold.clock untold.ip untold.link.medium

#print axioms StillPutOff.untold
#print axioms StillPutOff.now

end StackGlue.Poll
