import LinkLayer.Top.SendTo
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Top.Glue.PollReplyIpHeader
import StackProofs.Top.Glue.TcpPrepare
import StackProofs.Top.Glue.TurnsBackKept

/-! # A reply that still waits when TCP offers it again -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open _root_.Ip.Calls (IpMemory)
open StackDriven.Prepare (ipTakes)
open fictionet_layer_link (Link)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Either IP waits on the reply, or the reply leaves the host and IP's frame waits for its next hop. -/
def ReplyWaitsBelow {im : IpMemory} (s : stackOn! lm im) (rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading) : Prop :=
  (ipTakes im).LayerInst.header s.ip rq = ok (.Later, s.ip) ∨
    ∃ hd link, (ipTakes im).LayerInst.header s.ip rq = ok (.Now hd, s.ip) ∧
      s.link.medium = .Ethernet ∧ Link.supports_family lm.mem s.link rq.destination = ok true ∧
      lm.takes.LayerInst.header s.link hd.requested = ok (.Later, link) ∧
      tx.Stack.turns_back lm.mem im.mem s rq.destination = ok false

/-- The same reply waits when it is offered at a state with the same routing and link answers. -/
theorem LowerAt.reoffer_waiting_reply {p : PublicProfile} {m n : PublicModel p} {a b : stackOn! p.link p.ip}
    (before : LowerAt m (unlimitedStack a)) (after : LowerAt n (unlimitedStack b)) (oldTime : IpRoutesNow a) (newTime : IpRoutesNow b)
    (clock : b.last_now = a.last_now) (hops : HopsKept a.ip b.ip) (tests : b.ip.host.six = a.ip.host.six)
    (medium : b.link.medium = a.link.medium) (family : ∀ address, Link.supports_family p.link.mem b.link address =
        Link.supports_family p.link.mem a.link address)
    (later : ∀ {request link},
      p.link.takes.LayerInst.header a.link request = ok (.Later, link) →
        ∃ next, p.link.takes.LayerInst.header b.link request = ok (.Later, next))
    {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (short : rq.payload.val ≤ 32)
    (plain : rq.initializing = false)
    (waits : ReplyWaitsBelow a rq) : ReplyWaitsBelow b rq := by
  have reoffer {answer} (first : (ipTakes p.ip).LayerInst.header a.ip rq = ok (answer, a.ip))
      (usable : ∀ why, answer ≠ .Never why) :=
    before.reoffer_short_reply after oldTime newTime clock hops tests short plain first usable
  rcases waits with wait | ⟨hd, link, ready, ethernet, supported, wait, away⟩
  · exact .inl (reoffer wait nofun)
  · obtain ⟨next, stays⟩ := later wait
    exact .inr ⟨hd, next, reoffer ready nofun, medium.trans ethernet, (family _).trans supported, stays,
      (turns_back_kept (a := a) (b := b) before.ip after.ip oldTime newTime clock hops medium _).trans away⟩

/-- The answer the stack finds for a waiting reply: it waits in IP, or it has a frame that waits in Link. -/
theorem ReplyWaitsBelow.found {im : IpMemory} {s : stackOn! lm im} {rq : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading}
    (waits : ReplyWaitsBelow s rq) {home : Bool} {answer : StackEffect.Tx.HeaderAnswer}
    (found : StackEffect.Tx.HeaderFound s rq (tx.Stack.tx_ip_header lm.mem im.mem s rq) home answer) :
    answer = .Later ∨ home = false ∧ s.link.medium = .Ethernet ∧ ∃ hd link, answer = .Now hd ∧
      lm.takes.LayerInst.header s.link hd.requested = ok (.Later, link) := by
  rcases waits with wait | ⟨hd, link, now_, ethernet, supported, wait, away⟩
  · cases found with
    | leaves header =>
      exact .inl (Library.ok_inj (header.symm.trans ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans
        (StackGlue.tx_ip_header_nonready_eq _ _ _ _ wait nofun))))
    | stays header =>
      exact .inl (IpLayerTop.header_inside_later (IpLayerTop.header_ready.mp wait).1 header)
  · cases found with
    | leaves header =>
      exact .inr ⟨rfl, ethernet, hd, link, Library.ok_inj
          (header.symm.trans ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans
        (StackGlue.tx_ip_header_now _ _ _ supported now_))), wait⟩
    | stays _ home => cases Library.ok_inj (home.symm.trans away)

end StackGlue.Poll
