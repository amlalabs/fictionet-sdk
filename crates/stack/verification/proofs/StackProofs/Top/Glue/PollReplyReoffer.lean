import StackProofs.Acceptance.OnMemory
import LinkLayer.Top.SendTo
import StackProofs.Effect.Tx.PrepareTcpEth
import StackProofs.Top.Glue.PollReplyIpHeader
import StackProofs.Top.Glue.TcpPrepare

/-! # A reply that still waits when TCP offers it again -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackDriven.Prepare (ipTakes)
open fictionet_layer_link (Link)

set_option autoImplicit false

variable {lm : _root_.Link.Calls.LinkMemory}

namespace StackGlue.Poll

/-- Either IP waits on the reply or IP's frame waits for its next hop. -/
def ReplyWaitsBelow {R MB : Usize} (s : stackOn! lm R MB) (rq : fictionet_interface_datagrams.IpSend U32 Unit) : Prop :=
  (ipTakes R MB).LayerInst.header s.ip rq = ok (.Later, s.ip) ∨
    ∃ hd link, (ipTakes R MB).LayerInst.header s.ip rq = ok (.Now hd, s.ip) ∧
      Link.supports_family lm.mem s.link rq.destination = ok true ∧
      lm.takes.LayerInst.header s.link hd.requested = ok (.Later, link)

/-- The same reply waits when it is offered at a state with the same routing and link answers. -/
theorem LowerAt.reoffer_waiting_reply {p : PublicProfile} {m n : PublicModel p} {a b : stackOn! p.link p.R p.MB}
    (before : LowerAt m (unlimitedStack a)) (after : LowerAt n (unlimitedStack b)) (oldTime : IpRoutesNow a) (newTime : IpRoutesNow b)
    (clock : b.last_now = a.last_now) (hops : HopsKept a.ip b.ip) (tests : b.ip.host.six = a.ip.host.six)
    (family : ∀ address, Link.supports_family p.link.mem b.link address = Link.supports_family p.link.mem a.link address)
    (later : ∀ {request link},
      p.link.takes.LayerInst.header a.link request = ok (.Later, link) →
        ∃ next, p.link.takes.LayerInst.header b.link request = ok (.Later, next))
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} (short : rq.payload.val ≤ 32)
    (source : match rq.destination with
      | .V4 _ => ∃ s, rq.source = .V4 s ∧ core.num.U32.from_be_bytes s ≠ 0#u32
      | .V6 _ => ∃ s, rq.source = .V6 s ∧ core.num.U128.from_be_bytes s ≠ 0#u128)
    (waits : ReplyWaitsBelow a rq) : ReplyWaitsBelow b rq := by
  have reoffer {answer} (first : (ipTakes p.R p.MB).LayerInst.header a.ip rq = ok (answer, a.ip))
      (usable : ∀ why, answer ≠ .Never why) :=
    before.reoffer_short_reply after oldTime newTime clock hops tests short source first usable
  rcases waits with wait | ⟨hd, link, ready, supported, wait⟩
  · exact .inl (reoffer wait nofun)
  · obtain ⟨next, stays⟩ := later wait
    exact .inr ⟨hd, next, reoffer ready nofun, (family _).trans supported, stays⟩

/-- In the native fast path, a waiting reply either waits in IP or has a frame that waits in Link. -/
theorem ReplyWaitsBelow.fast_header {R MB : Usize} {s : stackOn! lm R MB}
    {rq : fictionet_interface_datagrams.IpSend U32 Unit} (waits : ReplyWaitsBelow s rq) :
    tx.Stack.tx_ip_header lm.mem s rq = ok .Later ∨
      ∃ hd link, tx.Stack.tx_ip_header lm.mem s rq = ok (.Now hd) ∧
        lm.takes.LayerInst.header s.link hd.requested = ok (.Later, link) := by
  rcases waits with wait | ⟨hd, link, now_, supported, wait⟩
  · exact .inl ((StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans
      (StackGlue.tx_ip_header_nonready_eq _ _ _ _ wait nofun))
  · exact .inr ⟨hd, link, (StackEffect.Tx.tx_ip_header_turn _ .First _).symm.trans
      (StackGlue.tx_ip_header_now _ _ _ supported now_), wait⟩

/-- The native Ethernet preparation of this reply puts it off in IP or at Link. -/
theorem ReplyWaitsBelow.prepare_eth {M B C G O : Type} {r mb : Usize}
    {mem : fictionet_layer_tcp.memory.Memory M B C G O} {s out : stackOn! lm r mb}
    {host prepared after : fictionet_layer_tcp.Tcp M B C G O}
    {unit : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 Unit)} {step : tx.TcpEthStep}
    (waits : ReplyWaitsBelow s unit.requested)
    (offered : fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.prepare
      mem host s.last_now = ok (some unit, prepared))
    (run : StackEffect.Tx.PrepareTcpEth mem s host step out after) :
    ∃ told, (told = prepared ∨ ∃ hop,
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.waiting_for_v6
        mem prepared hop = ok told) ∧
      fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.deferred
        mem told s.last_now = ok after := by
  cases run with
  | idle other => cases (Library.ok_pair_inj (offered.symm.trans other)).1
  | emit other ready sent _ _ | refused other ready sent _ _ =>
    obtain ⟨same, rfl⟩ := Library.ok_pair_inj (offered.symm.trans other)
    obtain rfl := Option.some.inj same
    rcases waits.fast_header with wait | ⟨hd, link, now_, wait⟩
    · cases Library.ok_inj (wait.symm.trans ready)
    · have sameHeader := layer.Sending.Now.inj (Library.ok_inj (now_.symm.trans ready))
      subst hd
      have sentHeader := LinkLayerTop.send_to_prepared sent
      first
        | obtain ⟨_, _, _, sentHeader⟩ := sentHeader
          cases (Library.ok_pair_inj (wait.symm.trans sentHeader)).1
        | cases (Library.ok_pair_inj (wait.symm.trans sentHeader.2.2)).1
  | unresolved other _ _ run =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (offered.symm.trans other)
    cases run with
    | @waits _ _ hop _ _ _ _ _ named _ deferred =>
      refine ⟨_, ?_, deferred⟩
      cases hop with
      | none => exact .inl (Library.ok_inj named).symm
      | some hop => exact .inr ⟨hop, named⟩
  | later other _ _ deferred =>
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj (offered.symm.trans other)
    exact ⟨_, .inl rfl, deferred⟩
  | never other denied _ =>
    obtain ⟨same, rfl⟩ := Library.ok_pair_inj (offered.symm.trans other)
    obtain rfl := Option.some.inj same
    rcases waits.fast_header with wait | ⟨_, _, ready, _⟩
    · cases Library.ok_inj (wait.symm.trans denied)
    · cases Library.ok_inj (ready.symm.trans denied)

end StackGlue.Poll
