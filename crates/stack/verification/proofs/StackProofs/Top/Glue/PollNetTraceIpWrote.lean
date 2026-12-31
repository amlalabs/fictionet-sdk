import LayerJoin.Effect.ChainWrap
import StackProofs.Top.Glue.PollNativeTransportRouteSuffix
import StackProofs.Top.Glue.PollNetTraceWrapBehind
import StackProofs.Top.Glue.PollPublicPollJoinTurnLayers

/-! # What IP's record gets when a transport's unit leaves in a frame

IP takes the unit in the state where the step began, and its record gets the two events of that send right behind what it had
(`network_wrote`). -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines Machines.Calls
open StackIpTold StackIpLessons
open StackDriven.Prepare (networkTakes)
open fictionet_interface_datagrams (IpSend)

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile} {m : PublicModel p} {T : U64}

/-- IP went on from `m` by calls at `T`, `h` passed since, and `tells` holds of what it logged. -/
def PublicIpStepped (m : PublicModel p) (T : U64) (tells : List IpLayerTop.IpNativeRoutedEv → Prop) (ip : StackDriven.IpState p.ip)
    (h : List PollIpEv) : Prop :=
  (∃ es, PublicIpKept m ip (m.ipLog ++ es) (m.ipEvents ++ h) ∧ Stamped m.ipClockRules m.ipLog T (m.ipLog ++ es) ∧ tells es) ∧
    IpEgressClockReadyAt T ip

/-- The events of a send in a frame change no setting and send no message that IP owed. -/
private theorem NativeTransportEvents.quiet {im : _root_.Ip.Calls.IpMemory} {c₀ e4₀ g4 g6 six₀ ctor l h rq payload es}
    {apart : Prop} {s : StackDriven.IpState im} (sends : NativeTransportEvents c₀ e4₀ g4 g6 six₀ ctor s l h rq payload es) :
    (∀ e ∈ es, IpEvQuiet apart e) ∧ ipOffTurn es = [] := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, -, -, event, -, rfl⟩ := sends
  cases event <;> exact ⟨by simp [IpEvQuiet, IpLayerTop.IpNativeRoutedEv.refusedInside, StackAccept.insideOnly], rfl⟩

/-- Nothing is said of a step that gave IP no unit. -/
theorem network_unwritten {network : Network p.link p.ip} {h}
    (live : Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpTurn m T)) network h) :
    Unlessoned ipLessonCall ipLessonAnswer
      (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T) (PublicIpStepped m T fun _ => True)) network h := by
  obtain ⟨_, ⟨_, _, link, ⟨⟨es, kept, stamped⟩, clock⟩, joined⟩, rfl⟩ := live
  exact ⟨_, ⟨_, _, link, ⟨⟨es, kept, stamped, trivial⟩, clock⟩, joined⟩, rfl⟩

/-- The two lower layers wrap a unit of a transport: IP's record goes on by the events of the send. -/
theorem network_wrote {start : stackOn! p.link p.ip} {pending} {ready after : Network p.link p.ip} {rq : IpSend U32 Unit}
    {hd : layer.Header fictionet_interface_frames.Device} {input wire : Slice U8} (cap : T.val < U64.max)
    (link : PublicLinkTurn m T (unlimitedStack start).link []) (ip : PublicIpRel m start.ip m.ipLog m.ipEvents)
    (clock : IpEgressClockReadyAt T start.ip)
    (header : (networkTakes p.link p.ip).LayerInst.header ⟨(unlimitedStack start).link, start.ip, pending⟩ rq = ok (.Now hd, ready))
    (room : input.length = hd.len.val + rq.payload.val)
    (wrap : (networkTakes p.link p.ip).LayerInst.wrap ready T rq input = ok (after, wire)) :
    Unlessoned ipLessonCall ipLessonAnswer (ChainInv (sending p.link.takes) (ipStill p.ip) (PublicLinkTurn m T)
      (PublicIpStepped m T (PublicIpSends m start (rq, input.val.drop hd.len.val)))) after
      [.above (.unit rq (input.val.drop hd.len.val)), .down (.unit hd.requested (pad hd.least.val wire.val))] := by
  obtain ⟨inner, first, ipHeader, linkHeader, asked, len, least⟩ := chain_header_now header
  obtain ⟨_, _, ran, -, again, now_, -⟩ := (sending_lawful publicLink_lawful).header inner.requested link
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (ran.symm.trans linkHeader)
  obtain ⟨-, -, wraps, -⟩ := now_ first rfl
  have same : ready.upper = start.ip := ip_header_keeps_ip ipHeader
  rw [same] at ipHeader
  obtain ⟨packet, framed, ipRan, puts, linkRan⟩ :=
    chain_wrap_now (lo := p.link.takes) (s := ready) (by rw [same]; exact ipHeader) again (by omega) wrap
  rw [same] at ipRan
  have answer := ip_header_ready ipHeader
  obtain ⟨-, none_, bytes⟩ := IpLayerPads.header_shape _ _ _ _ answer
  have cut : (input.drop first.len).length = inner.requested.bytes.val := by
    simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop] at room ⊢; omega
  obtain ⟨es, sends, size, -, rel, at_, on⟩ := ip.1.transport_wrap_suffix answer (fun _ _ => clock.ceiling) cut ipRan
  have fits : packet.val.length = input.val.length - first.len.val := by
    simp only [Slice.length] at size cut room ⊢; omega
  have behind : framed.val.drop first.len.val = packet.val := by
    rw [puts]; exact setSlice_drop _ _ _ fits (by simp only [Slice.length] at room; omega)
  have long : framed.length = input.length := by simp [Slice.length, puts]
  obtain ⟨_, wire, linkWrap, wireLen, -, -, linkKept⟩ := wraps T rfl framed (by omega)
    (by unfold _root_.Link.Calls.linkSized; omega)
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (linkWrap.symm.trans linkRan)
  have padded : pad hd.least.val wire.val = pad first.least.val wire.val :=
    pad_eq_of (least.imp (congrArg _) fun ⟨least, sum⟩ => ⟨least, by simp only [Slice.length] at *; omega⟩)
  have drops : (input.drop first.len).val.drop inner.len.val = input.val.drop hd.len.val := by
    simp [List.drop_drop, len]
  rw [drops] at sends rel
  rw [asked, padded]
  refine ⟨_, chain_record_forwarded_unit inner.requested packet.val first.requested _ (h₁ := []) (h₂ := [.above (.unit rq _)])
    (H := [.above (.unit rq _)]) ⟨rfl, rfl, rfl, List.nil_subset _⟩ rfl rfl rfl rfl rfl (.inl rfl)
    ⟨List.nil_subset _, List.nil_subset _, List.Subset.refl _, rfl⟩ (behind ▸ linkKept)
    ⟨⟨es, ⟨⟨rel, ip.2.append (sends.quiet (apart := m.Apart)).1⟩, by
        rw [ipOffTurn_append, (sends.quiet (apart := m.Apart)).2, List.append_nil]⟩,
      Stamped.refl _ _ |>.grow at_ on, sends, _, _, _, answer, linkHeader⟩, clock.of_wrap cap ipRan⟩, rfl⟩

end StackGlue.Poll
