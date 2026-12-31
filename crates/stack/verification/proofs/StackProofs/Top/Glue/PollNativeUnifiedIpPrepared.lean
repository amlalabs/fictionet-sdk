import IpLayer.Top.Routed.Sends
import IpLayer.Top.SendKeeps
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeUnifiedIpRouted
import StackProofs.Top.Glue.PollNetTraceStepQuietIpCore

/-! Native requested and prepared egress on the unified routed relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerPmtu IpLayerPathReport IpLayerV4 IpLayerV6 IpLayerWire IpLayerQueue IpLayerHost IpLayerSend IpLayerTop IpLayerSix IpLayerReassemble
open FictionetSpec.Ip FictionetSpec.Ip.Host FictionetSpec.Ip.Host.Whole
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

section UnifiedIpCoreOps

variable {im : IpMemory}

theorem ipNativeUnifiedRel_want_of_header_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (header : ∃ o v, (ipTakes im).LayerInst.header s rq = ok (o, v)) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.want s now rq = ok s' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, v, header⟩ := header
  change Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header _ _ _ = _ at header
  unfold Ip.Insts.Fictionet_coreLayerLayerIpSendU32TupleFrameU32SendRefusal.header at header
  obtain ⟨hd, rawHeader, _⟩ := Library.bind_ok_inv header
  obtain ⟨⟨c, e4, e6, r4, r6, st, atSt⟩, htail⟩ := rel
  obtain ⟨wake, wanted⟩ := want_of_header (ipMem im) now ⟨_, rawHeader⟩ (atSt.inv.routed.inside_answers rq)
  refine ⟨_, [], wanted, ?_, (fun _ member => by cases member), (fun recoverable => by simpa using recoverable)⟩
  rw [List.append_nil]
  exact ⟨⟨c, e4, e6, r4, r6, st,
    { atSt with places := atSt.places.kept rfl, reports := atSt.reports.kept rfl, inv := atSt.inv.with_wake }⟩, htail⟩

theorem ipNativeUnifiedRel_want_of_header
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (header : ∃ o v, (ipTakes im).LayerInst.header s rq = ok (o, v)) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.want s now rq = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, wanted, hrel, hAt, hOn⟩ :=
    ipNativeUnifiedRel_want_of_header_quiet (apart := True) now rq ⟨rel, .refl⟩ header
  exact ⟨s', es, wanted, hrel.1, hAt, hOn⟩

/-! ### Prepared-frame `emit`, `unsent`, and `deferred` -/

/-- The head frame in `st.q.owed` fits the active IPv6 path limit whenever it is
an IPv6 frame (holds unconditionally when `c₀.mtu ≤ 1280` or after `prepare`). -/
def IpNativeUnifiedPreparedFrameFits
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv) : Prop :=
  ∀ {c e4 e6 r4 r6 st},
    IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st →
    ∀ frame rest, st.q.owed = frame :: rest →
      decide (frame.bytes.length ≥ 40 ∧ byteAt frame.bytes 0 / 16 = 6) = true →
      frame.bytes.length ≤ (st.q.cfg6 (st.hostConfig c₀)).mtu6 ∧
      frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (Whole.key6 frame.bytes)

/-- Consume the prepared head frame and record its emitted wire bytes on
`IpNativeUnifiedRel`, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepared_emit_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (offered : Offered (ipMem im) s.host hd)
    (fits : IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes im).LayerInst.emit s now out = ok (s', out') ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ {frames}, Owes (ipMem im) s.host.icmp frames → ∃ f ev now' keep4 keep6,
        es = [.evolved ev, .evolved (.normal (.age now' keep4 keep6))] ∧
          (ev = .configuredOut now' f ∧ f ∈ frames ∨ ∃ call, ev = .groupOut now' call f ∧ ReportOf call f) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  obtain ⟨s', out', frame, ev, keep4, keep6, q', ran, asked, octets, sent, ids, at_, routesKept, sixKept, reasmKept, agedEq⟩ :=
    related.routedAt.emits related.reports offered now length (fits related)
  replace ran : (ipTakes im).LayerInst.emit s now out = ok (s', out') := ran
  have clock := (emit_keeps ran).1
  have fitted := SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws ran)
  have clock : s'.host.now.val = r.clock l now := by
    rw [clock, related.now_eq]; exact Nat.max_comm _ _
  have down : RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) := by
    change frame = _
    cases frame
    simp only [ipAddrOf_eq, IpLayerTop.ipWire_eq_wire, asked.hop, asked.tos, octets]
  rw [clock] at sent ids
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now)
      [.evolved ev, .evolved (.normal (.age (r.clock l now) keep4 keep6))] := by
    intro _ member _ stamped
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · rcases sent with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> exact (Option.some.inj stamped).symm
    · exact (Option.some.inj stamped).symm
  have first : ∀ {frames}, Owes (ipMem im) s.host.icmp frames →
      ev = .configuredOut (r.clock l now) frame ∧ frame ∈ frames ∨ ∃ call, ev = .groupOut (r.clock l now) call frame ∧ ReportOf call frame :=
    fun owes => sent.imp_left fun ⟨is, inside⟩ => ⟨is, owes.unique related.inv.owed ▸ inside⟩
  rcases sent with ⟨rfl, _⟩ | ⟨call, rfl, _⟩ <;>
  · have after := related.of_unjudged_suffix (xs := [.down (.unit hd.requested out'.val)]) ids
      (related.hops_after ids.runs) (.of_routed at_.inv (by rw [sixKept, address_limits_eq fitted.settled.limits]; exact related.inv.six.held_assigned))
      (by same_settled) fitted.limit4_eq (redirOf_of_routing (emit_keeps_routing ran).routing) routesKept
      (reasmKept ▸ related.v6_entries)
      (by
        rw [IpLayerTop.latest_append, clock]
        change _ = max (r.latest l) (max (r.clock l now) (max (r.clock l now) 0))
        have : r.latest l ≤ r.clock l now := Nat.le_max_right _ _
        omega)
      agedEq rfl rfl .nil (.cons down .nil)
      (reports := related.reports.emitted ran)
    exact ⟨s', out', _, ran, ⟨⟨c, e4, e6, r4, r6, _, after⟩, htail.append (by simp [IpEvQuiet, StackAccept.insideOnly])⟩,
      ipOwnClock_at timed, related.onTime after timed, fun owes => ⟨frame, _, _, _, _, rfl, first owes⟩⟩

/-- Discard the prepared head frame on `IpNativeUnifiedRel`, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepared_unsent_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (offered : Offered (ipMem im) s.host hd) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.unsent s now why = ok s' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ {frames}, Owes (ipMem im) s.host.icmp frames → ∃ f ev, es = [.evolved ev] ∧
        ((∃ why', ev = .configuredOutUnsent f why' ∧ f ∈ frames) ∨ ∃ call why', ev = .groupOutUnsent call f why' ∧ ReportOf call f) := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  obtain ⟨s', frame, ev, q', ran, asked, sent, ids, at_, routesKept, sixKept, reasmKept, agedEq⟩ :=
    related.routedAt.gives_up related.reports offered now why
  replace ran : (ipTakes im).LayerInst.unsent s now why = ok s' := ran
  have kept := unsent_keeps (now := now) (why := why) ran
  have clock : s'.host.now = s.host.now := congrArg (·.host.now) kept
  have down : RfcFormIpReading.ipReading.down (.request hd.requested) (.request frame.nextHop frame.bytes.length frame.tos) := by
    simp [RfcFormIpReading.ipReading, ipAddrOf_eq, asked.hop, asked.bytes, asked.tos]
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [.evolved ev] := fun _ member _ stamped => by
    cases List.mem_singleton.mp member
    rcases sent with ⟨rfl, _⟩ | ⟨_, rfl, _⟩ <;> cases stamped
  have first : ∀ {frames}, Owes (ipMem im) s.host.icmp frames → (∃ why', ev = .configuredOutUnsent frame why' ∧ frame ∈ frames) ∨
      ∃ call why', ev = .groupOutUnsent call frame why' ∧ ReportOf call frame :=
    fun owes => sent.imp (fun ⟨is, inside⟩ => ⟨_, is, owes.unique related.inv.owed ▸ inside⟩) fun ⟨call, is⟩ => ⟨call, _, is⟩
  rcases sent with ⟨rfl, _⟩ | ⟨call, rfl, _⟩ <;>
  · have after := related.of_unjudged_suffix (xs := [.down (.request hd.requested), .unsent why]) ids
      (related.hops_after ids.runs) (.of_routed at_.inv (by rw [sixKept, kept]; exact related.inv.six.held_assigned))
      (by same_settled) (by keeps_limit4)
      (congrArg (redirOf ·.host) kept) routesKept (reasmKept ▸ related.v6_entries)
      (by rw [clock, related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero])
      (by rw [agedEq, clock]; exact related.aged) rfl rfl .nil (.cons down .nil)
      (reports := related.reports.given_up (now := now) (why := why) ran)
    exact ⟨s', _, ran, ⟨⟨c, e4, e6, r4, r6, _, after⟩, htail.snoc (by simp [IpEvQuiet, StackAccept.insideOnly])⟩,
      ipOwnClock_at timed, related.onTime after timed, fun owes => ⟨frame, _, rfl, first owes⟩⟩

end UnifiedIpCoreOps

end StackGlue.Poll
