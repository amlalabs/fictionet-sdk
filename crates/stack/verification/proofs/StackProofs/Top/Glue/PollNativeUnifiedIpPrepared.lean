import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory
import StackProofs.Top.Glue.PollNativeUnifiedIpRel
import StackProofs.Top.Glue.PollNativeRoutedLiftOps
import StackProofs.Top.Glue.PollNativeRoutedLiftPreparedOps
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
    { atSt with places := atSt.places.kept rfl, inv := atSt.inv.with_wake }⟩, htail⟩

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
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd))
    (fits : IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes im).LayerInst.emit s now out = ok (s', out') ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ {frames}, Owes (ipMem im) s.host.icmp frames → ∃ f ∈ frames, ∃ now' keep4 keep6,
        es = [.evolved (.configuredOut now' f), .evolved (.normal (.age now' keep4 keep6))] := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  obtain ⟨s', out', frame, keep4, keep6, q', ran, owed, hdown, ids, inv', routesKept, reasmKept, nowEq, agedEq⟩ :=
    ipNativeRoutedInv_prepared_emit now out related.cfgBase related.addrs4Eq related.inv front length (fits related)
  let effVal := max (Machines.callTime now) s.host.now.val
  let ev : IpNativeRoutedEv := .evolved (.configuredOut effVal frame)
  let ageEvent : IpNativeRoutedEv := .evolved (.normal (.age effVal keep4 keep6))
  have effClock : effVal = r.clock l now := by
    rw [show r.clock l now = max (Machines.callTime now) (r.latest l) by rfl, ← related.now_eq]
  have hAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [ev, ageEvent] := by
    intro event member t timedEvent
    rcases List.mem_cons.mp member with rfl | member
    · change some effVal = some t at timedEvent
      exact (Option.some.inj timedEvent).symm.trans effClock
    · obtain rfl := List.mem_singleton.mp member
      change some effVal = some t at timedEvent
      exact (Option.some.inj timedEvent).symm.trans effClock
  have after := related.of_unjudged_suffix (xs := [.down (.unit hd.requested out'.val)]) ids
    (related.hops_after ids.runs) inv' (by same_settled)
    (SameFitted.of (IpLayerTop.emit_reads StackDriven.ipMem_laws ran)).limit4_eq (ip_emit_keeps_redirect ran) routesKept
    (reasmKept ▸ related.v6_entries)
    (by
      rw [IpLayerTop.latest_append, nowEq, ← related.now_eq]
      change _ = max s.host.now.val (max effVal (max effVal 0))
      omega)
    (agedEq.trans nowEq.symm) rfl rfl .nil (.cons hdown .nil)
  exact ⟨s', out', [ev, ageEvent], ran, ⟨⟨c, e4, e6, r4, r6, _, after⟩,
    htail.append (fun e he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl <;> simp [ev, ageEvent, IpEvQuiet, StackAccept.insideOnly])⟩, ipOwnClock_at hAt, related.onTime after hAt,
    fun owes => ⟨frame, owes.unique related.inv.owed ▸ owed, _, _, _, rfl⟩⟩

/-- Consume the prepared head frame and record its emitted wire bytes on
`IpNativeUnifiedRel`, emitting `.evolved (.configuredOut eff frame)` followed
by `.evolved (.normal (.age eff keep4 keep6))`. -/
theorem ipNativeUnifiedRel_prepared_emit
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (out : Slice U8)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd))
    (fits : IpNativeUnifiedPreparedFrameFits c₀ e4₀ g4 g6 six₀ ctor s l h)
    (length : out.length = hd.len.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipTakes im).LayerInst.emit s now out = ok (s', out') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', out', es, ran, hrel, hAt, hOn, -⟩ :=
    ipNativeUnifiedRel_prepared_emit_quiet (apart := True) now out ⟨rel, .refl⟩ front fits length
  exact ⟨s', out', es, ran, hrel.1, hAt, hOn⟩

/-- Discard the prepared head frame on `IpNativeUnifiedRel`, keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepared_unsent_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd)) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.unsent s now why = ok s' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) ∧
      ∀ {frames}, Owes (ipMem im) s.host.icmp frames → ∃ f ∈ frames, ∃ why', es = [.evolved (.configuredOutUnsent f why')] := by
  intro r
  obtain ⟨⟨c, e4, e6, r4, r6, state, related⟩, htail⟩ := rel
  obtain ⟨s', frame, q', ran, owed, hreq, ids, inv', routesKept, reasmKept, nowEq, agedEq⟩ :=
    ipNativeRoutedInv_prepared_unsent now why related.cfgBase related.inv front
  let ev : IpNativeRoutedEv :=
    .evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))
  have hAt : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) [ev] := fun x hx _ ht => by
    simp only [List.mem_singleton] at hx; subst hx; cases ht
  have after := related.of_unjudged_suffix (xs := [.down (.request hd.requested), .unsent why]) ids
    (related.hops_after ids.runs) inv' (by same_settled) (by keeps_limit4) (ip_unsent_keeps_redirect ran) routesKept
    (reasmKept ▸ related.v6_entries)
    (by rw [nowEq, related.now_eq, IpLayerTop.latest_append, latest_singleton_none _ _ rfl, Nat.max_zero])
    (by rw [agedEq, nowEq]; exact related.aged) rfl rfl .nil (.cons hreq .nil)
  exact ⟨s', [ev], ran, ⟨⟨c, e4, e6, r4, r6, _, after⟩, htail.snoc (by simp [ev, IpEvQuiet, StackAccept.insideOnly])⟩, ipOwnClock_at
      hAt,
    related.onTime after hAt, fun owes => ⟨frame, owes.unique related.inv.owed ▸ owed, _, rfl⟩⟩

/-- Discard the prepared head frame on `IpNativeUnifiedRel`, recording its
request and refusal via `.evolved (.configuredOutUnsent ...)`. -/
theorem ipNativeUnifiedRel_prepared_unsent
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    {hd : layer.Header (Frame U32)} (now : U64) (why : SendRefusal)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (front : icmp.Icmp.front (ipMem im) s.host.icmp = ok (some hd)) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.unsent s now why = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.down (.request hd.requested), .unsent why]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨s', es, ran, hrel, hAt, hOn, -⟩ :=
    ipNativeUnifiedRel_prepared_unsent_quiet (apart := True) now why ⟨rel, .refl⟩ front
  exact ⟨s', es, ran, hrel.1, hAt, hOn⟩

end UnifiedIpCoreOps

end StackGlue.Poll
