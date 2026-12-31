import StackProofs.Top.Glue.PollNativeRoutedLiftWrap6Header
import StackProofs.Top.Glue.PollAnyIpSend6Unified
import StackProofs.Top.Glue.PollNativeUnifiedIpArrivalHistory

/-! IPv6 wrapping preserves the native capacity relation and records exact egress. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open IpLayerWire IpLayerHost IpLayerQueue IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipLayer ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- The actual wrapped bytes are recorded at the admitted egress clock while
the selected IPv6 route is recorded at the native header clock, keeping the
quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.wrap_v6_quiet
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (now : U64) (admitted : s.host.now.val ≤ callTime now) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipLayer im).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      Last6Fresh r6 s' ∧
      es.any StackAccept.insideOnly = false ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  intro r
  obtain ⟨selected, s', out', actual, wroteLen, suffix, clock, fresh, redirect, ident, inv, wrapStep⟩ :=
    ipNativeRoutedInv_wrap6_of_header atSt.inv atSt.aged
      atSt.sendView destination header now admitted out length
  have fitted := SameFitted.of ((IpLayerTop.wrap_reads StackDriven.ipMem_laws actual).mono fun _ _ => IpLayerTop.Wrapped.fitted)
  let frame : StackBoundary.Frame := ⟨addrOf hd.requested.next_hop, wire out'.val, hd.requested.tos.val⟩
  let q₁ : Whole.State := { st.q with sent6 := st.q.sent6 ++ [(source6 frame.bytes, destination6 frame.bytes)] }
  let afterWrap : IpEvolvedState := { st with q := q₁ }
  let ev : IpNativeRoutedEv := .evolved
    (.routedWrap6 (.send6 s'.host.now.val (sendOf rq (wire (out.val.drop hd.len.val))) [frame] .sent)
      st.q.aged (senderOf c e4 e6 r4 r6 s.host.now rq) selected)
  have wrapStep' : JudgedStep c₀ st ev afterWrap := wrapStep
  have forward : q₁.aged ≤ s'.host.now.val := by
    change st.q.aged ≤ s'.host.now.val
    rw [atSt.aged, clock]
    exact Nat.le_max_right _ _
  obtain ⟨k4, k6, q₂, age, after, shape⟩ := inv.age_step s'.host.now.val forward le_rfl
  let ageEv : IpNativeRoutedEv := .evolved (.normal (.age s'.host.now.val k4 k6))
  let es : List IpNativeRoutedEv := [ev, ageEv]
  have ageStep : IpNativeRoutedStep c₀ afterWrap ageEv { st with q := q₂ } := by
    refine ⟨(IpEvolvedStep.normal id q₂ (by simp [Whole.Ev.Reconfig]) ?_), IpEvolvedEv.noEnd4 rfl⟩
    change Whole.Step (st.hostConfig c₀) ipChoices q₁ _ q₂
    rwa [atSt.hostConfig_eq]
  have localRun := (CountedRun.one (c₀ := c₀) wrapStep'.1 (.silent rfl
    (IpLayerId4.hostIds_idle ident (by rw [clock]; exact Nat.le_max_right _ _)))).snoc
    (i' := IpLayerId4.hostIds s'.host) ageStep (.still rfl)
  have eff : s'.host.now.val = r.clock l now := by
    rw [clock, show r.clock l now = max (callTime now) (r.latest l) by rfl, ← atSt.now_eq]
  have timed : (ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀).At (r.clock l now) es := by
    intro event member t eventTime
    rcases List.mem_cons.mp member with rfl | member
    · change some s'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
    · obtain rfl := List.mem_singleton.mp member
      change some s'.host.now.val = some t at eventTime
      exact (Option.some.inj eventTime).symm.trans eff
  have latest : s'.host.now.val = r.latest (l ++ es) := by
    change _ = r.latest (l ++ ([ev] ++ [ageEv]))
    rw [IpLayerTop.latest_append, IpLayerTop.latest_append, latest_singleton_some _ _ _ rfl,
      latest_singleton_some _ _ _ rfl, Nat.max_self, ← atSt.now_eq, clock]
    exact (Nat.max_eq_right (Nat.le_max_right _ _)).symm
  let xs : List IpEv := [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]
  have below : es.flatMap (ipNativeRoutedBelow c₀) = tookBelow RfcFormIpReading.ipReading h xs := by
    simp [xs, tookBelow, es, ev, ageEv, ipNativeRoutedBelow, ipEvolvedBelow, Whole.whole, Machines.Rfc.ofSteps]
  have above : es.flatMap (ipNativeRoutedAbove c₀) = tookAbove RfcFormIpReading.ipReading h xs := by
    simp [xs, tookAbove, RfcFormIpReading.ipReading, es, ev, ageEv, ipNativeRoutedAbove,
      ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps, ipSendOf_eq, ipWire_eq_ev]
  have up : List.Forall₂ RfcFormIpReading.ipReading.up (ups xs) (es.flatMap (ipNativeRoutedUp c₀)) := .nil
  have down : List.Forall₂ RfcFormIpReading.ipReading.down (downs xs) (es.flatMap (ipNativeRoutedDown c₀)) := by
    apply List.Forall₂.cons _ .nil
    simp [RfcFormIpReading.ipReading, frame, ipAddrOf_eq, ipWire_eq_ev]
  have reached := atSt.of_unjudged_suffix localRun (atSt.hops_after localRun.runs)
    after fitted.settled fitted.limit4_eq redirect
    (by rw [shape]) (by rw [shape]; exact atSt.v6_entries) latest (by rw [shape]) below above up down
    (about := .inr ⟨.snoc (.snoc (log := []) (.nil rfl) wrapStep') (judgedStep_plain ageStep (by rintro _ ⟨⟩; rfl)),
      by simp [HandsNoneBack, ev, ageEv, ipNativeRoutedAbove, ipEvolvedAbove, Whole.whole, Machines.Rfc.ofSteps]⟩)
    (passes := (·.append (by simp [xs])))
  exact ⟨s', out', es, actual, wroteLen, suffix, fresh, rfl,
    ⟨⟨c, e4, e6, r4, r6, _, reached⟩,
      htail.append (fun e he => by
        simp only [es, List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> simp [ev, ageEv, IpEvQuiet, StackAccept.insideOnly])⟩, ipOwnClock_at timed,
    fun _ => atSt.onTime_from reached timed (by rw [shape])⟩

/-- The actual wrapped bytes are recorded at the admitted egress clock while
the selected IPv6 route is recorded at the native header clock. -/
theorem IpNativeUnifiedAt.wrap_v6
    {c₀ c : Config} {e4₀ e4 : List Cidr4} {e6 : Addresses6}
    {r4 : List routes.Route4} {r6 : List routes.Route6} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {st : IpEvolvedState}
    {rq : IpSend U32 Unit} {da : Array U8 16#usize} {hd : layer.Header (Frame U32)}
    (atSt : IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (destination : rq.destination = .V6 da)
    (header : Host.header_for (ipMem im) s.host rq = ok (.Now hd))
    (now : U64) (admitted : s.host.now.val ≤ callTime now) (out : Slice U8)
    (length : out.length = hd.requested.bytes.val) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' out' es, (ipLayer im).wrap s now rq out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
      Last6Fresh r6 s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es)
        (h ++ [.above (.unit rq (out.val.drop hd.len.val)), .down (.unit hd.requested out'.val)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t := by
  obtain ⟨s', out', es, actual, wlen, suf, fresh, -, hrel, timed, onTime⟩ :=
    atSt.wrap_v6_quiet (apart := True) .refl destination header now admitted out length
  exact ⟨s', out', es, actual, wlen, suf, fresh, hrel.1, timed, onTime⟩

end StackGlue.Poll
