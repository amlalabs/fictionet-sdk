import IpLayer.Effect.Ip.Wrap
import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Settings.CallsAt
import StackProofs.Top.Glue.PollEntryIpNativeRouted
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap4Header
import StackProofs.Top.Glue.PollNativeRoutedLiftWrap6Header

/-! # IP writes a datagram of a transport for the link -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend IpLayerAcceptance.Runs
open FictionetSpec.Ip FictionetSpec.Ip.Host
open StackEffect.Tx (ipMem)
open StackGlue.Poll

set_option autoImplicit false

namespace IpLayerTop

variable {im : IpMemory} {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried}
  {s s' prepared : StackDriven.IpState im} {st : IpEvolvedState} {request : IpSend U32 Unit} {head : layer.Header (Frame U32)}

/-- The event of the datagram that `request` asks for, written as `frame` at `now`: the host sends it toward the
router `selected` of its static routes, if one leads there, from an address of its own or the one in `address`. The 0 is the
clock of a Timestamp option; a transport asks for none. An IPv6 packet is no longer than the host counts its path to carry. -/
inductive WroteEvent (c₀ : Config) (st : IpEvolvedState) (redirect : Option (U32 × U32 × U8 × U32)) (address : TakenAddress)
    (now : Nat) (request : Send) (frame : StackBoundary.Frame) : IpNativeRoutedEv → Prop
  | v4 (datagram : Ipv4Datagram) (selected : Option U32) : WroteEvent c₀ st redirect address now request frame
      (.evolved (.routedWrap4 (.send4 now 0 request (.sent frame.nextHop [datagram]) [frame] .sent)
        st.q.aged address selected redirect))
  | v6 (selected : Option U128)
      (fits : frame.bytes.length ≤ st.q.paths.sendLimit (st.q.cfg6 (st.hostConfig c₀)) (sendKey request)) :
      WroteEvent c₀ st redirect address now request frame
        (.evolved (.routedWrap6 (.send6 now request [frame] .sent) st.q.aged address selected))

/-- After the event of a datagram written, the learned path MTUs age to the time of the call. -/
private theorem CallsAt.after_wrap (here : CallsAt (ipMem im) c₀ limits h k s st) {now : U64} {out out' : Slice U8}
    {ev : IpNativeRoutedEv} {q : Whole.State}
    (run : (ipCompletionNativeLayer (ipMem im)).LayerInst.wrap s now request out = ok (s', out'))
    (inv : IpNativeRoutedInv h.config h.addresses4 h.addresses6 h.routes4 h.routes6 h.groups4 h.groups6 s' q)
    (same : q = { st.q with sent4 := q.sent4, sent6 := q.sent6 })
    (step : IpNativeRoutedStep c₀ st ev { st with q })
    (ids : RoutedIds c₀ st (hostIds s.host) ev { st with q } (hostIds s'.host)) :
    ∃ keep4 keep6 q' i', let st' := { st with q := q' }
      RoutedIdsRun c₀ st k.ids [ev, .evolved (.normal (.age (st.clock now) keep4 keep6))] st' i' ∧
      CallsAt (ipMem im) c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q'.aged = st.clock now ∧ q'.paths.routes = st.q.paths.routes ∧ q'.six = st.q.six ∧ q'.reasm = st.q.reasm ∧
      q'.owed = st.q.owed := by
  have fit := IpEffect.wrap_fit (mem := ipMem im) run
  obtain ⟨clock, _, _, _, _, _, later, -, rfl⟩ := IpEffect.wrap_writes (mem := ipMem im) run
  have now_ : clock.val = st.clock now := by rw [later, IpEvolvedState.clock, here.aged, Nat.max_comm]
  generalize q.sent4 = sent4, q.sent6 = sent6 at same
  subst same
  have at_ : RoutedAt (ipMem im) c₀ h _ { st with q := { st.q with sent4, sent6 } } := { here.at_ with inv := inv.routed }
  obtain ⟨keep4, keep6, qa, aged, after, rest⟩ := at_.age at_.inv.agedLe le_rfl
  have ages : IpNativeRoutedStep c₀ { st with q := { st.q with sent4, sent6 } }
      (.evolved (.normal (.age clock.val keep4 keep6))) { st with q := qa } :=
    ⟨IpEvolvedStep.normal (by not_sets_host) qa id aged, IpEvolvedEv.noEnd4 rfl⟩
  have time : qa.aged = clock.val := by rw [rest]
  refine ⟨keep4, keep6, qa, _, now_ ▸ here.ids ▸ (CountedRun.one step ids).snoc ages (.still rfl),
    here.wait ▸ here.moved after fit (here.reports.kept rfl) (by rw [rest]) time (by rw [time, now_]; exact Nat.le_max_right ..)
      here.redirect, time.trans now_, by rw [rest], by rw [rest], by rw [rest], by rw [rest]⟩

/-- **A transport's datagram is written for the link**, where IP gave it a header: the payload stays where it is, and the packet
goes to the next hop that the header names. `senderOf` is the source of `request` where
the host only takes that in. -/
theorem CallsAt.wrap (here : CallsAt (ipMem im) c₀ limits h k s st)
    (header : (ipCompletionNativeLayer (ipMem im)).LayerInst.header s request = ok (.Now head, prepared)) (now : U64)
    {out : Slice U8} (size : out.length = head.requested.bytes.val) :
    ∃ s' out' ev keep4 keep6 q i' clock, let st' := { st with q }
      (ipCompletionNativeLayer (ipMem im)).LayerInst.wrap prepared now request out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop head.len.val = out.val.drop head.len.val ∧
      (clock : U64).val = st.q.aged ∧
      WroteEvent c₀ st k.redirect (senderOf h.config h.addresses4 h.addresses6 h.routes4 h.routes6 clock request) (st.clock now)
        (sendOf request (wire (out.val.drop head.len.val)))
        ⟨addrOf head.requested.next_hop, wire out'.val, head.requested.tos.val⟩ ev ∧
      RoutedIdsRun c₀ st k.ids [ev, .evolved (.normal (.age (st.clock now) keep4 keep6))] st' i' ∧
      CallsAt (ipMem im) c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q.aged = st.clock now ∧ q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm ∧
      q.owed = st.q.owed := by
  obtain ⟨_, ran⟩ := here.at_.inv.header_answers request
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ((layer_header_of_host ran).symm.trans header)
  have time {clock : Nat} (is : clock = max (Machines.callTime now) s.host.now.val) : clock = st.clock now := by
    rw [is, IpEvolvedState.clock, here.aged, Machines.callNow_val]; rfl
  cases to_ : request.destination with
  | V4 =>
    obtain ⟨selected, s', out', dg, run, length, payload, clock, -, -, -, ids, -, -, -, inv, -, step⟩ :=
      ipNativeRoutedInv_wrap4_of_header here.native here.aged here.at_.host here.at_.idKey here.at_.anyIp here.at_.addresses4
        here.at_.routes4 (or_iff_not_imp_left.mpr here.at_.entries4) to_ ran now out size
    obtain ⟨keep4, keep6, q, i', rest⟩ := here.after_wrap run inv rfl step ids
    rw [here.redirect, time clock] at rest
    exact ⟨s', out', _, keep4, keep6, q, i', _, run, length, payload, here.aged.symm, .v4 dg selected, rest⟩
  | V6 =>
    obtain ⟨selected, s', out', run, length, payload, clock, -, -, ident4, inv, step, judged⟩ :=
      ipNativeRoutedInv_wrap6_of_header here.native here.aged
        ⟨here.at_.host, here.at_.anyIp, here.at_.addresses4, here.at_.routes4, here.at_.routes6, here.at_.inv.six.held⟩
        to_ ran now out size
    obtain ⟨keep4, keep6, q, i', rest⟩ := here.after_wrap run inv rfl step
      (.silent rfl (hostIds_idle ident4 (clock ▸ Nat.le_max_right ..)))
    rw [time clock] at rest
    exact ⟨s', out', _, keep4, keep6, q, i', _, run, length, payload, here.aged.symm,
      .v6 selected ((judged (by rintro _ _ ⟨⟩ ⟨⟩) []).2.2.2.2.2.within6 _ _ rfl), rest⟩

end IpLayerTop
