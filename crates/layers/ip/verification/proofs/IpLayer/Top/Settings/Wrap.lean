import IpLayer.Top.Rfc.AcquisitionCompletionSteps
import IpLayer.Top.Settings.Wraps4
import IpLayer.Top.Settings.Wraps6

/-! # IP writes a datagram of a transport for the link -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_interface_datagrams fictionet_interface_packets fictionet_layer_ip
open IpLayerWire IpLayerHost IpLayerId4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {c₀ : Config} {limits : memory.Limits} {h : Hosted} {k : Carried} {s s' prepared : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {st : IpEvolvedState} {request : IpSend U32 fictionet_interface_datagrams.Leading} {head : layer.Header (Frame U32)}

/-- After the event of a datagram written, the learned path MTUs age to the time of the call. -/
private theorem CallsAt.after_wrap (here : CallsAt mem c₀ limits h k s st) {now : U64} {out out' : Slice U8}
    {address : TakenAddress} {ev : IpNativeRoutedEv} {q : Whole.State}
    (wrote : WrittenFor mem c₀ h st s request head now out s' out' address ev q) :
    ∃ keep4 keep6 q' i', let st' := { st with q := q' }
      RoutedIdsRun c₀ st k.ids [ev, .evolved (.normal (.age (st.clock now) keep4 keep6))] st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q'.aged = st.clock now ∧ q'.paths.routes = st.q.paths.routes ∧ q'.six = st.q.six ∧ q'.reasm = st.q.reasm ∧
      q'.owed = st.q.owed := by
  obtain ⟨run, -, -, -, step, ids, inv, same⟩ := wrote
  have fit := IpEffect.wrap_fit run
  obtain ⟨clock, _, _, _, _, _, later, -, rfl⟩ := IpEffect.wrap_writes run
  have now_ : clock.val = st.clock now := by rw [later, IpEvolvedState.clock, here.aged, Nat.max_comm]
  generalize q.sent4 = sent4, q.sent6 = sent6 at same
  subst same
  have at_ : RoutedAt mem c₀ h _ { st with q := { st.q with sent4, sent6 } } := { here.at_ with inv }
  obtain ⟨keep4, keep6, qa, aged, after, rest⟩ := at_.age at_.inv.agedLe le_rfl
  have ages : IpNativeRoutedStep c₀ { st with q := { st.q with sent4, sent6 } }
      (.evolved (.normal (.age clock.val keep4 keep6))) { st with q := qa } :=
    ⟨IpEvolvedStep.normal (by not_sets_host) qa id aged, IpEvolvedEv.noEnd4 rfl⟩
  have time : qa.aged = clock.val := by rw [rest]
  refine ⟨keep4, keep6, qa, _, now_ ▸ here.ids ▸ (CountedRun.one step ids).snoc ages (.still rfl),
    here.wait ▸ here.moved after fit (here.reports.kept rfl) (by rw [rest]) time (by rw [time, now_]; exact Nat.le_max_right ..)
      here.redirect, time.trans now_, by rw [rest], by rw [rest], by rw [rest], by rw [rest]⟩

/-- **A transport's datagram is written for the link**, where IP gave it a header: the payload behind its options stays where it is, and the packet
goes to the next hop that the header names. -/
theorem CallsAt.wrap (here : CallsAt mem c₀ limits h k s st)
    (header : (ipCompletionNativeLayer mem).LayerInst.header s request = ok (.Now head, prepared)) (now : U64)
    {out : Slice U8} (size : out.length = head.requested.bytes.val) :
    ∃ s' out' at_ ev keep4 keep6 q i', let st' := { st with q }
      (ipCompletionNativeLayer mem).LayerInst.wrap prepared now request out = ok (s', out') ∧
      out'.length = out.length ∧ out'.val.drop (head.len.val + request.options.len.val) = out.val.drop (head.len.val + request.options.len.val) ∧
      at_.val = st.q.aged ∧ WroteEvent c₀ st k.redirect (st.takenFrom c₀ at_ request) (st.clock now) (sendOf request (wire (out.val.drop head.len.val)))
        ⟨addrOf head.requested.next_hop, wire out'.val, head.requested.tos.val⟩ ev ∧
      RoutedIdsRun c₀ st k.ids [ev, .evolved (.normal (.age (st.clock now) keep4 keep6))] st' i' ∧
      CallsAt mem c₀ limits h { k with ids := i', offered := none } s' st' ∧
      q.aged = st.clock now ∧ q.paths.routes = st.q.paths.routes ∧ q.six = st.q.six ∧ q.reasm = st.q.reasm ∧
      q.owed = st.q.owed := by
  obtain ⟨ran, rfl⟩ := header_ready.mp header
  obtain ⟨s', out', ev, q, wrote⟩ : ∃ s' out' ev q,
      WrittenFor mem c₀ h st prepared request head now out s' out' (st.takenFrom c₀ prepared.host.now request) ev q := by
    cases to_ : request.destination with
    | V4 => exact here.at_.wraps4 here.aged to_ ran now size
    | V6 => exact here.at_.wraps6 here.aged to_ ran now size
  obtain ⟨keep4, keep6, q, i', rest⟩ := here.after_wrap wrote
  exact ⟨s', out', _, ev, keep4, keep6, q, i', wrote.run, wrote.length, wrote.payload, here.aged.symm, here.redirect ▸ wrote.event, rest⟩

end IpLayerTop
