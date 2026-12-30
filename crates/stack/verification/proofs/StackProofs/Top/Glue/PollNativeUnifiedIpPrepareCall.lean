import IpLayer.Lemmas.Queue.Front
import IpLayer.Top.Offered
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepare
import StackProofs.Top.Glue.PollNativeUnifiedIpControl

/-! Callable native prepare and its egress continuations on the unified relation. -/

open IpLayerQueue IpLayerTop

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- Actual preparation supplies every prepared-frame callback and the quiet continuation,
keeping the quiet-event tail from `l₀`. -/
theorem ipNativeUnifiedRel_prepareAt_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h)
    (clock : s.host.now.val ≤ callTime now) :
    let m := ipTakes im
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.len.val = hd.requested.bytes.val ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          DeferredThen r RfcFormIpReading.ipReading Rel s'' (l ++ es) es' h hd.requested now ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r Rel
  obtain ⟨hdr, written, events, prepare, reached, atTime, ready, idle⟩ :=
    ipNativeUnifiedRel_prepare_spec_quiet now rel clock
  refine ⟨hdr, written, events, prepare, reached, atTime, ?_, idle⟩
  intro hd isSome
  subst hdr
  have front := IpLayerTop.ip_prepare_some_front StackDriven.ipMem_laws prepare
  obtain ⟨timely, fits⟩ := ready hd rfl
  have live := reached
  obtain ⟨⟨_, _, _, _, _, state, post⟩, htail'⟩ := reached
  have owed : Owes (ipMem im) written.host.icmp state.q.owed := post.inv.owed
  obtain ⟨candidate, read, empty, nonempty⟩ := front_spec (ipMem im) written.host.icmp state.q.owed owed
  have candidateEq := Library.ok_inj (read.symm.trans front)
  cases queue : state.q.owed with
  | nil => rw [empty queue] at candidateEq; cases candidateEq
  | cons frame rest =>
    obtain ⟨actual, actualEq, size, _, bytes, _, _⟩ := nonempty frame rest queue
    have same := Option.some.inj (actualEq.symm.trans candidateEq)
    refine ⟨same ▸ (size.trans_le (post.inv.owedWire frame (queue ▸ List.mem_cons_self)).1).trans
      post.inv.routed.cfgOk.mtu_le, same ▸ size.trans bytes.symm, timely, ?_, ?_, ?_⟩
    · intro input length
      obtain ⟨next, output, more, run, nextRel, moreAt, moreTime, -⟩ :=
        ipNativeUnifiedRel_prepared_emit_quiet now input live front fits length
      exact ⟨next, output, more, run, (IpLayerTop.emit_length run).trans length, nextRel, moreAt, moreTime⟩
    · intro why
      obtain ⟨next, more, run, nextRel, moreAt, moreTime, -⟩ :=
        ipNativeUnifiedRel_prepared_unsent_quiet now why live front
      exact ⟨next, more, run, nextRel, moreAt, moreTime⟩
    · obtain ⟨tick, run, _⟩ := IpEffect.ip_deferred_effect (ipMem im) written now
      let next := { written with deferred_at := tick, retry := none }
      have reachedNext : Rel next ((l ++ events) ++ []) (h ++ [.deferred (callTime now)]) := by
        rw [List.append_nil]
        exact ⟨⟨_, _, _, _, _, state, { post with
          inv := post.inv.with_retry tick none
          kept := ⟨post.kept.allowed,
            by simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using post.kept.below,
            by simpa [tookAbove_append, tookAbove] using post.kept.above,
            by simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using post.kept.up,
            by simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using post.kept.down⟩
          passed := post.passed.append_events (by simp) }⟩, htail'⟩
      exact ⟨next, [], run, ⟨reachedNext, Or.inl (fun _ member => nomatch member)⟩,
        (fun _ member => nomatch member), fun recoverable => by simpa using recoverable⟩

/-- Actual preparation supplies every prepared-frame callback and the quiet continuation. -/
theorem ipNativeUnifiedRel_prepareAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) :
    let m := ipTakes im
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    let Rel := IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor
    ∃ o s' es, m.LayerInst.prepare s now = ok (o, s') ∧
      Rel s' (l ++ es) h ∧ r.At (r.clock l now) es ∧
      (∀ hd, o = some hd → hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.len.val = hd.requested.bytes.val ∧
        OnTime r l es (r.clock l now) (r.clock l now) ∧
        (∀ out : Slice U8, out.length = hd.len.val →
          ∃ s'' out' es', m.LayerInst.emit s' now out = ok (s'', out') ∧
            out'.length = hd.len.val ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.unit hd.requested out'.val)]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∀ f : fictionet_interface_datagrams.SendRefusal,
          ∃ s'' es', m.LayerInst.unsent s' now f = ok s'' ∧
            Rel s'' (l ++ es ++ es') (h ++ [.down (.request hd.requested), .unsent f]) ∧
            r.At (r.clock (l ++ es) now) es' ∧
            OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now)) ∧
        (∃ s'' es', m.LayerInst.deferred s' now = ok s'' ∧
          DeferredThen r RfcFormIpReading.ipReading Rel s'' (l ++ es) es' h hd.requested now ∧
          r.At (r.clock (l ++ es) now) es' ∧
          OnTime r (l ++ es) es' (r.clock (l ++ es) now) (r.clock (l ++ es) now))) ∧
      (o = none → OnTime r l es (r.clock l now + 1) (r.clock l now) ∧
        ((∃ s'', m.pull s' now = ok (.Nothing, s'')) →
          (∀ w : U64, m.LayerInst.wake s' = ok w → r.clock l now < w.val →
            ¬ r.Due (l ++ es) (r.clock l now)) ∧
          ∀ w : U64, m.LayerInst.wake s' = ok w → w.val = U64.max →
            r.Recoverable (l ++ es) (r.latest (l ++ es)) →
              QuietEnd true m s' (r.Finished (l ++ es)))) := by
  intro m r Rel
  obtain ⟨hdr, written, events, prepare, reached, atTime, ready, idle⟩ :=
    ipNativeUnifiedRel_prepareAt_quiet (apart := True) now ⟨rel, .refl⟩ clock
  refine ⟨hdr, written, events, prepare, reached.1, atTime, ?_, idle⟩
  intro hd isSome
  obtain ⟨b1, b2, timely, emit, unsent, deferred⟩ := ready hd isSome
  refine ⟨b1, b2, timely, ?_, ?_, ?_⟩
  · intro out len
    obtain ⟨s'', out', es', run, hlen, hrel, hAt, hOn⟩ := emit out len
    exact ⟨s'', out', es', run, hlen, hrel.1, hAt, hOn⟩
  · intro f
    obtain ⟨s'', es', run, hrel, hAt, hOn⟩ := unsent f
    exact ⟨s'', es', run, hrel.1, hAt, hOn⟩
  · obtain ⟨s'', es', run, ⟨hrel, htail⟩, hAt, hOn⟩ := deferred
    exact ⟨s'', es', run, ⟨hrel.1, htail⟩, hAt, hOn⟩

#print axioms ipNativeUnifiedRel_prepareAt_quiet
#print axioms ipNativeUnifiedRel_prepareAt

end StackGlue.Poll
