import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared

/-! Callable native prepare and its egress continuations on the unified relation. -/

open IpLayerTop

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
    (now : U64) (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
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
  obtain ⟨⟨_, _, _, _, _, _, atSt⟩, tail⟩ := rel
  obtain ⟨o, s', es, _, ran, atEnd, quiet, -, at_, ready, idle⟩ := atSt.prepares (apart := apart) now
  have tail := tail.append quiet
  refine ⟨o, s', es, ran, ⟨⟨_, _, _, _, _, _, atEnd⟩, tail⟩, at_, fun hd is => ?_, idle⟩
  obtain ⟨timely, offers⟩ := ready hd is
  obtain ⟨_, _, _, _, _, here, _, offered, _⟩ := id offers
  obtain ⟨_, asked, short, -⟩ := here.offers offered
  refine ⟨asked.len.trans_le short, asked.len.trans asked.bytes.symm, timely, fun out size => ?_, fun why => ?_, ?_⟩
  · obtain ⟨next, out', more, run, rel, quiet, at_, onTime, -⟩ := offers.emits (apart := apart) now size
    exact ⟨next, out', more, run, (IpLayerTop.emit_length run).trans size, ⟨rel, tail.append quiet⟩, at_, onTime⟩
  · obtain ⟨next, more, run, rel, quiet, at_, onTime, -⟩ := offers.gives_up (apart := apart) now why
    exact ⟨next, more, run, ⟨rel, tail.append quiet⟩, at_, onTime⟩
  · obtain ⟨next, run, rel⟩ := offers.puts_off now
    exact ⟨next, [], run, ⟨by rw [List.append_nil]; exact ⟨rel, tail⟩, .inl fun _ inside => nomatch inside⟩,
      (fun _ inside => nomatch inside), fun recoverable => by simpa using recoverable⟩

/-- Actual preparation supplies every prepared-frame callback and the quiet continuation. -/
theorem ipNativeUnifiedRel_prepareAt
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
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
    ipNativeUnifiedRel_prepareAt_quiet (apart := True) now ⟨rel, .refl⟩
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
