import StackProofs.Top.Glue.PollNativeOwedOutputCallbackEmit
import StackProofs.Top.Glue.PollNativeOwedOutputCallbackUnsent
import StackProofs.Top.Glue.PollNativeOwedOutputCallbackLedger
import StackProofs.Top.Glue.PollNativeUnifiedIpPrepareCall

/-! The actual prepare of an owed frame, and what each answer from below does
with that same frame. -/

open IpLayerQueue IpLayerTop

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- A native event that sends an owed message hands one frame down. -/
theorem owedSent_sublist_down (c₀ : Config) (ev : IpNativeRoutedEv) :
    ((owedSent ev).map Whole.Down.frame).Sublist (ipNativeRoutedDown c₀ ev) := by
  have whole : ∀ ev : Whole.Ev, ((owedSentBy ev).map Whole.Down.frame).Sublist
      (ipEvolvedDown c₀ (.normal ev)) := fun ev => by
    cases ev <;> simp [owedSentBy, ipEvolvedDown, Whole.whole, Machines.Rfc.ofSteps]
  cases ev with
  | evolved ev =>
    cases ev with
    | normal ev | routed ev | taken ev | routedWrap4 ev | routedWrap6 ev => exact whole ev
    | _ => simp [owedSent, ipNativeRoutedDown, ipEvolvedDown]
  | timed ev =>
    cases ev with
    | own ev => exact whole ev
    | _ => simp [owedSent]
  | _ => simp [owedSent]

/-- What the layers below can do with the frame `prepare` named: take it, drop
it, or leave it for later. `st` is the reached state with the frame owed. -/
structure OwedFrameReady
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv) (now : U64)
    (hd : layer.Header (Frame U32)) (frame : StackBoundary.Frame) (rest : List StackBoundary.Frame) :
    Prop where
  hop : frame.nextHop = RfcFormIpReading.ipAddrOf hd.requested.next_hop
  length : hd.len.val = frame.bytes.length
  emitted : ∀ out : Slice U8, out.length = hd.len.val →
    let eff := max (callTime now) s.host.now.val
    ∃ s' out' keep4 keep6 c e4 e6 r4 r6 after,
      (ipTakes R MB).LayerInst.emit s now out = ok (s', out') ∧
      RfcFormIpReading.ipReading.down (.unit hd.requested out'.val) (.frame frame) ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s'
        (l ++ [.evolved (.configuredOut eff frame), .evolved (.normal (.age eff keep4 keep6))])
        (h ++ [.down (.unit hd.requested out'.val)]) after ∧
      after.q.owed = rest
  dropped : ∀ why : fictionet_interface_datagrams.SendRefusal,
    ∃ s' c e4 e6 r4 r6 next,
      (ipTakes R MB).LayerInst.unsent s now why = ok s' ∧
      IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s'
        (l ++ [.evolved (.configuredOutUnsent frame (RfcFormIpReading.ipSendRefusalOf why))])
        (h ++ [.down (.request hd.requested), .unsent why]) next ∧
      next.q.owed = rest
  deferred : ∃ s' c e4 e6 r4 r6 st,
    (ipTakes R MB).LayerInst.deferred s now = ok s' ∧
    s'.host.icmp = s.host.icmp ∧
    IpNativeUnifiedAt c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s' l (h ++ [.deferred (callTime now)]) st ∧
    st.q.owed = frame :: rest

/-- The actual prepare names the head of the owed queue, sends nothing
itself, and each answer from below is about that frame. -/
theorem ipNativeUnifiedRel_owed_prepare
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : Whole.Six} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState R MB} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (clock : s.host.now.val ≤ callTime now) :
    ∃ o s' es, (ipTakes R MB).LayerInst.prepare s now = ok (o, s') ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      es.flatMap owedSent = [] ∧
      ∀ hd, o = some hd → ∃ frame rest,
        OwedFrameReady c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h now hd frame rest := by
  obtain ⟨o, s', es, prepare, reached, _, ready, _⟩ := ipNativeUnifiedRel_prepare_spec now rel clock
  refine ⟨o, s', es, prepare, reached, ?_, ?_⟩
  · have before := (List.Forall₂.length_eq rel.kept.down)
    have after := (List.Forall₂.length_eq reached.kept.down)
    simp only [Machines.Rfc.madeDown, ipNativeRoutedRfc, Machines.Rfc.ofSteps, List.flatMap_append,
      List.length_append] at before after
    have none : es.flatMap (ipNativeRoutedDown c₀) = [] := List.length_eq_zero_iff.mp (by omega)
    rw [List.flatMap_eq_nil_iff] at none ⊢
    intro ev member
    have less := (owedSent_sublist_down c₀ ev).length_le
    rw [none ev member, List.length_map] at less
    exact List.length_eq_zero_iff.mp (by simpa using less)
  · rintro hd rfl
    have front := ip_prepare_some_front prepare
    obtain ⟨_, fits⟩ := ready hd rfl
    obtain ⟨c, e4, e6, r4, r6, state, related⟩ := reached
    have owed : Owes (ipMem R MB) s'.host.icmp state.q.owed := related.inv.shadowRouted.owed
    obtain ⟨candidate, read, empty, nonempty⟩ := front_spec (ipMem R MB) s'.host.icmp state.q.owed owed
    have candidateEq := Library.ok_inj (read.symm.trans front)
    cases queue : state.q.owed with
    | nil => rw [empty queue] at candidateEq; cases candidateEq
    | cons frame rest =>
      obtain ⟨actual, actualEq, size, _, hop, _, _, _⟩ := nonempty frame rest queue
      obtain rfl := Option.some.inj (actualEq.symm.trans candidateEq)
      refine ⟨frame, rest, {
        hop := by rw [ipAddrOf_eq]; exact hop.symm
        length := size
        emitted := ?_, dropped := ?_, deferred := ?_ }⟩
      · intro out length
        obtain ⟨_, _, next, out', keep4, keep6, after, queue', ran, _, down, at', left, _⟩ :=
          ipNativeUnifiedAt_owed_emit now out related front fits length
        obtain ⟨rfl, rfl⟩ := List.cons.inj (queue.symm.trans queue')
        exact ⟨next, out', keep4, keep6, c, e4, e6, r4, r6, after, ran, down, at', left⟩
      · intro why
        obtain ⟨_, _, next, after, queue', ran, _, at', left, _⟩ :=
          ipNativeUnifiedAt_owed_unsent now why related front
        obtain ⟨rfl, rfl⟩ := List.cons.inj (queue.symm.trans queue')
        exact ⟨next, c, e4, e6, r4, r6, after, ran, at', left⟩
      · obtain ⟨tick, run, _⟩ := IpEffect.ip_deferred_effect (ipMem R MB) s' now
        exact ⟨{ s' with deferred_at := tick, retry := none }, c, e4, e6, r4, r6, state, run, rfl,
          { related with
            inv := related.inv.with_deferred tick
            kept := ⟨related.kept.allowed,
              by simpa [tookBelow_append, tookBelow, RfcFormIpReading.ipReading] using related.kept.below,
              by simpa [tookAbove_append, tookAbove] using related.kept.above,
              by simpa [ups_append, ups, Ev.asUp, List.filterMap_cons, List.filterMap_nil] using related.kept.up,
              by simpa [downs_append, downs, Ev.asDown, List.filterMap_cons, List.filterMap_nil] using related.kept.down⟩ },
          queue⟩

#print axioms ipNativeUnifiedRel_owed_prepare

end StackGlue.Poll
