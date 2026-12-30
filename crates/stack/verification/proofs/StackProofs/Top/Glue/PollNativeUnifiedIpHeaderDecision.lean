import StackProofs.Top.Glue.PollNativeUnifiedIpPrepared
import StackProofs.Top.Glue.PollNativeRoutedLiftHeaderInv

/-! The actual clock-free header decision on the unified native relation. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets IpLayerTop IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes ipLayer)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

theorem ipNativeUnifiedRel_header_totality
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ o, Host.header_for (ipMem im) s.host rq = ok o := by
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  exact ipNativeRoutedInv_header_totality atSt.inv rq

theorem ipNativeUnifiedRel_header_decision
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    ∃ o, (ipLayer im).header s rq = ok (o, s) ∧
      ∀ hd, o = .Now hd →
        hd.len.val ≤ RfcFormIpReading.ipMaxPacketLen ∧ hd.least.val ≤ RfcFormIpReading.ipMaxPacketLen := by
  obtain ⟨o, decision⟩ := ipNativeUnifiedRel_header_totality rq rel
  refine ⟨o, layer_header_of_host decision, ?_⟩
  intro hd ready
  subst o
  obtain ⟨bound, least, _⟩ := IpLayerPads.header_shape (ipMem im) _ rq hd decision
  exact ⟨bound.trans (by decide), by rw [least]; exact Nat.zero_le _⟩

theorem ipNativeUnifiedRel_want_quiet
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l₀ l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.want s now rq = ok s' ∧
      IpQuietFrom apart (IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor) l₀ s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, decision, _⟩ := ipNativeUnifiedRel_header_decision rq rel.1
  obtain ⟨s', es, wanted, reached, atTime, onTime⟩ :=
    ipNativeUnifiedRel_want_of_header_quiet now rq rel ⟨o, s, decision⟩
  exact ⟨s', es, wanted, reached, atTime, onTime⟩

theorem ipNativeUnifiedRel_want
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    (now : U64) (rq : IpSend U32 Unit)
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h) :
    let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
    ∃ s' es, (ipTakes im).LayerInst.want s now rq = ok s' ∧
      IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s' (l ++ es) h ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now) := by
  obtain ⟨o, decision, _⟩ := ipNativeUnifiedRel_header_decision rq rel
  obtain ⟨s', es, wanted, reached, atTime, onTime⟩ :=
    ipNativeUnifiedRel_want_of_header now rq rel ⟨o, s, decision⟩
  exact ⟨s', es, wanted, reached, atTime, onTime⟩

/-- A native Later decision keeps the sender busy and retains its finite wake
across every quiet preparation. -/
theorem ipNativeUnifiedRel_header_later
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128}
    {six₀ : StartSix} {ctor : Whole.State → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv}
    {rq : IpSend U32 Unit}
    (rel : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h)
    (later : Host.header_for (ipMem im) s.host rq = ok .Later) :
    let m := ipTakes im
    ∀ (now : U64) s', m.LayerInst.want s now rq = ok s' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s' rq = ok (.Later, waiting)) →
      Busy m s' now ∧ ∀ s'', m.LayerInst.prepare s' now = ok (none, s'') →
        ∃ w, m.LayerInst.wake s'' = ok w ∧ w.val ≠ U64.max := by
  intro m now s' wanted _
  obtain ⟨c, e4, e6, r4, r6, st, atSt⟩ := rel
  have inv := atSt.inv
  obtain ⟨armed, wake, wakeRun, finite⟩ :=
    header_spec_later (ipMem im) s rq (Or.inr ⟨⟨_, rfl⟩, _, rfl⟩) later inv.owed now s' wanted
  have sameClock := ip_want_keeps_now wanted
  refine ⟨Or.inl ⟨wake, wakeRun, finite⟩, fun s'' quiet => ?_⟩
  exact IpLayerMoves.prepare_wake_of_armed StackDriven.ipMem_laws (.inr ⟨⟨_, rfl⟩, _, rfl⟩)
    (by rwa [sameClock, Machines.callNow_val]) quiet

#print axioms ipNativeUnifiedRel_header_decision
#print axioms ipNativeUnifiedRel_want
#print axioms ipNativeUnifiedRel_header_later

end StackGlue.Poll
