import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderRefusal6
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderNever
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderDecision

/-! Exact linked header decisions and their native continuations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open _root_.Ip.Calls (IpMemory)
open fictionet_interface_datagrams fictionet_interface_packets IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {apart : Prop}

variable {im : IpMemory}

/-- Exact header specification clause on any relation `Rel` over `ipNativeRoutedRfc`. The events of a
send, and those of a refusal, miss no deadline at the time of the call, nor at any time after it. -/
def IpNativeUnifiedHeaderClauseOn
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix)
    (Rel : StackDriven.IpState im → List IpNativeRoutedEv → List IpEv → Prop)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  let m := ipTakes im
  let r := ipOwnClockRfc c₀ e4₀ g4 g6 six₀
  ∃ o, Host.header_for (ipMem im) s.host rq = ok o ∧
    (∀ hd, o = .Now hd →
      (∀ (now : U64), s.host.now.val ≤ callTime now →
        ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
        ∃ s'' out' es, m.LayerInst.wrap s now rq out = ok (s'', out') ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Rel s'' (l ++ es)
            (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                   .down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t) ∧
      ∀ f selected, ∃ g, headerRefusal m.LayerInst s hd.len selected f = ok g ∧
        ∀ now : U64, ∃ es,
          Rel s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t) ∧
    (o = .Later → ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ now : U64, ∃ es,
      Rel s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
      r.At (r.clock l now) es ∧ ∀ t, r.clock l now ≤ t → OnTime r l es t t)

/-- Exact header specification clause on `IpNativeUnifiedRel` / `ipNativeRoutedRfc`. -/
abbrev IpNativeUnifiedHeaderClause
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  IpNativeUnifiedHeaderClauseOn c₀ e4₀ g4 g6 six₀
    (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) s l h rq

/-- Exact header specification clause keeping the quiet-event tail from `l₀`. -/
abbrev IpNativeUnifiedHeaderClauseQuiet (apart : Prop)
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : StartSix) (ctor : Whole.State → Prop)
    (l₀ : List IpNativeRoutedEv)
    (s : StackDriven.IpState im) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  IpNativeUnifiedHeaderClauseOn c₀ e4₀ g4 g6 six₀
    (IpQuietFrom apart (IpNativeUnifiedRel (im := im) c₀ e4₀ g4 g6 six₀ ctor) l₀) s l h rq

theorem IpNativeUnifiedHeaderClauseOn.imp
    {c₀ : Config} {e4₀ : List Cidr4} {g4 : List U32} {g6 : List U128} {six₀ : StartSix}
    {Rel₁ Rel₂ : StackDriven.IpState im → List IpNativeRoutedEv → List IpEv → Prop}
    {s : StackDriven.IpState im} {l : List IpNativeRoutedEv} {h : List IpEv} {rq : IpSend U32 Unit}
    (hclause : IpNativeUnifiedHeaderClauseOn c₀ e4₀ g4 g6 six₀ Rel₁ s l h rq)
    (himp : ∀ {s' l' h'}, Rel₁ s' l' h' → Rel₂ s' l' h') :
    IpNativeUnifiedHeaderClauseOn c₀ e4₀ g4 g6 six₀ Rel₂ s l h rq := by
  obtain ⟨o, hhead, hnow, hlater, hnever⟩ := hclause
  refine ⟨o, hhead, fun hd eq => ?_, hlater, fun f eq now => ?_⟩
  · obtain ⟨hwrap, href⟩ := hnow hd eq
    refine ⟨fun now adm out fits pay => ?_, fun f sel => ?_⟩
    · obtain ⟨s'', out', es, hw, hd', hr, hAt, hOn⟩ := hwrap now adm out fits pay
      exact ⟨s'', out', es, hw, hd', himp hr, hAt, hOn⟩
    · obtain ⟨g, hg, hrest⟩ := href f sel
      exact ⟨g, hg, fun now => let ⟨es, hr, hAt, hOn⟩ := hrest now; ⟨es, himp hr, hAt, hOn⟩⟩
  · obtain ⟨es, hr, hAt, hOn⟩ := hnever f eq now
    exact ⟨es, himp hr, hAt, hOn⟩

/-- The native IPv6 header supplies exact selected wrapping, selected refusal,
finite retry or immediate refusal, keeping the quiet-event tail from `l₀`. -/
theorem IpNativeUnifiedAt.header_v6_quiet
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l₀ l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (htail : EventTailFrom (IpEvQuiet apart) l₀ l)
    (rq : IpSend U32 Unit) {da : Array U8 16#usize}
    (destination : rq.destination = .V6 da) :
    IpNativeUnifiedHeaderClauseQuiet apart c₀ e4₀ g4 g6 six₀ ctor l₀ s l h rq := by
  let live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atSt⟩
  obtain ⟨o, header⟩ := ipNativeUnifiedRel_header_totality rq live
  refine ⟨o, header, ?_, ?_, ?_⟩
  · intro hd eq
    subst o
    refine ⟨?_, ?_⟩
    · intro now admitted out fits payload
      obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem im) s rq hd header
      have length : out.length = hd.requested.bytes.val := by omega
      obtain ⟨s', out', es, actual, _, same, _, _, reached, timed, onTime⟩ :=
        atSt.wrap_v6_quiet htail destination header now admitted out length
      exact ⟨s', out', es, actual, same, reached, timed, onTime⟩
    · intro f selected
      obtain ⟨g, actual, _, reached⟩ := atSt.headerRefusal_v6_quiet htail destination header f selected
      exact ⟨g, actual, fun now => let ⟨es, after, _, timed⟩ := reached now; ⟨es, after, timed⟩⟩
  · intro eq
    subst o
    exact ipNativeUnifiedRel_header_later live header
  · intro why eq now
    subst o
    exact atSt.header_never_v6_quiet htail destination header now

/-- The native IPv6 header supplies exact selected wrapping, selected refusal,
finite retry or immediate refusal as dictated by its actual decision. -/
theorem IpNativeUnifiedAt.header_v6
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (im := im) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (rq : IpSend U32 Unit) {da : Array U8 16#usize}
    (destination : rq.destination = .V6 da) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq :=
  (atSt.header_v6_quiet (apart := True) .refl rq destination).imp (fun h => h.1)

#print axioms IpNativeUnifiedAt.header_v6_quiet
#print axioms IpNativeUnifiedAt.header_v6

end StackGlue.Poll
