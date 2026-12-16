import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderRefusal6
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderNever
import StackProofs.Top.Glue.PollNativeUnifiedIpHeaderDecision

/-! Exact linked header decisions and their native continuations. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_ip
open fictionet_interface_datagrams fictionet_interface_packets IpLayerTop
open FictionetSpec.Ip FictionetSpec.Ip.Host
open Machines Machines.Calls
open StackEffect.Tx (ipMem)
open StackDriven.Prepare (ipTakes)

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize}

/-- Exact header specification clause on `IpNativeUnifiedRel` / `ipNativeRoutedRfc`. -/
def IpNativeUnifiedHeaderClause
    (c₀ : Config) (e4₀ : List Cidr4) (g4 : List U32) (g6 : List U128)
    (six₀ : Whole.Six) (ctor : Whole.State → Prop)
    (s : StackDriven.IpState R MB) (l : List IpNativeRoutedEv) (h : List IpEv)
    (rq : IpSend U32 Unit) : Prop :=
  let m := ipTakes R MB
  let r := ipNativeRoutedRfc c₀ e4₀ g4 g6 six₀
  let Rel := IpNativeUnifiedRel (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor
  ∃ o, Host.header_for (ipMem R MB) s.host rq = ok o ∧
    (∀ hd, o = .Now hd →
      (∀ (now : U64), s.host.now.val ≤ callTime now →
        ∀ (out : Slice U8), hd.len.val ≤ out.length → out.length - hd.len.val = rq.payload.val →
        ∃ s'' out' es, m.LayerInst.wrap s now rq out = ok (s'', out') ∧
          out'.val.drop hd.len.val = out.val.drop hd.len.val ∧
          Rel s'' (l ++ es)
            (h ++ [.above (.unit rq (out.val.drop hd.len.val)),
                   .down (.unit hd.requested out'.val)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
      ∀ f selected, ∃ g, headerRefusal m.LayerInst s hd.len selected f = ok g ∧
        ∀ now : U64, ∃ es,
          Rel s (l ++ es) (h ++ [.above (.request rq), .down (.request hd.requested), .unsent f, .up (.never g)]) ∧
          r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now)) ∧
    (o = .Later → ∀ (now : U64) s'', m.LayerInst.want s now rq = ok s'' →
      ((∃ s₀, m.LayerInst.prepare s₀ now = ok (none, s)) ∨
        ∃ waiting, m.LayerInst.header s'' rq = ok (.Later, waiting)) →
      Busy m s'' now ∧ ∀ s3, m.LayerInst.prepare s'' now = ok (none, s3) →
        ∃ w, m.LayerInst.wake s3 = ok w ∧ w.val ≠ U64.max) ∧
    (∀ f, o = .Never f → ∀ now : U64, ∃ es,
      Rel s (l ++ es) (h ++ [.above (.request rq), .up (.never f)]) ∧
      r.At (r.clock l now) es ∧ OnTime r l es (r.clock l now) (r.clock l now))

/-- The native IPv6 header supplies exact selected wrapping, selected refusal,
finite retry or immediate refusal as dictated by its actual decision. -/
theorem IpNativeUnifiedAt.header_v6
    {c₀ c e4₀ e4 e6 r4 r6 g4 g6 six₀ ctor s l h st}
    (atSt : IpNativeUnifiedAt (R := R) (MB := MB) c₀ e4₀ g4 g6 six₀ ctor c e4 e6 r4 r6 s l h st)
    (rq : IpSend U32 Unit) {da : Array U8 16#usize}
    (fresh : Last6Fresh r6 s) (destination : rq.destination = .V6 da) :
    IpNativeUnifiedHeaderClause c₀ e4₀ g4 g6 six₀ ctor s l h rq := by
  let live : IpNativeUnifiedRel c₀ e4₀ g4 g6 six₀ ctor s l h := ⟨c, e4, e6, r4, r6, st, atSt⟩
  obtain ⟨o, header⟩ := ipNativeUnifiedRel_header_totality rq live
  refine ⟨o, header, ?_, ?_, ?_⟩
  · intro hd eq
    subst o
    refine ⟨?_, ?_⟩
    · intro now admitted out fits payload
      obtain ⟨_, _, bytes⟩ := IpLayerPads.header_shape (ipMem R MB) s rq hd header
      have length : out.length = hd.requested.bytes.val := by omega
      obtain ⟨s', out', es, actual, _, same, _, _, _, reached, timed, onTime⟩ :=
        atSt.wrap_v6 fresh destination header now admitted out length
      exact ⟨s', out', es, actual, same, reached, timed, onTime⟩
    · intro f selected
      obtain ⟨g, actual, _, reached⟩ := atSt.headerRefusal_v6 fresh destination header f selected
      exact ⟨g, actual, reached⟩
  · intro eq
    subst o
    exact ipNativeUnifiedRel_header_later live header
  · intro why eq now
    subst o
    exact atSt.header_never_v6 fresh destination header now

#print axioms IpNativeUnifiedAt.header_v6

end StackGlue.Poll
