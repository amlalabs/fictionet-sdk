import LayerJoin.PairLessons
import TcpLayer.Top.Join.Learned

/-! # TCP's lesson is quiet

TCP's `learned` answers the ICMP Too Big it took for IP (`too_big`) and
clears it; its `held`, `held_refused`, `release` and `refused` change
nothing (`TcpLayerTopJoin.held_eq`, `release_eq`, `refused_eq`). So the lesson is
quiet (`Machines.Calls.LearnsQuiet`) for TCP's top relation, which does not
read `too_big` (`TcpTopInvPlus.with_too_big`): a pair with TCP in it reads
its lessons as core's `LearnsQuiet.pair` says. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopRowsInvPlus TcpLayerTopJoin

set_option autoImplicit false

namespace StackTcpQuiet

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpProtoSpec.HostCalls.TcpHostConfig} {key : Std.Array U8 32#usize}

/-- **TCP's lesson is quiet** for any relation clearing `too_big` keeps: it
answers `too_big`, clears it, and every call a join makes of a held or
refused unit commutes with the clearing. A lesson read is valid when every
`too_big` a related state holds is (`good`). -/
theorem tcp_learns_quiet_of {H : Type} {I : Tcp M Bf Rn Rw Ow → H → Prop}
    {valid : fictionet_interface_datagrams.TooBig → Prop}
    (keeps : ∀ {s h}, I s h → I { s with too_big := none } h)
    (good : ∀ {s h}, I s h → ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet (tcpTakes mem) (tcpLearns mem) I valid
      (fun s => s.too_big) (fun s => { s with too_big := none }) where
  learned s := learned_eq mem s
  keeps := keeps
  valid_of := fun i e => good i _ e
  held s := by rw [TcpLayerTopJoin.held_eq, TcpLayerTopJoin.held_eq]
  held_refused s w := rfl
  release := by
    intro s now k r e
    rw [release_eq] at e
    obtain rfl := Result.ok_injective e
    exact ⟨release_eq mem _ now k, rfl⟩
  refused := by
    intro s now why r e
    rw [refused_eq] at e
    obtain rfl := Result.ok_injective e
    exact ⟨refused_eq mem _ now why, rfl⟩

/-- **TCP's lesson is quiet** for its top relation, which does not read
`too_big` (`TcpTopInvPlus.with_too_big`). -/
theorem tcp_learns_quiet {valid : fictionet_interface_datagrams.TooBig → Prop}
    (good : ∀ s l h, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h →
      ∀ x, s.too_big = some x → valid x) :
    LearnsQuiet (tcpTakes mem) (tcpLearns mem)
      (fun s h => ∃ l, TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h) valid
      (fun s => s.too_big) (fun s => { s with too_big := none }) :=
  tcp_learns_quiet_of (fun ⟨l, H⟩ => ⟨l, H.with_too_big none⟩) (fun ⟨l, H⟩ x e => good _ l _ H x e)

end StackTcpQuiet

#print axioms StackTcpQuiet.tcp_learns_quiet_of
#print axioms StackTcpQuiet.tcp_learns_quiet
