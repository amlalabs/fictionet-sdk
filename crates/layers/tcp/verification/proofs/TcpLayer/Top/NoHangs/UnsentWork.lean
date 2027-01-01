import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Lemmas.NoHangs.Deferred.Ceiling
import TcpLayer.Lemmas.NoHangs.GrownWork
import TcpLayer.Lemmas.Timers.Burst.Host.PrepareEmitBurstLt
import TcpLayer.Step.NoHangs.Deferred

/-! # `unsent` lowers the work left

A segment `prepare` answered and the layer below can never send lowers `retryBurst`
(`prepare_refused_burst_lt`), and so the work left (`WorkLt`). A segment put off (`PutsOff`) lowers it as
`deferred` does. A segment put off lowers it whatever the clock says (`put_off_workLt`). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopRowsInvPlus (TcpTopInvPlus)
open TcpLayerStepClock (effNow)

set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerNoHangs

variable {cookieKey : Option TcpCookieKey} {deviceMtu : Aeneas.Std.U32}
variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow}
  {laws : TcpStorageLaws mem} {config : TcpHostConfig} {key : Std.Array U8 32#usize}

theorem unsent_workLt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)}
    {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    {f : fictionet_interface_datagrams.SendRefusal}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hunsent : (tcpTakes mem).LayerInst.unsent s₁ now f = ok s') :
    WorkLt mem s' s := by
  obtain ⟨_, refuse, grow⟩ := TcpEffect.Tcp.layer_unsent_ok.mp hunsent
  refine WorkLt.of_grow_sent laws grow ?_
  by_cases waits : TcpEffect.PutsOff s₁ f
  · exact deferred_workLt now rel hprep nextRel
      ((TcpEffect.Tcp.refused_puts_off waits).symm.trans refuse) fun reset => by
        obtain ⟨⟨_, row⟩, _⟩ := waits
        rw [reset] at row; cases row
  · exact .inl
      (TcpLayerTopTimersBurstHost.prepare_refused_burst_lt now hd f rel.toRel hprep nextRel waits refuse)

/-- **A segment put off lowers the work left**, at the clock's ceiling too, where a reset is given up. -/
theorem put_off_workLt {s s₁ s' : Tcp M Bf Rn Rw Ow} {l es : List (CallsEv Msg)} {h : List LayerEv} (now : U64)
    {hd : fictionet_core.layer.Header (fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading)}
    (rel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s l h)
    (hprep : (tcpTakes mem).LayerInst.prepare s now = ok (some hd, s₁))
    (nextRel : TcpTopInvPlus mem laws config key cookieKey deviceMtu s₁ (l ++ es) h)
    (hdef : (tcpTakes mem).LayerInst.deferred s₁ now = ok s') : WorkLt mem s' s := by
  by_cases ceiling : s₁.prepared = .Reset ∧ ¬ (effNow s₁ now).val < seq.FAR.val - 1
  · exact unsent_workLt now rel hprep nextRel
      ((deferred_eq_unsent_ceiling .Arguments ceiling.1 ceiling.2).symm.trans hdef)
  · exact deferred_workLt now rel hprep nextRel hdef fun reset => by_contra fun high => ceiling ⟨reset, high⟩

#print axioms unsent_workLt
#print axioms put_off_workLt

end TcpLayerNoHangs
