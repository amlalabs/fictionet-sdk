import TcpLayer.Top.CallForm.HostNoConn

/-! # A host with no connection refuses no segment for its size

`pathLimit_of_noConn` says this with the rule on a refused RECEIVE, and asks for that rule. -/

open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerTop

theorem pathLimitOk_of_noConn {Secret : Type}
    {cfgOf : Secret → TcpProtoSpec.LocalConfig} {secret : Secret} {tolPpm : Nat}
    {cfg : TcpProtoSpec.EndpointConfig} {l : List (TcpProtoSpec.HostCalls.CallsEv Msg)}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (closed : HostNoConnOk (TcpProtoSpec.HostCalls.toHostLog l)) :
    TcpProtoSpec.HostCalls.PathLimitOk cfgOf secret tolPpm cfg l cookies := by
  intro i x member _ _
  have logged : TcpProtoSpec.HostCalls.toHostLog [x] ⊆ TcpProtoSpec.HostCalls.toHostLog l := by
    intro e he
    obtain ⟨pre, post, split⟩ := List.append_of_mem (List.mem_of_getElem? member)
    rw [split, show pre ++ x :: post = pre ++ ([x] ++ post) from rfl,
      TcpProtoSpec.HostCalls.toHostLog_append, TcpProtoSpec.HostCalls.toHostLog_append]
    exact List.mem_append_right _ (List.mem_append_left _ he)
  cases x with
  | pathLimited nm pair t limit tx more lost =>
    exact (closed (.conn nm ⟨some pair, none, .entry (.wire (.pathMtuReduced t limit))⟩)
      (logged (by cases lost <;> simp [TcpProtoSpec.HostCalls.toHostLog]))).1.elim
  | unsentSeg nm pair tx more _ =>
    exact (closed (.conn nm ⟨some pair, none, .entry (.sent tx more)⟩)
      (logged (by simp [TcpProtoSpec.HostCalls.toHostLog]))).1.elim
  | _ => trivial

#print axioms pathLimitOk_of_noConn

end TcpLayerTop
