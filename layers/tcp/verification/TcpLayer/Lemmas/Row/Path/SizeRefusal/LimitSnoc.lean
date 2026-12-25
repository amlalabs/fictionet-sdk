import RfcFormTcpReading
import RfcFormTcpCalls.PathAndReceive

/-! # The rule on path limits across one refusal -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerSizeRefusal

/-- `PathLimitOk` across one event that is a lawful size refusal under every
reading of the log before it. -/
theorem pathLimitOk_snoc_read {Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret}
    {tolPpm : Nat} {cfg : EndpointConfig} {Message : Type} {L : List (CallsEv Message)} {x : CallsEv Message}
    {cookies : Option TcpProtoSpec.Cookie.Tag}
    (h : PathLimitOk cfgOf secret tolPpm cfg L cookies)
    (hx : ∀ cs, HostReads cfgOf secret tolPpm cfg (toHostLog L) cs cookies →
      sizeRefusalOk (cfgOf secret) cs (toHostLog L) x) :
    PathLimitOk cfgOf secret tolPpm cfg (L ++ [x]) cookies := by
  intro i y hi cs hr
  by_cases hlt : i < L.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hr ⊢
    exact h i y hi cs hr
  · rw [List.getElem?_append_right (by omega)] at hi
    have atLen : i = L.length := by
      cases hk : i - L.length with
      | zero => omega
      | succ k => rw [hk] at hi; simp at hi
    subst atLen
    rw [Nat.sub_self] at hi
    obtain rfl : y = x := by simpa using hi.symm
    rw [List.take_left' rfl] at hr ⊢
    exact hx cs hr

end TcpLayerSizeRefusal
