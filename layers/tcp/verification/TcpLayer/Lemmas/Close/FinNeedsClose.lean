import TcpLayer.Inv.TopInv.RowDefs.RowEnd

/-! # Our FIN follows the application's CLOSE (RFC 9293 3.10.4) -/

open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls

set_option autoImplicit false

namespace TcpLayerTopCloseFin

theorem closeCall_of_fin {Message Secret : Type} {cfgOf : Secret → LocalConfig} {secret : Secret} {net : Network}
    {tolPpm : Nat} {cfg : EndpointConfig} {a : Agreed} {tr : List (Entry Message)} {reopened : Bool}
    {offer : Nat → List (Option Bool)} {handedOff cookie : Bool}
    (trace : EndpointTraceUntimed cfgOf secret net tolPpm cfg a tr reopened offer handedOff cookie)
    (fin : (ourFinSeq (proj tr)).isSome = true) : tr.any Entry.closeCall = true := by
  unfold ourFinSeq at fin
  rw [Option.isSome_map, List.find?_isSome] at fin
  obtain ⟨x, sent, shape⟩ := fin
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at shape
  obtain ⟨event, inProj, is⟩ := List.mem_filterMap.mp sent
  obtain ⟨entry, inLog, from_⟩ := List.mem_filterMap.mp inProj
  cases event with
  | sent _ =>
    cases is
    cases entry with
    | sent _ _ =>
      cases from_
      obtain ⟨before, after, rfl⟩ := List.append_of_mem inLog
      have called := trace.fin_after_close _ (TcpLayerTopInv.mem_prefixes_split before after _) shape.1 shape.2
      rw [List.any_append, called.1, Bool.true_or]
    | wire _ => cases from_; exact (trace.1 _ inLog).elim
    | user _ call => cases call <;> cases from_
    | _ => cases from_
  | _ => cases is

#print axioms closeCall_of_fin

end TcpLayerTopCloseFin
