import TcpProtoSpec.SendStream

/-! # A FIN sent is among the FINs sent

`finSends_ne_nil_of_ourFinSeq`: once our FIN has a sequence number, `finSends` lists its sending. -/

open TcpProtoSpec

set_option autoImplicit false

namespace TcpLayerTopEmitFinSends

theorem finSends_ne_nil_of_ourFinSeq {a : Agreed} {p : List Event} {position : UInt32}
    (sent : ourFinSeq p = some position) : finSends a p ≠ [] := by
  induction p using List.reverseRecOn with
  | nil => cases sent
  | append_singleton p e ih =>
    unfold finSends at ih ⊢
    rw [Progress.withPrefix_append, List.filterMap_append]
    rw [SendStream.ourFinSeq_append] at sent
    cases before : ourFinSeq p with
    | some first => exact List.append_ne_nil_of_left_ne_nil (ih (before.trans (by rw [before] at sent; exact sent))) _
    | none =>
      rw [before] at sent
      apply List.append_ne_nil_of_right_ne_nil
      cases e with
      | sent t =>
        dsimp only at sent
        split at sent
        · rename_i fin; simpa using fin
        · cases sent
      | _ => cases sent

end TcpLayerTopEmitFinSends
