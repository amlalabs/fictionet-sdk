import FictionetLayerTcpCounted.assemble_Runs_clear
import CoreProofs.Lemmas.CountedBound
import TcpWork.Explore.Basic

/-! # `assemble.Runs.clear` empties the table -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.clear.keeps {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E)
    (out : assemble.Runs E) (c : Nat)
    (h : (assemble.Runs.clear i1 i2 self).run = ok (out, c)) :
    out.len.val = 0 := by
  unfold assemble.Runs.clear at h
  run_walk h
  obtain ⟨rfl, -⟩ := Counted.run_pure_value_ok h
  simp

end fictionet_layer_tcp.Counted
