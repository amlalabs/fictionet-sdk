import DhcpEngine.Lemmas.Server.Lib

/-! # Which options a vendor class can change -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerSelect

theorem class_parameter_eq (c : server.config.Config) (code : U8) :
    server.select.class_parameter c code =
      ok (c.classes.val.any fun row => decide (row.code = code)) := by
  refine any_loop c.classes.val c.classes.property (fun row => decide (row.code = code))
    (server.select.class_parameter_loop c.classes code) ?_ ?_ 0#usize
  · intro i z hi hz
    rw [server.select.class_parameter_loop]
    simp only [(len_lt c.classes i).2 hi, ↓reduceIte, index_ok c.classes i hi,
      bind_ok, hz, decide_eq_true_eq]
  · intro i hi
    have hn : ¬ i < Slice.len c.classes := fun h => (Nat.not_lt.mpr hi) ((len_lt _ _).1 h)
    rw [server.select.class_parameter_loop]
    simp only [hn, ↓reduceIte]

end DhcpServerSelect
