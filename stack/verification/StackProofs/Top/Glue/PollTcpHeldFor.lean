import FictionetLayerTcp.Groups.assemble_Runs
import Library

/-! # A TCP row held for the generation of an OPEN -/

open Aeneas Aeneas.Std

set_option autoImplicit false

namespace StackGlue.Poll

variable {B G : Type}

/-- The row is held for the generation an entry keeps, which is not 0, and has 0 where it keeps none. It is not
released. -/
structure HeldFor (opened : Option U64) (row : fictionet_layer_tcp.conn.Conn B G) : Prop where
  generation : row.generation = opened.getD 0#u64
  numbered : opened ≠ some 0#u64
  owned : row.orphaned = false

theorem HeldFor.kept {opened : Option U64} {old row : fictionet_layer_tcp.conn.Conn B G} (held : HeldFor opened old)
    (same : row.generation = old.generation ∧ row.orphaned = old.orphaned) : HeldFor opened row :=
  ⟨same.1.trans held.generation, held.numbered, same.2.trans held.owned⟩

end StackGlue.Poll
