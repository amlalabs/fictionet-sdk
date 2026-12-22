import TcpWork.Calls.AssembleFits
import FictionetLayerTcp.Groups.assemble_Runs_fits
import FictionetLayerTcpCounted.assemble_Runs_fits

/-! # Work of `assemble.Runs.fits`

The table's rows (one callback) and `assemble.fits` on its `len` runs. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.Runs.fits.work {E : Type _}
    (i1 : core.convert.AsRef E (Slice assemble.Run)) (i2 : core.convert.AsMut E (Slice
        assemble.Run))
    (self : assemble.Runs E) (start «end» : Std.U64) :
    Bounded (assemble.Runs.fits i1 i2 self start «end») (4 + self.len.val * 2) := by
  unfold assemble.Runs.fits
  bound_done

end fictionet_layer_tcp.Counted
