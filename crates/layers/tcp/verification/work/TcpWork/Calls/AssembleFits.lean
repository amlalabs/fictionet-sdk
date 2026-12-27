import TcpWork.Loops.AssembleFirstFromLoop
import TcpWork.Runs.Add
import FictionetLayerTcpCounted.assemble_fits

/-! # Work of `assemble.fits`

A table with a free place answers at once; a full one looks for the place
of the run (`assemble.first_from`, two steps a run of the table). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem assemble.fits.work (rows : Slice assemble.Run) (len : Std.Usize) (start «end» : Std.U64) :
    Bounded (assemble.fits rows len start «end») (2 + len.val * 2) := by
  unfold assemble.fits
  bound_done

end fictionet_layer_tcp.Counted
