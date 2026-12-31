import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Lemmas.Flight.Grown

/-! # `emit` on memory that never has more places -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s written : Tcp M Bf Rn Rw Ow}

/-- `emit` is `write_chosen` where the memory never has more places. -/
theorem emit_fixed (laws : TcpStorageLaws mem) (fixed : ∀ rows runs, mem.more_sent rows runs = ok (none, rows))
    {now : U64} {out frame : Slice U8} (write : Tcp.write_chosen mem s now out = ok (written, frame))
    (table : written.built.plan.text = 0#u64 ∨ ∀ i row, s.prepared = .Row i →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows i = ok (some row) →
        FlightCapWf (runsLaw laws) row.flight) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32TupleSendRefusal.emit mem s now out =
      ok (written, frame) := by
  refine TcpEffect.Tcp.layer_emit_ok.mpr ⟨written, write, ?_⟩
  rcases table with none_ | table
  · rw [TcpEffect.Tcp.grow_sent_eq, none_]
    rfl
  · obtain ⟨after, run⟩ := TcpLayerFlight.grow_sent_total laws table
    rwa [TcpEffect.Tcp.grow_sent_fixed mem fixed run] at run

end TcpTop
