import TcpLayer.Effect.Tcp.LayerThenGrows
import TcpLayer.Lemmas.Flight.Grown

/-! # `emit` on memory that never has more places -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {s written : Tcp M Bf Rn Rw Ow}

/-- `Tcp::grow_sent` answers where the chosen row's table is as one that was made. -/
theorem grow_answers (laws : TcpStorageLaws mem) {chosen : Prepared}
    (table : ∀ i row, chosen = .Row i →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row s.rows i = ok (some row) →
        FlightCapWf (runsLaw laws) row.flight) :
    ∃ after, Tcp.grow_sent mem s chosen = ok after :=
  TcpLayerFlight.grow_sent_total laws table

/-- `emit` is `write_chosen` where the memory never has more places and the step that asks for them answers. -/
theorem emit_fixed_of_grow (fixed : ∀ rows runs, mem.more_sent rows runs = ok (none, rows))
    {now : U64} {out frame : Slice U8} (write : Tcp.write_chosen mem s now out = ok (written, frame))
    (grows : written.built.plan.text = 0#u64 ∨ ∃ after, Tcp.grow_sent mem written s.prepared = ok after) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out =
      ok (written, frame) := by
  refine TcpEffect.Tcp.layer_emit_ok.mpr ⟨written, write, ?_⟩
  rcases grows with none_ | ⟨after, run⟩
  · rw [TcpEffect.Tcp.grow_sent_eq, none_]
    rfl
  · rwa [TcpEffect.Tcp.grow_sent_fixed mem fixed run] at run

/-- `emit` is `write_chosen` where the memory never has more places. -/
theorem emit_fixed (laws : TcpStorageLaws mem) (fixed : ∀ rows runs, mem.more_sent rows runs = ok (none, rows))
    {now : U64} {out frame : Slice U8} (write : Tcp.write_chosen mem s now out = ok (written, frame))
    (table : written.built.plan.text = 0#u64 ∨ ∀ i row, s.prepared = .Row i →
      mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst.row written.rows i = ok (some row) →
        FlightCapWf (runsLaw laws) row.flight) :
    Tcp.Insts.Fictionet_coreLayerLayerNoUnitIpSendU32LeadingSendRefusal.emit mem s now out =
      ok (written, frame) :=
  emit_fixed_of_grow fixed write (table.imp_right (grow_answers laws))

end TcpTop
