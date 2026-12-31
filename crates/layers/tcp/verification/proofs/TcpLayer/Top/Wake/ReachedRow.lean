import TcpLayer.Lemmas.Timers.OfferRow.ResumeTotal
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Top.Wake.RowSound

/-! # Every row of a reached host is sound (`row_sound`) -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls TcpLayerTopInv

set_option autoImplicit false

namespace TcpTop

theorem row_sound {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {i : Usize} {row : conn.Conn Bf Rn}
    (rel : TcpTopRel mem laws config key cookieKey deviceMtu s l h) (slot : SlotSome mem s i row) : RowSound row := by
  obtain ⟨_, reads, rows, notBefore, _⟩ := rel.witness
  refine ⟨fun syn => ?_, (TcpLayerTopTimersQuiet.quietRowWf_of_rel rel slot).waits_open,
    TcpLayerTopTimersOfferRow.send_text_fits rows slot,
    TcpLayerTopTimersOfferRow.send_edge_fits reads rows notBefore slot,
    TcpLayerTopTimersOfferRow.open_edge_fits rows slot,
    fun off => ((rows.slot_wf i row slot).idle_off_iff.mp off).2⟩
  have wf := (rows.slot_wf i row slot).connected (by
    change HasFourTuple row.incarnation.state
    rcases syn with state | state <;> rw [state] <;> trivial)
  exact ⟨wf.iss_le_una.trans wf.una_le_next, wf.next_le_max⟩

#print axioms row_sound

end TcpTop
