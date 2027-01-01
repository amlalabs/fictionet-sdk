import TcpLayer.Lemmas.Timers.OfferRow.ResumeTotal
import TcpLayer.Lemmas.Timers.Quiet.QuietRowWfOfRel
import TcpLayer.Top.Calls.HalfOpenArmed
import TcpLayer.Top.Wake.Never

/-! # A reached host is sound (`host_sound`), and so is every row of it (`row_sound`) -/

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

/-- Every reached host is sound. -/
theorem host_sound {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
    {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
    {s : Tcp M Bf Rn Rw Ow} {settled h}
    (rel : TcpLayerTopJoin.OpenResolutionRelWithSettle mem laws config key cookieKey deviceMtu s settled h) :
    TcpHostSound mem s := by
  have armed := fun count i row counted inside read =>
    half_open_armed (count := count) (at_ := i) (row := row) rel counted inside read
  obtain ⟨_, _, base, _⟩ := rel
  obtain ⟨_, _, rows, _, _⟩ := base.witness
  obtain ⟨count, counted, _⟩ := rows.1.count_ok
  refine ⟨⟨count, counted⟩, base.clock_inv.clock_lt_far, ⟨_, (owedLaw laws).as_ref s.owed, base.clock_inv.owed_cap_pos⟩,
    fun i row read => row_sound base.toRel ⟨count, counted, ?_, read⟩, armed⟩
  by_contra past
  cases Library.ok_inj (read.symm.trans (laws.rows.2.2.1 s.rows count i counted (Nat.le_of_not_lt past)))

end TcpTop
