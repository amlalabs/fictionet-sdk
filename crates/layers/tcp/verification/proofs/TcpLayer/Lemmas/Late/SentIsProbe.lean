import TcpLayer.Lemmas.Timers.Tick.Row.ProbingNotKeepAlive

/-! # A segment sent below SND.UNA while the row probes is a window probe of the log -/

open Aeneas Aeneas.Std fictionet_layer_tcp
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerLate

/-- `P` is what makes the segment one of the keep-alive form (`keepAliveForm_iff_plan`). It is a window probe exactly
when it has that form and the row probes. -/
theorem isWindowProbe_iff {Bf Rn : Type} {deviceMtu : U32}
    {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
    {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
    {l : List (CallsEv Msg)} {nm : Nat} {row : conn.Conn Bf Rn} {inc : Inc Msg} {seg : Segment} {P : Prop}
    (matched : RowMatchesInc deviceMtu lwB lwE l nm row inc) (four : HasFourTuple row.incarnation.state)
    (went : ∀ at_ : U64, row.incarnation.send.fin = .Sent at_ → at_.val < row.incarnation.send.max.val)
    (acked : ∀ at_ : U64, row.incarnation.send.fin = .Sent at_ → at_.val < row.incarnation.send.una.val →
      row.send_buffer.len.val = 0)
    (form : keepAliveForm (sndState inc.agreed inc.proto) seg = true ↔ P)
    (shape : P → row.incarnation.state ≠ .TimeWait ∧ row.incarnation.send.iss.val ≤ row.incarnation.send.una.val ∧
      row.incarnation.send.max = row.incarnation.send.una ∧ row.incarnation.send.next = row.incarnation.send.una ∧
      seg.data.length = 0) :
    isWindowProbe inc.agreed (entries inc.log) seg = true ↔ P ∧ TcpEffect.probing row = true := by
  have probes (is : P) : isWindowProbe inc.agreed (entries inc.log) seg = TcpEffect.probing row :=
    have ⟨open_, iss, flat, next, empty⟩ := shape is
    TcpLayerTopTimersTickRow.isWindowProbe_eq_probing matched four open_ went acked iss flat next (form.mpr is) empty
  refine ⟨fun probe => ?_, fun ⟨is, on⟩ => (probes is).trans on⟩
  have is : P := form.mp (by
    unfold isWindowProbe at probe
    exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp probe).1).2)
  exact ⟨is, (probes is).symm.trans probe⟩

end TcpLayerLate
