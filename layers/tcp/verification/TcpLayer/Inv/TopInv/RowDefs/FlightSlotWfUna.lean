import TcpLayer.Inv.TopInv.RowDefs.PlanningFlightWf

/-! # The flight clause across an advancing SND.UNA that keeps the table

`FlightSlotWf.una_grows`: a step that keeps the flight table, ISS and SND.MAX
and moves SND.UNA forward (and does not shrink the send buffer) keeps the
`flight` clause of `RowSlotWfWith`. The groups' bounds read SND.MAX and the end
of the queued text, which do not move back; a retry needs ISS < SND.UNA, which
an advance keeps. Example: the ACK of our SYN in SYN-SENT (`arrive_syn_sent`
sets SND.UNA = SEG.ACK and leaves `flight` alone). -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopInv

variable {Rn : Type}

theorem FlightSlotWf.una_grows
    {eR : core.convert.AsRef Rn (Slice assemble.Run)}
    {eM : core.convert.AsMut Rn (Slice assemble.Run)}
    {law : PoolProofs.Lawful eR eM} {stored : flight.Flight Rn} {iss una una' top : U64}
    {queued queued' : Usize} (wf : FlightSlotWf law stored iss una top queued)
    (advanced : una.val ≤ una'.val) (grown : queued.val ≤ queued'.val) :
    FlightSlotWf law stored iss una' top queued' :=
  ⟨wf.bounds.mono (Nat.le_refl _)
      (Nat.add_le_add (max_le_max advanced (Nat.le_refl _)) grown)
      (fun lt => Nat.lt_of_lt_of_le lt advanced),
    wf.beforeSyn⟩

end TcpLayerTopInv
