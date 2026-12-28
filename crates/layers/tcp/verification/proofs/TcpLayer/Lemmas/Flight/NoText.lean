import TcpLayer.CoreProofs.SentFlight

/-! # A segment without text and the packet table -/

open Aeneas Aeneas.Std
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

/-- A segment without text (a SYN, a FIN or a pure ACK) leaves the packet table as it is. -/
theorem SentFlightRecordRun.no_text {B E : Type} {eR : core.convert.AsRef E (Slice assemble.Run)}
    {eM : core.convert.AsMut E (Slice assemble.Run)} {self self4 : conn.Conn B E} {plan : output.Plan}
    {endSeq now : U64} : SentFlightRecordRun eR eM self self4 plan plan.seq endSeq now self4.flight :=
  .kept fun text =>
    Nat.not_lt.mpr ((Nat.le_max_left _ _).trans_eq (greater_val _ _).symm) text.2

end TcpEffect
