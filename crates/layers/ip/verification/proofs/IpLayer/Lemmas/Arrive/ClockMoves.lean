import IpLayer.Lemmas.Arrive.HostMoves
import IpLayer.Top.ClockMoves

/-! # An arrival moves the clock and leaves the routes and the wake -/

open Aeneas Aeneas.Std Result fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerMoves

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {now : U64} {a b : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

theorem HostMoves.clocked {learns : Prop} (moves : HostMoves now a b learns) : ClockMoves now a b :=
  ⟨congrArg (fun s => (s.2.2.1.1, s.2.2.1.2.1, s.2.2.2.1.1, s.2.2.2.1.2.1)) moves.settings, moves.clock, moves.late, moves.want⟩

end IpLayerMoves
