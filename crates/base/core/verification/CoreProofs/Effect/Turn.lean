module

public import CoreProofs.Lemmas.Copies
public import FictionetCore.Groups.layer_Turn
import all FictionetCore.Groups.layer_Turn

public section

/-! # `clone` of `Turn`, whose sending goes first -/

open Aeneas Aeneas.Std Result

namespace TurnClone

theorem turn_copies : Machines.Storage.Copies fictionet_core.layer.Turn.Insts.CoreCloneClone :=
  fun _ => rfl

end TurnClone
