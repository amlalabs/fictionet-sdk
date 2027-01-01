import FictionetInterfaceDatagrams.Groups.Leading_NONE

/-! # `Leading::NONE`, the one place proofs read it -/

open Aeneas Aeneas.Std
open fictionet_interface_datagrams

namespace DatagramsEffect

theorem none_len : Leading.NONE.len = 0#u8 := by rw [Leading.NONE]

end DatagramsEffect
