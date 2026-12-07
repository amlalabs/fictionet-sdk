import FictionetLayerTcp.Groups.icmp_Reading

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

namespace TcpEffect

/-- Cloning a reading preserves its tag and reported MTU. -/
theorem reading_clone_eq (reading : icmp.Reading) :
    icmp.Reading.Insts.CoreCloneClone.clone reading = ok reading := by
  unfold icmp.Reading.Insts.CoreCloneClone.clone
  rfl

end TcpEffect
