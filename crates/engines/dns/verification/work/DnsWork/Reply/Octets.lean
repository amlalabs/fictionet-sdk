import CoreProofs.Lemmas.CountedBound
import DnsWork.Tables.Scan
import FictionetEngineDnsCounted.responder_names_copy_loop
import FictionetEngineDnsCounted.responder_write_Server_stage_again_loop
import FictionetEngineDnsCounted.responder_write_Server_stage_octets
import FictionetEngineDnsCounted.responder_write_Server_stage

/-! # The work of a copy into the stage

One step an octet. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_engine_dns.Counted

theorem responder.names.copy_loop_rounds_le (x : Slice U8) (start length : Usize) (out : Slice U8) («to» i : Usize) :
    Bounded (responder.names.copy_loop x start length out «to» i) ((length.val - i.val) * 1) := by
  refine Bounded.scan (turns := fun out => responder.names.copy_loop x start length out «to») (fun out i left fits go => ?_) out i
  rw [responder.names.copy_loop]
  bound_done

counted_work responder.names.copy

theorem responder.write.Server.stage_again_loop_rounds_le (start length a : Usize) (out : Slice U8) (i : Usize) :
    Bounded (responder.write.Server.stage_again_loop start length a out i) ((length.val - i.val) * 1) := by
  refine Bounded.scan (turns := responder.write.Server.stage_again_loop start length a) (fun out i left fits go => ?_) out i
  rw [responder.write.Server.stage_again_loop]
  bound_done

counted_work responder.write.Server.stage_octets
counted_work responder.write.Server.stage
counted_work responder.write.Server.stage_again

end fictionet_engine_dns.Counted
