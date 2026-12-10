import IpWork.ReassemblyAllocate

/-! # Preserved storage dimension of allocated records -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem reasm.Reassembly.open_count
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (now timeout : U64)
    (out : Usize × reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
    (run : (reasm.Reassembly.open mem self key now timeout).run = ok (out, c)) :
    out.2.count = self.count := by
  unfold reasm.Reassembly.open at run
  run_walk run
  all_goals rw [(Counted.run_pure_value_ok run).1]

theorem v4.slot_for_count
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (key : reasm.Key) (now timeout : U64)
    (out : Usize × reasm.Reassembly M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (c : Nat)
    (run : (v4.slot_for mem self key now timeout).run = ok (out, c)) :
    out.2.count = self.count := by
  unfold v4.slot_for at run
  run_walk run
  all_goals
    first
    | rw [(Counted.run_pure_value_ok run).1]
    | exact reasm.Reassembly.open_count mem self key now timeout out _ run

end fictionet_layer_ip.Counted
