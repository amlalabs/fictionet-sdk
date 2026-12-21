import StackProofs.Lemmas.IpLayerWitness
import StackProofs.Lemmas.IpLayerNew

/-! # The standard IP arenas admit the 1500-byte MTU -/

open Aeneas Aeneas.Std Result fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

local notation "R0" => (7172#usize)
local notation "MB0" => (6000#usize)

/-- The application matrix uses arenas that admit the standard 1500-byte MTU
and construct the actual native IP layer at that MTU. -/
theorem compile_time_applications_standard_arenas :
    arena_mtu R0 MB0 = ok 1500#usize ∧
    ∃ ip, ip_layer R0 MB0 1500#usize = ok (some ip) := by
  constructor
  · unfold arena_mtu
    rw [StackDifftest.standard_data, bind_ok]
    have header : fictionet_layer_ip.v4.HEADER = 20#usize := by
      unfold fictionet_layer_ip.v4.HEADER fictionet_proto_ip.ipv4.HEADER_MIN
      rfl
    rw [header, StackDifftest.usize_add_eq 1480#usize 20#usize 1500#usize rfl, bind_ok,
      StackDifftest.standard_message, bind_ok]
    simp
  · obtain ⟨limits, makeLimits, validLimits⟩ := StackDifftest.standard_limits_valid
    obtain ⟨ip, _, run, _, _⟩ :=
      StackDifftest.ip_layer_some_of_limits_valid R0 MB0 1500#usize 1500#usize 1480#usize limits
        StackDifftest.standard_message StackDifftest.standard_data makeLimits validLimits
        (by decide)
    exact ⟨ip, run⟩

end StackGlue.Poll
