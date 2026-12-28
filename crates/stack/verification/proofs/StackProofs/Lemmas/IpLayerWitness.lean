import FictionetStack
import IpLayer.Top.LimitsNew
import StackProofs.Lemmas.ArenaData
import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.StandardMessages

/-! # A configuration `limits_valid` accepts

The stack's arenas for a 1500-octet link: 7172 octets of reassembly and
`standardMessages` of ICMP messages (`reassembly_arena(1500)` and
`message_arena(1500)`, the defaults). They take 1480 data octets of a
datagram, and `limits_valid` accepts the limits `ip_layer` makes of that at an
MTU of 1500. The acceptance file's witness for
`tcp_mss_fits_ip_payload_max_rfc` reads these facts. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackDifftest

theorem standard_data : fictionet_stack.arena_data 7172#usize standardMessages = ok 1480#usize := by
  obtain ⟨data, run, value⟩ := arena_data_val 7172#usize standardMessages
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq (value.trans (by decide))))

theorem standard_limits_valid :
    ∃ limits, fictionet_layer_ip.memory.Limits.new 1480#usize = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits 1500#usize = ok true := by
  obtain ⟨limits, valid, made, run, suits⟩ := IpLayerLimitsValid.limits_new_valid (data := 1480#usize) 1500#usize
    (by decide) (by decide)
  exact ⟨limits, made, run.trans (congrArg ok (suits.mpr (by constructor <;> decide)))⟩

end StackDifftest
