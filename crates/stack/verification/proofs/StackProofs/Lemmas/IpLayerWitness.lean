import FictionetStack
import IpLayer.Top.LimitsSuit
import StackProofs.Lemmas.ArenaData
import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.StandardMessages

/-! # A configuration `limits_valid` accepts

The stack's arenas for a 1500-octet link: 7172 octets of reassembly and
`standardMessages` of ICMP messages (`reassembly_arena(1500)` and
`message_arena(1500, 16)`, the defaults). They take 1480 data octets of a
datagram, and `limits_valid` accepts the limits `ip_layer` makes of that at an
MTU of 1500. The acceptance file's witness for
`tcp_mss_fits_ip_payload_max_rfc` reads these facts. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackDifftest

theorem standard_limits_valid :
    ∃ limits, fictionet_stack.ip_limits 7172#usize standardMessages = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits 1500#usize = ok true := by
  obtain ⟨limits, made, asked⟩ := ip_limits_val 7172#usize standardMessages
  have data : limits.data_max = 1480#usize := UScalar.eq_of_val_eq (asked.data.trans (by decide))
  have messages : limits.messages = 16#usize := UScalar.eq_of_val_eq (asked.messages.trans (by decide))
  obtain ⟨valid, run, suits⟩ := IpLayerLimitsValid.limits_valid_iff_suits (limits := limits) 1500#usize
    asked.slots (by rw [messages]; decide) (by rw [messages]; decide)
    (by rw [data]; decide) (by rw [data]; decide)
  exact ⟨limits, made, run.trans (congrArg ok (suits.mpr (by rw [data]; constructor <;> decide)))⟩

end StackDifftest
