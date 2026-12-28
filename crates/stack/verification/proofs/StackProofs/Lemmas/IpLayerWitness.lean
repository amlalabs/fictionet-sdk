import FictionetStack
import IpLayer.Top.DataIn
import IpLayer.Top.LimitsNew
import StackProofs.Lemmas.EffectSupport
import StackProofs.Lemmas.StandardMessages

/-! # A configuration `limits_valid` accepts

The stack's arenas for a 1500-octet link: 7172 octets of reassembly and 6000
of ICMP messages (`reassembly_arena(1500)` and `message_arena(1500)`, the
defaults). `ip_layer` computes from them 1500 octets for each ICMP message and
1480 data octets for each reassembly slot, and `limits_valid` accepts those
limits at an MTU of 1500. The acceptance file's witness for
`tcp_mss_fits_ip_payload_max_rfc` reads these facts. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace StackDifftest

theorem standard_message :
    (standardMessages : Usize) / fictionet_layer_ip.icmp.QUEUE = ok 1500#usize := by
  unfold fictionet_layer_ip.icmp.QUEUE fictionet_layer_ip.reasm.SLOTS
  obtain ⟨q, hq, hqv⟩ := ok_of_spec (Usize.div_spec (x := standardMessages) (y := 4#usize) (by decide))
  rw [hq]; congr 1; scalar_tac

theorem standard_data :
    fictionet_layer_ip.memory.data_in 7172#usize fictionet_layer_ip.reasm.SLOTS = ok 1480#usize := by
  obtain ⟨data, run, value⟩ := IpEffect.data_in_val 7172#usize
  exact run.trans (congrArg ok (UScalar.eq_of_val_eq (value.trans (by decide))))

theorem standard_limits_valid :
    ∃ limits, fictionet_layer_ip.memory.Limits.new 1500#usize 1480#usize = ok limits ∧
      fictionet_layer_ip.memory.limits_valid limits 1500#usize = ok true := by
  obtain ⟨limits, valid, made, run, suits⟩ := IpLayerLimitsValid.limits_new_valid (message := 1500#usize)
    (data := 1480#usize) 1500#usize (by decide) (by decide)
  exact ⟨limits, made, run.trans (congrArg ok (suits.mpr (by constructor <;> decide)))⟩

end StackDifftest
