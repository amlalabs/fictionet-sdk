import IpLayer.Effect.Constants

/-! # What the stack may read of IP's constants when it cuts its arenas

IP puts four datagrams back together at a time, and a datagram has at most 65,535 octets (RFC 791 section 3.1).
`limits_new`: the limits IP starts from, with 16 ICMP messages, and one more for each of the four datagrams. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpLayerTop

theorem reasm_slots_eq : reasm.SLOTS = 4#usize := IpEffect.reasm_SLOTS_eq

theorem limits_new (data : Usize) : memory.Limits.new data = ok
    { addresses4 := 4#usize, addresses6 := 4#usize, routes4 := 8#usize, routes6 := 8#usize
      path_mtu_entries := (61#usize, 61#usize), slots := 4#usize, data_max := data, messages := 20#usize } := by
  unfold memory.Limits.new ADDRESSES routes.ROUTES PMTU4_SLOTS PMTU6_SLOTS
  obtain ⟨n, sum, value⟩ := Library.ok_of_spec (Usize.add_spec (x := 16#usize) (y := 4#usize) (by scalar_tac))
  rw [reasm_slots_eq, IpEffect.icmp_QUEUE_eq]
  simp only [sum, bind_ok, UScalar.eq_of_val_eq (show n.val = (20#usize : Usize).val from value)]

theorem length_max_eq : LENGTH_MAX = 65535#usize := IpEffect.LENGTH_MAX_eq

end IpLayerTop
