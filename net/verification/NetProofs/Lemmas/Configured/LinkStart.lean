import NetProofs.Lemmas.TopCore
import LinkLayer.Effect.New

/-! # The stack `net` builds, before `configure`

`NetTopCore.netStackNew` builds the stack with `Stack::new` at time 0 and
sets the loopback flag. Its clock is 0, and its link is `Link::new`'s: no
IPv4 address, no IPv4 neighbour row in use, clock 0, and room for four
directed broadcasts (`Config::DEFAULT.addresses`). -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace NetConfigured

/-- The stack `net` builds: its clock and the parts of its link that
`configure` reads. -/
theorem start_link {R MB : Usize} {medium : fictionet_layer_link.Medium} {address : Std.Array U8 6#usize}
    {mtu : Usize} {loopback : Bool} {sources : fictionet_layer_link.Sources} {st₀ : Stack R MB}
    (mtuLo : FictionetSpec.Ip.ipv4MinReassembly ≤ mtu.val)
    (mtuHi : mtu.val ≤ fictionet_layer_ip.icmp.MESSAGE_MAX.val)
    (created : NetTopCore.netStackNew R MB medium address mtu loopback sources = ok (some st₀)) :
    st₀.last_now = 0#u64 ∧ st₀.link.now = 0#u64 ∧ st₀.link.neighbours_used = 0#usize ∧
      st₀.link.addresses_len = 0#usize ∧ st₀.link.broadcasts_capacity = 4#usize := by
  unfold NetTopCore.netStackNew at created
  obtain ⟨made, create, finish⟩ := Library.bind_ok_inv created
  cases made with
  | none => simp at finish
  | some before =>
    dsimp only at finish
    rw [StackEffect.set_loopback_eq, Std.bind_ok] at finish
    cases Option.some.inj (Library.ok_inj finish)
    obtain ⟨⟨_, -, linkNew⟩, -, lastNow, -⟩ :=
      NetTopCore.stack_new_parts medium address mtu sources before mtuLo mtuHi create
    match LinkEffect.link_new_to_run _ _ _ _ _ _ _ _ linkNew with
    | .created (fields := fields) .. =>
      refine ⟨lastNow, fields.nowEq, fields.neighboursUsedEq, fields.addressesLenEq, ?_⟩
      rw [fields.broadcastsCapacityEq, fictionet_layer_link.memory.Config.DEFAULT,
        fictionet_layer_link.ADDRESSES]

end NetConfigured
