import LinkLayer.Inv.State.Memory

/-! # `Link.address4` is `Link.call` with that command, at a clock not later than the link's -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

private theorem advancedLink_eq_self {s : lm.State} {now : U64}
    (hle : (Machines.callNow now).val ≤ s.now.val) :
    LinkEffect.advancedLink s now = s := by
  have hnow : LinkEffect.advancedNow s.now now = s.now := by
    apply UScalar.eq_of_val_eq
    rw [LinkEffect.advancedNow_val, ← Machines.callNow_val]
    omega
  unfold LinkEffect.advancedLink
  rw [hnow]

/-- When `callNow now ≤ s.now`, `Link.advance` is a no-op so
`Link.call (.Address4 rq)` executes the exact native `Link.address4` called
by `Stack.configure`. -/
theorem link_address4_matches_link_call_when_clock_le
    {s s' : lm.State} {now : U64}
    {rq : fictionet_interface_packets.Address4Request}
    (hle : (Machines.callNow now).val ≤ s.now.val) :
    Link.call lm.mem s now (.Address4 rq) = ok (.Done, s') ↔
      Link.address4 lm.mem s rq = ok s' := by
  unfold Link.call
  rw [LinkEffect.advance_eq lm.mem s now, advancedLink_eq_self hle, Std.bind_ok]
  dsimp only
  constructor
  · intro h
    obtain ⟨s2, ha4, hok⟩ := Library.bind_ok_inv h
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Result.ok_injective hok)
    exact ha4
  · intro ha4; rw [ha4, Std.bind_ok]

end LinkLayerForm
