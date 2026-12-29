import LinkLayer.Step.Driven.Plan.Pulled

/-! # The link keeps the frame it planned through the pulls

For any family of links `G` closed under `prepare` and `pull` whose members
have the invariant, room reserved for every live resolution, and their
Router Solicitation time past when one is ready (`PlanGround`): after a
`prepare` that plans a frame and a `pull` that hands up what is owed up,
`prepare` at the same time answers the same header and changes nothing
(`keeps_first`); and from a link where `prepare` already does that, a
`pull` keeps it so (`keeps_pulled`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerNdWire

set_option autoImplicit false

namespace LinkDriven

variable {lm : _root_.Link.Calls.LinkMemory}

/-- What the plan's facts read of a link. -/
structure PlanGround (s : lm.State) : Prop where
  inv : ∃ c q, StateInv c s q
  cap : ResolutionCapacity s
  sol : rsReadyPred s s.now → s.nd.solicit_at.val ≤ s.now.val

variable {G : lm.State → Prop} (ground : ∀ {s}, G s → PlanGround s)
  (prepG : ∀ {s : lm.State} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)} {s' : lm.State},
    G s → lm.layer.prepare s now = ok (o, s') → G s')
  (pullG : ∀ {s : lm.State} {now : U64}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))} {s' : lm.State},
    G s → lm.takes.pull s now = ok (p, s') → G s')
include ground prepG pullG

/-- **After the plan and a pull that hands up, the plan is settled.** -/
theorem keeps_first {s s' s'' : lm.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (g : G s) (run : lm.layer.prepare s now = ok (some hd, s')) (owes : 0 < s'.owed_up_len.val)
    (pull : lm.takes.pull s' now = ok (p, s'')) :
    lm.layer.prepare s'' now = ok (some hd, s'') := by
  obtain ⟨⟨c, q, inv⟩, -, -⟩ := ground g
  have g' := prepG g run
  obtain ⟨⟨c', q', inv'⟩, cap', sol'⟩ := ground g'
  obtain ⟨plan, le⟩ := plan_of_prepare inv run cap'
  rcases plan_pull inv' cap' sol' plan le pull with ⟨-, z⟩ | ⟨plan'', now''⟩
  · rw [z] at owes; simp at owes
  · obtain ⟨⟨c'', q'', inv''⟩, -, -⟩ := ground (pullG g' pull)
    exact plan_prepare inv'' plan'' (by rw [now'']; exact le)

omit prepG in
/-- **A pull keeps a settled plan settled.** -/
theorem keeps_pulled {s s' : lm.State} {now : U64}
    {hd : fictionet_core.layer.Header fictionet_interface_frames.Device}
    {p : fictionet_core.layer.Pulled (fictionet_interface_packets.ToIp (Slice U8))}
    (g : G s) (run : lm.layer.prepare s now = ok (some hd, s))
    (pull : lm.takes.pull s now = ok (p, s')) :
    lm.layer.prepare s' now = ok (some hd, s') := by
  obtain ⟨⟨c, q, inv⟩, cap, sol⟩ := ground g
  obtain ⟨plan, le⟩ := plan_of_prepare inv run cap
  rcases plan_pull inv cap sol plan le pull with ⟨e, -⟩ | ⟨plan', now'⟩
  · rw [e]; exact run
  · obtain ⟨⟨c', q', inv'⟩, -, -⟩ := ground (pullG g pull)
    exact plan_prepare inv' plan' (by rw [now']; exact le)

end LinkDriven
