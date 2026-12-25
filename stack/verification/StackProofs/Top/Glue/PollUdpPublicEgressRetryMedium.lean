import LinkLayer.Top.Resolve6
import Batteries.Tactic.OpenPrivate
import StackProofs.Top.Glue.PollReceiveLoopMedium
import LinkLayer.Effect.Resolve4

/-! # Link's `want` keeps the medium

It advances the clock and starts or renews a lookup. Neither changes the medium
the interface sends on. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

open private apply6_keeps_medium from StackProofs.Top.Glue.PollReceiveLoopMedium

private theorem resolve4_keeps_medium {s s' : ArrayLink} {now : U64} {address : U32}
    (h : Link.resolve4 Mem s now address = ok s') : s'.medium = s.medium := by
  cases (LinkEffect.resolve4_effect Mem s now address s').mp h with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ => rfl
  | full _ _ _ _ _ _ _ _ _ ask => exact (LinkEffect.ask_at_keeps_parts Mem ask).medium
  | taken _ _ _ _ _ _ tail =>
    cases tail with
    | noCredit _ _ _ _ => rfl
    | write _ _ _ _ forget _ _ _ ask =>
      have asked := (LinkEffect.ask_at_keeps_parts Mem ask).medium
      unfold Link.forget_neighbour_hint at forget
      split at forget <;> (cases Library.ok_inj forget; exact asked)

private theorem resolve6_now_keeps_medium {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : s'.medium = s.medium := by
  rcases LinkLayerTop.resolve6_now_applied h with rfl | ⟨_, _, run⟩
  · exact rfl
  · exact apply6_keeps_medium run

theorem link_want_keeps_medium {s s' : ArrayLink} {now : U64}
    {request : fictionet_interface_packets.Frame U32}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now request = ok s') :
    s'.medium = s.medium := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  cases medium : s.medium with
  | Ip =>
    simp only [medium, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ok.injEq] at h
    rw [← h]
  | Ethernet =>
    simp only [medium, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    rw [LinkEffect.advance_eq, Std.bind_ok] at h
    cases hop : request.next_hop with
    | V4 _ =>
      simp only [hop, lift, Std.bind_ok] at h
      exact resolve4_keeps_medium h
    | V6 _ =>
      simp only [hop, lift, Std.bind_ok] at h
      unfold discovery.Link.resolve6 at h
      iterate 2 obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases Library.ok_inj h; rfl
      · obtain ⟨s1, timed, h⟩ := Library.bind_ok_inv h
        refine (resolve6_now_keeps_medium h).trans ?_
        split at timed
        · exact timers_keeps_medium timed
        · cases Library.ok_inj timed; rfl

#print axioms link_want_keeps_medium

end StackGlue.Poll
