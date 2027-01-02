import LinkLayer.Step.DisabledV6Eth.AnyMtu
import LinkLayer.Top.Deps.Later
import LinkLayer.Top.LookupOwed

/-! # After the answer `Later` a link without IPv6 wakes in time -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s s' : lm.State}
  {q : _root_.Link.Calls.State} {now : U64} {rq : fictionet_interface_packets.Frame U32}

theorem DisabledV6EthInv.later_wakes (inv : DisabledV6EthInv c s q) {hop : Std.Array U8 4#usize}
    (to_ : rq.next_hop = .V4 hop) (later : LinkEffect.headerAnswer lm.mem (shadowLink s) rq = ok .Later)
    (want : lm.layer.want s now rq = ok s') :
    ArpWakes s' ∧ ∀ {t}, lm.layer.prepare s' now = ok (none, t) → ArpWakes t := by
  have ran := (want_v4_eq (s := s) inv.shadow.medium to_).symm.trans want
  have before := inv.still.advanced now
  have kept := resolve4_keeps_parts ran
  have still : NdStill s' := ⟨kept.due.trans before.due_max, kept.now ▸ before.now_lt_max,
    kept.owed_start ▸ before.owed_start_lt, kept.owed_len ▸ before.owed_len_le,
    by rw [kept.owed, kept.owed_start, kept.owed_len]; exact before.owed_no_nd⟩
  obtain ⟨wakes, rests⟩ := later4_wakes inv.shadow to_ later
    ((want_v4_eq inv.shadow.medium to_).trans (resolve4_withMtu 1500#u32 _ _ _ _ ran).1)
  exact ⟨wakes, fun {t} run => rests (t := withMtu 1500#u32 t) (still.prepare_withMtu 1500#u32 run).1⟩

end LinkLayerDisabledV6Eth
