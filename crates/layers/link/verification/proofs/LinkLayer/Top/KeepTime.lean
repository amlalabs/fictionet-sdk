import LinkLayer.Top.Form.DisabledV6.Clock
import LinkLayer.Top.Form.Ethernet.Clock
import LinkLayer.Top.ReceiveLimit

/-! # A learned ARP pair is kept for some time

The link may have another receive limit than the one the relation speaks of. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerDisabledV6Eth
open LinkLayerTop (limited)

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory} {c : _root_.Link.Calls.Config} {s : lm.State} {t : U64} {limit : Usize}
  {l : List LinkConfigEv} {h : LinkCrossed}

private theorem stateInv_keeps {c q} (inv : StateInv c s q) : 0 < s.keep_ms.val := by
  rw [inv.keep_ms_eq, KEEP_MS]; decide

/-- Ethernet with IPv6. -/
theorem LinkClockRel.keeps (rel : LinkClockRel c (limited limit s) t l h) : 0 < s.keep_ms.val := by
  rw [limited] at rel
  obtain ⟨_, body⟩ := rel
  exact (stateInv_keeps body.at_target.inv :)

/-- Ethernet without IPv6. -/
theorem DisabledV6EthClockRel.keeps (rel : DisabledV6EthClockRel c (limited limit s) t l h) : 0 < s.keep_ms.val := by
  rw [limited] at rel
  obtain ⟨_, _, body⟩ := rel
  exact (stateInv_keeps body.inv.shadow :)

end LinkLayerForm
