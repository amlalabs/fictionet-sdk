import LinkLayer.Effect.Advance
import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Memory

/-! # With no frame owed and no timer due, `prepare` only moves the link's clock -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

variable {lm : _root_.Link.Calls.LinkMemory}

theorem prepare_quiet {s : lm.State} {now : U64} (owed : s.owed_len = 0#usize)
    (due : advancedNow s.now now < s.due) (arp : advancedNow s.now now < s.arp_due) :
    lm.layer.prepare s now = ok (none, advancedLink s now) := by
  have settle : PrepareSettle lm.mem s now (advancedLink s now) (advancedLink s now) (advancedLink s now) :=
    ⟨advance_eq lm.mem s now, .early (not_le.mpr due), .empty (by simp [advancedLink, owed])⟩
  apply (prepare_effect lm.mem s now none _).mpr
  cases held : deferredAt (advancedLink s now).deferred (advancedLink s now).now
  · exact .rest settle held (.idle (not_le.mpr due) (.quiet arp)) owed
  · exact .held settle held (.idle (not_le.mpr due))

end LinkLayerTop
