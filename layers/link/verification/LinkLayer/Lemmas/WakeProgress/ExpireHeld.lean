import LinkLayer.Lemmas.Arp.AnycastOver
import LinkLayer.Lemmas.Arp.SweepOwed
import LinkLayer.Effect.DeferredBefore
import LinkLayer.Effect.Elapsed
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.U64
import LinkLayer.Effect.Constants

/-! # Expiring anycast advertisements the time after a "later"

When the layer below answered "later" at the time before the link's
(`LinkEffect.deferredBefore`), that "later" moved every owed anycast
advertisement's deadline to now, so `expire_anycast_owed` drops none and
leaves the link as it was (native `discovery.rs` `expire_anycast_owed`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-- The time after a "later", `expire_anycast_owed` keeps the link. -/
theorem expire_anycast_owed_held {s s' : ArrayLink} (hst : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8) (hdb : LinkEffect.deferredBefore s s.now = true)
    (hexp : discovery.Link.expire_anycast_owed Mem s s.now = ok s') : s' = s := by
  obtain ⟨_, read, sweep⟩ := (LinkEffect.expire_anycast_owed_effect Mem s s.now s').mp hexp
  obtain rfl := Library.ok_inj ((mem_owed_ref _).symm.trans read)
  rw [owed_slice_len] at sweep
  refine sweep_none sweep hst hlen fun item _ => ?_
  cases item with
  | Arp _ => rfl
  | Nd out =>
    obtain ⟨over, test, iff⟩ := LinkEffect.anycastOver_spec Mem s.now s out
    cases over with
    | false => exact test
    | true =>
      obtain ⟨_, _, _, fresh⟩ := iff.mp rfl
      exact absurd (hdb.symm.trans fresh) (by decide)

end LinkLayerWakeProgress
