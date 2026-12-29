import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Top.Form.Ethernet.Clock

/-! # A neighbour with an entry has no failure that still runs

Link keeps the failure of a lookup in the neighbour's own place, and a new lookup of that neighbour takes the failure's
place. So while Link looks a neighbour up, or knows it, no earlier failure of it is in force. -/

open Aeneas Aeneas.Std
open LinkLayerNdCore LinkLayerState

set_option autoImplicit false

namespace LinkLayerForm

variable {lm : _root_.Link.Calls.LinkMemory}

variable {c₀ : _root_.Link.Calls.Config} {s : lm.State} {clock : U64} {log : List LinkConfigEv}
  {crossed : LinkCrossed} {cs : LinkConfigState}

/-- A neighbour in the Neighbor Cache, INCOMPLETE or not, is not cooling down at the log's clock or later. -/
theorem LinkClockRelBody.not_cooling (rel : LinkClockRelBody c₀ s clock log crossed cs) {a : _root_.Link.Nd.Ip6}
    {entry : _root_.Link.Nd.Host.Entry} (cached : cs.state.nd.cache a = some entry) {t : Nat} (time : clock.val ≤ t) :
    ¬ cs.state.nd.CoolingDown a t := by
  rintro ⟨expiry, recorded, live⟩
  have inv := rel.at_target.inv
  obtain ⟨row, found, -⟩ := Option.bind_eq_some_iff.mp (inv.cache_eq a ▸ cached)
  have named := List.find?_some found
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at named
  obtain ⟨nonzero, rfl⟩ := named
  obtain ⟨other, member, same, failed, -⟩ :=
    (inv.nd_cooldown row.address nonzero expiry (time.trans_lt live)).mp recorded
  have none_ := cache_of_mem inv member (same ▸ nonzero)
  simp [same, failed, cached] at none_

end LinkLayerForm
