import LinkLayerState

/-! # `StateInv` when only the owed-frame ring changes

A step that only rewrites, pops or appends owed frames (`owed`, `owed_start`,
`owed_len`) keeps every other field of `StateInv`; it states only the ring's
bounds and its two relations to the model. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link

set_option autoImplicit false

namespace LinkLayerState

theorem StateInv.of_owed {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (s' : ArrayLink)
    (hs' : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len })
    (hst : s'.owed_start.val < 8) (hlen : s'.owed_len.val ≤ 8)
    (harp : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
      (owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) q.arp.owed)
    (hnd : ∃ dropped live,
      q.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val)) ∧
      List.Forall₂ (NdNaRel c q s.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) :
    StateInv c s' q := by
  obtain ⟨o, os, ol, rfl⟩ : ∃ o os ol,
      s' = { s with owed := o, owed_start := os, owed_len := ol } := ⟨_, _, _, hs'⟩
  exact { inv with
    owed_start_lt := hst
    owed_len_le := hlen
    owed_arp_rel := harp
    owed_nd_rel := hnd }

end LinkLayerState
