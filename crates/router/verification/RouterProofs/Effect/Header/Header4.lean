import FictionetRouter.Groups.header_header4
import RouterProofs.Effect.Header.Ipv4HeaderLen

/-! # Prefix slice of an IPv4 header

`header.header4` returns the leading `ipv4_header_len p` octets of `p`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Header

theorem header4_spec (p : Slice U8) (h0 : 0 < p.length)
    (hle : (p.val[0]!.val % 16) * 4 ≤ p.length) :
    header.header4 p ⦃ s =>
      s.length = (p.val[0]!.val % 16) * 4 ∧
      s.length ≤ 60 ∧
      s.val = p.val.take s.length ⦄ := by
  unfold header.header4
  step with ipv4_header_len_spec p h0 as ⟨n, hn_eq, hn_le⟩
  step as ⟨s, hs⟩
  have hsl : s.length = n.val := by
    show s.val.length = n.val
    have hplen : p.val.length = p.length := rfl
    rw [hs]
    simp
    omega
  refine ⟨hsl.trans hn_eq, by omega, ?_⟩
  rw [hs, hsl]
  simp [List.slice]

end RouterProofs.Effect.Header
