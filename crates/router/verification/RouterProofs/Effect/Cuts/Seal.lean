import FictionetRouter.Groups.cuts_seal
import CodecMeaning.Checksum.Internet
import Library

/-! # Effect of `cuts::seal`

`cuts::seal` zeros the IPv4 header checksum field, computes the RFC 1071
checksum over the header, and writes it back. For any slice of at least
twelve octets it returns without error and preserves the slice length. -/

open Aeneas Aeneas.Std Result
open fictionet_router

set_option autoImplicit false

namespace RouterProofs.Cuts

theorem seal_spec (header : Slice U8) (h12 : 12 ≤ header.length) :
    cuts.seal header ⦃ out => out.length = header.length ⦄ := by
  unfold cuts.seal
  step as ⟨s, back, hs, _, hback⟩
  step as ⟨s1, hs1⟩
  step as ⟨s2, hs2⟩
  have h1len : (back s2).length = header.length := by
    rw [hback s2]
    simp [Slice.length]
  step with CodecMeaning.internet_spec (back s2) as ⟨sum, _⟩
  step as ⟨s3, back1, hs3, _, hback1⟩
  step as ⟨a1, ha1⟩
  step as ⟨s4, hs4⟩
  step as ⟨s5, hs5⟩
  rw [hback1 s5]
  simp [Slice.length, h1len]

theorem seal_ok (header : Slice U8) (h12 : 12 ≤ header.length) :
    ∃ out, cuts.seal header = ok out ∧ out.length = header.length :=
  Library.ok_of_spec (seal_spec header h12)

end RouterProofs.Cuts
