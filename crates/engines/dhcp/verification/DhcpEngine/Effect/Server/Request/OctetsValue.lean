import DhcpEngine.Lemmas.Server.Lib
import DhcpValues

/-! # `request::Octets::value`, the one place proofs read it

`value octets joined`: the octets of a joined value, read from the arena.

Form: straight-line (one outcome). `value_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpServerReq

/-- The effect lemma of `request::Octets::value`, for a span inside the
arena. -/
theorem value_eq (o : server.request.Octets) (j : Slice U8)
    (h : o.start.val + o.length.val ≤ j.val.length) :
    ∃ s, server.request.Octets.value o j = ok s ∧
      s.val = (j.val.drop o.start.val).take o.length.val := by
  unfold server.request.Octets.value
  obtain ⟨e, he, hev⟩ := DhcpServerEffect.ok_of_spec
    (Usize.add_spec (x := o.start) (y := o.length) (by have := j.property; scalar_tac))
  rw [he, bind_ok]
  have hev' : e.val = o.start.val + o.length.val := by simpa using hev
  obtain ⟨r, hr, hrv⟩ := DhcpValues.range_index j o.start e (by omega) (by omega)
  refine ⟨r, hr, ?_⟩
  rw [hrv]
  simp only [List.slice, hev']
  congr 1
  omega

end DhcpServerReq
