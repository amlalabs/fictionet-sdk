import DhcpEngine.Lemmas.Server.Lib

/-! # `table::probation_over`, the one place proofs read it

`probation_over d now probation`: with a probation set, declined row `d`
was marked no later than `now` and at least the probation before it.

Form: straight-line (one outcome, `declinedOver`). `probation_over_ok` reads
a run and `probation_over_total` gives one. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerDrop

/-- Whether declined row `d`'s probation is over at `now` (seconds). -/
def declinedOver (now : U64) (probation : Option U64) (d : server.Declined) : Bool :=
  match probation with
  | none => false
  | some p => decide (d.at_s.val ≤ now.val ∧ p.val ≤ now.val - d.at_s.val)

/-- The effect lemma of `table::probation_over`: what it answers. -/
theorem probation_over_ok (d : server.Declined) (now : U64) (probation : Option U64) (b : Bool)
    (h : server.table.probation_over d now probation = ok b) :
    b = declinedOver now probation d := by
  unfold server.table.probation_over at h
  cases probation with
  | none => exact (ok_inj h).symm
  | some p =>
    obtain ⟨z, hz, hb⟩ := bind_ok_iff.1 h
    have he := UScalar.sub_equiv now d.at_s
    rw [hz] at he
    simp only [Result.match.ok] at he
    obtain ⟨hle, hzv, -⟩ := he
    have hb' := ok_inj hb
    subst hb'
    have hzn : z.val = now.val - d.at_s.val := by omega
    simp [declinedOver, UScalar.le_equiv, hzn, hle]

/-- `probation_over` answers on a row not marked after `now`. -/
theorem probation_over_total (d : server.Declined) (now : U64) (probation : Option U64)
    (h : d.at_s.val ≤ now.val) :
    ∃ b, server.table.probation_over d now probation = ok b := by
  unfold server.table.probation_over
  cases probation with
  | none => exact ⟨_, rfl⟩
  | some p =>
    obtain ⟨z, hz, -⟩ := ok_of_spec (U64.sub_spec (x := now) (y := d.at_s) (by scalar_tac))
    simp only [hz, bind_ok]
    exact ⟨_, rfl⟩

end DhcpServerDrop
