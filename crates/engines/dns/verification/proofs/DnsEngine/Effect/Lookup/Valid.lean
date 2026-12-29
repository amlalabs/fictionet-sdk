import FictionetEngineDns
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Lookup.ServersValid

/-! # `lookup::valid`, the one place proofs read it

`Lookup.Valid` but for the handle: a valid name (`Name::valid`), not a
transfer QTYPE (251, 252), a nonempty server list, and its servers valid and
distinct (`lookup::servers_valid`).

`valid_eq` states what it does; this file is the only one that unfolds
`lookup.valid`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Lookup

open DnsEffect.Table

variable {S : Usize}

/-- A transfer QTYPE (AXFR, IXFR). -/
def transferType (r : Lookup S) : Bool :=
  decide (r.question.qtype = 251#u16) || decide (r.question.qtype = 252#u16)

/-- The effect of `lookup::valid`, for a name check that answers `nameOk`. -/
theorem valid_eq (r : Lookup S) (nameOk : Bool)
    (hname : names.Name.valid r.question.name = ok nameOk) :
    lookup.valid r = ok (nameOk && !transferType r && decide ((serverCount r).val ≠ 0) &&
      serversOk r.servers (serverCount r)) := by
  unfold lookup.valid transferType
  rw [hname, bind_ok]
  cases nameOk
  · rfl
  · simp only [↓reduceIte, Bool.true_and]
    by_cases ht : (decide (r.question.qtype = 251#u16) || decide (r.question.qtype = 252#u16)) = true
    · simp only [ht, ↓reduceIte, Bool.not_true, Bool.false_and]
    · simp only [ht, Bool.false_eq_true, ↓reduceIte, server_count_eq, bind_ok]
      by_cases hz : serverCount r = 0#usize
      · have hzv : (serverCount r).val = 0 := by rw [hz]; rfl
        simp [hz]
      · have hzv : (serverCount r).val ≠ 0 := fun h => hz (UScalar.eq_of_val_eq (by rw [h]; rfl))
        simp [hz, hzv, servers_valid_eq]

end DnsEffect.Lookup
