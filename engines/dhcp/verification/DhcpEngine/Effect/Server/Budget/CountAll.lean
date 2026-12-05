import DhcpEngine.Effect.Server.Budget.CountExplicit
import DhcpEngine.Effect.Server.Budget.CountClients
import DhcpEngine.Effect.Server.Budget.CountClasses
import DhcpEngine.Effect.Server.Budget.CountSubnets
import DhcpEncodeBase

/-! # `budget::count_all`, the one place proofs read it

`count_all config code`: the rows of `code` across the four tables
(`count_explicit`, `count_clients`, `count_classes`, `count_subnets`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The rows of `code` across the four tables. -/
def countOf (c : server.config.Config) (code : U8) : Nat :=
  (c.explicit.val.filter (fun r => r.code == code)).length +
    (c.clients.val.filter (fun r => r.code == code)).length +
    (c.classes.val.filter (fun r => r.code == code)).length +
    (c.subnets.val.filter (fun r => r.code == code)).length

/-- The effect lemma of `budget::count_all`: when it answers, the rows of
`code` across the tables. -/
theorem count_all_val (c : server.config.Config) (code : U8) (x : Usize)
    (h : server.budget.count_all c code = ok x) : x.val = countOf c code := by
  unfold server.budget.count_all at h
  obtain ⟨e, he, hev⟩ := count_explicit_eq c code
  obtain ⟨cl, hcl, hclv⟩ := count_clients_eq c code
  obtain ⟨cs, hcs, hcsv⟩ := count_classes_eq c code
  obtain ⟨sn, hsn, hsnv⟩ := count_subnets_eq c code
  rw [he, bind_ok, hcl, bind_ok] at h
  obtain ⟨a, ha, h⟩ := bind_ok_iff.1 h
  rw [hcs, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  rw [hsn, bind_ok] at h
  rw [DhcpEncode.usize_add_of_ok h, DhcpEncode.usize_add_of_ok hb, DhcpEncode.usize_add_of_ok ha,
    hev, hclv, hcsv, hsnv]
  rfl

end DhcpServerBudget
