import DhcpEngine.Effect.Server.Budget.CountExplicit
import DhcpEngine.Effect.Server.Budget.CountClients
import DhcpEngine.Effect.Server.Budget.CountClasses
import DhcpEngine.Effect.Server.Budget.CountSubnets
import DhcpEncodeBase

/-! # `budget::count_all`, the one place proofs read it

`count_all config pool code`: the rows of `code` for `pool` across the four tables
(`count_explicit`, `count_clients`, `count_classes`, `count_subnets`).

Form: straight-line (one outcome). `count_all_eq` is its equation lemma
(`countOf`); `count_all_val` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The rows of `code` for `pool` across the four tables. -/
def countOf (c : server.config.Config) (pool : Usize) (code : U8) : Nat :=
  (c.explicit.val.filter (fun r => r.code == code)).length +
    (c.clients.val.filter (fun r => r.pool == pool && r.code == code)).length +
    (c.classes.val.filter (fun r => r.code == code)).length +
    (c.subnets.val.filter (fun r => r.pool == pool && r.code == code)).length

/-- The effect lemma of `budget::count_all`: when it answers, the rows of
`code` across the tables. -/
theorem count_all_val (c : server.config.Config) (pool : Usize) (code : U8) (x : Usize)
    (h : server.budget.count_all c pool code = ok x) : x.val = countOf c pool code := by
  unfold server.budget.count_all at h
  obtain ⟨e, he, hev⟩ := count_explicit_eq c code
  obtain ⟨cl, hcl, hclv⟩ := count_clients_eq c pool code
  obtain ⟨cs, hcs, hcsv⟩ := count_classes_eq c code
  obtain ⟨sn, hsn, hsnv⟩ := count_subnets_eq c pool code
  rw [he, bind_ok, hcl, bind_ok] at h
  obtain ⟨a, ha, h⟩ := bind_ok_iff.1 h
  rw [hcs, bind_ok] at h
  obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
  rw [hsn, bind_ok] at h
  rw [DhcpEncode.usize_add_of_ok h, DhcpEncode.usize_add_of_ok hb, DhcpEncode.usize_add_of_ok ha,
    hev, hclv, hcsv, hsnv]
  rfl

/-- `budget::count_all` answers when the count fits a `usize`. -/
theorem count_all_eq (c : server.config.Config) (pool : Usize) (code : U8)
    (hle : countOf c pool code ≤ Usize.max) :
    ∃ x, server.budget.count_all c pool code = ok x ∧ x.val = countOf c pool code := by
  unfold server.budget.count_all
  obtain ⟨e, he, hev⟩ := count_explicit_eq c code
  obtain ⟨cl, hcl, hclv⟩ := count_clients_eq c pool code
  obtain ⟨cs, hcs, hcsv⟩ := count_classes_eq c code
  obtain ⟨sn, hsn, hsnv⟩ := count_subnets_eq c pool code
  unfold countOf at hle
  rw [he, bind_ok, hcl, bind_ok]
  obtain ⟨a, ha, hav⟩ := ok_of_spec (Usize.add_spec (x := e) (y := cl) (by omega))
  rw [ha, bind_ok, hcs, bind_ok]
  obtain ⟨b, hb, hbv⟩ := ok_of_spec (Usize.add_spec (x := a) (y := cs) (by omega))
  rw [hb, bind_ok, hsn, bind_ok]
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.add_spec (x := b) (y := sn) (by omega))
  refine ⟨d, hd, ?_⟩
  rw [hdv, hbv, hav, hev, hclv, hcsv, hsnv]
  rfl

end DhcpServerBudget
