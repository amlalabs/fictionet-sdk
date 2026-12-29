import IpLayer.Top.Given.Split

/-! # `split` reads the addresses given, not the empty places after them -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip

set_option autoImplicit false

namespace IpGiven

private theorem filled_same {α : Type} {v w : Std.Array α 8#usize} {n : Usize} {empty : α}
    (live : v.val.take n.val = w.val.take n.val) (rest : ∀ c ∈ v.val.drop n.val, c = empty)
    (rest' : ∀ c ∈ w.val.drop n.val, c = empty) : v = w := by
  refine (Array.eq_iff _ _).mpr ?_
  rw [← List.take_append_drop n.val v.val, ← List.take_append_drop n.val w.val, live,
    List.eq_replicate_of_mem rest, List.eq_replicate_of_mem rest', List.length_drop, List.length_drop, v.property, w.property]

theorem given_addrs_split_of_list {a b : given.GivenAddrs} (same : a.list = b.list) :
    given.GivenAddrs.split a = given.GivenAddrs.split b := by
  obtain ⟨v4, n4, v6, n6, ran, live4, rest4, count4, live6, rest6, count6⟩ := given_addrs_split_spec a
  obtain ⟨w4, k4, w6, k6, ran', live4', rest4', count4', live6', rest6', count6'⟩ := given_addrs_split_spec b
  rw [same] at live4 count4 live6 count6
  obtain rfl := UScalar.eq_of_val_eq (count4.trans count4'.symm)
  obtain rfl := UScalar.eq_of_val_eq (count6.trans count6'.symm)
  rw [ran, ran', filled_same (live4.trans live4'.symm) rest4 rest4', filled_same (live6.trans live6'.symm) rest6 rest6']

#print axioms given_addrs_split_of_list

end IpGiven
