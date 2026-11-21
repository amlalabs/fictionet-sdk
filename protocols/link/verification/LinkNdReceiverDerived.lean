import LinkNdDerived

open Aeneas Aeneas.Std Result
open fictionet_proto_link

namespace LinkNdDerived

theorem role_clone (x : ndp.Role) :
    ndp.Role.Insts.CoreCloneClone.clone x = ok x := by cases x <;> rfl

theorem role_eq (a b : ndp.Role) :
    Decides (ndp.Role.Insts.CoreCmpPartialEqRole.eq a b) (a = b) := by
  cases a <;> cases b <;>
    simp [Decides, ndp.Role.Insts.CoreCmpPartialEqRole.eq, ndp.Role.read_discriminant]

#print axioms role_clone
#print axioms role_eq

end LinkNdDerived
