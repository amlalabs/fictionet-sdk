import FictionetNet

/-! # A reference read and written through

`net.tcp(..)` and `net.udp(..)` hold the table by `&`, `net.tcp_mut(..)` and
`net.udp_mut(..)` by `&mut`; the views `Tcp` and `Udp` reach it by `Deref` and
`DerefMut`. Aeneas has no model of core's own two impls for references.

**The two definitions here are written by hand, and assumed, not proved, to be
what Rust does.** Nothing in the translation checks them. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace NetCalls

/-- Core's `Deref` for `&T`, `fn deref(&self) -> &T { self }`
(`core/src/ops/deref.rs`): it lends the value on, whole, and cannot fail. Aeneas
translates a `&T` to the `T` it borrows, so that is the identity. -/
def sharedRef (T : Type) : core.ops.deref.Deref T T where
  deref := ok

/-- Core's `Deref` and `DerefMut` for `&mut T`, `fn deref(&self) -> &T { self }`
and `fn deref_mut(&mut self) -> &mut T { self }`: both lend the borrowed value
on, whole, and cannot fail. Aeneas translates a `&mut T` to the `T` it borrows,
and a loan of it to the value lent with a function from the value left there to
the lender's; for a loan of the whole value both are the identity. -/
def mutRef (T : Type) : core.ops.deref.DerefMut T T where
  derefInst := sharedRef T
  deref_mut x := ok (x, id)

end NetCalls
