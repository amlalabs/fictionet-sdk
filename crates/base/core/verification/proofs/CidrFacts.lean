module

public import FictionetCore
import all FictionetCore.Groups.addresses_Cidr_impl_address
import all FictionetCore.Groups.addresses_Cidr_impl_length

@[expose] public section

/-! # Reading an address and its prefix length -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace CidrFacts

@[simp] theorem address_eq (cidr : addresses.Cidr) : addresses.Cidr.impl.address cidr = ok cidr.address := by
  unfold addresses.Cidr.impl.address; rfl

@[simp] theorem length_eq (cidr : addresses.Cidr) : addresses.Cidr.impl.length cidr = ok cidr.length := by
  unfold addresses.Cidr.impl.length; rfl

end CidrFacts
