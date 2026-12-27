import FictionetInterfaceDatagrams.Groups.DfMode
import FictionetInterfaceDatagrams.Groups.IpSend

/-! # The builder of `fictionet_interface_datagrams.IpSend`

The one place proofs and checks build a `IpSend` from nothing
(the fields that matter as arguments, the rest defaulted), so a field the Rust
code adds changes this builder, not every proof. -/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace UdpBuild

/-- The low-level legacy UDP send supplies an explicit DF choice. -/
abbrev explicitDfMode (flag : Bool) : fictionet_interface_datagrams.DfMode :=
  if flag then .Do else .Dont

/-- A send to IP (no receiver limit, not initializing, by default). -/
@[simp] abbrev ipSend
    {Bd O : Type}
    (source : fictionet_core.addresses.Address)
    (destination : fictionet_core.addresses.Address)
    (protocol : U8)
    (tos : U8)
    (hop_limit : Option U8)
    (dfMode : fictionet_interface_datagrams.DfMode)
    (options : O)
    (payload : Bd)
    (receiver_limit : Option U32 := none)
    (initializing : Bool := false) :
    fictionet_interface_datagrams.IpSend Bd O :=
  { source := source,
    destination := destination,
    protocol := protocol,
    tos := tos,
    hop_limit := hop_limit,
    df_mode := dfMode,
    options := options,
    payload := payload,
    receiver_limit := receiver_limit,
    initializing := initializing }

theorem dfMode_result (flag : Bool) :
    (if flag then ok fictionet_interface_datagrams.DfMode.Do
     else ok fictionet_interface_datagrams.DfMode.Dont) =
    ok (explicitDfMode flag) := by
  cases flag <;> rfl

end UdpBuild
