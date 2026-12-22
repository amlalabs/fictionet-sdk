import FictionetProtoDhcp.Groups.dhcp_Overload
import FictionetProtoDhcp.Groups.dhcp_Overload_file
import FictionetProtoDhcp.Groups.dhcp_Overload_sname

/-! # `dhcp::Overload::file` and `sname`, the one place proofs read them

Form: one equation lemma (`overload_file_eq`, `overload_sname_eq`), since the call always answers.

Whether an 'option overload' value (RFC 2132 §9.3) puts options in the
'file' field (`usesFile`) and in the 'sname' field (`usesSname`). The only
proofs that unfold the two methods. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- Overload values 1 and 3 carry options in 'file'. -/
def usesFile : dhcp.Overload → Bool
  | .File => true
  | .Both => true
  | _ => false

/-- Overload values 2 and 3 carry options in 'sname'. -/
def usesSname : dhcp.Overload → Bool
  | .Sname => true
  | .Both => true
  | _ => false

theorem overload_file_eq (o : dhcp.Overload) : dhcp.Overload.file o = ok (usesFile o) := by
  unfold dhcp.Overload.file
  cases o <;> rfl

theorem overload_sname_eq (o : dhcp.Overload) : dhcp.Overload.sname o = ok (usesSname o) := by
  unfold dhcp.Overload.sname
  cases o <;> rfl

end DhcpEffect
