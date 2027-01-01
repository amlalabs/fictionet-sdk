import IpLayer.Effect.Host.HeaderInside
import IpLayer.Top.Admission.TakesLocal
import IpLayer.Top.HeaderReadback
import IpLayer.Top.HeaderReplay6

/-! # A packet that IP puts off, when it is for the host itself

It waits for its source, as one for the link does (`header_inside_later`). Which addresses are the host's own stays while the
reading of its routing does (`takes_local_kept`). -/

open Aeneas Aeneas.Std Result fictionet_layer_ip IpEffect

set_option autoImplicit false

namespace IpLayerTop

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- A request that waits for a link would wait inside the host too. -/
theorem header_inside_later {s : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {request : fictionet_interface_datagrams.IpSend U32 fictionet_interface_datagrams.Leading} (waits : Host.header_for mem s.host request = ok .Later) {answer}
    (run : Ip.header_inside mem s request = ok answer) : answer = .Later := by
  obtain ⟨_, _, run⟩ := (header_inside_effect ..).mp run
  obtain ⟨_, dest, route⟩ := header_later waits
  refine Library.ok_inj (((header_local_effect ..).mpr run).symm.trans
    ((header_local_effect ..).mpr (.v6Refused dest (.refused ((check_send6_effect ..).mpr ?_)))))
  cases route with
  | checked source plain scope top away first allowed pick =>
    cases pick with
    | lookup named _ lookup =>
      cases lookup with
      | later held ours test =>
        exact .checked source plain scope top away first allowed (.sender named nofun (.later held ours test))

/-- The host answers the same of an address while its routing reading is kept. -/
theorem takes_local_kept {before after : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {v w : IpHostView} {tick : U64}
    (oldAdmission : IpAdmissionReads mem before.host v.toIpAdmissionView)
    (newAdmission : IpAdmissionReads mem after.host w.toIpAdmissionView)
    (old : IpReads mem before v) (new : IpReads mem after w)
    (beforeAt : RoutesAt mem before tick) (afterAt : RoutesAt mem after tick) (routed : v.Routed w)
    (address : fictionet_core.addresses.Address) :
    Host.takes_local mem after.host address = Host.takes_local mem before.host address := by
  have same : w.toIpAdmissionView = _ := routed
  rw [newAdmission.takes_local_run, oldAdmission.takes_local_run]
  unfold IpAdmissionView.takesLocal
  cases address with
  | V4 octets =>
    have takes : w.takes4 (core.num.U32.from_be_bytes octets) = v.takes4 (core.num.U32.from_be_bytes octets) := by
      rw [taken4_at afterAt new, taken4_at beforeAt old, same]; rfl
    simp only [takes]
    rw [same]; rfl
  | V6 octets =>
    simp only [takes6_kept routed beforeAt afterAt old new]
    rw [same]; rfl

#print axioms header_inside_later
#print axioms takes_local_kept

end IpLayerTop
