import StackProofs.Top.Glue.PollNativeIpAdmissionRecheck

/-! The addresses a host takes in under `any_ip`: none while it is off, and while it is on
each unicast address whose longest live static route, at the clock the host stores, names
an address the host holds. The native test is the function of the host's reading. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerDropTo
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace StackGlue.Poll

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type}

/-- The host takes in the IPv4 address `address` under `any_ip`. -/
def IpAdmissionView.takes4 (view : IpAdmissionView) (address : U32) : Bool :=
  view.config.any_ip && unicastSource4 address &&
    (selectRoute4 view.routes4 address view.stored).any view.holds4

/-- The host takes in the IPv6 address `address` under `any_ip`. -/
def IpAdmissionView.takes6 (view : IpAdmissionView) (address : U128) : Bool :=
  view.config.any_ip && unicastSource6 address &&
    (selectRoute6 view.routes6 address view.stored).any view.holds6

/-- The host sends from what it holds and from what it takes in. -/
theorem IpAdmissionView.sends4_eq (view : IpAdmissionView) (address : U32) :
    view.sends4 address = (view.holds4 address || view.takes4 address) := rfl

theorem IpAdmissionView.sends6_eq (view : IpAdmissionView) (address : U128) :
    view.sends6 address = (view.holds6 address || view.takes6 address) := rfl

theorem IpAdmissionView.takes4_off {view : IpAdmissionView} (off : view.config.any_ip = false)
    (address : U32) : view.takes4 address = false := by simp [takes4, off]

theorem IpAdmissionView.takes6_off {view : IpAdmissionView} (off : view.config.any_ip = false)
    (address : U128) : view.takes6 address = false := by simp [takes6, off]

/-- `v4::Host::any_ip_ours4` answers what the reading says, at either setting. -/
theorem IpAdmissionReads.takes4_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U32) :
    v4.Host.any_ip_ours4 mem host address = ok (view.takes4 address) := by
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses4
  obtain ⟨table, readTable, sameTable⟩ := reads.routes4
  have holds (address : U32) : Host.holds4 mem host address = ok (view.holds4 address) := by
    obtain ⟨answer, run, meaning⟩ :=
      ok_of_spec (holds4_spec mem host addresses readAddresses fits address)
    rw [run, meaning, IpAdmissionView.holds4, sameAddresses]
  obtain ⟨unicast, unicastRun, meaning⟩ := ok_of_spec (IpLayerRoutes.is_unicast4_spec address)
  rw [Bool.eq_iff_iff.mpr (meaning.trans (unicastSource4_iff address).symm)] at unicastRun
  unfold v4.Host.any_ip_ours4 IpAdmissionView.takes4
  rw [← reads.config]
  cases view.config.any_ip with
  | false => simp
  | true =>
    simp only [↓reduceIte, Bool.true_and, unicastRun, bind_ok]
    cases unicastSource4 address with
    | false => simp
    | true =>
      simp only [↓reduceIte, readTable, bind_ok, lookup4_eq_selectRoute4, ← sameTable, ← reads.stored]
      cases selectRoute4 view.routes4 address view.stored with
      | none => rfl
      | some gateway => simp [holds]

/-- `v6::Host::any_ip_ours6` answers what the reading says, at either setting. -/
theorem IpAdmissionReads.takes6_run {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
    {host : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6} {view : IpAdmissionView}
    (reads : IpAdmissionReads mem host view) (address : U128) :
    v6.Host.any_ip_ours6 mem host address = ok (view.takes6 address) := by
  have whole := reads.sends6_run address
  obtain ⟨addresses, readAddresses, fits, sameAddresses⟩ := reads.addresses6
  obtain ⟨answer, run, meaning⟩ :=
    ok_of_spec (holds6_spec mem host addresses readAddresses fits address)
  sorry

#print axioms IpAdmissionReads.takes4_run
#print axioms IpAdmissionReads.takes6_run

end StackGlue.Poll
