import IpLayer.Top.Admission.Arrive4
import IpLayer.Top.Error4.TimeExceeded
import IpLayer.Top.Form.EndOwes4
import IpLayer.Top.Runs.TakenState

/-! # The IPv4 address a host takes in for a datagram

`arrivesFor4` names at most the destination of the datagram, and only a unicast address that the host does not hold. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip IpLayerWire IpLayerHost IpLayerV4 IpLayerSend
open FictionetSpec.Ip FictionetSpec.Ip.Host

set_option autoImplicit false

namespace IpLayerTop

variable {view : IpAdmissionView} {source destination d : U32}

/-- Only an IPv4 address is taken in for an IPv4 datagram: its destination, not held, with its source none of the
host's own unless the host talks to itself. -/
theorem IpAdmissionView.arrivesFor4_named (view : IpAdmissionView) (source destination : U32) :
    (view.arrivesFor4 source destination).v6 = none ∧
    ((view.arrivesFor4 source destination).v4 = none → view.arrivesFor4 source destination = {}) ∧
    ∀ d, (view.arrivesFor4 source destination).v4 = some d → d = destination ∧
      view.takes4 d = true ∧ view.holds4 d = false ∧
      (view.config.loopback = true ∨ view.holds4 source = false) := by
  unfold IpAdmissionView.arrivesFor4 IpAdmissionView.takenFrom4
  split
  · rename_i open_
    split
    · rename_i both
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at open_ both
      refine ⟨rfl, (fun no => by cases no), fun d named => ?_⟩
      cases named
      exact ⟨rfl, both.1, both.2, open_.2⟩
    · exact ⟨rfl, fun _ => rfl, fun _ no => by cases no⟩
  · exact ⟨rfl, fun _ => rfl, fun _ no => by cases no⟩

/-- The address taken in is a unicast one, and no broadcast address of the host's networks. -/
theorem IpAdmissionView.arrivesFor4_unicast (named : (view.arrivesFor4 source destination).v4 = some d) :
    d = destination ∧ unicastSource4 d = true ∧ bcast4 view.addresses4 d = false := by
  obtain ⟨is, takes, _, _⟩ := (view.arrivesFor4_named source destination).2.2 d named
  unfold IpAdmissionView.takes4 at takes
  simp only [Bool.and_eq_true] at takes
  refine ⟨is, takes.1.2, ?_⟩
  unfold IpAdmissionView.arrivesFor4 at named
  split at named
  · rename_i open_
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at open_
    rw [is]; exact open_.1
  · cases named

/-- It is one host's address. -/
theorem IpAdmissionView.arrivesFor4_single (named : (view.arrivesFor4 source destination).v4 = some d) :
    SingleHost4 view.addresses4 d := by
  obtain ⟨_, unicast, quiet⟩ := arrivesFor4_unicast named
  simp only [unicastSource4, Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq] at unicast
  obtain ⟨⟨notZero, notLoop⟩, low⟩ := unicast
  refine ⟨?_, low, notZero, notLoop⟩
  unfold bcast4 at quiet
  rw [Bool.or_eq_false_iff, List.any_eq_false] at quiet
  rintro (top | zero | ⟨cidr, inside, short, same⟩)
  · omega
  · exact notZero (by rw [zero]; rfl)
  · exact quiet.2 cidr inside (decide_eq_true ⟨short, same⟩)

/-- What counts as the host's own when it takes the destination in: that address, and those it holds. -/
theorem IpAdmissionView.taking_local4 (view : IpAdmissionView) (e6 : List Cidr6) (g4 : List U32) (g6 : List U128)
    (source destination a : U32) :
    (hostConfigTaking (hostOf view.config view.addresses4 e6 g4 g6) (view.arrivesFor4 source destination)).local4
        (natBytes 4 a.val) = true ↔
      view.holds4 a = true ∨ (view.arrivesFor4 source destination).v4 = some a := by
  change ((hostOf view.config view.addresses4 e6 g4 g6).local4 (natBytes 4 a.val) ||
    (view.arrivesFor4 source destination).names4 (natBytes 4 a.val)) = true ↔ _
  rw [Bool.or_eq_true, local4_hostOf_iff]
  refine or_congr ?_ ?_
  · simp only [IpAdmissionView.holds4, IsLocal4, List.any_eq_true, decide_eq_true_eq]
    exact ⟨fun ⟨e, m, h⟩ => ⟨e, m, UScalar.eq_of_val_eq h⟩, fun ⟨e, m, h⟩ => ⟨e, m, by rw [h]⟩⟩
  · unfold TakenAddress.names4
    cases (view.arrivesFor4 source destination).v4 with
    | none => simp
    | some d =>
      simp only [Option.any_some, beq_iff_eq, Option.some.injEq]
      exact ⟨fun h => UScalar.eq_of_val_eq (natBytes4_inj _ _ (u32_lt _) (u32_lt _) h.symm), fun h => by rw [h]⟩

/-- The state of the rules takes in at the host's clock what the host does. -/
theorem IpEvolvedState.takenFor4_view {st : IpEvolvedState} (anyIp : view.config.any_ip = st.anyIp)
    (addresses : view.addresses4 = st.addrs4) (routes : view.routes4 = st.routes4)
    (loopback : view.config.loopback = st.q.loopback) (p : List UInt8) :
    st.takenFor4 view.stored p = view.arrivesFor4 (wireSource4 p) (wireDestination4 p) := by
  have holds (a : U32) : view.holds4 a = st.holds4 a := by
    unfold IpAdmissionView.holds4 IpEvolvedState.holds4; rw [addresses]
  unfold IpAdmissionView.arrivesFor4 IpAdmissionView.takenFrom4 IpEvolvedState.takenFor4
  rw [loopback, holds, holds, IpEvolvedState.takes4_view anyIp addresses routes, addresses]

end IpLayerTop
