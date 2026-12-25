import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckEntry
import StackProofs.Top.Glue.PollUdpExplicitSourceRecheckRow

/-! # The next native source check or pull after a send from a named source

The native code reads the entry again at these places:
- `Udp::check_sources`, which `sync_sockets_slow` calls when the host's
  addresses or sizes changed, checks every entry of every row;
- `Udp::pull`, in every poll, selects one row. A head it may send as it stands
  stays, unchecked when its source is the interface's own address. Otherwise
  `Udp::unsendable` looks the source up: a head the host holds stays and its
  whole row is checked again; any other is dropped and refused, and the entries
  behind it are checked again.
So a poll with no address change moves an unchecked entry only when a pull
reaches its row. `udp_explicit_unchecked_recheck_of_run` reads back each case. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec

set_option autoImplicit false

namespace StackGlue.Poll

section ExplicitUdpRecheck

variable {UM U P Rows Addr : Type}
local notation "UdpState" => Udp UM U P Rows Addr

/-- A native step that reads queued sources. -/
inductive UdpSourceStep where
  | check
  | pull (now : U64) (answer : fictionet_core.layer.Pulled Ab)

/-- The native run of `step` from `s` to `s'`, at the host addresses of `c`. -/
inductive UdpSourceStep.Runs (mem : memory.Memory UM U P Rows Addr) (c : Cfg) (s : UdpState) :
    UdpSourceStep → UdpState → Prop
  | check {s' : UdpState} (source4 : UdpEffect.source4Of s.source4 c.addrs = c.s4)
      (run : Udp.check_sources mem s = ok s') : Runs mem c s .check s'
  | pull {s' : UdpState} {now : U64} {answer : fictionet_core.layer.Pulled Ab}
      (source4 : s.source4 = c.s4) (idle : s.send_error = none)
      (run : udpPull mem s now = ok (answer, s')) : Runs mem c s (.pull now answer) s'

/-- The pull answers that it dropped `m` from row `slot`: the row, why, and
where `m` was to go. -/
def UdpSourceStep.Refused (step : UdpSourceStep) (slot : Usize) (m : Meta)
    (why : fictionet_interface_datagrams_with_ports.SendRefusal) : Prop :=
  ∃ now, step = .pull now (.Up (.Unsent slot why m.remote))

/-- Why the native pull refuses `occ`'s entry `m`, queued with check `sc`. -/
inductive ExplicitUdpRefusal (c : Cfg) (occ : ExplicitUdpOccurrence) (sc : SourceCheck) (m : Meta) :
    fictionet_interface_datagrams_with_ports.SendRefusal → Prop
  /-- It is larger than IP now sends. -/
  | unfit (size : fits_family m.remote m.len c.z4 c.z6 = ok false) :
      ExplicitUdpRefusal c occ sc m .DoesNotFit
  /-- No check ever held the fitting datagram's named source, and the host
  does not hold it at the time of the native pull. -/
  | neverHeld (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (absent : toAddress occ.source ∉ hostAddressesOf c) (tag : sc = .Unchecked) :
      ExplicitUdpRefusal c occ sc m .SourceNotLocal
  /-- A check held its source, and the host lost it since. -/
  | withdrawn (size : fits_family m.remote m.len c.z4 c.z6 = ok true)
      (absent : toAddress occ.source ∉ hostAddressesOf c) (tag : sc = .Withdrawn) :
      ExplicitUdpRefusal c occ sc m .SourceNotLocal

/-- What the model allows where the native pull refuses the entry. A datagram
too large may be refused with `doesNotFit`, and a source the host does not have
with `sourceNotLocal`, whether or not a prior native source check held it. -/
theorem explicitUdpRefusal_model {c : Cfg} {occ : ExplicitUdpOccurrence} {sc : SourceCheck}
    {pay : List U8} {m : Meta} {why : fictionet_interface_datagrams_with_ports.SendRefusal}
    {ps : Udp.Host.PendingSend} (ports boots : List Udp.Host.ReceivePort)
    (entry : ExplicitUdpEntry occ sc pay m) (req : ExplicitUdpRequest occ ps)
    (reason : ExplicitUdpRefusal c occ sc m why) :
    let f := sendFactsOf c ports boots ps.request
    (fits_family m.remote m.len c.z4 c.z6 = ok false ∧ why = .DoesNotFit ∧
      RetainedSendAllowed f ps.taken (.refused .doesNotFit)) ∨
    (sc = .Withdrawn ∧ why = .SourceNotLocal ∧
      RetainedSendAllowed f ps.taken (.refused .sourceNotLocal)) ∨
    (sc = .Unchecked ∧ why = .SourceNotLocal ∧
      RetainedSendAllowed f ps.taken (.refused .sourceNotLocal) ∧
      ¬ RetainedSendAllowed f ps.taken (.refused .doesNotFit)) := by
  intro f
  have hFits := entry.fits_iff (c := c) ports boots req
  have hTaken : ps.taken.source = some (toAddress occ.source) := req.reported
  have hSame := (retainedSendAllowed_agrees_with_existing_on_compatible (fNow := f) hTaken)
  have hLost (hAbsent : toAddress occ.source ∉ hostAddressesOf c) :
      RetainedSendAllowed f ps.taken (.refused .sourceNotLocal) :=
    (hSame.2.1 req.source _).mpr
      (current_rfc_ordinaryLost_explicit_sourceNotLocal (fNow := f) req.source occ.nonzero hAbsent).1
  cases reason with
  | unfit size =>
    refine Or.inl ⟨size, rfl, hSame.1.mpr (current_rfc_replay_unfit_doesNotFit (fNow := f) ?_).1⟩
    intro h
    rw [hFits.mpr h] at size; cases Library.ok_inj size
  | neverHeld size absent tag =>
    exact Or.inr (Or.inr ⟨tag, rfl, hLost absent,
      retainedSendAllowed_forbids_doesNotFit_when_fits (hFits.mp size)⟩)
  | withdrawn size absent tag => exact Or.inr (Or.inl ⟨tag, rfl, hLost absent⟩)

end ExplicitUdpRecheck

#print axioms explicitUdpRefusal_model

end StackGlue.Poll
