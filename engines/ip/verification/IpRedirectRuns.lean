import IpProbeRuns
import IpReroute

/-! # A Redirect taken and refused, on runs from the start state

Spec-only. Both arms of a valid Redirect (`RedirectValid` holds) are shown
on states reached from `RfcExamples.start` by `Admitted` steps (RFC 1122
3.2.2.2, 3.3.1.2 (c)).

The host 198.51.100.2 sends a UDP datagram to 192.0.2.1 through its default
gateway 198.51.100.254 (`IpProbeRuns.step_send0`). The send builds the route
cache entry for 192.0.2.1 through that gateway (`NextHop.default`). This is
`IpProbeRuns.sent0`. Then the gateway sends a Host Redirect for 192.0.2.1
naming 198.51.100.253, a neighbor on the host's connected net:

* under `RfcExamples.config` the Redirect is valid (`sent0_valid`) and taken
  (`redirected_admitted`): the entry's gateway becomes 198.51.100.253 and
  one `routeChanged` is queued for the upper layer (`redirected_routes`,
  `redirected_received`); the whole run is `redirected_run`;
* under the same configuration with an upper queue of one row
  (`config1`, valid: `config1_valid`), the run first fills that row with the
  refusal of TTL 0 (`full`, `full_run`), so the same Redirect is still valid
  (`full_valid`) but its notice has no row: no step is admitted
  (`full_refused`, through `redirect_admitted`), and the engine must stay as
  it was. -/

namespace IpRedirectRuns

open IpSpec IpSpec.RfcExamples FictionetSpec.Ip IpProbeRuns

/-- The neighbor the Redirect names: on 198.51.100.0/24, not the old gateway. -/
def gateway2 : List UInt8 := [198, 51, 100, 253]

theorem gateway2_ne : gateway2 ≠ gateway := by decide

/-- The Redirect: from the current first hop for 192.0.2.1, a Host Redirect
(every TOS) to `gateway2`. -/
def redirectMsg : Message := .redirect false gateway dst none gateway2

/-- The route cache after the send: one entry, for 192.0.2.1 through the
default gateway. -/
theorem sent0_routes : sent0.routes = [⟨false, dst, 0, gateway⟩] := rfl

theorem sent0_valid : RedirectValid config sent0 false gateway dst none gateway2 :=
  ⟨by decide +kernel, fun _ => ⟨[198, 51, 100, 2], by decide, by decide +kernel, by decide +kernel⟩,
    rfl⟩

/-! ## Taken -/

theorem redirected_admitted :
    Admitted config sent0 redirectMsg (sent0.redirect false gateway dst none gateway2) :=
  (redirect_admitted _ _ _ _ _ _ _ _).2 (.inl ⟨sent0_valid, rfl, by decide +kernel⟩)

/-- The entry now goes through `gateway2`. -/
theorem redirected_routes :
    (sent0.redirect false gateway dst none gateway2).routes = [⟨false, dst, 0, gateway2⟩] := by
  decide +kernel

/-- One change notice is queued, the only output so far. -/
theorem redirected_received :
    (sent0.redirect false gateway dst none gateway2).received =
      [.routeChanged false dst 0 gateway2] := rfl

/-- The whole run, from the start state. -/
theorem redirected_run :
    Admission.Steps (Admitted config) start (sent0.redirect false gateway dst none gateway2) :=
  .step _ (.step _ .refl step_send0) redirected_admitted

/-! ## Refused: the notice has no row -/

/-- `RfcExamples.config` with one upper-queue row. -/
def config1 : Config := { config with receivedRows := 1 }

theorem config1_valid : config1.Valid :=
  { config_valid with rows := ⟨by decide, by decide, by decide, by decide⟩ }

theorem step_send0_1 : Admitted config1 start (.send (small 0 payload0)) sent0 := by
  refine .accept (.send4 _ _ _ _ _ ?_
    ?_ (Or.inl (by decide +kernel)) (.default gateway (by decide +kernel) rfl ?_)) ?_
  · exact send0_sendable
  · unfold Emits4 ChecksumVerifies
    decide +kernel
  · exact ⟨by simp [gateways, config1, config, gateway], Or.inl rfl⟩
  · decide +kernel

/-- After the send, TTL 0 is refused (RFC 1122 3.2.1.7) and the refusal takes
the one upper-queue row. -/
def full : Machine := sent0.emit (.refusedSetting 0)

theorem step_full : Admitted config1 sent0 (.setTtl 0) full :=
  .accept (.setTtlRefused _ 0 (by decide)) (by decide +kernel)

theorem full_run : Admission.Steps (Admitted config1) start full :=
  .step _ (.step _ .refl step_send0_1) step_full

theorem full_received : full.received.length = config1.receivedRows := rfl

theorem full_valid : RedirectValid config1 full false gateway dst none gateway2 :=
  ⟨by decide +kernel, fun _ => ⟨[198, 51, 100, 2], by decide, by decide +kernel, by decide +kernel⟩,
    rfl⟩

/-- The Redirect is valid but its notice does not fit: the spec admits no
step, so the engine must refuse it and stay as it was. -/
theorem full_refused : ¬ ∃ m', Admitted config1 full redirectMsg m' := by
  rintro ⟨m', h⟩
  rcases (redirect_admitted _ _ _ _ _ _ _ _).1 h with ⟨-, rfl, room⟩ | ⟨bad, -, -⟩
  · exact absurd room (by decide +kernel)
  · exact bad full_valid

end IpRedirectRuns

#print axioms IpRedirectRuns.redirected_admitted
#print axioms IpRedirectRuns.redirected_routes
#print axioms IpRedirectRuns.redirected_received
#print axioms IpRedirectRuns.redirected_run
#print axioms IpRedirectRuns.config1_valid
#print axioms IpRedirectRuns.full_run
#print axioms IpRedirectRuns.full_refused
