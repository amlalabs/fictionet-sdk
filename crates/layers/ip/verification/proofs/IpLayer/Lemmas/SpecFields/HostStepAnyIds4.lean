import IpLayer.Lemmas.SpecFields.StepAnyIds4

/-! # Facts of a step of `HostStepAnyIds4`

A step of `HostStepAnyIds4` is a step of `HostStep` from the state with no IPv4
datagram sent, the list put back after it. Every fact of `HostStep` that reads
no list of IPv4 datagrams sent holds of it: under the configuration the host
has now it is a step of `StepAnyIds4` (`HostStepAnyIds4.step`), a reconfiguring
event keeps what `HostStep.reconfig_frame` says it keeps, and the loopback
setting, IPv4 reassembly timeout, IPv4 default gateway and IPv6 addresses after
it are those `HostStep` gives. -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

variable {H : Hosts} {ch : Choices}

/-- Under the configuration the host has now, a step of an event that does not
reconfigure the host is a step of `StepAnyIds4`. -/
theorem HostStepAnyIds4.step {q q' : State} {e : Ev} (h : HostStepAnyIds4 H ch q e q')
    (he : ¬ e.Reconfig) (kept : H.Keeps e := by keeps_message) : StepAnyIds4 (H.now q) ch q e q' := by
  obtain ⟨q₁, s, rfl⟩ := h
  exact ⟨q₁.sent4, by cases q₁; exact (hostStep_iff he kept).1 s, rfl⟩

/-- A reconfiguring event keeps the reassembly table, the held key, the
records of what was sent, and the counts and clocks of the state. -/
theorem HostStepAnyIds4.reconfig_frame {q q' : State} {e : Ev} (h : HostStepAnyIds4 H ch q e q')
    (he : e.Reconfig) :
    q'.reasm = q.reasm ∧ q'.held = q.held ∧ q'.aged = q.aged ∧ q'.slots = q.slots ∧
      q'.ring = q.ring ∧ q'.pmtu6Slots = q.pmtu6Slots ∧ q'.sent4 = q.sent4 ∧
      q'.sent6 = q.sent6 ∧ q'.sent6Frag = q.sent6Frag ∧ q'.errors6 = q.errors6 ∧
      q'.acquiring4 = q.acquiring4 ∧ q'.pmtu4 = q.pmtu4 ∧
      q'.reassembly_data4 = q.reassembly_data4 := by
  obtain ⟨q₁, s, rfl⟩ := h
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := s.reconfig_frame he
  refine ⟨a1, a2, a3, a4, a5, a6, ?_, a8, a9, a10, a11, a12, a13⟩
  change q.sent4 ++ q₁.sent4 = q.sent4
  rw [a7]
  exact List.append_nil _

/-- An event that sets nothing of the host keeps the configuration it has now. -/
theorem HostStepAnyIds4.now_eq {q q' : State} {e : Ev} (h : HostStepAnyIds4 H ch q e q') (plain : ¬ e.Reconfig)
    (he : ¬ e.SetsHost) : H.now q' = H.now q := by
  obtain ⟨q₁, s, rfl⟩ := h
  obtain s | ⟨_, _, _, lost⟩ := s.step_or_loses plain
  · exact step_now (H := H) (q := { q with sent4 := [] }) (q' := q₁) s he
  · rw [lost.frame]
    rfl

/-- The loopback setting and IPv4 reassembly timeout after an event are those
`HostStep` gives. -/
theorem HostStepAnyIds4.loopback_timeout4 {q q' : State} {e : Ev} (h : HostStepAnyIds4 H ch q e q') :
    q'.loopback = e.loopbackAfter q.loopback ∧ q'.timeout4 = e.timeout4After q.timeout4 := by
  obtain ⟨q₁, s, rfl⟩ := h
  exact s.loopback_timeout4

/-- Only `setGateway4` sets the IPv4 default gateway. -/
theorem HostStepAnyIds4.gateway4 {q q' : State} {e : Ev} (h : HostStepAnyIds4 H ch q e q') :
    q'.gateway4 = e.gateway4After q.gateway4 := by
  obtain ⟨q₁, s, rfl⟩ := h
  exact s.gateway4

end FictionetSpec.Ip.Host.Whole
