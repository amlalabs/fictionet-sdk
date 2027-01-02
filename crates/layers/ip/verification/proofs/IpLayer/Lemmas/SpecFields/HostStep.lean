import IpLayer.Lemmas.SpecFields.WholeAnyIds4
import IpLayer.Top.HostSettings

/-! # Facts of `HostStep`, the rules under the configuration the host has now

Every event but the link's parameters and address reports (`Ev.Reconfig`) is
a `Step` under the configuration of the addresses and router the host holds
(`hostStep_iff`), and keeps them (`step_six`). The two that may reconfigure the
host leave its reassembly table, held key and other records as they were
(`HostStep.reconfig_frame`), and what the host holds after any event is
determined by what it held before (`hostStep_six_det`). -/

set_option autoImplicit false

namespace FictionetSpec.Ip.Host.Whole

/-- The hosts of the one configuration `cfg`, whatever addresses and router the
host holds, starting from none (`Hosts.fixed_now`). What `whole` reads of an event (`below`,
`above`, `up`, `down`, `time`) is the same for every `Hosts`, so the lemmas
about one call's events read it through these; what reads the runs (`Allowed`,
`Recoverable`, `Finished`) reads them under the host's own `Hosts`. -/
def Hosts.fixed (cfg : HostConfig) : Hosts := ⟨fun _ _ _ _ _ => cfg, ⟨[], [], none, none⟩, none, false, 0, 1, False⟩

/-- Keep the held addresses for checking quotes. With no configured prefixes,
the fixed host reads its on-link rule straight from the configuration. -/
def Six.onlyHeld (six : Six) : Six := { six with configured := [] }

theorem Hosts.fixed_now (cfg : HostConfig) (q : State) (six : Six) :
    (Hosts.fixed cfg).now { q with six := six.onlyHeld } = cfg := by
  simp [Hosts.now, Hosts.fixed, Six.onlyHeld]

theorem hostStep_fixed {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev} {six : Six} (he : ¬ e.Reconfig) :
    HostStep (.fixed cfg) ch { q with six := six.onlyHeld } e { q' with six := six.onlyHeld } ↔
      Step cfg ch { q with six := six.onlyHeld } e { q' with six := six.onlyHeld } := by
  rw [hostStep_iff he, Hosts.fixed_now]

/-- A reconfiguring event keeps the reassembly table, the held key, the
records of what was sent, and the counts and clocks of the state. -/
theorem HostStep.reconfig_frame {H : Hosts} {ch : Choices} {q q' : State} {e : Ev}
    (step : HostStep H ch q e q') (he : e.Reconfig) :
    q'.reasm = q.reasm ∧ q'.held = q.held ∧ q'.aged = q.aged ∧ q'.slots = q.slots ∧
      q'.ring = q.ring ∧ q'.pmtu6Slots = q.pmtu6Slots ∧ q'.sent4 = q.sent4 ∧
      q'.sent6 = q.sent6 ∧ q'.sent6Frag = q.sent6Frag ∧ q'.errors6 = q.errors6 ∧
      q'.acquiring4 = q.acquiring4 ∧ q'.pmtu4 = q.pmtu4 ∧
      q'.reassembly_data4 = q.reassembly_data4 := by
  cases e with
  | linkMtu l =>
    rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := reconfigured_eq h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | linkAddress r =>
    rcases step with ⟨_, rfl⟩ | ⟨_, h⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · obtain ⟨_, rfl⟩ := reconfigured_eq h
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | setGateway4 g learned =>
    obtain ⟨_, _, -, -, rfl⟩ := step
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | _ => exact absurd he id

/-- What the host holds after an event is determined by what it held before. -/
theorem hostStep_six_det {H : Hosts} {ch : Choices} {q1 q2 q1' q2' : State} {e : Ev}
    (h1 : HostStep H ch q1 e q1') (h2 : HostStep H ch q2 e q2') (same : q1.six = q2.six) :
    q1'.six = q2'.six := by
  by_cases he : e.Reconfig
  · cases e with
    | linkMtu l =>
      rcases h1 with ⟨r1, rfl⟩ | ⟨r1, h1⟩ <;> rcases h2 with ⟨r2, rfl⟩ | ⟨r2, h2⟩
      · exact same
      · exact absurd (same ▸ r1) r2
      · exact absurd (same ▸ r2) r1
      · obtain ⟨_, rfl⟩ := reconfigured_eq h1
        obtain ⟨_, rfl⟩ := reconfigured_eq h2
        simp only [same]
    | linkAddress r =>
      rcases h1 with ⟨r1, rfl⟩ | ⟨r1, h1⟩ <;> rcases h2 with ⟨r2, rfl⟩ | ⟨r2, h2⟩
      · exact same
      · exact absurd (same ▸ r1) r2
      · exact absurd (same ▸ r2) r1
      · obtain ⟨_, rfl⟩ := reconfigured_eq h1
        obtain ⟨_, rfl⟩ := reconfigured_eq h2
        simp only [same]
    | setGateway4 g learned =>
      obtain ⟨_, _, -, -, rfl⟩ := h1
      obtain ⟨_, _, -, -, rfl⟩ := h2
      exact same
    | _ => exact absurd he id
  · have keeps {q q' : State} (step : HostStep H ch q e q') : q'.six = q.six := by
      obtain s | ⟨_, _, _, lost⟩ := step.step_or_loses he
      · exact step_six s
      · rw [lost.frame]
    rw [keeps h1, keeps h2, same]

/-- The reconfiguring events have no time. -/
theorem time_reconfig {H : Hosts} {ch : Choices} {e : Ev} (he : e.Reconfig) :
    (wholeAnyIds4 H ch).time e = none := by
  cases e <;> first | rfl | exact absurd he id

/-! What `whole` reads of an event is the same under every `Hosts`: a fact
about one reads under any other. -/

theorem io_below {H H' : Hosts} {ch : Choices} {e : Ev} {x : List Below}
    (h : (wholeAnyIds4 H ch).below e = x) : (wholeAnyIds4 H' ch).below e = x := h
theorem io_above {H H' : Hosts} {ch : Choices} {e : Ev} {x : List FromTransport}
    (h : (wholeAnyIds4 H ch).above e = x) : (wholeAnyIds4 H' ch).above e = x := h
theorem io_up {H H' : Hosts} {ch : Choices} {e : Ev} {x : List Up}
    (h : (wholeAnyIds4 H ch).up e = x) : (wholeAnyIds4 H' ch).up e = x := h
theorem io_down {H H' : Hosts} {ch : Choices} {e : Ev} {x : List Down}
    (h : (wholeAnyIds4 H ch).down e = x) : (wholeAnyIds4 H' ch).down e = x := h
theorem io_time {H H' : Hosts} {ch : Choices} {e : Ev} {x : Option Nat}
    (h : (wholeAnyIds4 H ch).time e = x) : (wholeAnyIds4 H' ch).time e = x := h
theorem io_at {H H' : Hosts} {ch : Choices} {t : Nat} {es : List Ev}
    (h : (wholeAnyIds4 H ch).At t es) : (wholeAnyIds4 H' ch).At t es := h
theorem io_latest (H H' : Hosts) (ch : Choices) (l : List Ev) :
    (wholeAnyIds4 H ch).latest l = (wholeAnyIds4 H' ch).latest l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [Machines.Rfc.latest, ih]; rfl
theorem io_clock (H H' : Hosts) (ch : Choices) (l : List Ev) (now : Aeneas.Std.U64) :
    (wholeAnyIds4 H ch).clock l now = (wholeAnyIds4 H' ch).clock l now := by
  simp only [Machines.Rfc.clock, io_latest H H' ch l]

theorem below_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (wholeAnyIds4 H ch).below = (wholeAnyIds4 (.fixed cfg) ch).below := rfl
theorem above_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (wholeAnyIds4 H ch).above = (wholeAnyIds4 (.fixed cfg) ch).above := rfl
theorem up_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (wholeAnyIds4 H ch).up = (wholeAnyIds4 (.fixed cfg) ch).up := rfl
theorem down_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (wholeAnyIds4 H ch).down = (wholeAnyIds4 (.fixed cfg) ch).down := rfl
theorem time_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (wholeAnyIds4 H ch).time = (wholeAnyIds4 (.fixed cfg) ch).time := rfl

/-- An event that takes nothing from below or above does not reconfigure the host. -/
theorem not_reconfig_of_below_nil {H : Hosts} {ch : Choices} {e : Ev}
    (h : (wholeAnyIds4 H ch).below e = []) (ha : (wholeAnyIds4 H ch).above e = []) : ¬ e.Reconfig := by
  cases e with
  | linkMtu l => exact fun _ => List.cons_ne_nil _ _ h
  | linkAddress r => exact fun _ => List.cons_ne_nil _ _ h
  | setGateway4 g learned => exact fun _ => List.cons_ne_nil _ _ ha
  | _ => exact id

/-- An event that takes an input from below does not reconfigure the host. -/
theorem not_reconfig_of_below_input {H : Hosts} {ch : Choices} {e : Ev}
    {x : StackBoundary.IpInput (List UInt8)} (h : (wholeAnyIds4 H ch).below e = [.input x]) : ¬ e.Reconfig := by
  cases e with
  | linkMtu l => exact fun _ => by cases h
  | linkAddress r => exact fun _ => by cases h
  | setGateway4 g learned => exact fun _ => by cases h
  | _ => exact id

/-- An event that takes a SEND refusal from below does not reconfigure the host. -/
theorem not_reconfig_of_below_unsent {H : Hosts} {ch : Choices} {e : Ev}
    {w : StackBoundary.SendRefusal} (h : (wholeAnyIds4 H ch).below e = [.unsent w]) : ¬ e.Reconfig := by
  cases e with
  | linkMtu l => exact fun _ => by cases h
  | linkAddress r => exact fun _ => by cases h
  | setGateway4 g learned => exact fun _ => by cases h
  | _ => exact id

/-- Close `¬ e.Reconfig` for an event that is not the link's parameters or an
address report. -/
macro "not_reconfig" : tactic =>
  `(tactic| first
    | exact id
    | (intro hr; cases hr)
    | exact FictionetSpec.Ip.Host.Whole.not_reconfig_of_below_nil (by assumption) (by assumption)
    | exact FictionetSpec.Ip.Host.Whole.not_reconfig_of_below_input (by assumption)
    | exact FictionetSpec.Ip.Host.Whole.not_reconfig_of_below_unsent (by assumption)
    | (intro hr; simp_all [FictionetSpec.Ip.Host.Whole.Ev.Reconfig]))

end FictionetSpec.Ip.Host.Whole
