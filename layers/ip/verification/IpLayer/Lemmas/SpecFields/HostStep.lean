import RfcFormIpHost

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
host holds, starting from none. What `whole` reads of an event (`below`,
`above`, `up`, `down`, `time`) is the same for every `Hosts`, so the lemmas
about one call's events read it through these; what reads the runs (`Allowed`,
`Recoverable`, `Finished`) reads them under the host's own `Hosts`. -/
def Hosts.fixed (cfg : HostConfig) : Hosts := ⟨fun _ _ => cfg, ⟨[], [], none, none⟩⟩

/-- The link's parameters and address reports: the events that may change the
host's IPv6 addresses or default router. -/
def Ev.Reconfig : Ev → Prop
  | .linkMtu _ | .linkAddress _ => True
  | _ => False

/-- Any other event is a `Step` under the configuration the host has now. -/
theorem hostStep_iff {H : Hosts} {ch : Choices} {q q' : State} {e : Ev} (he : ¬ e.Reconfig) :
    HostStep H ch q e q' ↔ Step (H.now q.six) ch q e q' := by
  cases e <;> first | exact absurd trivial he | exact Iff.rfl

/-- A `Step` keeps the IPv6 addresses and router the host holds. -/
theorem step_six {cfg : HostConfig} {ch : Choices} {q q' : State} {e : Ev}
    (step : Step cfg ch q e q') : q'.six = q.six := by
  cases e
  all_goals
    simp only [Step, State.owe, Aged] at step
    repeat' (first | subst q' | (obtain ⟨_, step⟩ := step) | split at step |
      (rcases step with step | step))
    all_goals first | rfl | (rename_i branch; rw [branch.2])

/-- The state after `Reconfigured`. -/
theorem reconfigured_eq {H : Hosts} {q q' : State} {v : Six} (h : Reconfigured H q v q') :
    ∃ owed', q' =
      { q with
        six := { v with held := v.assigned }
        paths := { q.paths with routes := q.paths.routes.filter (fun e => !e.key.ipv6) }
        owed := owed' } := by
  obtain ⟨owed', -, rfl⟩ := h
  exact ⟨owed', rfl⟩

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
    | _ => exact absurd he id
  · rw [step_six ((hostStep_iff he).1 h1), step_six ((hostStep_iff he).1 h2), same]

/-- The reconfiguring events have no time. -/
theorem time_reconfig {H : Hosts} {ch : Choices} {e : Ev} (he : e.Reconfig) :
    (whole H ch).time e = none := by
  cases e <;> first | rfl | exact absurd he id

/-! What `whole` reads of an event is the same under every `Hosts`: a fact
about one reads under any other. -/

theorem io_below {H H' : Hosts} {ch : Choices} {e : Ev} {x : List Below}
    (h : (whole H ch).below e = x) : (whole H' ch).below e = x := h
theorem io_above {H H' : Hosts} {ch : Choices} {e : Ev} {x : List FromTransport}
    (h : (whole H ch).above e = x) : (whole H' ch).above e = x := h
theorem io_up {H H' : Hosts} {ch : Choices} {e : Ev} {x : List Up}
    (h : (whole H ch).up e = x) : (whole H' ch).up e = x := h
theorem io_down {H H' : Hosts} {ch : Choices} {e : Ev} {x : List Down}
    (h : (whole H ch).down e = x) : (whole H' ch).down e = x := h
theorem io_time {H H' : Hosts} {ch : Choices} {e : Ev} {x : Option Nat}
    (h : (whole H ch).time e = x) : (whole H' ch).time e = x := h
theorem io_at {H H' : Hosts} {ch : Choices} {t : Nat} {es : List Ev}
    (h : (whole H ch).At t es) : (whole H' ch).At t es := h
theorem io_latest (H H' : Hosts) (ch : Choices) (l : List Ev) :
    (whole H ch).latest l = (whole H' ch).latest l := by
  induction l with
  | nil => rfl
  | cons e l ih => simp only [Machines.Rfc.latest, ih]; rfl
theorem io_clock (H H' : Hosts) (ch : Choices) (l : List Ev) (now : Aeneas.Std.U64) :
    (whole H ch).clock l now = (whole H' ch).clock l now := by
  simp only [Machines.Rfc.clock, io_latest H H' ch l]

theorem below_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (whole H ch).below = (whole (.fixed cfg) ch).below := rfl
theorem above_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (whole H ch).above = (whole (.fixed cfg) ch).above := rfl
theorem up_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (whole H ch).up = (whole (.fixed cfg) ch).up := rfl
theorem down_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (whole H ch).down = (whole (.fixed cfg) ch).down := rfl
theorem time_fixed (H : Hosts) (cfg : HostConfig) (ch : Choices) :
    (whole H ch).time = (whole (.fixed cfg) ch).time := rfl

/-- An event that takes nothing from below does not reconfigure the host. -/
theorem not_reconfig_of_below_nil {H : Hosts} {ch : Choices} {e : Ev}
    (h : (whole H ch).below e = []) : ¬ e.Reconfig := by
  cases e with
  | linkMtu l => exact fun _ => List.cons_ne_nil _ _ h
  | linkAddress r => exact fun _ => List.cons_ne_nil _ _ h
  | _ => exact id

/-- An event that takes an input from below does not reconfigure the host. -/
theorem not_reconfig_of_below_input {H : Hosts} {ch : Choices} {e : Ev}
    {x : StackBoundary.IpInput (List UInt8)} (h : (whole H ch).below e = [.input x]) : ¬ e.Reconfig := by
  cases e with
  | linkMtu l => exact fun _ => by cases h
  | linkAddress r => exact fun _ => by cases h
  | _ => exact id

/-- An event that takes a SEND refusal from below does not reconfigure the host. -/
theorem not_reconfig_of_below_unsent {H : Hosts} {ch : Choices} {e : Ev}
    {w : StackBoundary.SendRefusal} (h : (whole H ch).below e = [.unsent w]) : ¬ e.Reconfig := by
  cases e with
  | linkMtu l => exact fun _ => by cases h
  | linkAddress r => exact fun _ => by cases h
  | _ => exact id

/-- Close `¬ e.Reconfig` for an event that is not the link's parameters or an
address report. -/
macro "not_reconfig" : tactic =>
  `(tactic| first
    | exact id
    | (intro hr; cases hr)
    | exact FictionetSpec.Ip.Host.Whole.not_reconfig_of_below_nil (by assumption)
    | exact FictionetSpec.Ip.Host.Whole.not_reconfig_of_below_input (by assumption)
    | exact FictionetSpec.Ip.Host.Whole.not_reconfig_of_below_unsent (by assumption)
    | (intro hr; simp_all [FictionetSpec.Ip.Host.Whole.Ev.Reconfig]))

end FictionetSpec.Ip.Host.Whole
