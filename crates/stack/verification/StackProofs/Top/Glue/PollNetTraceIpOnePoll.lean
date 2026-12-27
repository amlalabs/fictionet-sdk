import StackProofs.Top.Glue.PollNetTraceIpPoll
import StackProofs.Top.Glue.PollNetTraceIpOne

/-! # One native run has one list of steps: the four polls

The steps of a poll are fixed by the state it began in and its timestamp. A list that leaves a
call out, adds one, swaps two or puts one under another step is therefore refused, also where
IP's states before and after would allow it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackGlue.Poll

variable {p : PublicProfile}

theorem EntrySockets.one {cfg : p.Iface} {before first first' : p.Sockets} {f f' : Bool}
    (x : EntrySockets p cfg before f first) (y : EntrySockets p cfg before f' first') : f = f' ∧ first = first' := by
  cases x with
  | matched same =>
    cases y with
    | matched => exact ⟨rfl, rfl⟩
    | regular other | acquiring other => exact (other same).elim
  | regular other boot sync =>
    cases y with
    | matched same => exact (other same).elim
    | regular _ _ sync' => exact ⟨rfl, Library.ok_inj (sync.symm.trans sync')⟩
    | acquiring _ boot' => cases Library.ok_inj (boot.symm.trans boot')
  | acquiring other boot prepare =>
    cases y with
    | matched same => exact (other same).elim
    | regular _ boot' => cases Library.ok_inj (boot.symm.trans boot')
    | acquiring _ _ prepare' => exact ⟨rfl, (Library.ok_pair_inj (prepare.symm.trans prepare')).2⟩

theorem ReceiveSteps.one {cfg : p.Iface} {eff : time.Instant} {dev : p.D} {first : p.Sockets} {f : Bool}
    {input input' : PollEgressInput p.R p.MB p.D p.TM p.UM p.TE p.UE p.B p.G p.C p.O p.U p.P p.Rows p.Addr}
    {a b : List (IpStepMade p.R p.MB p.TransportTurn)} (x : ReceiveSteps p cfg eff dev first f input a)
    (y : ReceiveSteps p cfg eff dev first f input' b) : input = input' ∧ a = b := by
  cases x with
  | regular medium firstPull first_ ran taken pulled pull =>
    cases y with
    | regular medium' firstPull' first_' ran' taken' pulled' pull' =>
      obtain rfl := Library.ok_inj (medium.symm.trans medium')
      obtain ⟨_, same⟩ := Library.ok_pair_inj (firstPull.symm.trans firstPull')
      cases same
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj (ran.symm.trans ran')
      obtain rfl := EgressState.toTuple_inj same
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj (pulled.symm.trans pulled')
      cases same
      exact ⟨rfl, by rw [first_.one first_', taken.one taken', pull.one pull']⟩
  | acquiring firstPull first_ prepare enter ran taken leave lastPull last_ medium =>
    cases y with
    | acquiring firstPull' first_' prepare' enter' ran' taken' leave' lastPull' last_' medium' =>
      obtain ⟨_, same⟩ := Library.ok_pair_inj (firstPull.symm.trans firstPull')
      cases same
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans prepare')
      obtain rfl := Library.ok_inj (enter.symm.trans enter')
      obtain ⟨rfl, same⟩ := Library.ok_pair_inj (ran.symm.trans ran')
      obtain rfl := EgressState.toTuple_inj same
      obtain rfl := Library.ok_inj (leave.symm.trans leave')
      obtain ⟨_, same⟩ := Library.ok_pair_inj (lastPull.symm.trans lastPull')
      cases same
      obtain rfl := Library.ok_inj (medium.symm.trans medium')
      exact ⟨rfl, by rw [first_.one first_', taken.one taken', last_.one last_']⟩

theorem PollSteps.one {s : p.State} {timestamp : time.Instant} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : PollSteps p s timestamp a) (y : PollSteps p s timestamp b) : a = b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, advance, owed, entry, before, routes, receive, egress, rfl⟩ := x
  obtain ⟨_, _, _, _, _, _, _, _, _, advance', owed', entry', before', routes', receive', egress', rfl⟩ := y
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advance')
  obtain rfl := Library.ok_inj (owed.symm.trans owed')
  obtain ⟨rfl, rfl⟩ := entry.one entry'
  obtain rfl := Library.ok_inj (before.symm.trans before')
  rw [routes.one routes', (receive.one receive').2, egress.one egress']

private theorem standalone_entry_one {cfg s s' : p.Iface} {before synced synced' set set' : p.Sockets}
    (x : StandaloneEgressEntry p.tcp p.udp cfg before synced s set)
    (y : StandaloneEgressEntry p.tcp p.udp cfg before synced' s' set') : s = s' ∧ set = set' := by
  cases x with
  | matched same pull =>
    cases y with
    | matched _ pull' => exact (Prod.mk.inj (Library.ok_pair_inj (pull.symm.trans pull')).2)
    | regular other | acquiring other => exact (other same).elim
  | regular other boot sync pull =>
    cases y with
    | matched same => exact (other same).elim
    | regular _ _ sync' pull' =>
      obtain rfl := Library.ok_inj (sync.symm.trans sync')
      exact (Prod.mk.inj (Library.ok_pair_inj (pull.symm.trans pull')).2)
    | acquiring _ boot' => cases Library.ok_inj (boot.symm.trans boot')
  | acquiring other boot test sync refresh pull prepare =>
    cases y with
    | matched same => exact (other same).elim
    | regular _ boot' => cases Library.ok_inj (boot.symm.trans boot')
    | acquiring _ _ test' sync' refresh' pull' prepare' =>
      obtain rfl := Library.ok_inj (test.symm.trans test')
      obtain rfl := Library.ok_inj (sync.symm.trans sync')
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (refresh.symm.trans refresh')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_pair_inj (pull.symm.trans pull')).2
      exact ⟨rfl, (Library.ok_pair_inj (prepare.symm.trans prepare')).2⟩

theorem PollEgressSteps.one {s : p.State} {timestamp : time.Instant} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : PollEgressSteps p s timestamp a) (y : PollEgressSteps p s timestamp b) : a = b := by
  obtain ⟨_, _, _, _, _, entry, _, _, _, _, _, _, _, _, _, _, run, sockets_, routes, pull, egress, rfl⟩ := x
  obtain ⟨_, _, _, _, _, entry', _, _, _, _, _, _, _, _, _, _, run', sockets_', routes', pull', egress', rfl⟩ := y
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.advance.symm.trans run'.advance)
  obtain rfl := Library.ok_inj (run.routes.symm.trans run'.routes)
  obtain ⟨rfl, rfl⟩ := sockets_.one sockets_'
  obtain rfl : entry = entry' := by
    have same := standalone_entry_one run.entered run'.entered
    have dev := run.device.trans run'.device.symm
    cases entry; cases entry'
    obtain ⟨rfl, rfl⟩ := same
    obtain rfl := dev
    rfl
  obtain rfl := Library.ok_inj (run.medium.symm.trans run'.medium)
  rw [routes.one routes', pull.one pull', egress.one egress']

private theorem single_entry_one {cfg s s' : p.Iface} {before set set' : p.Sockets} {f f' act act' : Bool}
    (x : IngressSingleEntry p.tcp p.udp cfg before f act s set)
    (y : IngressSingleEntry p.tcp p.udp cfg before f' act' s' set') : act = act' ∧ s = s' ∧ set = set' := by
  cases x with
  | matched same pull =>
    cases y with
    | matched _ pull' => exact ⟨rfl, Prod.mk.inj (Library.ok_pair_inj (pull.symm.trans pull')).2⟩
    | regular other | acquiring other => exact (other same).elim
  | regular other boot sync pull =>
    cases y with
    | matched same => exact (other same).elim
    | regular _ _ sync' pull' =>
      obtain rfl := Library.ok_inj (sync.symm.trans sync')
      exact ⟨rfl, Prod.mk.inj (Library.ok_pair_inj (pull.symm.trans pull')).2⟩
    | acquiring _ boot' => cases Library.ok_inj (boot.symm.trans boot')
  | acquiring other boot prepare pull again =>
    cases y with
    | matched same => exact (other same).elim
    | regular _ boot' => cases Library.ok_inj (boot.symm.trans boot')
    | acquiring _ _ prepare' pull' again' =>
      obtain ⟨_, rfl⟩ := Library.ok_pair_inj (prepare.symm.trans prepare')
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_pair_inj (pull.symm.trans pull')).2
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (again.symm.trans again')
      exact ⟨rfl, rfl, rfl⟩

theorem SingleFrameSteps.one {acquiring active : Bool} {eff : time.Instant} {ready : p.State}
    {a b : List (IpStepMade p.R p.MB p.TransportTurn)} (x : SingleFrameSteps p acquiring active eff ready a)
    (y : SingleFrameSteps p acquiring active eff ready b) : a = b := by
  cases x with
  | empty none_ =>
    cases y with
    | empty => rfl
    | frame taken => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
  | frame taken enter made deliver leave pulled =>
    cases y with
    | empty none_ => cases (Library.ok_pair_inj (none_.symm.trans taken)).1
    | frame taken' enter' made' deliver' leave' pulled' =>
      cases (Library.ok_pair_inj (taken.symm.trans taken')).1
      obtain rfl := Library.ok_inj (enter.symm.trans enter')
      obtain rfl := Library.ok_inj (made.symm.trans made')
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (deliver.symm.trans deliver')
      obtain rfl := Library.ok_inj (leave.symm.trans leave')
      rw [pulled.one pulled']

theorem PollIngressSingleSteps.one {s : p.State} {timestamp : time.Instant} {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : PollIngressSingleSteps p s timestamp a) (y : PollIngressSingleSteps p s timestamp b) : a = b := by
  obtain ⟨_, _, _, _, _, ready, _, _, _, _, _, _, _, run, sockets_, routes, pull, single, rfl⟩ := x
  obtain ⟨_, _, _, _, _, ready', _, _, _, _, _, _, _, run', sockets_', routes', pull', single', rfl⟩ := y
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (run.advance.symm.trans run'.advance)
  obtain rfl := Library.ok_inj (run.routes.symm.trans run'.routes)
  obtain ⟨rfl, rfl⟩ := sockets_.one sockets_'
  obtain ⟨rfl, same, set⟩ := single_entry_one run.entry run'.entry
  obtain rfl : ready = ready' := by
    have dev := run.device.trans run'.device.symm
    cases ready; cases ready'
    obtain rfl := same
    obtain rfl := set
    obtain rfl := dev
    rfl
  rw [routes.one routes', pull.one pull', single.one single']

theorem PollMaintenanceSteps.one {s : p.Iface} {set : p.Sockets} {timestamp : time.Instant}
    {a b : List (IpStepMade p.R p.MB p.TransportTurn)}
    (x : PollMaintenanceSteps p s set timestamp a) (y : PollMaintenanceSteps p s set timestamp b) : a = b := by
  obtain ⟨_, _, _, _, _, _, advance, owed, told, routes, pull, rfl⟩ := x
  obtain ⟨_, _, _, _, _, _, advance', owed', told', routes', pull', rfl⟩ := y
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (advance.symm.trans advance')
  obtain rfl := Library.ok_inj (owed.symm.trans owed')
  obtain rfl := Library.ok_inj (told.symm.trans told')
  rw [routes.one routes', pull.one pull']

#print axioms PollSteps.one
#print axioms PollEgressSteps.one
#print axioms PollIngressSingleSteps.one
#print axioms PollMaintenanceSteps.one

end StackGlue.Poll
