import StackProofs.Top.Accept.ListenerOnward
import StackProofs.Top.Accept.ListenerStart

/-! # What a call on a listener shows

`ListenerTold` is what the walk through the sockets of a listener gives. From it come all clauses that `Replay.next` asks of the
call (`ListenerTold.replays`): no frame passed, and no layer but TCP had a part in it. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {s : Settings} {n : Nat} {i : p.Iface} {ss ss' : p.Sockets} {g told : Program} {r more : Records}
  {step : Step}

/-- In a call on a listener `more` came, and the program `g` became `told` but for what TCP reported. -/
structure ListenerTold (s : Settings) (n : Nat) (i : p.Iface) (g : Program) (r : Records) (step : Step) (ss ss' : p.Sockets)
    (told : Program) (more : Records) : Prop where
  along : ListenerAlong s n i g r step ss' told more
  user : TellsUser codeOffsets s (r.and more) step r (userCalls more.tcpEvents) g told step.call
  memory : TellsMemory s more.tcpLog g told step.call
  places : MakesTcpPlace s r more g told step.call
  /-- What it leaves of the connections and sockets that were there. -/
  onward : ∃ on linked, ListenerOnward s r on linked ss ss' g told more

/-- Which layers but TCP had a part in it. -/
private theorem nothing_else (tcp : more.OnlyTcp) : more.linkLog = [] ∧ more.linkEvents = [] ∧ more.ipLog = [] ∧
    more.udpRun = [] ∧ more.udpLog = [] ∧ more.ended = [] := by
  rw [tcp]
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A call on a listener is no other. -/
private theorem not_other {call was : ProgramCall} (on : onListener call = true) (said : call = was)
    (off : onListener was = false) : False := by
  rw [said, off] at on
  cases on

/-- It asks for no setting. -/
private theorem settings_asked (on : onListener step.call = true) (tcp : more.OnlyTcp)
    (addresses : ∀ v6, heldBy step.addressing v6 = g.addrs v6) : SettingsAsked s g r step more := by
  obtain ⟨link, -, ip, -⟩ := nothing_else tcp
  exact {
    groups := fun _ _ here => by simp [ip, groupsIn] at here
    joined := fun _ _ said => (not_other on said rfl).elim
    commits := fun _ here => by simp [ip] at here
    anyIp := fun _ _ here => by simp [ip] at here
    timeout := fun _ _ here => by simp [ip] at here
    noTimeout := fun _ said => (not_other on said rfl).elim
    addresses := by
      cases call : step.call <;> rw [call] at on <;> first | exact addresses | cases on
    noAddresses := fun _ said => (not_other on said rfl).elim
    noRoutes := fun _ said => (not_other on said rfl).elim
    station := fun _ here => by simp [link] at here
    noStation := fun _ said => (not_other on said rfl).elim
    learned := fun _ _ here => by simp [link] at here
    learns := fun _ _ said => (not_other on said rfl).elim
    link4 := fun _ here => by simp [link] at here
    link6 := fun _ _ _ _ here => by simp [link] at here
    broadcasts := fun _ here => by simp [link] at here }

/-- It is no poll, and does not set TCP's clock. -/
theorem quiet_of_listener {call : ProgramCall} (on : onListener call = true) :
    sends call = false ∧ polls call = false ∧ setsTcpClock call = false := by
  cases call <;> first | exact ⟨rfl, rfl, rfl⟩ | cases on

/-- **What the call shows**, from what stands before it and after it. -/
theorem ListenerTold.shows (stands : Stands codeOffsets s n i ss g r) (at_ : AtInterface i step) (on : onListener step.call = true)
    (device : step.read = [] ∧ step.refused = [] ∧ step.wrote = []) (kept : ∀ no ∈ step.messagesRefused, no = [])
    (ran : ListenerTold s n i g r step ss ss' told more) :
    CallShows codeOffsets s g told r more step g.tcpNow := by
  obtain ⟨_, before, said, now_, addressing, first⟩ := stands.same_limit at_
  obtain ⟨_, after_, said', _, _, last⟩ := ran.along.stands.same_limit at_
  obtain ⟨read, refused, wrote⟩ := device
  obtain ⟨link, frames, ip, udpRun, udpLog, ended⟩ := nothing_else ran.along.onlyTcp
  have quiet := quiet_of_listener on
  have clock := first.clock
  have addresses := first.settings.addresses
  have inForce := last.inForce
  simp only [Clocked, said] at clock addresses
  exact {
    frames := by rw [frames, read, wrote]; rfl
    carried := ⟨[], List.nil_sublist _, by rw [frames]; exact .nil⟩
    link := by rw [link, ← now_]; exact first.link
    ip := by rw [ip, ← now_]; exact first.ip
    tcp := by rw [quiet.2.2]; exact ran.along.clock
    asked := fun _ here => by rw [refused] at here; cases here
    cause := fun _ here => by rw [refused] at here; cases here
    lost := fun no here => by rw [ip, kept no here]; rfl
    arp := fun _ _ here => by rw [wrote] at here; cases here
    sources := fun _ _ here => by simp [udpLog, passedIn] at here
    stale := fun _ _ here => by rw [ended] at here; cases here
    messages := fun yes => by rw [quiet.1] at yes; cases yes
    stations := fun _ _ _ _ _ here => absurd (wrote.symm.trans here) (by simp)
    stations6 := fun _ _ _ _ here => absurd (wrote.symm.trans here) (by simp)
    refusedOwn := fun _ _ _ => by rw [link]; exact List.not_mem_nil
    places := .inl (by rw [Records.udpMade, udpRun]; rfl)
    tcpPlaces := ran.places
    clock := by
      unfold Clocked
      cases call : step.call <;> rw [call] at on <;> first | exact now_.symm.trans clock | cases on
    tcpClock := by rw [TcpClock, quiet.2.2]; rfl
    calls := fun _ => ran.along.calls
    settings := settings_asked on ran.along.onlyTcp (addressing ▸ addresses)
    inForce := by
      rw [Records.and_nothing] at inForce
      have settings := inForce.settings
      have wires := inForce.link
      simp only [said'] at settings wires
      constructor
      · cases call : step.call <;> rw [call] at on <;> first | exact settings | cases on
      · cases call : step.call <;> rw [call] at on <;> first | exact wires | cases on
      · exact fun _ yes => by rw [quiet.2.1] at yes; cases yes
    polled := by
      unfold PollSays
      cases call : step.call <;> rw [call] at on <;> trivial
    reads := fun _ said => (not_other on said rfl).elim }

/-- **What the call told is true.** -/
theorem ListenerTold.tells (on : onListener step.call = true) (ran : ListenerTold s n i g r step ss ss' told more) :
    Tells codeOffsets s r more g told step := by
  obtain ⟨-, -, -, -, udpLog, -⟩ := nothing_else ran.along.onlyTcp
  obtain ⟨_, _, stood⟩ := ran.along.stands
  have with_ := stood.with_
  refine ⟨⟨ran.user, ?_, fun other => ?_⟩, ran.memory, with_.memory_known, fun _ here => ?_, fun _ mine =>
    with_.sizes.inForce with_.reached with_.records with_.holds with_.program mine⟩
  · rw [udpLog]
    cases call : step.call <;> rw [call] at on <;> first | exact ⟨rfl, rfl⟩ | cases on
  · cases call : step.call <;> rw [call] at on other <;> first | (cases on; done) | cases other
  · rw [udpLog] at here
    cases here

/-- And what stands after it. -/
theorem ListenerTold.stands (on : onListener step.call = true)
    (device : step.read = [] ∧ step.refused = [] ∧ step.wrote = []) (ran : ListenerTold s n i g r step ss ss' told more) :
    Stands codeOffsets s n i ss' (told.after codeOffsets s step (r.and more) more g.tcpNow) (r.and more) := by
  rw [Program.after_heard (.inl (by rw [on, Bool.or_true])) device.1 device.2.2 (by rw [ran.along.onlyTcp])]
  exact ran.along.stands

end StackAccept
