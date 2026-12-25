import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Accept.DialsHeard
import StackProofs.Top.Accept.DialSyns
import StackProofs.Top.Accept.ListensPassive
import StackProofs.Top.Accept.StandsReads
import StackProofs.Top.Accept.RecordsOfRun
import StackProofs.Top.Accept.RoomsLent
import StackProofs.Top.Accept.RunRecords
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.SettingReadsRun
import StackProofs.Top.Accept.SettingsKept
import StackProofs.Top.Accept.TcpLeavingCalls
import StackProofs.Top.Accept.TcpNamesCounted
import StackProofs.Top.Accept.TcpSetsNamed
import StackProofs.Top.Accept.UdpUnboundIdleHeld
import StackProofs.Top.Glue.PollPublicUdpUnowed
import StackProofs.Top.Glue.PollReturnsTcpTable

/-! # The step law: what stands before a call stands after it

`StandsWith` is what a replay carries along a trace, with the model named: the state is reached with
the model, the records are the model's, the ledger is what the native state holds, the TCP table
is kept, IP holds what the program set (`SettingsHeld`), the model holds the settings of the run
(`HoldsSettings`), UDP owes no refusal, TCP's log names every connection with a SET on record
(`SetsNamed`), the connection of a socket that listens was opened passively (`ListensPassive`), a room
with octets in the ledger is lent in the code (`RoomsLent`), a row that its socket left and that is
over waits for a sweep (`TcpLeavingKept`), each name TCP gave is that of an OPEN on record (`NamesCounted`), each
row of UDP is bound to what the ledger has for it (`UdpNamesHeld`), and the dials of the ledger are on record
(`DialsKept`), with the SYNs that went (`DialSyns`) and what they heard (`DialsHeard`).
`StandsWith.step` is the step: from it before a call, a step of
the model for the call, the step shown, what the call told and TCP's clock after it, it stands after the
call, at the ledger and the records `Replay.next` goes on with.

Of the parts the step proves all but one for every call: the state after is reached with the model
after (given), the records (`RecordsOf.step`), the table (`PublicReached.tcpTableKept`, Glue), the
settings (`SettingsHeld.step`, `HoldsSettings.follows`), that nothing is owed
(`PublicReached.udpUnowed`, Glue), the SETs (`SetsNamed.step`), the listeners (`ListensPassive.step`),
the rows left (`PublicReached.leaving_kept`), the names of TCP (`NamesCounted.step`), the names of UDP's rows
(`UdpNamesHeld.step`), the dials (`DialsKept.step`, `DialSyns.step`, `DialsHeard.step`), and the rooms
(`RoomsLent.step`), given the ledger. The one, the ledger (`ProgramOf`), is `KeepsProgram`, one statement for
each call. `keepsProgram_joined` (KeepsJoined) proves it for every call but the three polls.

`KeepsProgram o s call Saw` takes what the step of the model saw as `Saw seen`: the per-call proof
reads the call's records off it. It is what the law of the call gives for its own step (for a call
whose law is quiet, `seen = []`); it is no fact about every valid step, since a step of the model may
hold a settlement the code never ran.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll
open StackAcceptJoin (HoldsSettings)

variable {p : PublicProfile}

/-- What a replay carries at a state, with the model named. -/
structure StandsWith (o : Offsets) (s : Settings) (n : Nat) (state : p.State) (m : PublicModel p) (g : Program)
    (r : Records) : Prop where
  reached : PublicReached p state m
  records : RecordsOf n m r
  program : ProgramOf o s state g r
  table : PublicTcpTableKept p state.sockets.tcp
  settings : SettingsHeld state g
  holds : HoldsSettings s m
  unowed : state.sockets.udp.udp.send_error = none
  sets : SetsNamed r
  listens : ListensPassive g r
  lent : RoomsLent state g
  leaving : TcpLeavingKept p.tcp state.sockets.tcp
  counted : NamesCounted r
  names : UdpNamesHeld state g
  idle : UdpUnboundIdle p.udp state.sockets.udp
  dials : DialsKept s g r
  syns : DialSyns s.medium g r
  heard : DialsHeard g r

theorem StandsWith.standsAt {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p}
    {g : Program} {r : Records} (stands : StandsWith o s n state m g r) : StandsAt o s n state g r :=
  ⟨m, stands.reached, stands.records, stands.program, stands.table.ready⟩

/-- The call keeps the ledger true of the native state, for the step of the model its native code made
(`PublicCall.Saw`). -/
def KeepsProgram (o : Offsets) (s : Settings) {before after : p.State} (call : PublicCall p before after) : Prop :=
  ∀ {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat},
    StandsWith o s n before m g r → call.Saw m next seen → call.Valid p m next seen → PublicReached p after next →
    RunStepOf call step → UdpItemsOf (PublicObservation.udps seen) items →
    Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step →
    DraftAsPlaced after.sockets told step.call → TcpClock g step tcpNow →
    ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))

/-- **The step law.** -/
theorem StandsWith.step {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {g told : Program} {r : Records} {step : Step} {items : List UdpItem}
    {tcpNow : Nat} {call : PublicCall p before after} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)}
    (stands : StandsWith o s n before m g r) (keeps : KeepsProgram o s call) (saw : call.Saw m next seen)
    (ordered : call.Ordered m next seen entries calls) (reached : PublicReached p after next)
    (ran : RunStepOf call step) (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : Tells o s (r.and (recordsSeen seen items)) (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) (clock : TcpClock g step tcpNow) :
    StandsWith o s n after next
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have valid := ordered.valid
  have program := keeps stands saw valid reached ran read tells placed clock
  exact
  { reached
    records := stands.records.step valid read
    program
    table := stands.reached.tcpTableKept stands.table call
    settings := .step stands.reached stands.settings ran.shown tells
    holds := stands.holds.follows valid.follows
    unowed := stands.reached.udpUnowed stands.unowed call
    sets := stands.sets.step stands.reached stands.table saw reached (stands.records.step valid read) ran.shown tells
    listens := stands.listens.step stands.reached stands.records stands.program stands.table saw
      valid.follows.base reached
      (stands.records.step valid read) ran.shown tells
    lent := stands.lent.step stands.reached stands.program ran.shown tells program
    leaving := stands.reached.leaving_kept reached stands.table stands.leaving call
    counted := stands.counted.step stands.reached stands.records saw valid.follows reached
      (stands.records.step valid read) ran.shown tells
    names := stands.names.step stands.reached stands.program saw read ran.shown tells
    idle := udpUnboundIdle_step stands.idle stands.reached stands.program stands.names ran.shown tells
    dials := stands.dials.step tells tcpNow
    syns := stands.syns.step stands.dials stands.records stands.holds.medium saw ordered ran tells tcpNow
    heard := stands.heard.step stands.records stands.reached ordered reached stands.settings.limit ran tells tcpNow }

theorem no_items {log : PublicUdpLog} {items : List UdpItem} (read : UdpItemsOf log items) (none_ : log = []) :
    items = [] := by
  cases read <;> simp at none_ ⊢

/-- A call the text shows as a read keeps the ledger: its law is quiet. -/
theorem keepsProgram_reads {o : Offsets} {s : Settings} {before after : p.State} (call : PublicCall p before after)
    {what : Reading} (reads : shownBy call = .reads what) : KeepsProgram o s call := by
  intro n m next seen g told r step items tcpNow stands saw valid reached ofRun read tells placed clock
  have shown := ofRun.shown
  have free : call.layerFree = true := by cases call <;> first | rfl | cases reads
  obtain ⟨rfl, rfl⟩ := saw.of_free free
  obtain rfl := no_items read rfl
  obtain rfl : g = told := (tells.2.2 (by rw [shown.said, reads]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, shown.said, reads, polls] using clock
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.reads call shown reads
  exact program

#print axioms StandsWith.step
#print axioms keepsProgram_reads

end StackAccept
