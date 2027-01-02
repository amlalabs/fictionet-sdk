import StackProofs.Top.Glue.PollNetTraceSawOne
import StackProofs.Top.Accept.DialsAnsweredStep
import StackProofs.Top.Accept.ClockedOfStands
import StackProofs.Top.Accept.DialsNotLeftStep
import StackProofs.Top.Accept.IpTimesAfter
import StackProofs.Top.Accept.NotHanded
import StackProofs.Top.Accept.StandsReads
import StackProofs.Top.Accept.PermitsHeld
import StackProofs.Top.Accept.RecordsOfRun
import StackProofs.Top.Accept.RunRecords
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.TcpLeavingCalls
import StackProofs.Top.Accept.UdpUnboundIdleHeld
import StackProofs.Top.Glue.PollPublicUdpUnowed

/-! # The step law: what stands before a call stands after it

`StandsWith` is what a replay carries along a trace, with the model named: the state is reached with
the model, the records are the model's, the ledger is what the native state holds, the TCP table
is kept with the deadline TCP saved (`TcpDueKept`), its places are those on record (`TcpPlacesHeld`), IP holds what the
program set (`SettingsHeld`), the model holds the settings of the run (`HoldsSettings`), UDP owes no refusal, TCP's log names
every connection with a SET on record (`SetsNamed`), each active OPEN is to a host outside (`OpensAway`), the connection of a
socket that listens was opened passively (`ListensPassive`), a room with octets in the ledger is lent in the code (`RoomsLent`),
a row that its socket left and that is
over waits for a sweep (`TcpLeavingKept`), each name TCP gave is that of an OPEN on record (`NamesCounted`), each
row of UDP is bound to what the ledger has for it (`UdpNamesHeld`) and has the queues the ledger has for it (`SizesHeld`), and a datagram the program placed lies in
its socket's send queue (`DraftsHeld`). A row of UDP may send from 0.0.0.0 exactly when the ledger has the
permission for it (`PermitsHeld`, `PermittedRows`). The dials of the ledger are on record (`DialsKept`), with the
SYNs that went (`DialSyns`), what came of what they sent (`DialsSent`), what they heard (`DialsHeard`), those
answered (`DialsAnswered`), and that the user left none of them (`DialsNotLeft`).
`StandsWith.step` is the step: from it before a call, a step of
the model for the call, the step shown, what the call told and TCP's clock after it, it stands after the
call, at the ledger and the records `Replay.next` goes on with.

Of the parts the step proves all but one for every call: the state after is reached with the model
after (given), the records (`RecordsOf.step`), the table (`PublicReached.tcpTableKept`, Glue) and its
deadline (`TcpDueKept.step`), its places (`TcpPlacesHeld.step`), the settings (`SettingsHeld.step`, `HoldsSettings.follows`), that nothing is owed
(`PublicReached.udpUnowed`, Glue), the SETs (`SetsNamed.step`), the active OPENs (`OpensAway.step`),
the listeners (`ListensPassive.step`), the rows left (`PublicReached.leaving_kept`), the names of TCP (`NamesCounted.step`), the
names of UDP's rows (`UdpNamesHeld.step`) and their queues (`SizesHeld.step`), the rows of UDP that are bound to nothing
(`udpUnboundIdle_step`), the dials
(`DialsKept.step`, `DialSyns.step`, `DialsSent.step`, `DialsHeard.step`, `StandsWith.answered_step`,
`SynsFrom.kept`, `StandsWith.not_left_step`), the datagrams placed (`DraftsHeld.step`), the permissions
(`PermitsHeld.step`, `PermittedRows.step`), and the rooms (`RoomsLent.step`), given the ledger. The one, the
ledger (`ProgramOf`), is `KeepsProgram`, one statement for each call. `keepsProgram` (KeepsJoined) proves
it for every call.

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
open TcpProtoSpec.HostCalls (tcpNameId)

variable {p : PublicProfile}

/-- The call keeps the ledger true of the native state, for the step of the model its native code made
(`PublicCall.Saw`). -/
def KeepsProgram (o : Offsets) (s : Settings) {before after : p.State} (call : PublicCall p before after) : Prop :=
  ∀ {n : Nat} {m next : PublicModel p} {seen : List (PublicObservation p)} {g told : Program} {r : Records}
    {step : Step} {items : List UdpItem} {tcpNow : Nat},
    StandsWith o s n before m g r → call.Saw m next seen → (∃ entries calls, call.Ordered m next seen entries calls) →
    PublicReached p after next →
    RunStepOf call step → UdpItemsOf (PublicObservation.udps seen) items →
    TellsOne o s r (recordsSeen seen items) g told step →
    DraftAsPlaced after.sockets told step.call → TcpClock g step tcpNow →
    ProgramOf o s after (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items))

/-- **The step law.** -/
theorem StandsWith.step {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {m next : PublicModel p}
    {seen : List (PublicObservation p)} {g told : Program} {r : Records} {step : Step} {items : List UdpItem}
    {tcpNow : Nat} {call : PublicCall p before after} {entries : List (PublicDeviceEntry p.D)}
    {calls : List (PublicDeviceCall p.D)}
    (stands : StandsWith o s n before m g r) (keeps : KeepsProgram o s call) (saw : call.Saw m next seen)
    (ordered : call.Ordered m next seen entries calls) (low : call.LowerShown seen)
    (reached : PublicReached p after next) (ran : RunStepOf call step) (read : UdpItemsOf (PublicObservation.udps seen) items)
    (tells : TellsOne o s r (recordsSeen seen items) g told step)
    (placed : DraftAsPlaced after.sockets told step.call) (clock : TcpClock g step tcpNow)
    (within : after.sockets.tcp.host.clock.val ≤ after.ifaceState.stack.last_now.val) :
    StandsWith o s n after next
      (told.after o s step (r.and (recordsSeen seen items)) (recordsSeen seen items) tcpNow)
      (r.and (recordsSeen seen items)) := by
  have valid := ordered.valid
  have program := keeps stands saw ⟨_, _, ordered⟩ reached ran read tells placed clock
  have records := stands.records.step valid read
  have syns := stands.syns.step stands.dials stands.records stands.holds.medium saw ordered ran tells tcpNow
  have opens := stands.opens.step stands.reached stands.records saw valid.follows.base reached records ran.shown tells
  have holds := stands.holds.follows valid.follows
  have dated := stands.dated.after tells (StackAcceptJoin.clocked_of_stands stands.standsAt call ran.shown).after
  have apart {K} : ∀ d ∈ told.dials, Outside s (r.and (recordsSeen seen items)) d K →
      ¬ HandedInside m.base.ipCfg (PublicObservation.ipSteps seen) d.toFlow.pair K := fun d dialled =>
    syns.not_handed opens holds stands.reached reached saw valid.follows ran.shown dialled (dated d dialled) (List.Subset.refl _)
      reached valid.follows records.ipLog
  have heard : ∀ d ∈ told.dials, ∀ {K : TcpProtoSpec.Bytes → Prop} [DecidablePred K],
    Outside s (r.and (recordsSeen seen items)) d K →
      (recordOf (recordsSeen seen items) (tcpNameId d.nm)).countP (TcpTop.Heard ·.ev K) ≤ step.read.length :=
    fun d dialled _ _ outside =>
    have ⟨_, _, _, _, opened⟩ := records.tcpLog ▸ syns.opened dialled
    heard_in_call stands.reached ordered reached stands.settings.limit ran opened (apart d dialled outside)
  exact
  { reached
    records
    program
    table := stands.reached.tcpTableKept stands.table call
    tcpDue := stands.tcpDue.step stands.reached reached call within
    places := stands.places.step stands.reached stands.table stands.program.tcpTable saw valid.follows reached records holds
      program.tcpTable ran.shown.said tells
    settings := .step stands.reached stands.settings ran.shown tells
    holds
    unowed := stands.reached.udpUnowed stands.unowed call
    sets := stands.sets.step stands.reached stands.table saw reached records ran.shown tells
    opens
    listens := stands.listens.step stands.reached stands.records stands.program stands.table saw
      valid.follows.base reached records ran.shown tells
    lent := stands.lent.step stands.reached stands.program stands.table ran.shown tells program
    leaving := stands.reached.leaving_kept reached stands.table stands.leaving call
    counted := stands.counted.step stands.reached stands.records saw valid.follows reached
      records ran.shown tells
    names := stands.names.step stands.reached stands.program saw read ran.shown tells
    sizes := stands.sizes.step stands.reached call stands.program program fun _ held =>
      (tells.udpQueues held).imp_right fun ⟨buffers, shown, at_⟩ => ⟨buffers, ran.shown.said.symm.trans shown, at_⟩
    idle := udpUnboundIdle_step stands.idle stands.reached stands.program stands.names ran.shown tells
    drafts := stands.drafts.step stands.reached stands.records stands.unowed stands.program reached
      (stands.reached.udpUnowed stands.unowed call) records ran.shown tells placed
    permits := stands.permits.step stands.reached stands.program stands.names valid saw reached ran.shown tells
    permitted := stands.permitted.step stands.reached stands.program valid saw reached ran.shown tells
    dials := stands.dials.step tells tcpNow
    syns
    sent := stands.sent.step stands.dials stands.records stands.holds.medium stands.reached saw ordered reached ran
      tells syns
    heard := stands.heard.step stands.records stands.reached valid.follows reached heard tells tcpNow
    answered := stands.answered_step valid apart (fun d dialled => heard d dialled) reached ran tells tcpNow
    from_ := stands.from_.kept stands.holds.medium stands.reached low ordered reached ran tells tcpNow
    made := stands.made.step stands.reached ordered reached stands.settings.limit ran tells tcpNow
    notLeft := stands.not_left_step saw valid.follows reached records ran.shown tells tcpNow
    dated
    ipTimes := stands.ip_times_after saw valid.follows reached ran.shown }

theorem no_items {log : PublicUdpLog} {items : List UdpItem} (read : UdpItemsOf log items) (none_ : log = []) :
    items = [] := by
  cases read <;> simp at none_ ⊢

/-- A call the text shows as a read keeps the ledger: its law is quiet. -/
theorem keepsProgram_reads {o : Offsets} {s : Settings} {before after : p.State} (call : PublicCall p before after)
    {what : Reading} (reads : shownBy call = .reads what) : KeepsProgram o s call := by
  intro n m next seen g told r step items tcpNow stands saw _ reached ofRun read tells placed clock
  have shown := ofRun.shown
  have free : call.layerFree = true := by cases call <;> first | rfl | cases reads
  obtain ⟨rfl, rfl⟩ := saw.of_free free
  obtain rfl := no_items read rfl
  obtain rfl : g = told := (tells.2.2 (by rw [shown.said, reads]; rfl)).symm
  obtain rfl : tcpNow = g.tcpNow := by simpa [TcpClock, setsTcpClock, shown.said, reads, polls] using clock
  obtain ⟨_, _, _, program, _⟩ := stands.standsAt.reads call shown reads
  exact program

#print axioms StandsWith.step
#print axioms keepsProgram_reads

end StackAccept
