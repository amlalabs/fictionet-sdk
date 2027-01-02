import StackProofs.Top.Accept.AnswersKept
import StackProofs.Top.Accept.AssignedStand
import StackProofs.Top.Accept.AtRestLower
import StackProofs.Top.Accept.BareStand
import StackProofs.Top.Accept.CauseStand
import StackProofs.Top.Accept.DatagramsWaitStand
import StackProofs.Top.Accept.DatagramSources
import StackProofs.Top.Accept.DialFrameClocks
import StackProofs.Top.Accept.DialsTimed
import StackProofs.Top.Accept.LimitsKept
import StackProofs.Top.Accept.IpHeldStep
import StackProofs.Top.Accept.IpTimes
import StackProofs.Top.Accept.StaleHeld
import StackProofs.Top.Accept.StandsStep
import StackProofs.Top.Accept.UdpNamesStart
import StackProofs.Top.Accept.ProgramTrace
import StackProofs.Top.Accept.RequestsFour
import StackProofs.Top.Accept.RunSteps
import StackProofs.Top.Accept.LastNow
import StackProofs.Top.Accept.LocalEndStand
import StackProofs.Top.Accept.LinkStand
import StackProofs.Top.Accept.LostStand
import StackProofs.Top.Accept.MessagesStand
import StackProofs.Top.Accept.PathsWaitStand
import StackProofs.Top.Accept.RoutersStand
import StackProofs.Top.Accept.StartsWithTicks
import StackProofs.Top.Accept.StationsStand
import StackProofs.Top.Accept.SynsApart
import StackProofs.Top.Accept.ServicesKept
import StackProofs.Top.Accept.LinkCarries
import StackProofs.Top.Accept.SettingsStand
import StackProofs.Top.Accept.TcpStand
import StackProofs.Top.Accept.TextSincePolls

/-! # What stands between two calls of a program

`Stood o s n state m g r` is all that the clauses proved for one call read of the state before it, one
field a group: the state is reached at the model `m`, with the records `r` and the ledger `g` true of it
(`StandsWith`); the settings (`SettingsStand`); where the record of Link started (`StartsWithTicks`); the
clock and the dials of TCP (`TcpStand`); since when text waits after the polls of the program (`TextSincePolls`); what
was asked of Link (`LinkStand`); that the path of every segment TCP put off waits (`PathsWait`); what the answers of a
poll need (`MessagesStand`); what a long frame can be of (`CauseStand`); that no datagram whose permission was
withdrawn may go (`StaleHeld`); that IP has only addresses the interface shows (`HeldIn`), and as assigned only those
assigned at Link (`AssignedStand`), and on bare IP all those of Link (`BareStand`), and was told of no IPv6 router `::`
or `::1` (`RoutersStand`); that Link refused as too large nothing that IP offered it (`LinkCarries`); that the ledger has what
the stations of its frames rest on (`StationsStand`); that Link was given only addresses of four octets as IPv4 addresses
(`InstallsFour`); that no SYN passed a reset of its pair that goes by the same next hop (`SynsApart`).

`Stands` is the same with the device and the model under an exists: it has the type `CallReplays` asks,
since a program trace names no device between two calls.

`CallRan` is one call from such a state with all that the join fixes for it: the step of the model its
native code made (`Saw`), in the order of its device calls (`Ordered`), with what it put on the logs of IP
and Link named (`LowerShown`), the step of the run
(`RunStepOf`) and the items of what UDP logged. Every clause of the join is stated of these.

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll StackAcceptJoin

variable {p : PublicProfile}

/-- What stands at a state, with the model named. -/
structure Stood (o : Offsets) (s : Settings) (n : Nat) (state : p.State) (m : PublicModel p) (g : Program)
    (r : Records) : Prop where
  with_ : StandsWith o s n state m g r
  settings : SettingsStand s state g
  starts : StartsWithTicks n state.ifaceState.stack.last_now m
  tcp : TcpStand o s g r
  texts : TextSincePolls state m g
  link : LinkStand state m
  paths : WaitsStand (PathsWait p) state.ifaceState.stack state.sockets
  messages : MessagesStand s state m g
  cause : CauseStand g r
  stale : StaleHeld state m g.stale
  ipHeld : HeldIn state.ifaceState.stack.ip (heldBy state.ifaceState.cx.asked)
  assigned : m.base.medium = .Ethernet → AssignedStand state m
  bare : m.base.medium = .Ip → BareStand state m
  routers : RoutersStand m
  carries : LinkCarries m
  stations : StationsStand state m g
  lost : LostPlaced s r
  timed : DialsTimed g r
  frameClocks : DialFrameClocks s.medium g r
  limits : LimitsKept g r
  services : ServicesKept p.tcp.fictionet_layer_tcpmemoryMemoryInst state.sockets.tcp.host r
  answers : AnswersKept s state.ifaceState.stack.last_now.val g r
  installs : InstallsFour s r
  datagramPaths : WaitsStand (DatagramsWait p) state.ifaceState.stack state.sockets
  datagramSources : DatagramSources r.udpLog
  opensLocal : OpensLocal r
  commitsNonZero6 : CommitsNonZero6 m
  synsApart : SynsApart o s r

/-- The medium of the native Link is the one of the settings. -/
theorem Stood.medium {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
    {r : Records} (stood : Stood o s n state m g r) : state.ifaceState.stack.link.medium = s.medium :=
  stood.with_.reached.lower.medium.trans stood.with_.holds.medium.symm

theorem Stood.lower {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
    {r : Records} {t : Nat} (stood : Stood o s n state m g r)
    (rest : AtRest state t) : LowerAtRest state t :=
  rest.lower stood.with_.reached stood.with_.table.ready

/-- What stands between two calls: on some device, at some model. -/
def Stands (o : Offsets) (s : Settings) (n : Nat) (iface : p.Iface) (sockets : p.Sockets) (g : Program)
    (r : Records) : Prop :=
  ∃ (dev : p.D) (m : PublicModel p), Stood o s n ⟨iface, dev, sockets⟩ m g r

/-- What the layers below still put off does not read the device. -/
private theorem stillPutOff_on {a : stackOn! p.link p.ip} {who network} {D : Type} {driver : device.Device D} :
    StillPutOff (p := p) a who network ↔ StillPutOff (p := p.on driver) a who network :=
  exists_congr fun _ => and_congr_left fun _ =>
    ⟨fun put => { put with lower := have ⟨m, lower⟩ := put.lower; ⟨modelOn m driver, ⟨lower.link, lower.ip, lower.clock⟩⟩ },
      fun put => { put with lower := have ⟨m, lower⟩ := put.lower; ⟨modelBack m, ⟨lower.link, lower.ip, lower.clock⟩⟩ }⟩

private theorem pathsWait_on {a : stackOn! p.link p.ip} {ss : p.Sockets} {D : Type} {driver : device.Device D} :
    PathsWait p a ss ↔ PathsWait (p.on driver) a ss :=
  ⟨fun paths t past => (paths t past).weaker fun _ _ _ waits => waits.imp_right fun may now_ =>
      (may now_).imp_right stillPutOff_on.mp,
    fun paths t past => (paths t past).weaker fun _ _ _ waits => waits.imp_right fun may now_ =>
      (may now_).imp_right stillPutOff_on.mpr⟩

/-- It does not read the device: it moves to any device of any type. -/
theorem Stood.on {o : Offsets} {s : Settings} {n : Nat} {state : p.State} {m : PublicModel p} {g : Program}
    {r : Records} (stood : Stood o s n state m g r) {D : Type} (driver : device.Device D) (device : D) :
    Stood (p := p.on driver) o s n ⟨state.ifaceState, device, state.sockets⟩ (modelOn m driver) g r :=
  { stood with
    with_ :=
      { stood.with_ with
        reached := reached_on stood.with_.reached driver device
        records := { stood.with_.records with }
        program := { stood.with_.program with tcp := fun h e named => { stood.with_.program.tcp h e named with } }
        table := tcpTableKept_on stood.with_.table driver
        tcpDue := { stood.with_.tcpDue with }
        places := { stood.with_.places with }
        holds := { stood.with_.holds with }
        settings := { stood.with_.settings with }
        answered := { stood.with_.answered with }
        sizes := { stood.with_.sizes with }
        names := stood.with_.names.on driver device }
    settings := stood.settings.on driver device
    starts := { stood.starts with }
    texts := ⟨stood.texts.timed, stood.texts.polls⟩
    link := { stood.link with }
    assigned := fun ethernet => { stood.assigned ethernet with }
    bare := fun ip => { stood.bare ip with }
    routers := { stood.routers with }
    carries := { stood.carries with same := { stood.carries.same with } }
    paths := { stood.paths with waits := pathsWait_on.mp stood.paths.waits }
    datagramPaths := { stood.datagramPaths with }
    messages := stood.messages.on driver device
    stations := stood.stations.on driver device
    stale := ⟨stood.stale.owns, stood.stale.never⟩ }

/-- And back to the device type of the profile. -/
theorem Stood.back {o : Offsets} {s : Settings} {n : Nat} {D : Type} {driver : device.Device D}
    {state : (p.on driver).State} {m : PublicModel (p.on driver)} {g : Program} {r : Records}
    (stood : Stood o s n state m g r) (device : p.D) :
    Stood (p := p) o s n ⟨state.ifaceState, device, state.sockets⟩ (modelBack m) g r :=
  { stood with
    with_ :=
      { stood.with_ with
        reached := reached_back stood.with_.reached device
        records := { stood.with_.records with }
        program := { stood.with_.program with tcp := fun h e named => { stood.with_.program.tcp h e named with } }
        table := tcpTableKept_back (driver := driver) stood.with_.table
        tcpDue := { stood.with_.tcpDue with }
        places := { stood.with_.places with }
        holds := { stood.with_.holds with }
        settings := { stood.with_.settings with }
        answered := { stood.with_.answered with }
        sizes := { stood.with_.sizes with }
        names := stood.with_.names.back device }
    settings := stood.settings.back device
    starts := { stood.starts with }
    texts := ⟨stood.texts.timed, stood.texts.polls⟩
    link := { stood.link with }
    assigned := fun ethernet => { stood.assigned ethernet with }
    bare := fun ip => { stood.bare ip with }
    routers := { stood.routers with }
    carries := { stood.carries with same := { stood.carries.same with } }
    paths := { stood.paths with waits := pathsWait_on.mpr stood.paths.waits }
    datagramPaths := { stood.datagramPaths with }
    messages := stood.messages.back device
    stations := stood.stations.back device
    stale := ⟨stood.stale.owns, stood.stale.never⟩ }

/-- One call from a state that stands, with the step of the model its code made, the step of the run and
the items of what UDP logged in it. -/
structure CallRan (o : Offsets) (s : Settings) (n : Nat) {before after : p.State} (call : PublicCall p before after)
    (m next : PublicModel p) (seen : List (PublicObservation p)) (entries : List (PublicDeviceEntry p.D))
    (calls : List (PublicDeviceCall p.D)) (items : List UdpItem) (g : Program) (r : Records) (step : Step) : Prop where
  stood : Stood o s n before m g r
  saw : call.Saw m next seen
  ordered : call.Ordered m next seen entries calls
  low : call.LowerShown seen
  there : PublicReached p after next
  ran : RunStepOf call step
  items : UdpItemsOf (PublicObservation.udps seen) items

namespace CallRan

variable {o : Offsets} {s : Settings} {n : Nat} {before after : p.State} {call : PublicCall p before after}
  {m next : PublicModel p} {seen : List (PublicObservation p)} {entries : List (PublicDeviceEntry p.D)}
  {calls : List (PublicDeviceCall p.D)} {items : List UdpItem} {g : Program} {r : Records} {step : Step}

/-- The records after the call are the model's after it. -/
theorem records (c : CallRan o s n call m next seen entries calls items g r step) :
    RecordsOf n next (r.and (recordsSeen seen items)) :=
  c.stood.with_.records.step c.ordered.valid c.items

/-- The settings are those of the model after the call. -/
theorem holds (c : CallRan o s n call m next seen entries calls items g r step) : HoldsSettings s next :=
  c.stood.with_.holds.follows c.ordered.valid.follows

theorem starts (c : CallRan o s n call m next seen entries calls items g r step) :
    StartsWithTicks n after.ifaceState.stack.last_now next :=
  c.stood.starts.step (last_now_grows c.stood.with_.reached call) c.ordered.valid.follows (taught_late_of_shown c.low _)

/-- The time TCP has after the call, as `TcpClock` fixes it. -/
def tcpNow (g : Program) (step : Step) : Nat := if setsTcpClock step.call then msOf step.now else g.tcpNow

end CallRan

end StackAccept
