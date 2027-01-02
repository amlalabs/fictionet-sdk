import StackProofs.Top.Accept.FinalStands
import StackProofs.Top.Accept.ListenerLinkedTable
import StackProofs.Top.Accept.TcpLeavingCalls
import StackProofs.Top.Glue.ListenerStepCall
import StackProofs.Top.Glue.PollTcpNoRoom

/-! # What stands between two calls, over a write of which socket of a listener comes next

A call on a listener is a run of calls on one socket and of such writes. A write is no call of the program, and changes
one field of one TCP entry. So all that stands before it stands after it, with the ledger that has the write
(`Stands.linked`).

Nothing here is a clause of the whole-stack statement. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack

set_option autoImplicit false

namespace StackAccept

open StackGlue.Poll

variable {p : PublicProfile} {o : Offsets} {s : Settings} {n : Nat} {before : p.State} {m : PublicModel p} {g : Program}
  {r : Records} {h : sockets.TcpHandle} {next : Option sockets.TcpHandle} {table : p.TcpTable}

theorem StandsWith.linked (stands : StandsWith o s n before m g r) (tagged : ∀ k, next = some k → k.tag ≠ 0#u64)
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table) :
    StandsWith o s n (before.withTcp table) m { g with follows := put g.follows h next } r := by
  have entries := (tcp_set_next_kept ran).entries
  have frame := fun slot => tcpSockets_set_next_frame p.storage.tcpEntries slot ran
  have leaving := stands.leaving.step (.set_next ran)
  obtain ⟨last, rfl⟩ : ∃ last, table = { before.sockets.tcp with entries := last } := ⟨_, set_next_only ran⟩
  exact { stands with
    reached := stands.reached.tcpFacade rfl
    program := stands.program.tcp_linked ran
    table := stands.reached.tcpTableKept_listener stands.table (.single (.next tagged ran))
    tcpDue := { stands.tcpDue with }
    places := { stands.places with
      reaches := fun es read => by
        obtain ⟨_, _, was, -⟩ := p.storage.tcpEntries before.sockets.tcp.entries
        obtain ⟨_, now, length, -⟩ := entries _ was
        obtain rfl := Library.ok_inj (now.symm.trans read)
        exact length ▸ stands.places.reaches _ was }
    settings := { stands.settings with given := { stands.settings.given with } }
    lent := fun k some_ => (stands.lent k some_).imp_right fun ⟨loan, is, written, room⟩ =>
      ⟨loan, is, written, room.of_frame (frame loan.slot)⟩
    leaving
    names := { stands.names with }
    sizes := { stands.sizes with }
    dials := stands.dials.same rfl
    answered := { stands.answered with }
    made := { stands.made with } }

theorem Stood.linked (stood : Stood o s n before m g r) (tagged : ∀ k, next = some k → k.tag ≠ 0#u64)
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp before.sockets.tcp h next = ok table) :
    Stood o s n (before.withTcp table) m { g with follows := put g.follows h next } r := by
  have with_ := stood.with_.linked tagged ran
  obtain ⟨last, rfl⟩ : ∃ last, table = { before.sockets.tcp with entries := last } := ⟨_, set_next_only ran⟩
  exact { stood with
    with_
    settings := { stood.settings with addrs := { stood.settings.addrs with } }
    tcp := { inTime := { stood.tcp.inTime with }, dials := stood.tcp.dials.same rfl }
    texts := { stood.texts with }
    link := { stood.link with }
    messages := { stood.messages with
      changed := { stood.messages.changed with }
      since := fun polls some_ plain =>
        have ⟨asked, gone, left, since, rest⟩ := stood.messages.since polls some_ { plain with }
        ⟨asked, gone, left, since.mono (.refl _) rfl le_rfl, rest⟩ }
    cause := { stood.cause with ledger := { stood.cause.ledger with } }
    paths := { stood.paths with }
    datagramPaths := { stood.datagramPaths with }
    stale := ⟨stood.stale.owns, stood.stale.never⟩
    assigned := fun ethernet => { stood.assigned ethernet with }
    bare := fun ip => { stood.bare ip with }
    stations := { stood.stations with named := { stood.stations.named with } }
    frameClocks := { stood.frameClocks with }
    limits := fun d dialled quiet => { stood.limits d dialled quiet with } }

/-- **A write of which socket of a listener comes next keeps all that stands between two calls.** -/
theorem Stands.linked {iface : p.Iface} {set : p.Sockets} (stands : Stands o s n iface set g r)
    (tagged : ∀ k, next = some k → k.tag ≠ 0#u64)
    (ran : sockets.tcp_calls.TcpSockets.set_next p.tcp set.tcp h next = ok table) :
    Stands o s n iface { set with tcp := table } { g with follows := put g.follows h next } r :=
  let ⟨dev, m, stood⟩ := stands
  ⟨dev, m, stood.linked tagged ran⟩

end StackAccept
