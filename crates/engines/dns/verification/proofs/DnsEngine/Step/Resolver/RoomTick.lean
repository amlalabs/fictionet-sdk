import DnsEngine.Lemmas.Resolver.RoomSpend
import DnsEngine.Lemmas.Resolver.TickInv
import DnsEngine.Effect.Wake.Outstanding
import DnsEngine.Effect.Tick.CloseIfIdle
import DnsEngine.Effect.Tick.CloseIdle
import DnsEngine.Effect.Tick.Tick

/-! # A tick keeps the room

`finish` stores the failure in the place the lookup kept, and every other
output of a tick is stored after `Dns::room` said there is a place. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open fictionet_core.addresses

namespace DnsResolverRoom

open DnsResolverInv DnsResolverLog DnsResolverRecord

variable {L S A C Q P X : Usize} {m : Nat} {s s' : Dns L S A C Q P X}

theorem expire_room {at_ : Usize} {b : Bool} (h : Room m 0 s)
    (hat : at_.val < s.lookups.count.val) (run : tick.Dns.expire s at_ = ok (b, s')) :
    Room m 0 s' := by
  match (DnsEffect.Tick.expire_effect s s' at_ b).mp run with
  | .outside .. => exact h
  | .timeout (finish := finish) .. => exact finish_room h hat finish
  | .exhausted (finish := finish) .. => exact finish_room h hat finish
  | .kept .. => exact h

private theorem advance_steps_room {at_ : Usize} (steps : DnsEffect.Tick.AdvanceSteps s at_ s')
    (h : Room m 0 s) : Room m 0 s' := by
  induction steps with
  | done => exact h
  | left within expire _ ih => exact ih (expire_room h within expire)
  | kept within expire _ _ ih => exact ih (expire_room h within expire)

theorem advance_room {elapsed : U64} (h : Room m 0 s)
    (run : tick.Dns.advance s elapsed = ok s') : Room m 0 s' := by
  cases (DnsEffect.Tick.advance_effect s s' elapsed).mp run with
  | run _ walk _ => exact (advance_steps_room walk h.same).same

/-- `send` pays two credits for its unit of work and takes one place. -/
theorem send_room {at_ slot server : Usize} {route : Route} {draw : Draw} {delay : U64}
    {all_in : Bool} (h : Room m 1 s) (hp : LivePos s at_ slot)
    (run : tick.Dns.send s slot server route draw delay all_in = ok s') : Room m 0 s' := by
  match (DnsEffect.Tick.send_effect s s' slot server route draw delay all_in).mp run with
  | .outside out => exact absurd (livePos_row h.slots hp).1 out
  | .sent (read := read) (record := record) (charge := charge) (touch := touch)
      (enqueue := enqueue) .. =>
    have work := ((DnsEffect.Lookup.record_effect _ _ _ _ _ _ _).mp record).counts.work
    have kept := ((DnsEffect.Tick.touch_effect _ _ _).mp touch).same
    refine Room.enqueue (Room.same (h.spent hp read work charge) ?_ ?_ ?_) enqueue
    · exact kept .output (by decide)
    · exact kept .lookups (by decide)
    · exact kept .clientCredits (by decide)

/-- `start_open` pays two credits for its unit of work and takes one place. -/
theorem start_open_room {at_ slot : Usize} {loc remote : Endpoint} (h : Room m 1 s)
    (hp : LivePos s at_ slot) (run : tick.Dns.start_open s slot loc remote = ok s') :
    Room m 0 s' := by
  match (DnsEffect.Tick.start_open_effect s s' slot loc remote).mp run with
  | .opened (row := row) (rem := rem) (cost := cost) (enqueue := enqueue) ..
  | .full (row := row) (rem := rem) (cost := cost) (enqueue := enqueue) .. =>
    have paid := h.spent (row' := { row with remaining := rem }) hp cost.read
      (u32_pred cost.take) cost.charge
    exact Room.enqueue paid.same enqueue

theorem service_udp_room {at_ slot : Usize} {all_in b : Bool} (h : Room m 0 s)
    (room : Dns.room s = ok true) (hp : LivePos s at_ slot)
    (run : tick.Dns.service_udp s at_ slot all_in = ok (b, s')) : Room m 0 s' := by
  match (DnsEffect.Tick.service_udp_effect s s' at_ slot all_in b).mp run with
  | .exhausted (finish := finish) .. => exact finish_room h hp.1 finish
  | .later (read := read) .. => exact h.row read
  | .noDraw .. => exact h
  | .noRoute .. => exact h.same
  | .sent (send := send) .. => exact send_room (h.one room) hp send

theorem service_tcp_room {at_ slot : Usize} {all_in b : Bool} (h : Room m 0 s)
    (room : Dns.room s = ok true) (hp : LivePos s at_ slot)
    (run : tick.Dns.service_tcp s at_ slot all_in = ok (b, s')) : Room m 0 s' := by
  match (DnsEffect.Tick.service_tcp_effect s s' at_ slot all_in b).mp run with
  | .noDraw .. => exact h
  | .noRoute .. => exact h.same
  | .sent (send := send) .. => exact send_room (h.one room) hp send
  | .wait .. => exact h
  | .opens (start := start) .. => exact start_open_room (h.one room) hp start
  | .exhausted (finish := finish) .. => exact finish_room h hp.1 finish

theorem service_one_room {at_ : Usize} {b : Bool} (h : Room m 0 s)
    (hat : at_.val < s.lookups.count.val) (run : tick.Dns.service_one s at_ = ok (b, s')) :
    Room m 0 s' := by
  match (DnsEffect.Tick.service_one_effect s s' at_ b).mp run with
  | .outside .. => exact h
  | .waiting .. => exact h
  | .full .. => exact h
  | .noServers (finish := finish) .. => exact finish_room h hat finish
  | .tcp (find := find) (ready := ready) (serve := serve) .. =>
    exact service_tcp_room h ready.room ⟨hat, find⟩ serve
  | .udp (find := find) (ready := ready) (serve := serve) .. =>
    exact service_udp_room h ready.room ⟨hat, find⟩ serve

private theorem service_steps_room {at_ : Usize} (steps : DnsEffect.Tick.ServiceSteps s at_ s')
    (h : Room m 0 s) : Room m 0 s' := by
  induction steps with
  | done => exact h
  | left within serve _ ih => exact ih (service_one_room h within serve)
  | kept within serve _ _ ih => exact ih (service_one_room h within serve)

theorem outstanding_room {key : U64} {b : Bool} (h : Room m 0 s)
    (run : wake.Dns.outstanding s key = ok (b, s')) : Room m 0 s' := by
  cases (DnsEffect.Wake.outstanding_effect s key (b, s')).mp run with
  | lookup => exact h
  | queued _ scan => exact h.shorter (queue_any_shorter _ scan)

theorem close_if_idle_room {at_ : Usize} {b : Bool} (h : Room m 0 s)
    (run : tick.Dns.close_if_idle s at_ = ok (b, s')) : Room m 0 s' := by
  match (DnsEffect.Tick.close_if_idle_effect s s' at_ b).mp run with
  | .outside .. => exact h
  | .early .. => exact h
  | .active .. => exact h
  | .awaited .. => exact h
  | .busy (outstanding := outstanding) .. => exact outstanding_room h outstanding
  | .full (outstanding := outstanding) .. => exact outstanding_room h outstanding
  | .closed (outstanding := outstanding) (room := room) (enqueue := enqueue) .. =>
    exact Room.enqueue ((outstanding_room h outstanding).one room).same enqueue

private theorem close_idle_steps_room {at_ : Usize}
    (steps : DnsEffect.Tick.CloseIdleSteps s at_ s') (h : Room m 0 s) : Room m 0 s' := by
  induction steps with
  | done => exact h
  | closed _ close _ ih => exact ih (close_if_idle_room h close)
  | kept _ close _ _ ih => exact ih (close_if_idle_room h close)

/-- A tick keeps the room. -/
theorem tick_room {elapsed : U64} (h : Room m 0 s) (run : tick.Dns.tick s elapsed = ok s') :
    Room m 0 s' := by
  cases (DnsEffect.Tick.tick_effect s s' elapsed).mp run with
  | run advance service closeIdle =>
    exact close_idle_steps_room ((DnsEffect.Tick.close_idle_effect _ _).mp closeIdle)
      (service_steps_room ((DnsEffect.Tick.service_effect _ _).mp service) (advance_room h advance))

end DnsResolverRoom
