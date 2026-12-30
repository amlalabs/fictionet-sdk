import DnsEngine.Lemmas.Resolver.RoomSpend
import DnsEngine.Effect.Reply.Replied
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.RetryClassic
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Lookup.LeaveRound
import DnsEngine.Effect.Retry.RemoveServer
import DnsEngine.Effect.Retry.ConsumeAttempt
import DnsEngine.Effect.Retry.ServerFault
import DnsEngine.Effect.Rtt.RecordRtt
import DnsEngine.Effect.Reply.AgainOverTcp
import DnsEngine.Effect.Reply.AgainClassic
import DnsEngine.Effect.Reply.TakeReply

/-! # A reply keeps the room -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverRoom

open DnsResolverInv DnsResolverLog DnsResolverRecord

variable {B : Type} {L S A C Q P X R : Usize} {m : Nat} {s s' : Dns L S A C Q P X}

/-- `restart` keeps the room and where its lookup is. -/
theorem restart_room {at_ slot : Usize} (h : Room m 0 s) (hp : LivePos s at_ slot)
    (run : retry.Dns.restart s slot = ok s') : Room m 0 s' ∧ LivePos s' at_ slot := by
  cases (DnsEffect.Retry.restart_effect s s' slot).mp run with
  | run clear read =>
    cases (DnsEffect.Tick.clear_queries_effect s _ slot).mp clear with
    | none => exact ⟨h.row read, hp⟩
    | dropped _ _ drop => exact ⟨(h.shorter (drop_where_shorter _ drop)).row read, hp⟩

theorem retry_classic_room {at_ slot : Usize} (h : Room m 0 s) (hp : LivePos s at_ slot)
    (run : retry.Dns.retry_classic s slot = ok s') : Room m 0 s' := by
  cases (DnsEffect.Retry.retry_classic_effect s s' slot).mp run with
  | run restart read spend =>
    obtain ⟨h1, hp1⟩ := restart_room h hp restart
    exact spend_room (h1.row read) hp1 spend

theorem retry_tcp_room {at_ slot server : Usize} (h : Room m 0 s) (hp : LivePos s at_ slot)
    (run : retry.Dns.retry_tcp s slot server = ok s') : Room m 0 s' := by
  cases (DnsEffect.Retry.retry_tcp_effect s s' slot server).mp run with
  | run restart read _ spend =>
    obtain ⟨h1, hp1⟩ := restart_room h hp restart
    exact spend_room (h1.row read) hp1 spend

theorem remove_server_room {at_ slot server : Usize} (h : Room m 0 s) (hp : LivePos s at_ slot)
    (run : retry.Dns.remove_server s at_ slot server = ok s') : Room m 0 s' := by
  cases (DnsEffect.Retry.remove_server_effect s s' at_ slot server).mp run with
  | noServers _ _ finish => exact finish_room h hp.1 finish
  | @removed _ row tried _ _ read _ _ _ leave spend =>
    refine spend_room (h.row read ?_) hp spend
    have hrow : (DnsEffect.Retry.removeServerRow row tried s.now).remaining = row.remaining := by
      unfold DnsEffect.Retry.removeServerRow; split <;> rfl
    rw [hrow]
    cases (DnsEffect.Lookup.leave_round_effect _ row server).mp leave <;> rfl

theorem server_fault_room {at_ slot server : Usize} {route : Route} {id : U16} (h : Room m 0 s)
    (hp : LivePos s at_ slot) (run : retry.Dns.server_fault s at_ slot server route id = ok s') :
    Room m 0 s' := by
  cases (DnsEffect.Retry.server_fault_effect s s' at_ slot server route id).mp run with
  | ended remove => exact remove_server_room h hp remove
  | kept remove _ consume =>
    cases (DnsEffect.Retry.consume_attempt_effect _ s' slot route id).mp consume with
    | run read _ => exact (remove_server_room h hp remove).row read

theorem record_rtt_room {slot : Usize} {route : Route} (h : Room m 0 s)
    (run : rtt.Dns.record_rtt s slot route = ok s') : Room m 0 s' := by
  cases (DnsEffect.Rtt.record_rtt_effect s s' slot route).mp run with
  | tcp => exact h
  | noMean => exact h
  | remembered _ remember =>
    cases (DnsEffect.Rtt.remember_effect _ _ _ _ _).mp remember <;> exact h.same

/-- `Dns::take_reply` keeps the room. -/
theorem take_reply_room {inst : message.Octets B} {at_ : Usize} {route : Route}
    {msg : message.Message B R} {t : reply.Taken} (h : Room m 0 s)
    (run : reply.Dns.take_reply inst s at_ route msg = ok (t, s')) : Room m 0 s' := by
  match (DnsEffect.Reply.take_reply_effect inst s at_ route msg t s').mp run with
  | .unlisted .. => exact h
  | .unslotted .. => exact h
  | .truncated (pick := pick) (finish := finish) .. => exact finish_room h pick.listed finish
  | .over_tcp (pick := pick) (again := again) .. =>
    match (DnsEffect.Reply.again_over_tcp_effect s at_ _ _ t s').mp again with
    | .ended (finish := finish) .. => exact finish_room h pick.listed finish
    | .again (tcp := tcp) .. => exact retry_tcp_room h ⟨pick.listed, pick.slot_eq⟩ tcp
  | .classic (pick := pick) (again := again) .. =>
    match (DnsEffect.Reply.again_classic_effect s at_ _ _ t s').mp again with
    | .again (s1 := s1) (classic := classic) (replied := replied) .. =>
      have h1 := retry_classic_room h ⟨pick.listed, pick.slot_eq⟩ classic
      cases (DnsEffect.Reply.replied_effect s1 s' _ _).mp replied with
      | stamped _ read _ => exact h1.row read
      | skipped => exact h1
    | .ended (finish := finish) .. => exact finish_room h pick.listed finish
  | .fault_kept (pick := pick) (fault := fault) .. =>
    exact server_fault_room h ⟨pick.listed, pick.slot_eq⟩ fault
  | .fault_ended (pick := pick) (fault := fault) .. =>
    exact server_fault_room h ⟨pick.listed, pick.slot_eq⟩ fault
  | .answer (rtt := rtt) .. => exact record_rtt_room h rtt

end DnsResolverRoom
