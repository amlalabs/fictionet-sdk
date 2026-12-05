import DnsEngine.Lemmas.Resolver.TickHelpers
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

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverInv

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Usize}

/-! ## A reply -/

/-- `replied` writes only a row's `server_next`. -/
theorem replied_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (reply.Dns.replied s slot server) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Reply.replied_effect s s' slot server).mp h' with
  | .stamped (read := read) .. =>
      exact h.withRow read ⟨rfl, rfl, rfl⟩ (SameCount.refl' rfl rfl rfl rfl rfl)
  | .skipped .. => exact h

theorem restart_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.restart s slot) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Retry.restart_effect s s' slot).mp h' with
  | .run (s1 := s1) (clear := clear) (read := read) .. =>
    exact (clear_queries_inv s slot h s1 clear).withRow read ⟨rfl, rfl, rfl⟩ (SameCount.refl' rfl rfl rfl rfl rfl)

theorem retry_classic_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_classic s slot) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Retry.retry_classic_effect s s' slot).mp h' with
  | .run (s1 := s1) (row := row) (restart := restart) (read := read) (spend := spend) .. =>
    exact spend_inv _ slot ((restart_inv s slot h s1 restart).withRow
      (row' := DnsEffect.Retry.classic row) read ⟨rfl, rfl, rfl⟩
      (SameCount.refl' rfl rfl rfl rfl rfl)) s' spend

theorem retry_tcp_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.retry_tcp s slot server) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Retry.retry_tcp_effect s s' slot server).mp h' with
  | .run (s1 := s1) (row := row) (keep := keep) (restart := restart) (read := read) (spend := spend) .. =>
    exact spend_inv _ slot ((restart_inv s slot h s1 restart).withRow
      (row' := DnsEffect.Retry.retryTcpRow row (DnsEffect.Retry.retryTcpPreferred keep server))
      read ⟨rfl, rfl, rfl⟩ (SameCount.refl' rfl rfl rfl rfl rfl)) s' spend

theorem leave_round_same (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameKey p) := by
  intro p' h
  cases (DnsEffect.Lookup.leave_round_effect p p' server).mp h <;> exact ⟨rfl, rfl, rfl⟩

theorem leave_round_count (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (SameCount p) := by
  intro p' h
  cases (DnsEffect.Lookup.leave_round_effect p p' server).mp h <;> exact (SameCount.refl' rfl rfl rfl rfl rfl)

theorem remove_server_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : Inv cfg d s) :
    Ok (retry.Dns.remove_server s at_ slot server) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Retry.remove_server_effect s s' at_ slot server).mp h' with
  | .noServers (finish := finish) .. => exact finish_inv s at_ _ h no_servers_ok s' finish
  | .removed (p := p) (row := row) (tried := tried) (bit := bit) (read := read) (leave := leave)
      (spend := spend) .. =>
    have hk : SameKey row (DnsEffect.Retry.removeServerRow row tried s.now) := by
      unfold DnsEffect.Retry.removeServerRow; split <;> exact ⟨rfl, rfl, rfl⟩
    have hc : SameCount row (DnsEffect.Retry.removeServerRow row tried s.now) := by
      unfold DnsEffect.Retry.removeServerRow; split <;> exact (SameCount.refl' rfl rfl rfl rfl rfl)
    have hk1 : SameKey p row := leave_round_same (DnsEffect.Retry.removeServerMark p bit) server row leave
    have hc1 : SameCount p row := SameCount.trans (q := DnsEffect.Retry.removeServerMark p bit)
      (SameCount.refl' rfl rfl rfl rfl rfl)
      (leave_round_count (DnsEffect.Retry.removeServerMark p bit) server row leave)
    exact spend_inv _ slot (h.withRow read (hk1.trans hk) (hc1.trans hc)) s' spend

theorem consume_attempt_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (id : U16) (h : Inv cfg d s) :
    Ok (retry.Dns.consume_attempt s slot route id) (Inv cfg d) := by
  intro s' h'
  cases (DnsEffect.Retry.consume_attempt_effect s s' slot route id).mp h' with
  | run read _ => exact h.withRow read ⟨rfl, rfl, rfl⟩ (SameCount.refl' rfl rfl rfl rfl rfl)

theorem server_fault_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16)
    (h : Inv cfg d s) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (Inv cfg d) := by
  intro s' h'
  match (DnsEffect.Retry.server_fault_effect s s' at_ slot server route id).mp h' with
  | .ended (remove := remove) .. => exact remove_server_inv s at_ slot server h s' remove
  | .kept (s1 := s1) (remove := remove) (consume := consume) .. =>
    exact consume_attempt_inv s1 slot route id (remove_server_inv s at_ slot server h s1 remove)
      s' consume

theorem record_rtt_inv {cfg : Config P X} {d : List (U16 × U16)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (h : Inv cfg d s) :
    Ok (rtt.Dns.record_rtt s slot route) (Inv cfg d) := by
  intro s' h'
  cases (DnsEffect.Rtt.record_rtt_effect s s' slot route).mp h' with
  | tcp => exact h
  | noMean => exact h
  | remembered _ remember =>
    cases (DnsEffect.Rtt.remember_effect _ _ _ _ _).mp remember with
    | fits => exact h.same rfl rfl rfl rfl
    | full => exact h.same rfl rfl rfl rfl

/-- `Dns::take_reply` keeps the invariant. -/
theorem take_reply_inv {cfg : Config P X}
    {d : List (U16 × U16)} (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize)
    (route : Route) (msg : message.Message B R) (h : Inv cfg d s) :
    Ok (reply.Dns.take_reply inst s at_ route msg) (fun r => Inv cfg d r.2) := by
  rintro ⟨t, s'⟩ h'
  match (DnsEffect.Reply.take_reply_effect inst s at_ route msg t s').mp h' with
  | .unlisted .. => exact h
  | .unslotted .. => exact h
  | .truncated (finish := finish) .. => exact finish_inv s at_ _ h truncated_ok s' finish
  | .over_tcp (slot := slot) (server := server) (again := again) .. =>
    match (DnsEffect.Reply.again_over_tcp_effect s at_ slot server t s').mp again with
    | .ended (finish := finish) .. => exact finish_inv s at_ _ h truncated_ok s' finish
    | .again (tcp := tcp) .. => exact retry_tcp_inv s slot server h s' tcp
  | .classic (slot := slot) (server := server) (again := again) .. =>
    match (DnsEffect.Reply.again_classic_effect s at_ slot server t s').mp again with
    | .again (s1 := s1) (classic := classic) (replied := replied) .. =>
      exact replied_inv s1 slot server (retry_classic_inv s slot h s1 classic) s' replied
    | .ended (finish := finish) .. => exact finish_inv s at_ _ h edns_unavailable_ok s' finish
  | .fault_kept (fault := fault) .. => exact server_fault_inv s at_ _ _ route _ h s' fault
  | .fault_ended (fault := fault) .. => exact server_fault_inv s at_ _ _ route _ h s' fault
  | .answer (rtt := rtt) .. => exact record_rtt_inv s _ route h s' rtt

end DnsResolverInv
