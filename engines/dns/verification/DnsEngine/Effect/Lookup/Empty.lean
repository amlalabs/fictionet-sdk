import FictionetEngineDns

/-! # `lookup::empty`, the one place proofs read it

A row no lookup holds (`Blank`): a zero request for the root name, every
table cleared, every count and clock `0`, every flag off. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Lookup

variable {S A : Usize}

/-- A row no lookup holds. -/
structure Blank (e : Pending S A) : Prop where
  handle : e.request.handle = 0#u64
  qname : e.request.question.name = names.Name.ROOT
  qtype : e.request.question.qtype = 0#u16
  qclass : e.request.question.qclass = 0#u16
  servers : e.request.servers = Array.repeat S Endpoint.ZERO
  server_count : e.request.server_count = 0#usize
  sources : e.request.sources = Array.repeat S Address.ZERO
  deadline : e.request.deadline = 0#u64
  tcp_first : e.request.tcp_first = false
  request_edns : e.request.edns = EdnsMode.Off
  current : e.current = names.Name.ROOT
  attempts : e.attempts = Array.repeat A Attempt.ZERO
  attempt_count : e.attempt_count = 0#usize
  removed : e.removed = 0#u64
  round : e.round = Array.repeat S 0#u8
  round_count : e.round_count = 0#usize
  sent : e.sent = Array.repeat A Sent.ZERO
  sent_count : e.sent_count = 0#usize
  udp_sends : e.udp_sends = Array.repeat S 0#u32
  tcp_sends : e.tcp_sends = Array.repeat S 0#u32
  next : e.next = 0#u64
  server_next : e.server_next = Array.repeat S 0#u64
  remaining : e.remaining = 0#u32
  tcp : e.tcp = false
  edns : e.edns = false
  udp_size : e.udp_size = 0#u16
  middle_size_tried : e.middle_size_tried = false
  preferred : e.preferred = none

/-- The effect of `lookup::empty`: the row it answers is `Blank`. -/
theorem empty_spec : ∃ e : Pending S A, lookup.empty S A = ok e ∧ Blank e := by
  unfold lookup.empty
  refine ⟨_, rfl, ?_⟩
  exact
    { handle := rfl
      qname := rfl
      qtype := rfl
      qclass := rfl
      servers := rfl
      server_count := rfl
      sources := rfl
      deadline := rfl
      tcp_first := rfl
      request_edns := rfl
      current := rfl
      attempts := rfl
      attempt_count := rfl
      removed := rfl
      round := rfl
      round_count := rfl
      sent := rfl
      sent_count := rfl
      udp_sends := rfl
      tcp_sends := rfl
      next := rfl
      server_next := rfl
      remaining := rfl
      tcp := rfl
      edns := rfl
      udp_size := rfl
      middle_size_tried := rfl
      preferred := rfl }

end DnsEffect.Lookup
