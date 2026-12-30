import DnsEngine.Effect.Lib.Search
import FictionetEngineDns

/-! # What a query costs its lookup and its server -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEffect.Lib

set_option autoImplicit false

namespace DnsResolver

/-- A server at the start of a round: it was not asked in it. -/
def fresh (s : lookup.ServerRow) : lookup.ServerRow := { s with tried := false }

/-- `new_round`: every server is as at the start of a round. -/
theorem new_round_ok {servers after : Slice lookup.ServerRow}
    (run : lookup.new_round servers = ok after) : after.val = servers.val.map fresh :=
  each_row (loop := lookup.new_round_loop)
    (fun s i below => by
      rw [lookup.new_round_loop.eq_def]; simp [show i < Slice.len s by simpa using below, fresh])
    (fun s i past => by
      rw [lookup.new_round_loop.eq_def]; simp [show ¬ i < Slice.len s by simpa using past]) run

/-- `record`: what a query costs its lookup and its server. When every server that may be
asked was asked in this round, a new round starts first. -/
theorem record_ok {row row' : lookup.LookupRow} {servers servers' : Slice lookup.ServerRow}
    {attempts attempts' : Slice lookup.Attempt} {a : lookup.Attempt} {wait : U64} {sends : U32}
    (run : lookup.record row servers attempts a wait sends = ok (row', servers', attempts')) :
    (∃ next : U64, next.val = a.sent.val + wait.val ∧
      row' = { row with
        attempts := row'.attempts, next := next, remaining := row'.remaining, preferred := none
        middle_size_tried := row'.middle_size_tried } ∧
      row'.attempts.val = row.attempts.val + 1 ∧ row.remaining.val = row'.remaining.val + 1 ∧
      ∃ over was udp tcp, lookup.round_over servers row.tcp sends = ok over ∧
        (if over then servers.val.map fresh else servers.val)[a.server.val]? = some was ∧
        servers'.val = (if over then servers.val.map fresh else servers.val).set a.server.val
          { was with
            tried := true, udp_sends := udp, tcp_sends := tcp
            next := if row.tcp then was.next else next } ∧
        udp.val = was.udp_sends.val + (if row.tcp then 0 else 1) ∧
        tcp.val = was.tcp_sends.val + if row.tcp then 1 else 0) ∧
    row.attempts.val < attempts.val.length ∧
      attempts'.val = attempts.val.set row.attempts.val a := by
  simp only [lookup.record] at run
  obtain ⟨⟨_, puts⟩, place, run⟩ := bind_ok_inv run
  obtain ⟨more, plus, run⟩ := bind_ok_inv run
  obtain ⟨left, minus, run⟩ := bind_ok_inv run
  obtain ⟨next, wait_, run⟩ := bind_ok_inv run
  obtain ⟨over, round, run⟩ := bind_ok_inv run
  obtain ⟨servers₁, starts, run⟩ := bind_ok_inv run
  obtain ⟨⟨was, puts'⟩, takes, run⟩ := bind_ok_inv run
  obtain ⟨at_, writes⟩ := slice_index_mut_ok place
  obtain ⟨at_', writes'⟩ := slice_index_mut_ok takes
  have start : servers₁.val = if over then servers.val.map fresh else servers.val := by
    cases over with
    | true => simpa using new_round_ok starts
    | false => cases ok_inj starts; rfl
  have more_ : more.val = row.attempts.val + 1 := by simpa using add_val plus
  have left_ : row.remaining.val = left.val + 1 := by simpa using sub_val minus
  have next_ := add_val wait_
  refine ⟨⟨next, next_, ?_⟩, ?_⟩
  · cases tcp : row.tcp <;> simp only [tcp, Bool.false_eq_true, ↓reduceIte] at run <;>
      obtain ⟨count, adds, run⟩ := bind_ok_inv run
    · split at run <;> cases ok_inj run <;>
        refine ⟨rfl, more_, left_, over, was, count, was.tcp_sends, tcp ▸ round,
          start ▸ at_', ?_, ?_, rfl⟩
      all_goals first
        | rw [writes', start]; rfl
        | simpa using add_val adds
    · cases ok_inj run
      refine ⟨rfl, more_, left_, over, was, was.udp_sends, count, tcp ▸ round,
        start ▸ at_', ?_, rfl, ?_⟩
      · rw [writes', start]; rfl
      · simpa using add_val adds
  · refine ⟨(List.getElem?_eq_some_iff.mp at_).1, ?_⟩
    rw [← writes]
    cases tcp : row.tcp <;> simp only [tcp, Bool.false_eq_true, ↓reduceIte] at run <;>
      obtain ⟨count, adds, run⟩ := bind_ok_inv run
    · split at run <;> cases ok_inj run <;> rfl
    · cases ok_inj run; rfl

end DnsResolver
