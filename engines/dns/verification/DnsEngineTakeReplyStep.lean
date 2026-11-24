import FictionetEngineDns
import Queue
import DnsProtoSpec
import DnsEngineTakeReplyRetry
import DnsEngineTakeReplyFault
import DnsEngineTakeReplyServer

/-! # The reply step's branches, one spec each

`reply::Dns::take_reply` reads the matched lookup's row, the server the reply
came from (`route_server`) and the header's decision (`classify_header`), then
takes one branch. `take_reply_unfold` names that dispatch; the other specs
are its callers' results: `again_over_tcp` (`retryTcp` at the server that
truncated), `again_classic` (`retryClassic`, or the end of the lookup where
it may not fall back), and `server_fault` (`removeServer` then
`consumeAttempt`, or the end of the lookup with no other live server). -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyStep

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

/-- The dispatch of `take_reply` on the lookup at position `at_` in slot
`slot`, the reply's server `k` and the header's decision `act`. -/
theorem take_reply_unfold {B : Type} {L S A C Q P X R : Std.Usize}
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (at_ slot k : Std.Usize)
    (route : Route) (msg : message.Message B R) (p : Pending S A) (act : reply.HeaderAction)
    (hat : at_.val < self.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hrs : reply.Dns.route_server self slot route = ok k)
    (hcls : reply.classify_header octInst p route msg = ok act) :
    reply.Dns.take_reply octInst self at_ route msg = (match act with
      | .Truncated => do
          let s ← tick.Dns.finish self at_ Failure.Truncated
          ok (reply.Taken.Ended, s)
      | .Tcp => reply.Dns.again_over_tcp self at_ slot k
      | .EdnsFailure => reply.Dns.again_classic self at_ slot
      | .ServerFault => do
          let i ← message.Message.id octInst msg
          let s ← retry.Dns.server_fault self at_ slot k route i
          if s.lookups.count = self.lookups.count then ok (reply.Taken.Again, s)
          else ok (reply.Taken.Ended, s)
      | .Answer => do
          let s ← rtt.Dns.record_rtt self slot route
          ok (reply.Taken.Answer, s)) := by
  obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have hge : ¬ (at_ >= self.lookups.count) := by scalar_tac
  have hgeL : ¬ (slot >= L) := by scalar_tac
  unfold reply.Dns.take_reply
  simp only [hge, ↓reduceIte, hslot, hgeL, hrs, hidx, hcls, bind_ok, bind_tc_ok]

/-- `again_over_tcp` at a server of the lookup: `retryTcp` there. -/
theorem again_over_tcp_spec {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A) (xs : List Queued)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 0 < p.remaining.val → 2 ≤ self.client_credits.val)
    (hk : k.val < (if p.request.server_count < S then p.request.server_count else S).val) :
    reply.Dns.again_over_tcp self at_ slot k =
      (do let s ← retry.Dns.retry_tcp self slot k; ok (reply.Taken.Again, s)) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have hn : ¬ (k >= (if p.request.server_count < S then p.request.server_count else S)) := by
    scalar_tac
  unfold reply.Dns.again_over_tcp
  simp only [hidx, bind_ok, bind_tc_ok, DnsEngineTakeReplyServer.server_count_spec, hn,
    ↓reduceIte]

/-- `again_classic`: `retryClassic` when the lookup sent OPT and may go on
without it; otherwise the lookup ends (`EdnsUnavailable`). -/
theorem again_classic_spec {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X)
    (at_ slot : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) :
    reply.Dns.again_classic self at_ slot =
      (if p.edns = true ∧ p.request.edns = .Optional then
        (do let s ← retry.Dns.retry_classic self slot; ok (reply.Taken.Again, s))
      else
        (do let s ← tick.Dns.finish self at_ Failure.EdnsUnavailable; ok (reply.Taken.Ended, s))) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  unfold reply.Dns.again_classic
  simp only [hidx, bind_ok, bind_tc_ok]
  cases hm : p.request.edns <;> cases he : p.edns <;> simp

/-- `server_fault` for server `k`: with another live server, the server is
removed and the answered transmission leaves the row, the lookup stays in
the list; with none, the lookup ends with `NoServers`. -/
theorem server_fault_spec {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (route : Route) (id : Std.U16) (p : Pending S A)
    (xs : List Queued)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hat : at_.val < self.lookups.count.val) (hcnt : self.lookups.count.val ≤ L.val)
    (hac : p.attempt_count.val ≤ A.val) (hk : k.val < 64) (hrc : p.round_count.val ≤ S.val)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 2 * p.remaining.val + 1 ≤ self.client_credits.val) :
    ((∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      ∃ mask round rc rem cred arr cnt, retry.Dns.server_fault self at_ slot k route id =
        ok { self with
              client_credits := cred,
              lookups := { self.lookups with
                rows := Aeneas.Std.Array.set self.lookups.rows slot
                  { p with
                    removed := mask, round := round, round_count := rc, next := self.now,
                    preferred := none, remaining := rem, attempts := arr,
                    attempt_count := cnt } } } ∧
        mask.val = p.removed.val ||| 2 ^ k.val) ∧
    ((¬ ∃ j, j < (if p.request.server_count < S then p.request.server_count else S).val ∧
        j ≠ k.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)) →
      ∃ self', retry.Dns.server_fault self at_ slot k route id = ok self' ∧
        self'.lookups.count.val = self.lookups.count.val - 1) := by
  obtain ⟨hlive, hnone⟩ := DnsEngineTakeReplyFault.remove_server_spec self at_ slot k p hrow hk hrc
    (fun h => by omega)
  refine ⟨fun hex => ?_, fun hnot => ?_⟩
  · obtain ⟨mask, round, rc, rem, cred, hrm, hmask, -, -⟩ := hlive hex
    let p1 : Pending S A := { p with
      removed := mask, round := round, round_count := rc, next := self.now,
      preferred := none, remaining := rem }
    have hrow1 := DnsEngineTakeReplyRetry.set_get self.lookups.rows slot p p1 hrow
    let s1 : Dns L S A C Q P X := { self with
      client_credits := cred,
      lookups := { self.lookups with rows := Aeneas.Std.Array.set self.lookups.rows slot p1 } }
    obtain ⟨cnt, arr, hca⟩ := DnsEngineTakeReplyFault.consume_attempt_spec s1 slot route id p1 hrow1
    refine ⟨mask, round, rc, rem, cred, arr, cnt, ?_, hmask⟩
    unfold retry.Dns.server_fault
    have hrm' : retry.Dns.remove_server self at_ slot k = ok s1 := hrm
    have hc : s1.lookups.count = self.lookups.count := rfl
    simp only [hrm', bind_ok, bind_tc_ok, hc, ↓reduceIte, hca, s1, p1,
      DnsEngineTakeReplyRetry.set_set]
  · obtain ⟨self', hfin, -, -, -, -, -, -, hc', -⟩ := DnsEngineTakeReplyRetry.finish_spec self at_
      slot Failure.NoServers p xs hslot hrow hat hcnt hac hout hcred
    refine ⟨self', ?_, hc'⟩
    have hne : ¬ (self'.lookups.count = self.lookups.count) := by
      intro h; have := congrArg UScalar.val h; omega
    unfold retry.Dns.server_fault
    simp only [hnone hnot, hfin, bind_ok, bind_tc_ok, hne, ↓reduceIte]

end DnsEngineTakeReplyStep
