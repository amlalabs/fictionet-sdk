import FictionetEngineDns
import Queue
import Dns.Facts.ProtoSpec
import Dns.Spec.Resolver
import DnsEngine.Lemmas.Resolver.UdpRoute
import DnsEngine.Lemmas.Resolver.Select
import DnsEngine.Lemmas.Resolver.LookupValid
import DnsEngine.Record.Clause.Expire
import DnsEngine.Effect.Tick.Expire
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Lemmas.Resolver.ReplyLookup
import DnsEngine.Effect.TakeReply.Header
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.TakeReply.Fault
import DnsEngine.Effect.TakeReply.Rtt
import DnsEngine.Effect.TakeReply.Server
import DnsEngine.Effect.Reply.TakeReply
import DnsEngine.Lemmas.Resolver.TakeReplyFacts
import DnsEngine.Record.Clause.Reply
import DnsEngine.Record.Notation

/-! # The client's reply step, `reply::Dns::take_reply`, against `rfc/dns`

`take_reply_rfc` is the top theorem of the reply path that follows
`reply_lookup` (`DnsEngineReplyLookup.reply_lookup_rfc`, which proves the QR
rule of RFC 1035 7.3). For the lookup `reply_lookup` matched and the server the
reply came from, the step always ends, and:

* RFC 2181 9 (`Dns.TcReplyHandling`): a truncated reply is never used; one
  that came over UDP makes the lookup ask again over TCP, now; one that came
  over TCP ends the lookup.
* RFC 6891 6.1.3 and 6.2.2 (`Dns.EdnsFallbackRecommended`): BADVERS to a query
  with OPT, or an EDNS query answered without OPT with FORMERR or NOTIMP or
  where EDNS is required, never gives the answer; the lookup asks again without OPT, now,
  only where it may; where EDNS is required it ends.
* RFC 1035 7.2 (`Dns.Resolver.PruneRecommended`): any other RCODE but NOERROR
  and NXDOMAIN removes exactly the server that sent it from the live list and
  makes the lookup due now; with no other live server the lookup ends.
* RFC 1034 5.2.1 and 5.2.3: the answer section is used only for NOERROR and
  NXDOMAIN, and always for them.
* RFC 1035 7.3 (`Dns.Resolver.RttSampleOk`): the RTT cache takes a sample only
  from a lookup with one transmission on the reply's route. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns
open DnsEngineNotation

namespace DnsEngineTakeReply

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Std.Usize}

-- The lookup's server count (`lookup::server_count`); `S` is the server
-- table's size where the macro is used.
set_option hygiene false in
local macro "cntOf(" q:term ")" : term =>
  `((if ($q).request.server_count < S then ($q).request.server_count else S).val)

-- The live servers of a row: the first `cntOf` configured servers whose bit
-- in `removed` is clear, as endpoints.
local macro "liveOf(" q:term "," c:term ")" : term =>
  `((List.range $c).filterMap fun j =>
    if j < 64 ∧ ($q).removed.val / 2 ^ j % 2 = 1 then none
    else ((($q).request.servers.val[j]?).map fun e => epOf(e)))

-- An EDNS query answered without OPT with FORMERR or NOTIMP, or where EDNS
-- is required (RFC 6891 6.2.2).
local macro "refusedOf(" q:term "," r:term ")" : term =>
  `(($q).edns = true ∧ ($r).opt? = none ∧
    (($r).rcode = 1 ∨ ($r).rcode = 4 ∨ ($q).request.edns = .Required))

theorem live_all_removed (sv : Array Endpoint S) (cnt m : Nat)
    (h : ∀ j, j < cnt → j < 64 ∧ m / 2 ^ j % 2 = 1) :
    DnsEngineTakeReplyFault.live sv cnt m = [] := by
  unfold DnsEngineTakeReplyFault.live
  rw [List.filterMap_eq_nil_iff]
  intro j hj
  rw [List.mem_range] at hj
  simp only [h j hj, and_self, ↓reduceIte]

/-- The reply step, read against `rfc/dns`: see the module comment. `r` is the
decoded reply and `msg` the engine's view of it (its header octets and its
additional rows); `replyLimit` is the size limit of the channel it came on
(the TCP limit on a TCP route); the lookup in slot `slot` is the one
`reply_lookup` matched at position `at_`; `peer` is the remote end the reply
came from (the UDP route's, or every live connection's with the TCP route's
key), and it is one of the lookup's configured servers, which are distinct.
The other hypotheses are the engine's invariants the step relies on: the
lookup list within its table, the row's transmissions and round within
theirs, at most 64 servers, the output queue a queue, the credits covering
the row, the clock and the remembered RTTs below `2 ^ 63`, and the RTT
table's order naming its rows. -/
theorem take_reply_rfc
    (octInst : message.Octets B) (self : Dns L S A C Q P X) (at_ : Std.Usize) (route : Route)
    (msg : message.Message B R) (bytes : Slice Std.U8) (r : Dns.Message)
    (slot : Std.Usize) (p : Pending S A) (peer : Endpoint) (xs : List Queued) (replyLimit : Nat)
    (hoct : octInst.octets msg.octets = ok bytes) (hlen : 12 ≤ bytes.length)
    (hdec : r.header = Dns.decodeHeader (wire(bytes.val)))
    (hfit : msg.answers.val + msg.authorities.val + r.additional.length ≤ R.val)
    (hadds : msg.additionals.val = r.additional.length)
    (hrows : ∀ (k : Nat) (row : message.Record), k < r.additional.length →
      msg.records.val[msg.answers.val + msg.authorities.val + k]? = some row →
      (row.kind.val = 41 ↔ ∃ o, r.additional[k]? = some (.opt o)) ∧
      (∀ o, r.additional[k]? = some (.opt o) → row.ttl.val / 2 ^ 24 = o.extendedRcode.val))
    (hlim : replyLimit ≤ Dns.tcpMessageLimit)
    (htcp : ∀ key, route = .Tcp key → replyLimit = Dns.tcpMessageLimit)
    (hat : at_.val < self.lookups.count.val)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hpeer : match (motive := Route → Prop) route with
      | .Udp _ rem => rem = peer
      | .Tcp key => (∃ i, ∃ (hi : i < C.val), i < self.connection_count.val ∧
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).key = key) ∧
          ∀ i (hi : i < C.val), i < self.connection_count.val →
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).key = key →
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).remote = peer)
    (hknown : ∃ j, ∃ (hj : j < S.val), j < cntOf(p) ∧
      epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) = epOf(peer))
    (hdist : ∀ i j (hi : i < S.val) (hj : j < S.val), i < cntOf(p) → j < cntOf(p) →
      epOf(p.request.servers.val[i]'(by rw [p.request.servers.property]; exact hi)) =
        epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) → i = j)
    (hcnt : self.lookups.count.val ≤ L.val) (hac : p.attempt_count.val ≤ A.val)
    (hrc : p.round_count.val ≤ S.val) (hS : S.val ≤ 64)
    (hout : QueueProofs.Holds self.output xs)
    (hcred : 2 * p.remaining.val + 1 ≤ self.client_credits.val)
    (hnow : self.now.val < 2 ^ 63) (hval : ∀ x ∈ self.rtts.rows.val, x.value.val < 2 ^ 63)
    (hrcnt : self.rtts.count.val ≤ 1024) (hent : ∀ v ∈ self.rtts.order.val, v.val < 1024) :
    ∃ taken self', reply.Dns.take_reply octInst self at_ route msg = ok (taken, self') ∧
      -- RFC 2181 9
      (r.header.tc = true →
        Dns.TcReplyHandling r replyLimit (match taken with | .Answer => true | _ => false)
          (match taken with | .Again => some Dns.tcpMessageLimit | _ => none) ∧
        (match taken with
          | .Again => ∃ p', self'.lookups.rows.val[slot.val]? = some p' ∧ p'.tcp = true ∧
              p'.attempt_count.val = 0 ∧ p'.next = self.now
          | _ => self'.lookups.count.val = self.lookups.count.val - 1)) ∧
      -- RFC 6891 6.1.3, 6.2.2
      (r.header.tc = false → ((r.rcode = 16 ∧ p.edns = true) ∨ refusedOf(p, r)) →
        Dns.EdnsFallbackRecommended (match p.request.edns with | .Required => true | _ => false)
          (match taken with | .Again => true | _ => false) ∧
        (match taken with
          | .Again => ∃ p', self'.lookups.rows.val[slot.val]? = some p' ∧ p'.edns = false ∧
              p'.next = self.now
          | .Answer => False
          | .Ended => self'.lookups.count.val = self.lookups.count.val - 1)) ∧
      -- RFC 1035 7.2
      (r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) → ¬ refusedOf(p, r) → r.rcode ≠ 0 → r.rcode ≠ 3 →
        (match taken with
          | .Again => ∃ p', self'.lookups.rows.val[slot.val]? = some p' ∧ p'.request = p.request ∧
              Dns.Resolver.PruneRecommended (liveOf(p, cntOf(p))) epOf(peer) true
                (liveOf(p', cntOf(p))) ∧ p'.next = self.now
          | .Answer => False
          | .Ended => (liveOf(p, cntOf(p))).filter (· ≠ epOf(peer)) = [] ∧
              self'.lookups.count.val = self.lookups.count.val - 1)) ∧
      -- RFC 1034 5.2.1, 5.2.3 and RFC 1035 7.3
      (r.header.tc = false → ¬ (r.rcode = 16 ∧ p.edns = true) → ¬ refusedOf(p, r) → (r.rcode = 0 ∨ r.rcode = 3) →
        taken = .Answer) ∧
      (match taken with
        | .Answer => r.header.tc = false ∧ (r.rcode = 0 ∨ r.rcode = 3) ∧
            self'.lookups = self.lookups ∧ self'.output = self.output ∧
            ∃ sample, rtt.sole_send p route = ok sample ∧
              Dns.Resolver.RttSampleOk
                (((p.attempts.val.take p.attempt_count.val).filter
                    (fun a => match Option.ofResult (Route.same a.route route) with
                      | some true => true | _ => false)).map (fun a => a.sent.val))
                none self.now.val (sample.map fun s => self.now.val - s.val) ∧
              (sample = none → self' = self)
        | _ => True) := by
  -- the row, and the server the reply came from
  obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  obtain ⟨k, hrs, hsa⟩ := DnsEngineTakeReplyServer.route_server_spec self slot route p peer hrow
    hpeer
  obtain ⟨k', hsat⟩ := DnsEngineTakeReplyServer.server_at_spec p peer
  have hsa' := hsat.run
  have hkr := hsat.bound
  have hbefore := hsat.ne_before
  have hkat := hsat.eq_found
  have hkk : k' = k := by rw [hsa] at hsa'; simpa using hsa'.symm
  subst hkk
  have hcS : cntOf(p) ≤ S.val := by split <;> scalar_tac
  have hkc : k'.val < cntOf(p) := by
    rcases hkr with h | h
    · obtain ⟨j, hj, hjc, hjeq⟩ := hknown
      exact absurd hjeq (hbefore j hj (by rw [h]; exact hjc))
    · exact h
  have hkS : k'.val < S.val := lt_of_lt_of_le hkc hcS
  have hk64 : k'.val < 64 := by omega
  have hkpeer := hkat hkS hkc
  have hcred2 : 0 < p.remaining.val → 2 ≤ self.client_credits.val := fun _ => by omega
  -- the header's decision, and the dispatch
  obtain ⟨act, _hch⟩ := DnsEngineTakeReplyHeader.classify_header_spec
    octInst p route msg bytes r hoct hlen hdec hfit hadds hrows
  have hcls := _hch.ok_eq; have hA1 := _hch.on_tc; have hA2 := _hch.on_badvers
  have hA3 := _hch.on_edns_fail; have hA4 := _hch.on_server_fault; have hA5 := _hch.on_answer
  have pick : DnsEffect.Reply.TakeReplyPick octInst self at_ route msg slot k' p act :=
    { listed := by scalar_tac, slot_eq := hslot, inL := by scalar_tac, server_eq := hrs,
      read := hidx, header := hcls }
  have run := fun t s' => (DnsEffect.Reply.take_reply_effect octInst self at_ route msg t s').mpr
  by_cases htc : r.header.tc = true
  · -- RFC 2181 9: a truncated reply
    have hact := hA1 htc
    have hnF : ¬ (r.header.tc = false) := by rw [htc]; decide
    cases route with
    | Tcp key =>
      have hactT : act = .Truncated := hact
      subst hactT
      obtain ⟨s, hfin⟩ := DnsEngineTakeReplyRetry.finish_spec
        self at_ slot .Truncated p xs hslot hrow hat hcnt hout hcred
      have hbig : ¬ replyLimit < 2 ^ 16 - 1 := by
        have := htcp key rfl
        unfold Dns.tcpMessageLimit at this
        omega
      refine ⟨.Ended, s, run _ _ (.truncated pick hfin.ok_eq),
        (takeReplyFacts_iff self s r p slot (.Tcp key) peer replyLimit .Ended).mp
        { truncated := fun _ => ⟨⟨hlim, fun n hn => (by simp at hn), fun _ => ⟨rfl, fun hlt => absurd hlt hbig⟩⟩,
            hfin.count_pred⟩
          edns_failure := fun h => absurd h hnF
          server_fault := fun h => absurd h hnF
          answer_used := fun h => absurd h hnF
          answered := trivial }⟩
    | Udp loc rem =>
      have hactT : act = .Tcp := hact
      subst hactT
      have hagain := DnsEngineTakeReplyServer.again_over_tcp_spec self at_ slot k' p hrow hkc
      obtain ⟨rt⟩ := DnsEngineTakeReplyRetry.retry_tcp_spec self slot k' p xs hrow hac hout hcred2
      refine ⟨.Again, rt.state, run _ _ (.over_tcp pick (by simp only [hagain, rt.ok_eq, bind_ok, bind_tc_ok])),
        (takeReplyFacts_iff self rt.state r p slot (.Udp loc rem) peer replyLimit .Again).mp
        { truncated := fun _ => ⟨DnsReplyFields.tcReplyHandling_iff.mpr
              { limit := hlim, requery_le := fun n hn => (by injection hn with h; omega)
                truncated := fun _ => ⟨rfl, fun hlt => ⟨_, rfl, (by unfold Dns.tcpMessageLimit; omega)⟩⟩ },
            ⟨rt.next, rt.row_eq hrow, (tcpAgainRow_iff ..).mp
              { tcp := by simp only [DnsEngineTakeReplyRetry.RetryOut.next]
                restarted := by simp [DnsEngineTakeReplyRetry.RetryOut.next]
                due := by simp only [DnsEngineTakeReplyRetry.RetryOut.next] }⟩⟩
          edns_failure := fun h => absurd h hnF
          server_fault := fun h => absurd h hnF
          answer_used := fun h => absurd h hnF
          answered := trivial }⟩
  · have htcF : r.header.tc = false := by
      cases h : r.header.tc
      · rfl
      · exact absurd h htc
    have hnT : r.header.tc = true → False := fun h => absurd htcF (by rw [h]; decide)
    by_cases hedns : (r.rcode = 16 ∧ p.edns = true) ∨ refusedOf(p, r)
    · -- RFC 6891 6.1.3, 6.2.2: an extension failure
      have hact : act = .EdnsFailure := by
        by_cases h16 : r.rcode = 16 ∧ p.edns = true
        · exact hA2 htcF h16.1 h16.2
        · rcases hedns with h | h
          · exact absurd h h16
          · exact hA3 htcF h16 h.1 h.2.1 h.2.2
      subst hact
      have hcl := DnsEngineTakeReplyServer.again_classic_spec self at_ slot k' p hrow
      have hnotfault : ¬ (r.rcode = 16 ∧ p.edns = true) → ¬ refusedOf(p, r) → False := fun h1 h2 => by
        rcases hedns with h | h
        · exact h1 h
        · exact h2 h
      by_cases hopt : p.edns = true ∧ p.request.edns = .Optional
      · obtain ⟨rc⟩ := DnsEngineTakeReplyRetry.retry_classic_spec self slot p xs hrow hac hout hcred2
        obtain ⟨sn, hrep, -, -⟩ := DnsEngineTakeReplyServer.replied_spec rc.state slot k' rc.next
          (rc.row_eq hrow)
        refine ⟨.Again, DnsEffect.Lib.withRow rc.state slot { rc.next with server_next := sn },
          run _ _ (.classic pick (by
            simp only [hcl.1 hopt.1 hopt.2, rc.ok_eq, hrep, bind_ok, bind_tc_ok,
              DnsEffect.Lib.withRow])),
          (takeReplyFacts_iff self _ r p slot route peer replyLimit .Again).mp
          { truncated := fun h => (hnT h).elim
            edns_failure := fun _ _ =>
              ⟨fun h => (by rw [hopt.2] at h; cases h),
                ⟨_, DnsEngineTakeReplyRetry.set_get _ slot rc.next _ (rc.row_eq hrow),
                  (ednsAgainRow_iff ..).mp
                    { edns_off := by simp only [DnsEngineTakeReplyRetry.RetryOut.next]
                      due := by simp only [DnsEngineTakeReplyRetry.RetryOut.next] }⟩⟩
            server_fault := fun _ h1 h2 => (hnotfault h1 h2).elim
            answer_used := fun _ h1 h2 => (hnotfault h1 h2).elim
            answered := trivial }⟩
      · obtain ⟨s, hfin⟩ := DnsEngineTakeReplyRetry.finish_spec
          self at_ slot .EdnsUnavailable p xs hslot hrow hat hcnt hout hcred
        refine ⟨.Ended, s, run _ _ (.classic pick (by simp only [hcl.2 hopt, hfin.ok_eq, bind_ok, bind_tc_ok])),
          (takeReplyFacts_iff self s r p slot route peer replyLimit .Ended).mp
          { truncated := fun h => (hnT h).elim
            edns_failure := fun _ _ => ⟨fun _ => rfl, hfin.count_pred⟩
            server_fault := fun _ h1 h2 => (hnotfault h1 h2).elim
            answer_used := fun _ h1 h2 => (hnotfault h1 h2).elim
            answered := trivial }⟩
    · have h16 : ¬ (r.rcode = 16 ∧ p.edns = true) := fun h => hedns (Or.inl h)
      have hnref : ¬ refusedOf(p, r) := fun h => hedns (Or.inr h)
      by_cases hans : r.rcode = 0 ∨ r.rcode = 3
      · -- RFC 1034 5.2.1, 5.2.3: the answer section decides
        have hact : act = .Answer := hA5 htcF h16 hnref hans
        subst hact
        obtain ⟨s, hrr⟩ := DnsEngineTakeReplyRtt.record_rtt_spec self slot
          route p hrow hac hnow hval hrcnt hent
        obtain ⟨sample, hss, hok⟩ := DnsEngineRetry.sole_send_rtt_rfc p route self.now hac
        refine ⟨.Answer, s, run _ _ (.answer pick hrr.ok_eq),
          (takeReplyFacts_iff self s r p slot route peer replyLimit .Answer).mp
          { truncated := fun h => (hnT h).elim
            edns_failure := fun _ h => absurd h hedns
            server_fault := fun _ _ _ h0 h3 => by rcases hans with h | h; exact absurd h h0; exact absurd h h3
            answer_used := fun _ _ _ _ => rfl
            answered := (answeredFacts_iff self s r p route).mp
              { not_tc := htcF, rcode := hans, lookups := hrr.lookups, output := hrr.output
                sample := ⟨sample, hss, hok, fun hn => hrr.on_none (hn ▸ hss)⟩ } }⟩
      · -- RFC 1035 7.2: a server fault
        have hn0 : r.rcode ≠ 0 := fun h => hans (Or.inl h)
        have hn3 : r.rcode ≠ 3 := fun h => hans (Or.inr h)
        have hact : act = .ServerFault := hA4 htcF h16 hnref hn0 hn3
        subst hact
        obtain ⟨v, hid, -⟩ := DnsEngineReplyLookup.id_eq_header octInst msg bytes r hoct hlen hdec
        have hsf := DnsEngineTakeReplyServer.server_fault_spec self at_ slot k' route v
          p xs hslot hrow hat hcnt hk64 hrc hout hcred
        have hlr := DnsEngineTakeReplyFault.live_remove p.request.servers (cntOf(p))
          p.removed.val k'.val hk64 hkS hdist hkc
        by_cases hex : ∃ j, j < cntOf(p) ∧ j ≠ k'.val ∧ ¬ (j < 64 ∧ p.removed.val / 2 ^ j % 2 = 1)
        · obtain ⟨fk⟩ := hsf.1 hex
          have hpruned : DnsEngineTakeReplyFault.live p.request.servers (cntOf(p)) fk.mask.val =
              (DnsEngineTakeReplyFault.live p.request.servers (cntOf(p)) p.removed.val).filter
                (· ≠ epOf(peer)) := by
            rw [fk.mask_eq, hlr, hkpeer]
          refine ⟨.Again, _, run _ _ (.fault_kept pick hid fk.ok_eq rfl),
            (takeReplyFacts_iff self _ r p slot route peer replyLimit .Again).mp
            { truncated := fun h => (hnT h).elim
              edns_failure := fun _ h => absurd h hedns
              server_fault := fun _ _ _ _ _ => ⟨_, DnsEngineTakeReplyRetry.set_get _ slot p _ hrow,
                (prunedRow_iff ..).mp { request := rfl, pruned := fun _ => hpruned, due := rfl }⟩
              answer_used := fun _ _ _ h => absurd h hans
              answered := trivial }⟩
        · obtain ⟨s, hsf', hcnt'⟩ := hsf.2 hex
          have hne : ¬ (s.lookups.count = self.lookups.count) := by
            intro h; have := congrArg UScalar.val h; omega
          have hall := live_all_removed p.request.servers (cntOf(p))
            (p.removed.val ||| 2 ^ k'.val) (fun j hj => by
              rw [DnsEngineTakeReplyFault.bit_or p.removed.val k'.val j hk64]
              by_cases hjk : j = k'.val
              · exact Or.inr hjk
              · left
                by_contra hnr
                exact hex ⟨j, hj, hjk, hnr⟩)
          have hgone : (DnsEngineTakeReplyFault.live p.request.servers (cntOf(p)) p.removed.val).filter
              (· ≠ epOf(peer)) = [] := by
            rw [← hkpeer, ← hlr, hall]
          refine ⟨.Ended, s, run _ _ (.fault_ended pick hid hsf' hne),
            (takeReplyFacts_iff self s r p slot route peer replyLimit .Ended).mp
            { truncated := fun h => (hnT h).elim
              edns_failure := fun _ h => absurd h hedns
              server_fault := fun _ _ _ _ _ => ⟨hgone, hcnt'⟩
              answer_used := fun _ _ _ h => absurd h hans
              answered := trivial }⟩

end DnsEngineTakeReply
