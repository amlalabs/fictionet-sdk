import FictionetEngineDns
import DnsEngine.Effect.Config
import Dns.Facts.ProtoSpec
import Queue
import DnsEngine.Effect.TakeReply.Retry
import DnsEngine.Effect.TakeReply.Fault
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Lib.EndpointSame
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Lookup.ServerCount
import DnsEngine.Effect.Reply.ServerAt
import DnsEngine.Effect.Reply.ConnectionRemote
import DnsEngine.Effect.Reply.RouteServer
import DnsEngine.Effect.Reply.TakeReply
import DnsEngine.Effect.Reply.AgainOverTcp
import DnsEngine.Effect.Reply.AgainClassic
import DnsEngine.Effect.Reply.Replied
import DnsEngine.Effect.Retry.ServerFault

/-! # Which server a reply came from, and the reply step's three rewrites

* `endpoint_same_iff`: `Endpoint::same` is equality of the endpoints `rfc/dns`
  reads (address octets of the family, port);
* `server_at_spec`, `route_server_spec`: the
  server of the lookup a reply on a route came from: the first configured
  server equal to the UDP route's remote end, or to the remote end of the
  connection a TCP route names;
* `take_reply_unfold`: the dispatch of `take_reply` on the header's decision;
* `again_over_tcp_spec`, `again_classic_spec`, `server_fault_spec`: the reply
  step's callers of `retryTcp`, `retryClassic`, `removeServer` and
  `consumeAttempt`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyServer

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {B : Type} {L S A C Q P X R : Std.Usize}

local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

theorem endpoint_same_iff (x y : Endpoint) :
    ∃ r, Endpoint.same x y = ok r ∧ (r = true ↔ epOf(x) = epOf(y)) := by
  obtain ⟨ra, hra, hiff, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc x y
  rw [DnsEffect.Lib.endpoint_same_addr_eq] at hra
  refine ⟨_, DnsEffect.Lib.endpoint_same_eq x y, ?_⟩
  unfold DnsEffect.Lib.endpointSame
  rw [DnsEffect.Lib.ok_inj hra]
  by_cases hp : x.port = y.port
  · rw [decide_eq_true hp, Bool.true_and, hiff]
    constructor
    · intro ha
      have hfin : (Fin.mk x.port.bv.toNat x.port.bv.isLt : Fin (2 ^ 16)) =
          Fin.mk y.port.bv.toNat y.port.bv.isLt := by
        apply Fin.ext; exact congrArg UScalar.val hp
      exact congrArg₂ Dns.Endpoint.mk ha hfin
    · intro heq; exact congrArg Dns.Endpoint.addr heq
  · rw [decide_eq_false hp, Bool.false_and]
    constructor
    · intro hf; cases hf
    · intro heq
      have hport := congrArg (fun e : Dns.Endpoint => e.port.val) heq
      exact absurd (UScalar.eq_of_val_eq hport) hp

/-- The server count a lookup uses. -/
theorem server_count_spec (l : Lookup S) :
    lookup.server_count l = ok (if l.server_count < S then l.server_count else S) :=
  DnsEffect.Lookup.server_count_eq l

/-- A server not the same as `remote`: `server_at` passes it over. -/
private theorem miss_of_ne (l : Lookup S) (remote : Endpoint) (j : Std.Usize) (hj : j.val < S.val)
    (hne : epOf(l.servers.val[j.val]'(by rw [l.servers.property]; exact hj)) ≠ epOf(remote)) :
    DnsEffect.Reply.ServerAtMiss l remote j := by
  obtain ⟨r, hr, hiff⟩ := endpoint_same_iff (l.servers.val[j.val]'(by rw [l.servers.property]; exact hj))
    remote
  cases r with
  | true => exact absurd (hiff.mp rfl) hne
  | false => exact .miss (DnsEffect.Table.index_live l.servers j hj) hr

/-- What `server_at` answered, as `server_at_spec` reads it. -/
private structure ServerAtFacts (p : Pending S A) (remote : Endpoint) (n k : Std.Usize) : Prop where
  run : DnsEffect.Reply.ServerAtRun p remote k
  bound : k = n ∨ k.val < n.val
  ne_before : ∀ j (hj : j < S.val), j < k.val →
    epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) ≠ epOf(remote)
  eq_found : ∀ (hk : k.val < S.val), k.val < n.val →
    epOf(p.request.servers.val[k.val]'(by rw [p.request.servers.property]; exact hk)) =
      epOf(remote)

/-- A run of `server_at` from `pos` on, once no server before `pos` was the same. -/
private theorem server_at_walk (p : Pending S A) (remote : Endpoint) (n : Std.Usize)
    (hn : n.val ≤ S.val) (hcount : lookup.server_count p.request = ok n) :
    ∀ (m : Nat) (pos : Std.Usize), n.val - pos.val = m → pos.val ≤ n.val →
      (∀ j (hj : j < S.val), j < pos.val →
        epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) ≠
          epOf(remote)) →
      ∃ k, ServerAtFacts p remote n k := by
  intro m
  induction m with
  | zero =>
    intro pos hm hle hpre
    have hpv : pos.val = n.val := by omega
    have hall : ∀ j : Std.Usize, j < n → j < S → DnsEffect.Reply.ServerAtMiss p.request remote j :=
      fun j hj hjS => miss_of_ne p.request remote j (by scalar_tac)
        (hpre j.val (by scalar_tac) (by scalar_tac))
    exact ⟨n, {
      run := .none hcount hall
      bound := Or.inl rfl
      ne_before := fun j hj h => hpre j hj (by omega)
      eq_found := fun _ h => absurd h (lt_irrefl _) }⟩
  | succ m ih =>
    intro pos hm hle hpre
    have hlt : pos.val < n.val := by omega
    have hS : pos.val < S.val := by omega
    obtain ⟨r, hr, hiff⟩ := endpoint_same_iff
      (p.request.servers.val[pos.val]'(by rw [p.request.servers.property]; exact hS)) remote
    cases r with
    | true =>
      have hbefore : ∀ j : Std.Usize, j < pos → DnsEffect.Reply.ServerAtMiss p.request remote j :=
        fun j hj => miss_of_ne p.request remote j (by scalar_tac)
          (hpre j.val (by scalar_tac) (by scalar_tac))
      have hpn : pos < n := by scalar_tac
      have hpS : pos < S := by scalar_tac
      exact ⟨pos, {
        run := .found hcount hpn hpS (DnsEffect.Table.index_live _ pos hS) hr hbefore
        bound := Or.inr hlt
        ne_before := hpre
        eq_found := fun _ _ => hiff.mp rfl }⟩
    | false =>
      obtain ⟨pos1, -, hv⟩ := DnsEffect.Lib.ok_of_spec
        (UScalar.add_spec (x := pos) (y := 1#usize) (by scalar_tac))
      have hv' : pos1.val = pos.val + 1 := by simpa using hv
      exact ih pos1 (by omega) (by omega) (fun j hj h => by
        by_cases hjp : j = pos.val
        · subst hjp; intro heq; exact absurd (hiff.mpr heq) (by simp)
        · exact hpre j hj (by omega))

/-- `server_at`: the first of the lookup's servers equal to `remote`, or the
server count when none is. -/
theorem server_at_spec (p : Pending S A) (remote : Endpoint) :
    ∃ k, reply.server_at p remote = ok k ∧
      (k = (if p.request.server_count < S then p.request.server_count else S) ∨
        k.val < (if p.request.server_count < S then p.request.server_count else S).val) ∧
      (∀ j (hj : j < S.val), j < k.val →
        epOf(p.request.servers.val[j]'(by rw [p.request.servers.property]; exact hj)) ≠
          epOf(remote)) ∧
      (∀ (hk : k.val < S.val),
        k.val < (if p.request.server_count < S then p.request.server_count else S).val →
        epOf(p.request.servers.val[k.val]'(by rw [p.request.servers.property]; exact hk)) =
          epOf(remote)) := by
  obtain ⟨k, f⟩ := server_at_walk p remote _ (DnsEffect.Lookup.serverCount_le _)
    (DnsEffect.Lookup.server_count_eq p.request) _ 0#usize rfl (by simp)
    (fun j _ h => by simp at h)
  refine ⟨k, (DnsEffect.Reply.server_at_effect _ _ _).mpr f.run, ?_⟩
  exact ⟨f.bound, f.ne_before, f.eq_found⟩

/-- The server of the lookup in slot `slot` a reply on `route` came from:
over UDP the first server equal to the remote end; over TCP the first server
equal to the remote end of a live connection with the route's key. When
`peer` is that remote end (every live connection with the key has it), the
server is the first configured server equal to `peer`. -/
theorem route_server_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (route : Route) (p : Pending S A) (peer : Endpoint)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hpeer : match route with
      | .Udp _ rem => rem = peer
      | .Tcp key => (∃ i, ∃ (hi : i < C.val), i < self.connection_count.val ∧
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).key = key) ∧
          ∀ i (hi : i < C.val), i < self.connection_count.val →
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).key = key →
            (self.connections.val[i]'(by rw [self.connections.property]; exact hi)).remote = peer) :
    ∃ k, reply.Dns.route_server self slot route = ok k ∧ reply.server_at p peer = ok k := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  obtain ⟨k, hk, -⟩ := server_at_spec p peer
  refine ⟨k, (DnsEffect.Reply.route_server_effect _ _ _ _).mpr ?_, hk⟩
  cases route with
  | Udp loc rem =>
    have hrp : rem = peer := hpeer
    subst hrp
    exact .udp hidx hk
  | Tcp key =>
    obtain ⟨⟨i, hi, hic, hik⟩, hall⟩ := hpeer
    have hconn := DnsEffect.Reply.connection_remote_eq self.connections self.connection_count key
    cases ho : DnsEffect.Reply.connectionRemoteOf self.connections self.connection_count key with
    | none =>
      -- a live connection has the key, so the remote end is found
      exfalso
      have hno := (DnsEffect.Reply.connectionRemoteOf_none _ _ _).mp ho
      exact hno (self.connections.val[i]'(by rw [self.connections.property]; exact hi))
        (List.mem_iff_getElem.mpr ⟨i, by simp [self.connections.property]; omega, by simp⟩) hik
    | some e =>
      obtain ⟨c, hc, hck, hce⟩ := DnsEffect.Reply.connectionRemoteOf_some _ _ _ e ho
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hc
      have hjc : j < self.connection_count.val := by simp at hj; omega
      have hjC : j < C.val := by simp [self.connections.property] at hj; omega
      have hget : (self.connections.val.take self.connection_count.val)[j]'hj =
          self.connections.val[j]'(by rw [self.connections.property]; exact hjC) := by simp
      rw [hget] at hck hce
      have he : e = peer := by rw [← hce]; exact hall j hjC hjc hck
      rw [he] at ho
      refine .tcp hidx ?_ hk
      rw [hconn, ho]

/-- The dispatch of `take_reply` on the lookup at position `at_` in slot
`slot`, the reply's server `k` and the header's decision `act`. -/
theorem take_reply_unfold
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
      | .EdnsFailure => reply.Dns.again_classic self at_ slot k
      | .ServerFault => do
          let i ← message.Message.id octInst msg
          let s ← retry.Dns.server_fault self at_ slot k route i
          if s.lookups.count = self.lookups.count then ok (reply.Taken.Again, s)
          else ok (reply.Taken.Ended, s)
      | .Answer => do
          let s ← rtt.Dns.record_rtt self slot route
          ok (reply.Taken.Answer, s)) := by
  obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have pick : DnsEffect.Reply.TakeReplyPick octInst self at_ route msg slot k p act :=
    { listed := by scalar_tac, slot_eq := hslot, inL := by scalar_tac, server_eq := hrs,
      read := hidx, header := hcls }
  rw [DnsEffect.Reply.take_reply_dispatch pick]
  cases act <;> rfl

/-- `again_over_tcp` at a server of the lookup: `retryTcp` there. -/
theorem again_over_tcp_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hk : k.val < (if p.request.server_count < S then p.request.server_count else S).val) :
    reply.Dns.again_over_tcp self at_ slot k =
      (do let s ← retry.Dns.retry_tcp self slot k; ok (reply.Taken.Again, s)) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  exact DnsEffect.Reply.again_over_tcp_inside self at_ slot k hidx
    (DnsEffect.Lookup.server_count_eq p.request)
    (show k < DnsEffect.Lookup.serverCount p.request from hk)

/-- Writing a row back as it is leaves the rows as they are. -/
theorem set_same (rows : Aeneas.Std.Array (Pending S A) L) (slot : Std.Usize)
    (p : Pending S A) (hrow : rows.val[slot.val]? = some p) :
    Aeneas.Std.Array.set rows slot p = rows := by
  apply Aeneas.Std.Array.ext
  have hlt := (List.getElem?_eq_some_iff.mp hrow).1
  have hp := (List.getElem?_eq_some_iff.mp hrow).2
  simp only [Aeneas.Std.Array.set_val_eq]
  rw [← hp]
  exact List.set_getElem_self hlt

/-- `replied` for server `k` of the row `p` in slot `slot`: the row's
`server_next` at `k` becomes the clock when `k` is below `S`, and nothing
else changes. -/
theorem replied_spec (self : Dns L S A C Q P X)
    (slot k : Std.Usize) (p : Pending S A) (hrow : self.lookups.rows.val[slot.val]? = some p) :
    ∃ sn, reply.Dns.replied self slot k = ok { self with
        lookups := { self.lookups with
          rows := Aeneas.Std.Array.set self.lookups.rows slot { p with server_next := sn } } } ∧
      (k.val < S.val → sn.val = p.server_next.val.set k.val self.now) ∧
      (¬ k.val < S.val → sn = p.server_next) := by
  obtain ⟨-, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  by_cases hk : k < S
  · have hkv : k.val < S.val := by scalar_tac
    obtain ⟨sn, hsn, hsnv⟩ := ok_of_spec
      (Array.update_spec p.server_next k self.now (by scalar_tac))
    exact ⟨sn, (DnsEffect.Reply.replied_effect _ _ _ _).mpr (.stamped hk hidx hsn),
      fun _ => by rw [hsnv]; simp [Aeneas.Std.Array.set], fun h => absurd hkv h⟩
  · refine ⟨p.server_next, ?_, fun h => absurd h (by scalar_tac), fun _ => rfl⟩
    rw [(DnsEffect.Reply.replied_effect _ _ _ _).mpr (.skipped hk)]
    exact congrArg ok (DnsEffect.Lib.withRow_self self slot p hidx).symm

/-- `again_classic`: `retryClassic` when the lookup sent OPT and may go on
without it, and the server `k` that replied may be asked at once
(`replied`); otherwise the lookup ends (`EdnsUnavailable`). -/
theorem again_classic_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) :
    (p.edns = true → p.request.edns = .Optional →
      reply.Dns.again_classic self at_ slot k =
        (do let s ← retry.Dns.retry_classic self slot
            let s2 ← reply.Dns.replied s slot k
            ok (reply.Taken.Again, s2))) ∧
    (¬ (p.edns = true ∧ p.request.edns = .Optional) →
      reply.Dns.again_classic self at_ slot k =
        (do let s ← tick.Dns.finish self at_ Failure.EdnsUnavailable; ok (reply.Taken.Ended, s))) :=
  DnsEffect.Reply.again_classic_split self at_ slot k
    (DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow).2

/-- `server_fault` for server `k`: with another live server, the server is
removed and the answered transmission leaves the row, the lookup stays in
the list; with none, the lookup ends with `NoServers`. -/
theorem server_fault_spec (self : Dns L S A C Q P X)
    (at_ slot k : Std.Usize) (route : Route) (id : Std.U16) (p : Pending S A)
    (xs : List Queued)
    (hslot : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hrow : self.lookups.rows.val[slot.val]? = some p)
    (hat : at_.val < self.lookups.count.val) (hcnt : self.lookups.count.val ≤ L.val)
    (hk : k.val < 64) (hrc : p.round_count.val ≤ S.val)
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
  · obtain ⟨r⟩ := hlive hex
    let p1 : Pending S A := { p with
      removed := r.mask, round := r.round, round_count := r.rc, next := self.now,
      preferred := none, remaining := r.rem }
    have hrow1 := DnsEngineTakeReplyRetry.set_get self.lookups.rows slot p p1 hrow
    let s1 : Dns L S A C Q P X := { self with
      client_credits := r.cred,
      lookups := { self.lookups with rows := Aeneas.Std.Array.set self.lookups.rows slot p1 } }
    obtain ⟨cnt, arr, hca⟩ := DnsEngineTakeReplyFault.consume_attempt_spec s1 slot route id p1 hrow1
    refine ⟨r.mask, r.round, r.rc, ?_⟩
    refine ⟨r.rem, r.cred, arr, ?_⟩
    refine ⟨cnt, ?_, r.mask_eq⟩
    rw [(DnsEffect.Retry.server_fault_effect _ _ _ _ _ _ _).mpr (.kept r.ok_eq rfl hca)]
    simp only [s1, p1, DnsEngineTakeReplyRetry.set_set]
    try rfl
  · obtain ⟨self', _hfin⟩ := DnsEngineTakeReplyRetry.finish_spec self at_
      slot Failure.NoServers p xs hslot hrow hat hcnt hout hcred
    have hne : self'.lookups.count ≠ self.lookups.count := by
      intro h; have := congrArg UScalar.val h; have := _hfin.count_pred; omega
    exact ⟨self', (DnsEffect.Retry.server_fault_effect _ _ _ _ _ _ _).mpr
      (.ended ((hnone hnot).trans _hfin.ok_eq) hne), _hfin.count_pred⟩

end DnsEngineTakeReplyServer
