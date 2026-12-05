import DnsEngine.Effect.Retry.Select
import DnsEngine.Effect.Lib.Bind
import DnsEngine.Effect.Lib.WithRow
import DnsEngine.Effect.Table.Any
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.Lookup.Sends
import DnsEngine.Effect.Lookup.Eligible
import DnsEngine.Effect.Tick.UdpSource
import DnsEngine.Effect.Tick.UdpRoute
import DnsEngine.Effect.Tick.Expire
import DnsEngine.Effect.Retry.Restart
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Retry.RouteFacts

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}
local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))
local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

/-! ## `tick.Dns.udp_route` and `tick.Dns.expire` -/

/-- The UDP route `udp_route_rfc` states, by name: from `loc` with the
chosen port toward `rem`, of one family, fresh for `id`. -/
@[mk_iff udpRouteSource_iff]
structure UdpRouteSource (s0 : Dns L S A C Q P X) (id port : Std.U16) (route : Route)
    (loc rem : Endpoint) : Prop where
  route_eq : route = .Udp loc rem
  port_eq : loc.port = port
  family : Dns.Endpoint.SameFamily epOf(loc) epOf(rem)
  fresh : tick.Dns.fresh s0 route id = ok true

/-- What `udp_route_rfc` states, by name. -/
@[mk_iff udpRouteFacts_iff]
structure UdpRouteFacts (s0 : Dns L S A C Q P X) (id port : Std.U16) (route : Route) : Prop where
  range : Dns.QueryPortRange portOf(port)
  not_excluded : portOf(port) ∉ (s0.config.excluded.val.take s0.config.excluded_count.val).map
    (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt)
  source : ∃ loc rem, route = .Udp loc rem ∧ loc.port = port ∧
    Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
    tick.Dns.fresh s0 route id = ok true

/-- RFC 5452 9.2, RFC 791 3.1, RFC 8200 3: when `tick::Dns::udp_route` selects
a UDP route, its source port lies in `Dns.QueryPortRange`, is not in the
configured exclusions, has `Dns.Endpoint.SameFamily` with the server, and is
fresh (`tick::Dns::fresh`) for `id`. -/
theorem udp_route_rfc
    (self : Dns L S A C Q P X) (slot : Std.Usize) (all_in : Bool)
    (id port : Std.U16) (srv : Std.Usize) (route : Route)
    (hslot : slot.val < L.val)
    (hx : self.config.excluded_count.val ≤ X.val)
    (hroute : tick.Dns.udp_route self slot all_in id port = ok (some (srv, route))) :
    Dns.QueryPortRange portOf(port) ∧
    portOf(port) ∉ (self.config.excluded.val.take self.config.excluded_count.val).map
      (fun p : Std.U16 => Fin.mk p.bv.toNat p.bv.isLt) ∧
    ∃ loc rem, route = .Udp loc rem ∧ loc.port = port ∧
      Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
      tick.Dns.fresh self route id = ok true := by
  -- the slot's range is not needed: `udp_route` reads the row itself (`UdpRouteRun.found`)
  have _ := hslot
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc self.config port hx
  match (DnsEffect.Tick.udp_route_effect _ _ _ _ _ _).mp hroute with
  | .found (use := use) (src := src) .. =>
    have hbt : bu = true := DnsEffect.Lib.ok_inj (hbu.symm.trans use)
    obtain ⟨hrange, hnex⟩ := hbu_iff.mp hbt
    obtain ⟨loc, rem, hs⟩ := ((DnsEffect.Tick.udp_source_effect _ _ _ _ _ _).mp src).some
    have hfam : Dns.Endpoint.SameFamily epOf(loc) epOf(rem) := by
      simp [Dns.Endpoint.SameFamily, hs.wide_eq, List.length_map, List.length_take,
        loc.addr.property, rem.addr.property]
    exact (udpRouteFacts_iff ..).mp
      { range := hrange, not_excluded := hnex,
        source := ⟨loc, rem, (udpRouteSource_iff ..).mp
          { route_eq := hs.route_eq, port_eq := hs.port_eq, family := hfam, fresh := hs.fresh }⟩ }

/-- RFC 1035 7.1: when a lookup's work counter has reached 0 (`remaining = 0`,
having used all `lim.work` units of `Dns.Resolver.RequestLimits`) after its last
transmission, while `self.now < row.next` (the reply to its last send is still in
flight) and `self.now < row.request.deadline`, `tick::Dns::expire` returns
`(false, self)` and waits for the in-flight reply instead of exhausting the
lookup prematurely. -/
theorem expire_waits_in_flight_rfc
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (slot : Std.Usize)
    (lim : Dns.Resolver.RequestLimits)
    (hlim : lim.work = self.config.work_limit.val)
    (hslot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hslot_lt : slot.val < L.val)
    (hrem : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining = 0#u32)
    (hwait : self.now.val < (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next.val)
    (hdl : self.now.val < (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline.val) :
    tick.Dns.expire self at_ = ok (false, self) ∧
      self.config.work_limit.val -
        (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining.val =
        lim.work := by
  have hnslot : ¬ (slot >= L) := by scalar_tac
  have hidx := DnsEffect.Table.index_live self.lookups.rows slot hslot_lt
  have hndl : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now) := by
    scalar_tac
  have hnnxt : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now) := by
    scalar_tac
  refine ⟨(DnsEffect.Tick.expire_effect _ _ _ _).mpr
    (.kept hslot_eq hnslot hidx hndl (fun h => hnnxt h.2)), ?_⟩
  simp [hrem, hlim]

/-- RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 1034 5.2.3: when a lookup's work
counter reaches zero (`remaining = 0`) and its wait timer has elapsed
(`row.next ≤ self.now`), `tick::Dns::expire` stops the lookup (`stopped = true`)
and finishes it with `Failure.Timeout` or `Failure.Exhausted` (the actual failure
`why` passed to `tick::Dns::finish`), whose `Dns.Resolver.Result` meets
`Dns.Resolver.RetryExhaustionOk` (for the engine's configured `work_limit` and
`retry_limit`) and `Dns.Resolver.TemporaryFailureNotAbsence`. -/
theorem expire_exhausted_rfc
    (self : Dns L S A C Q P X) (at_ : Std.Usize) (slot : Std.Usize)
    (retries : Nat)
    (hwork_pos : 0 < self.config.work_limit.val)
    (hret_two : 2 ≤ self.config.retry_limit.val)
    (hslot_eq : slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) self.lookups at_ = ok slot)
    (hslot_lt : slot.val < L.val)
    (hrem : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining = 0#u32)
    (hdue : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next.val ≤ self.now.val)
    (hret : retries ≤ self.config.retry_limit.val)
    (hfin : ∀ why, ∃ s', tick.Dns.finish self at_ why = ok s') :
    ∃ stopped why self', tick.Dns.expire self at_ = ok (stopped, self') ∧
      tick.Dns.finish self at_ why = ok self' ∧
      Dns.Resolver.RetryExhaustionOk
        ⟨self.config.work_limit.val, self.config.retry_limit.val, hwork_pos, hret_two⟩
        (self.config.work_limit.val -
          (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).remaining.val)
        retries false (!stopped)
        (decide ((match why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) = .temporaryFailure)) ∧
      Dns.Resolver.TemporaryFailureNotAbsence none
        (match why with
          | .NoData => Dns.Resolver.Result.dataNotFound
          | .NameError => Dns.Resolver.Result.nameError
          | _ => Dns.Resolver.Result.temporaryFailure) := by
  have hnslot : ¬ (slot >= L) := by scalar_tac
  have hidx := DnsEffect.Table.index_live self.lookups.rows slot hslot_lt
  have hnxt : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now := by
    scalar_tac
  by_cases hdl : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now
  · obtain ⟨s', hs'⟩ := hfin .Timeout
    refine ⟨true, .Timeout, s', ExpireStopped.out
      { expire := (DnsEffect.Tick.expire_effect _ _ _ _).mpr (.timeout hslot_eq hnslot hidx hdl hs'),
        finish := hs', exhaustion := ?_, not_absence := fun _ => ⟨by decide, by decide⟩ }⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero, decide_true]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨s', hs'⟩ := hfin .Exhausted
    refine ⟨true, .Exhausted, s', ExpireStopped.out
      { expire := (DnsEffect.Tick.expire_effect _ _ _ _).mpr
          (.exhausted hslot_eq hnslot hidx hdl hrem hnxt hs'),
        finish := hs', exhaustion := ?_, not_absence := fun _ => ⟨by decide, by decide⟩ }⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero, decide_true]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩

/-- The sends to server `j` a row counts on transport `tcp`: none past the table. -/
def sentOn (p : Pending S A) (j : Std.Usize) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD j.val 0#u32).val else (p.udp_sends.val.getD j.val 0#u32).val

/-- RFC 1035 7.1 (`eligibleServers`): server `j` is not removed and was sent
to fewer than `retry` times on the row's transport. -/
theorem eligible_spec (p : Pending S A) (j : Std.Usize) (retry : Std.U32) :
    lookup.eligible p j retry =
      ok (decide (¬ (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1) ∧
        sentOn p j p.tcp < retry.val)) := by
  rw [DnsEffect.Lookup.eligible_eq]
  congr 1
  unfold DnsEffect.Lookup.eligibleAt DnsEffect.Lookup.removedBit
  have hs : (DnsEffect.Lookup.sendsAt p j.val p.tcp).val = sentOn p j p.tcp := by
    unfold sentOn DnsEffect.Lookup.sendsAt; cases p.tcp <;> rfl
  by_cases hr : j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1
  · rw [decide_eq_true hr]; simp [hr]
  · rw [decide_eq_false hr]
    simp only [Bool.not_false, Bool.true_and, hr, not_false_eq_true, true_and]
    apply decide_eq_decide.mpr
    rw [← hs]
    constructor <;> intro h <;> scalar_tac

/-- The server a TCP retry waits for (`retryTcp`, board ruling (ii)): the one
that truncated while it is eligible over TCP, otherwise none. -/
def tcpPref (p : Pending S A) (server : Std.Usize) (retry : Std.U32) : Option Std.U8 :=
  if ¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧ sentOn p server true < retry.val
  then some (UScalar.cast .U8 server) else none

/-- Whether server `server` is eligible over TCP (`tcpPref`'s test). -/
def tcpOk (p : Pending S A) (server : Std.Usize) (retry : Std.U32) : Bool :=
  decide (¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧
    sentOn p server true < retry.val)

/-- `retryTcp`'s eligibility test of the row switched to TCP. -/
theorem eligible_tcp (p : Pending S A) (server : Std.Usize) (retry : Std.U32) :
    lookup.eligible (DnsEffect.Retry.retryTcpSwitched p) server retry = ok (tcpOk p server retry) :=
  eligible_spec _ server retry

/-- The server `retryTcp` prefers is `tcpPref`. -/
theorem tcpPref_eq (p : Pending S A) (server : Std.Usize) (retry : Std.U32) :
    DnsEffect.Retry.retryTcpPreferred (tcpOk p server retry) server = tcpPref p server retry := by
  unfold DnsEffect.Retry.retryTcpPreferred tcpPref tcpOk
  by_cases hc : ¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧
      sentOn p server true < retry.val
  · rw [decide_eq_true hc]
    split_ifs <;> first | rfl | contradiction
  · rw [decide_eq_false hc]
    split_ifs <;> first | rfl | contradiction

/-- RFC 2181 9 and RFC 7766 5: after a truncated UDP reply `r` (`r.header.tc = true`,
`replyLimit < Dns.tcpMessageLimit`), `retry::Dns::retry_tcp` switches the lookup in
`slot` to TCP (`row.tcp = true`), clearing in-flight UDP attempts and scheduling an
immediate retry (`next = self.now`) on a TCP channel whose limit (`Dns.tcpMessageLimit`)
satisfies `Dns.TcReplyHandling`. -/
theorem retry_tcp_rfc
    (self : Dns L S A C Q P X) (slot server : Std.Usize)
    (self1 : Dns L S A C Q P X)
    (r : Dns.Message) (replyLimit : Nat)
    (hslot_lt : slot.val < L.val)
    (hclear : tick.Dns.clear_queries self slot = ok self1)
    (hrem_pos : 0 < (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)).remaining.val)
    (hcred : 2 ≤ self1.client_credits.val)
    (hlim : replyLimit < Dns.tcpMessageLimit) :
    ∃ self', retry.Dns.retry_tcp self slot server = ok self' ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).tcp = true ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).attempt_count = 0#usize ∧
      (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).next = self1.now ∧
      Dns.TcReplyHandling r replyLimit false
        (if (self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt)).tcp then
          some Dns.tcpMessageLimit else none) := by
  set row0 := self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)
  have hread0 : Array.index_usize self1.lookups.rows slot = ok row0 :=
    DnsEffect.Table.index_live self1.lookups.rows slot hslot_lt
  have hrestart := (DnsEffect.Retry.restart_effect _ _ _).mpr (.run hclear hread0)
  have hread1 := DnsEffect.Lib.withRow_index self1 slot
    (DnsEffect.Retry.restarted row0 self1.now) hslot_lt
  have helig := eligible_tcp (DnsEffect.Retry.restarted row0 self1.now) server self1.config.retry_limit
  set row2 := DnsEffect.Retry.retryTcpRow (DnsEffect.Retry.restarted row0 self1.now)
    (DnsEffect.Retry.retryTcpPreferred
      (tcpOk (DnsEffect.Retry.restarted row0 self1.now) server self1.config.retry_limit) server)
  have hread2 := DnsEffect.Lib.withRow_index
    (DnsEffect.Lib.withRow self1 slot (DnsEffect.Retry.restarted row0 self1.now)) slot row2 hslot_lt
  have hgt0 : row0.remaining > 0#u32 := by scalar_tac
  obtain ⟨rem1, hrem1, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := row0.remaining) (y := 1#u32) (by scalar_tac))
  obtain ⟨cred1, hcred1, -⟩ := ok_of_spec
    (UScalar.sub_spec (x := self1.client_credits) (y := 2#u64) (by scalar_tac))
  have hspend := (DnsEffect.Retry.spend_effect _ _ _).mpr (.spent hread2 hgt0 hrem1 hcred1)
  have hrun := (DnsEffect.Retry.retry_tcp_effect _ _ _ _).mpr
    (.run hrestart hread1 helig hspend)
  obtain ⟨self', hself, hget⟩ : ∃ self' : Dns L S A C Q P X,
      retry.Dns.retry_tcp self slot server = ok self' ∧
      self'.lookups.rows.val[slot.val]'(by rw [self'.lookups.rows.property]; exact hslot_lt) =
        { row2 with remaining := rem1 } :=
    ⟨_, hrun, by simp [DnsEffect.Lib.withRow, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]⟩
  refine ⟨self', hself, ?_⟩
  rw [hget]
  refine ⟨rfl, rfl, rfl, ?_⟩
  show Dns.TcReplyHandling r replyLimit false (some Dns.tcpMessageLimit)
  exact ⟨Nat.le_of_lt hlim, fun n hn => by cases hn; exact le_refl _,
    fun _ => ⟨rfl, fun _ => ⟨Dns.tcpMessageLimit, rfl, hlim⟩⟩⟩

end DnsEngineRetry
