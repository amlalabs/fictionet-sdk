import DnsEngine.Lemmas.Resolver.LogReplyBase
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Retry.RemoveServer
import DnsEngine.Effect.Retry.ConsumeAttempt
import DnsEngine.Effect.Retry.ServerFault
import DnsEngine.Effect.Retry.RetryClassic
import DnsEngine.Effect.Lookup.LeaveRound
import DnsEngine.Effect.Rtt.RecordRtt
import DnsEngine.Effect.Rtt.Remember
import DnsEngine.Effect.Table.Remove
import DnsEngine.Effect.Table.Transmission
import DnsEngine.Effect.Route.Same
import DnsEngine.Effect.Endpoint.Same
import DnsEngine.Effect.Reply.ClassifyHeader
import DnsEngine.Effect.Reply.Truncation
import DnsEngine.Effect.Reply.EdnsRefused
import DnsEngine.Effect.Reply.ReplyLookup
import DnsEngine.Effect.Reply.FirstAnswered
import DnsEngine.Effect.Reply.AnswersTest
import DnsEngine.Effect.Reply.TakeReply
import DnsEngine.Effect.Reply.AgainOverTcp
import DnsEngine.Effect.Reply.AgainClassic
import DnsEngine.Effect.Reply.RouteServer
import DnsEngine.Effect.Reply.Replied

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog
open DnsResolverInv DnsEngineCancel

variable {B : Type} {L S A C Q P X R : Usize}

theorem retry_tcp_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (hS : S.val ≤ 64)
    (hsc : ∀ p, (live s.lookups)[at_.val]? = some p → server.val < cntOf p.request) :
    Ok (retry.Dns.retry_tcp s slot server) (J m tr) := by
  intro s' h'
  match (DnsEffect.Retry.retry_tcp_effect s s' slot server).mp h' with
  | .run (s1 := s1) (row := row) (keep := keep) (restart := restart) (read := read)
      (eligible := eligible) (spend := spend) .. =>
  have hrs := restart_J s at_ slot h hp.1 hp.2 s1 restart
  have h1 := hrs.inv; have ho1 := hrs.order; have hc1 := hrs.count; have hn1 := hrs.now
  have hp1 := hp.congr ho1 hc1
  obtain ⟨hsL0, hpl0⟩ := livePos_row h.inv.slots hp
  have hr1 := restart_req s at_ slot h.inv.slots hp _ ⟨_, hpl0, rfl⟩ s1 restart
  obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
  obtain ⟨hsL1, hpl1⟩ := livePos_row h1.inv.slots hp1
  have hreq1 : (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsL)).request =
      (s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL0)).request := by
    obtain ⟨q, hq, hqr⟩ := hr1
    rw [hpl1] at hq; cases hq; exact hqr
  have hsc1 := hsc _ hpl0
  rw [← hreq1] at hsc1
  refine (spend_J' _ at_ slot ?_ ?_ s' spend).1
  · refine h1.write at_ slot hp1.1 hp1.2 hsL _ ?_ rfl rfl rfl (hg := fun g => ?_)
    · exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }
    · refine {
      removedOk := g.removedOk,
      unreach := g.unreach,
      pref := (fun k hk => ?_),
      udpOnly := (fun ht => by cases ht),
      attServers := g.attServers,
      required := g.required,
      asked := g.asked,
      cntPos := g.cntPos }
      rw [DnsEngineRetry.eligible_eq_sent, ok_eq_ok] at eligible
      subst eligible
      simp only [DnsEffect.Retry.retryTcpRow_preferred, DnsEffect.Retry.retryTcpPreferred] at hk
      split at hk
      · rename_i hc
        simp only [Option.some.injEq] at hk
        subst hk
        have hcast : (UScalar.cast .U8 server).val = server.val := by
          have : server.val < 256 := by
            have := Nat.lt_of_lt_of_le hsc1 (by unfold cntOf; omega : cntOf _ ≤ S.val); omega
          scalar_tac
        have hc' := of_decide_eq_true hc
        refine ⟨by rw [hcast]; exact hsc1, fun hb => hc'.1 (by rw [hcast] at hb; exact hb), ?_⟩
        rw [hcast]
        exact hc'.2
      · cases hk
  · exact hp1.congr rfl rfl

/-- A row `leave_round` returns keeps the request, the current name and the
next-send times. -/
theorem leave_round_keeps (p : Pending S A) (server : Usize) :
    Ok (lookup.leave_round p server) (fun p' => SameRow p p' ∧ Keep p p' ∧ p'.next = p.next) := by
  intro p' h
  match (DnsEffect.Lookup.leave_round_effect p p' server).mp h with
  | .absent .. | .present .. => exact ⟨{
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }, Keep.of, rfl⟩

/-- Starting a new round or not keeps what `remove_server` reads of the row. -/
theorem tried_keeps (row : Pending S A) (tried : Bool) :
    SameRow row (if tried then { row with round_count := 0#usize } else row) ∧
      Keep row (if tried then { row with round_count := 0#usize } else row) := by
  cases tried <;> exact ⟨{
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ }, Keep.of⟩

theorem remove_server_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (hErr : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ hk : server.val < S.val,
      server.val < cntOf p.request →
        ErrFrom (lifeOf tr p.request.handle) p.request.handle (serverOf p.request server.val hk)) :
    Ok (retry.Dns.remove_server s at_ slot server) (fun s' => J m tr s' ∧
      (s'.lookups.count = s.lookups.count → s'.lookups.order = s.lookups.order)) := by
  intro s' h'
  obtain ⟨hsL0, hpl0⟩ := livePos_row h.inv.slots hp
  match (DnsEffect.Retry.remove_server_effect s s' at_ slot server).mp h' with
  | .noServers (p := p0) (read := read) (live := hlive) (finish := finish) .. =>
    obtain ⟨hsL', rfl⟩ := rows_index _ _ _ read
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL0)
    have hg := h.inv.rowsGood p (List.mem_of_getElem? hpl0)
    obtain ⟨b', hb', hbiff⟩ := DnsEngineTakeReplyFault.others_live_spec p server
    rw [hlive, ok_eq_ok] at hb'
    subst hb'
    have hcnt : (if p.request.server_count < S then p.request.server_count else S).val =
        cntOf p.request := by
      unfold cntOf; split <;> scalar_tac
    refine ⟨finish_J s at_ _ h hp.1 (fun p' hp' => ?_) s' finish, fun hc => ?_⟩
    · rw [hpl0] at hp'; cases hp'
      refine FailReason.rests (List.prefix_refl tr) (h.inv.begun p (List.mem_of_getElem? hpl0)).1
        ⟨hg.cntPos, fun j hj hjc => ?_⟩
      by_cases hjs : j = server.val
      · subst hjs
        exact Or.inr (Or.inl (hErr p hpl0 hj hjc))
      · have hrj : RemovedBit p j := by
          by_contra hn
          exact Bool.false_ne_true (hbiff.mpr ⟨j, by rw [hcnt]; exact hjc, hjs, hn⟩)
        rcases hg.removedOk j hj hjc hrj with hu | he
        · exact Or.inl hu
        · exact Or.inr (Or.inl he)
    · exfalso
      have := finish_count s at_ _ hp.1 h.inv.slots s' finish
      simp only at this
      rw [hc] at this
      omega
  | .removed (p := p0) (row := row1) (tried := tried) (bit := bit) (read := read) (shift := shift)
      (leave := leave) (spend := spend) .. =>
    obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
    set p := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL0)
    have hg := h.inv.rowsGood p (List.mem_of_getElem? hpl0)
    obtain ⟨hk64, hiv⟩ := shl_one server bit shift
    obtain ⟨hk1, hkk1, hn1⟩ := leave_round_keeps _ server row1 leave
    have hk2 := tried_keeps row1 tried
    rw [show DnsEffect.Retry.removeServerRow row1 tried s.now =
      { (if tried then { row1 with round_count := 0#usize } else row1) with
        next := s.now, preferred := none } from rfl] at spend
    generalize (if tried then { row1 with round_count := 0#usize } else row1) = row2 at spend hk2
    obtain ⟨hk2, hkk2⟩ := hk2
    have _hs13 := hkk1; have r1 := _hs13.request; have m1 := _hs13.removed; have t1 := _hs13.tcp
    have ts1 := _hs13.tcp_sends; have us1 := _hs13.udp_sends; have e1 := _hs13.edns
    have a1 := _hs13.attempts_sub
    have _hs12 := hkk2; have r2 := _hs12.request; have m2 := _hs12.removed; have t2 := _hs12.tcp
    have ts2 := _hs12.tcp_sends; have us2 := _hs12.udp_sends; have e2 := _hs12.edns
    have a2 := _hs12.attempts_sub
    simp only [DnsEffect.Retry.removeServerMark] at r1 m1 t1 ts1 us1 e1 a1
    refine (fun hh => ⟨hh.1, fun _ => hh.2.1⟩) (spend_J' _ at_ slot ?_ ?_ s' spend)
    · refine h.write at_ slot hp.1 hp.2 hsL _ ?_ rfl rfl rfl (hg := fun _ => ?_)
        (htcps := by simp only; rw [ts2, ts1])
      · exact { request := hk2.request.trans hk1.request
                current := hk2.current.trans hk1.current
                server_next := hk2.server_next.trans hk1.server_next
                udp_sends := hk2.udp_sends.trans hk1.udp_sends
                remaining_le := Nat.le_trans hk2.remaining_le hk1.remaining_le }
      · -- the row with server `server` removed
        have hmask : ∀ j, RemovedBit { row2 with next := s.now, preferred := none } j ↔
            RemovedBit p j ∨ (j < 64 ∧ j = server.val) := by
          intro j
          unfold RemovedBit
          simp only [m2, m1, UScalar.val_or, hiv]
          constructor
          · rintro ⟨hj, hb⟩
            rcases (bit_or_pow _ _ _).mp hb with hb | hb
            · exact Or.inl ⟨hj, hb⟩
            · exact Or.inr ⟨hj, hb⟩
          · rintro (⟨hj, hb⟩ | ⟨hj, hb⟩)
            · exact ⟨hj, (bit_or_pow _ _ _).mpr (Or.inl hb)⟩
            · exact ⟨hj, (bit_or_pow _ _ _).mpr (Or.inr hb)⟩
        have hreq : ({ row2 with next := s.now, preferred := none } : Pending S A).request = p.request := by
          simp only; rw [r2, r1]
        refine {
          removedOk := (fun j hj hjc hr => ?_),
          unreach := (fun j hj hjc hu => ?_),
          pref := (fun k hk => by cases hk),
          udpOnly := (fun ht a ha => ?_),
          attServers := (fun a ha loc rem hr => ?_),
          required := (fun hr => ?_),
          asked := (fun he => ?_),
          cntPos := ?_ }
        · rw [hreq] at hjc ⊢
          rcases (hmask j).mp hr with hr | ⟨-, rfl⟩
          · exact hg.removedOk j hj hjc hr
          · exact Or.inr (hErr p hpl0 hj hjc)
        · rw [hreq] at hjc hu
          exact (hmask j).mpr (Or.inl (hg.unreach j hj hjc hu))
        · simp only at ht a ha
          rw [t2, t1] at ht
          exact hg.udpOnly ht a (a1 a (a2 a ha))
        · rw [hreq]; exact hg.attServers a (a1 a (a2 a ha)) loc rem hr
        · simp only; rw [e2, e1]; exact hg.required (by rw [← hreq]; exact hr)
        · rw [hreq]; simp only at he; rw [e2, e1] at he; exact hg.asked he
        · rw [hreq]; exact hg.cntPos
    · exact hp.congr rfl rfl

theorem consume_attempt_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (route : Route) (id : U16) (h : J m tr s)
    (hp : LivePos s at_ slot) :
    Ok (retry.Dns.consume_attempt s slot route id) (J m tr) := by
  intro s' h'
  match (DnsEffect.Retry.consume_attempt_effect s s' slot route id).mp h' with
  | .run (row := row) (count := count) (attempts := attempts) (read := read) (remove := remove) =>
  set pr : Attempt → Bool := fun x =>
    if x.id != (DnsEffect.Retry.consumeAttemptKey route id).id then false
    else DnsEffect.Lib.routeSame x.route (DnsEffect.Retry.consumeAttemptKey route id).route with hpr
  have hc := DnsEffect.Table.remove_eq Attempt.Insts.CoreMarkerCopy
    table.Transmission.Insts.Fictionet_engine_dnsTableTestAttempt row.attempts row.attempt_count
    (DnsEffect.Retry.consumeAttemptKey route id) pr
    (fun x _ => by
      refine (DnsEffect.Table.transmission_attempt_test _ x).trans ?_
      simp only [hpr]
      split
      · rfl
      · exact DnsEffect.Lib.route_same_eq _ _)
  have hcv := DnsEffect.Table.keptCount_val row.attempts row.attempt_count pr
  rw [remove, ok.injEq, Prod.mk.injEq] at hc
  obtain ⟨hcount, rfl⟩ := hc
  rw [← hcount] at hcv
  have hsub : ∀ x ∈ attList (DnsEffect.Retry.consumeAttemptRow row
      (DnsEffect.Table.removed row.attempts row.attempt_count pr) count),
      x ∈ attList row := by
    intro x hx
    unfold attList at hx
    rw [DnsEffect.Retry.consumeAttemptRow_attempts, DnsEffect.Retry.consumeAttemptRow_attempt_count,
      DnsEffect.Table.removed_val, hcv] at hx
    simp only [List.take_left'] at hx
    have hx' : x ∈ DnsEffect.Table.kept row.attempts row.attempt_count pr := by simpa using hx
    exact (List.mem_filter.mp hx').1
  obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
  exact h.write at_ slot hp.1 hp.2 hsL (DnsEffect.Retry.consumeAttemptRow _ _ count) {
    request := rfl,
    current := rfl,
    server_next := rfl,
    udp_sends := rfl,
    remaining_le := Nat.le_refl _ } rfl rfl rfl
    (hg := fun g => RowGood.keep (Keep.of (h7 := fun x hx => hsub x hx)) g)

theorem server_fault_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot server : Usize) (route : Route) (id : U16) (h : J m tr s)
    (hp : LivePos s at_ slot)
    (hErr : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ hk : server.val < S.val,
      server.val < cntOf p.request →
        ErrFrom (lifeOf tr p.request.handle) p.request.handle (serverOf p.request server.val hk)) :
    Ok (retry.Dns.server_fault s at_ slot server route id) (J m tr) := by
  intro s' h'
  match (DnsEffect.Retry.server_fault_effect s s' at_ slot server route id).mp h' with
  | .ended (remove := remove) .. => exact (remove_server_J s at_ slot server h hp hErr s' remove).1
  | .kept (s1 := s1) (remove := remove) (stays := stays) (consume := consume) .. =>
    obtain ⟨h1, ho1⟩ := remove_server_J s at_ slot server h hp hErr s1 remove
    exact consume_attempt_J s1 at_ slot route id h1 (hp.congr (ho1 stays) stays) s' consume

theorem record_rtt_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (slot : Usize) (route : Route) (h : J m tr s) :
    Ok (rtt.Dns.record_rtt s slot route) (J m tr) := by
  intro s' h'
  cases (DnsEffect.Rtt.record_rtt_effect s s' slot route).mp h' with
  | tcp _ => exact h
  | noMean _ => exact h
  | remembered _ remember =>
    cases (DnsEffect.Rtt.remember_effect _ _ _ _ _).mp remember <;>
      exact ⟨Inv2.frame h.inv h.inv.slots rfl rfl (QKeep.same rfl), h.noq, h.holds⟩

/-- What `retry_classic` keeps: `J`, the live position, the clock, and the
lookup's request. -/
structure ClassicKeeps (m : Nat) (tr : List (LEv S)) (s s' : Dns L S A C Q P X) (at_ slot : Usize)
    (r : Lookup S) : Prop where
  inv : J m tr s'
  pos : LivePos s' at_ slot
  now : s'.now = s.now
  req : ReqAt s' at_ r

/-- `retry_classic` keeps `J`, the live position and its request. -/
theorem retry_classic_J {m : Nat} {tr : List (LEv S)}
    (s : Dns L S A C Q P X) (at_ slot : Usize) (h : J m tr s) (hp : LivePos s at_ slot)
    (r : Lookup S) (hr : ReqAt s at_ r) (hopt : r.edns ≠ .Required) :
    Ok (retry.Dns.retry_classic s slot) (fun s' => ClassicKeeps m tr s s' at_ slot r) := by
  intro s' h'
  match (DnsEffect.Retry.retry_classic_effect s s' slot).mp h' with
  | .run (s1 := s1) (row := row) (restart := restart) (read := read) (spend := spend) .. =>
  have hrs := restart_J s at_ slot h hp.1 hp.2 s1 restart
  have h1 := hrs.inv; have ho1 := hrs.order; have hc1 := hrs.count; have hn1 := hrs.now
  have hr1 := restart_req s at_ slot h.inv.slots hp r hr s1 restart
  have hp1 := hp.congr ho1 hc1
  obtain ⟨hsL, rfl⟩ := rows_index _ _ _ read
  set w : Dns L S A C Q P X := DnsResolverRecord.withRow s1 slot (DnsEffect.Retry.classic
    (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsL))) with hwdef
  have hpw : LivePos w at_ slot := hp1.congr rfl rfl
  have hw : J m tr w := by
    obtain ⟨hsL1, hpl1⟩ := livePos_row h1.inv.slots hp1
    have hreq1 : (s1.lookups.rows.val[slot.val]'(by rw [s1.lookups.rows.property]; exact hsL)).request
        = r := by
      obtain ⟨q, hq, hqr⟩ := hr1
      rw [hpl1] at hq; cases hq; exact hqr
    refine h1.write at_ slot hp1.1 hp1.2 hsL _ ?_ rfl rfl rfl (hg := fun g => ?_)
    · exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }
    · refine {
      removedOk := g.removedOk,
      unreach := g.unreach,
      pref := (fun k hk => by simp [DnsEffect.Retry.classic_preferred] at hk),
      udpOnly := g.udpOnly,
      attServers := g.attServers,
      required := (fun hrq => absurd (hreq1 ▸ hrq) hopt),
      asked := (fun he => by simp [DnsEffect.Retry.classic_edns] at he),
      cntPos := g.cntPos }
  have hrw : ReqAt w at_ r := by
    refine write_req h1.inv.slots at_ slot hp1 hsL _ ?_ rfl r hr1
    exact {
      request := rfl,
      current := rfl,
      server_next := rfl,
      udp_sends := rfl,
      remaining_le := Nat.le_refl _ }
  obtain ⟨h3, ho3, hc3⟩ := spend_J' w at_ slot hw hpw s' spend
  obtain ⟨hr3, hn3⟩ := spend_req w at_ slot hw.1.slots hpw r hrw s' spend
  exact { inv := h3, pos := hpw.congr ho3 hc3, now := by rw [hn3]; exact hn1, req := hr3 }

/-- What the reply step needs of the record: for the lookup the reply is for
and the server the engine finds it came from, a reply from that server is
the last event of that server's record. -/
def ReplyLast (tr : List (LEv S)) (s : Dns L S A C Q P X) (at_ : Usize)
    (route : Route) : Prop :=
  ∀ p, (live s.lookups)[at_.val]? = some p → ∀ slot k,
    slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot →
    reply.Dns.route_server s slot route = ok k →
    ∀ hk : k.val < S.val, k.val < cntOf p.request →
      lastSend ((lifeOf tr p.request.handle).filterMap
        (bevOf p.request.handle (serverOf p.request k.val hk))) = none

/-- An `edns_refused` that refuses: EDNS on, no OPT in the reply, and an
RCODE or mode that rules EDNS out. -/
theorem edns_refused_true {inst : message.Octets B} {p : Pending S A}
    {msg : message.Message B R} {rcode : U16} {b : Bool}
    (run : DnsEffect.Reply.EdnsRefusedRun inst p msg rcode b) (hb : b = true) :
    p.edns = true ∧ message.Message.has_opt inst msg = ok false ∧
      DnsEffect.Reply.ednsRefusal rcode p.request.edns = true := by
  cases run with
  | plain _ => cases hb
  | answered _ _ => cases hb
  | bare on opt => exact ⟨on, opt, hb⟩

/-- What the header decides, as the run's reply facts show it: TC over TCP;
an error RCODE other than NXDOMAIN; BADVERS, or no OPT with FORMERR, NOTIMP or
EDNS required, to a lookup with EDNS on. -/
theorem classify_facts (inst : message.Octets B) (p : Pending S A)
    (route : Route) (msg : message.Message B R) (act : reply.HeaderAction)
    (h : reply.classify_header inst p route msg = ok act) :
    (act = .Truncated → (factsOf inst route msg).tc = true ∧ (factsOf inst route msg).tcp = true) ∧
    (act = .ServerFault → (factsOf inst route msg).rcode ≠ 0 ∧ (factsOf inst route msg).rcode ≠ 3) ∧
    (act = .EdnsFailure → p.edns = true ∧ ((factsOf inst route msg).rcode = 16 ∨
      ((factsOf inst route msg).opt = false ∧ ((factsOf inst route msg).rcode = 1 ∨
        (factsOf inst route msg).rcode = 4 ∨ p.request.edns = .Required)))) := by
  match (DnsEffect.Reply.classify_header_effect inst p route msg act).mp h with
  | .truncated (tc := tc) =>
    have htc : (factsOf inst route msg).tc = true := by simp [factsOf, tc, ofResult_ok]
    cases route with
    | Udp loc rem =>
      rw [DnsEffect.Reply.truncationOf_udp]
      exact ⟨(fun he => by cases he), (fun he => by cases he), (fun he => by cases he)⟩
    | Tcp key =>
      rw [DnsEffect.Reply.truncationOf_tcp]
      exact ⟨fun _ => ⟨htc, rfl⟩, (fun he => by cases he), (fun he => by cases he)⟩
  | .badvers (rcode := rcode) (rc := rc) (bad := bad) (on := on) .. =>
    have hrcv : (factsOf inst route msg).rcode = rcode.val := by simp [factsOf, rc, ofResult_ok]
    refine ⟨(fun he => by cases he), (fun he => by cases he), fun _ => ⟨on, Or.inl ?_⟩⟩
    rw [hrcv, bad]; rfl
  | .refused (rcode := rcode) (rc := rc) (refused := refused) .. =>
    have hrcv : (factsOf inst route msg).rcode = rcode.val := by simp [factsOf, rc, ofResult_ok]
    refine ⟨(fun he => by cases he), (fun he => by cases he), fun _ => ?_⟩
    obtain ⟨on, opt, href⟩ := edns_refused_true
      ((DnsEffect.Reply.edns_refused_effect inst p msg rcode true).mp refused) rfl
    have hopt : (factsOf inst route msg).opt = false := by simp [factsOf, opt, ofResult_ok]
    refine ⟨on, Or.inr ⟨hopt, ?_⟩⟩
    rcases (DnsEffect.Reply.ednsRefusal_true rcode _).mp href with h1 | h4 | hm
    · left; rw [hrcv, h1]; rfl
    · right; left; rw [hrcv, h4]; rfl
    · right; right; exact hm
  | .fault (rcode := rcode) (rc := rc) (error := error) .. =>
    have hrcv : (factsOf inst route msg).rcode = rcode.val := by simp [factsOf, rc, ofResult_ok]
    refine ⟨(fun he => by cases he), fun _ => ⟨?_, ?_⟩, (fun he => by cases he)⟩
    · rw [hrcv]; intro h0; exact error.1 (UScalar.eq_of_val_eq (by rw [h0]; rfl))
    · rw [hrcv]; intro h3; exact error.2 (UScalar.eq_of_val_eq (by rw [h3]; rfl))
  | .answer .. =>
    exact ⟨(fun he => by cases he), (fun he => by cases he), (fun he => by cases he)⟩

/-- A header run on a TCP reply never asks to retry over TCP. -/
theorem classify_not_tcp {inst : message.Octets B} {p : Pending S A} {key : U64}
    {msg : message.Message B R} {act : reply.HeaderAction}
    (run : DnsEffect.Reply.ClassifyHeaderRun inst p (.Tcp key) msg act) : act ≠ .Tcp := by
  match run with
  | .truncated .. => rw [DnsEffect.Reply.truncationOf_tcp]; intro he; cases he
  | .badvers .. | .refused .. | .fault .. | .answer .. => intro he; cases he

/-- An attempt the `Answers` test passes is on the test's route. -/
theorem answers_route {t : reply.Answers} {a : Attempt} {b : Bool}
    (run : DnsEffect.Reply.AnswersTestRun t a b) (hb : b = true) :
    DnsEffect.Lib.routeSame a.route t.route = true := by
  cases run with
  | other_id _ => cases hb
  | other_route _ _ => cases hb
  | matched _ same =>
    rw [DnsEffect.Lib.route_same_eq, ok.injEq] at same
    exact same

/-- A transmission `a` sent over UDP toward the endpoint of `rem`. -/
inductive SentToward (a : Attempt) (rem : Endpoint) : Prop
  | udp (loc' rem' : Endpoint) (route : a.route = .Udp loc' rem') (same : epOf rem' = epOf rem)

/-- A reply `reply_lookup` names a lookup for answers one of its transmissions
on the reply's route: over UDP, one to the reply's source. -/
theorem reply_lookup_att (inst : message.Octets B)
    (s : Dns L S A C Q P X) (route : Route) (msg : message.Message B R) (at_ : Usize)
    (hsl : SlotsOk s.lookups)
    (h : reply.Dns.reply_lookup inst s route msg = ok at_) (hat : at_.val < s.lookups.count.val) :
    ∀ loc rem, route = .Udp loc rem → ∀ p, (live s.lookups)[at_.val]? = some p →
      ∃ a ∈ attList p, SentToward a rem := by
  intro loc rem hr p hp
  subst hr
  match (DnsEffect.Reply.reply_lookup_effect inst s _ msg at_).mp h with
  | .query .. => omega
  | .other_opcode .. => omega
  | .closed (tcp := tcp) .. => cases tcp
  | .searched (test := test) (testRoute := testRoute) (first := first) .. =>
    match (DnsEffect.Reply.first_answered_effect inst s.lookups s.now _ msg test at_).mp first with
    | .none .. => omega
    | .found (sl := slot) (p := q) (slot := hslot) (read := read) (yes := yes) .. =>
      obtain ⟨i, hi, hic, htest⟩ := (DnsEngineReplyLookup.answered_true inst _ s.now _ msg _ yes).sent
      obtain ⟨hsL, hpl⟩ := livePos_row hsl ⟨hat, hslot⟩
      obtain ⟨_, rfl⟩ := rows_index _ _ _ read
      rw [hpl] at hp; cases hp
      set q := s.lookups.rows.val[slot.val]'(by rw [s.lookups.rows.property]; exact hsL)
      set a := q.attempts.val[i]'(by rw [q.attempts.property]; exact hi)
      refine ⟨a, ?_, ?_⟩
      · unfold attList
        exact List.mem_take_iff_getElem.mpr ⟨i, by simp [q.attempts.property]; omega, rfl⟩
      · have hsame := answers_route ((DnsEffect.Reply.answers_test_effect test a true).mp htest) rfl
        rw [testRoute] at hsame
        cases har : a.route with
        | Tcp key =>
          rw [har, DnsEffect.Lib.routeSame_tcp, DnsEffect.Lib.routeIsTcp_udp] at hsame
          cases hsame
        | Udp loc' rem' =>
          rw [har, DnsEffect.Lib.routeSame_udp, Bool.and_eq_true] at hsame
          obtain ⟨r4, hr4, hiff⟩ := DnsEngineTakeReplyServer.endpoint_same_iff rem' rem
          rw [DnsEffect.Lib.endpoint_same_eq, ok.injEq] at hr4
          subst hr4
          exact .udp loc' rem' har (hiff.mp hsame.2)

/-- The row `take_reply` picked is the live row at its position. -/
theorem pick_live {inst : message.Octets B} {s : Dns L S A C Q P X} {at_ : Usize} {route : Route}
    {msg : message.Message B R} {slot server : Usize} {row : Pending S A}
    {act : reply.HeaderAction} (hsl : SlotsOk s.lookups)
    (pick : DnsEffect.Reply.TakeReplyPick inst s at_ route msg slot server row act) :
    (live s.lookups)[at_.val]? = some row := by
  obtain ⟨hsL, hpl⟩ := livePos_row hsl ⟨pick.listed, pick.slot_eq⟩
  obtain ⟨_, rfl⟩ := rows_index _ _ _ pick.read
  exact hpl

/-- `take_reply` at a live position, with nothing queued and the reply last in
its lookup's record, keeps `J`; a failure it reports rests on the reply the run
shows: TC over TCP (RFC 2181 9), BADVERS or no OPT where EDNS is required
(RFC 6891 6.2.2), or no server left that did not fail (RFC 1035 7.2). -/
theorem take_reply_J {m : Nat} {tr : List (LEv S)}
    (inst : message.Octets B) (s : Dns L S A C Q P X) (at_ : Usize) (route : Route)
    (msg : message.Message B R) (h : J m tr s) (hrep : ReplyLast tr s at_ route)
    (hS : S.val ≤ 64)
    (hev : ∀ p, (live s.lookups)[at_.val]? = some p →
      LEv.reply p.request.handle s.now (srcOf s route) (factsOf inst route msg) ∈
        lifeOf tr p.request.handle)
    (hsrc : ∀ p, (live s.lookups)[at_.val]? = some p → ∀ slot k,
      slots.Slots.slot (Pending.Insts.CoreMarkerCopy S A) s.lookups at_ = ok slot →
      reply.Dns.route_server s slot route = ok k → ∀ hk : k.val < S.val, k.val < cntOf p.request →
        srcOf s route = some (serverOf p.request k.val hk))
    (hans : ∀ loc rem, route = .Udp loc rem → ∀ p, (live s.lookups)[at_.val]? = some p →
      ∃ a ∈ attList p, SentToward a rem) :
    Ok (reply.Dns.take_reply inst s at_ route msg) (fun r => J m tr r.2) := by
  rintro ⟨t, s'⟩ h'
  match (DnsEffect.Reply.take_reply_effect inst s at_ route msg t s').mp h' with
  | .unlisted .. => exact h
  | .unslotted .. => exact h
  | .truncated (slot := slot) (server := server) (row := row) (pick := pick) (finish := finish) .. =>
    -- RFC 2181 9: TC over TCP
    have hpl := pick_live h.inv.slots pick
    have hat : at_.val < s.lookups.count.val := pick.listed
    refine finish_J s at_ _ h hat (fun p' hp' => ?_) s' finish
    rw [hpl] at hp'; cases hp'
    obtain ⟨htc, htcp⟩ := (classify_facts inst row route msg _ pick.header).1 rfl
    have hbeg := (h.inv.begun row (List.mem_of_getElem? hpl)).1
    exact FailReason.rests (List.prefix_refl tr) hbeg ⟨_, _, by exact ⟨_, hev row hpl, htc, htcp⟩⟩
  | .over_tcp (slot := slot) (server := server) (row := row) (pick := pick) (again := again) .. =>
    have hpl := pick_live h.inv.slots pick
    have hp : LivePos s at_ slot := ⟨pick.listed, pick.slot_eq⟩
    have hg := h.inv.rowsGood row (List.mem_of_getElem? hpl)
    have hcnt : (if row.request.server_count < S then row.request.server_count else S).val =
        cntOf row.request := by unfold cntOf; split <;> scalar_tac
    have hiv : ∀ n, lookup.server_count row.request = ok n →
        n = (if row.request.server_count < S then row.request.server_count else S) := by
      intro n hn
      rw [DnsEngineTakeReplyServer.server_count_spec, ok_eq_ok] at hn; exact hn.symm
    match (DnsEffect.Reply.again_over_tcp_effect s at_ slot server t s').mp again with
    | .ended (row := row') (n := n) (read := read) (count := count) (outside := outside) .. =>
      -- the reply came over UDP from none of the lookup's servers: impossible
      rw [pick.read, ok.injEq] at read
      subst read
      exfalso
      cases route with
      | Tcp key =>
        exact classify_not_tcp ((DnsEffect.Reply.classify_header_effect _ _ _ _ _).mp pick.header) rfl
      | Udp loc rem =>
        obtain ⟨a, ha', hst⟩ := hans loc rem rfl row hpl
        match hst with
        | .udp (loc' := loc') (rem' := rem') (route := har) (same := hre) =>
          obtain ⟨j, hj, hjc, hje⟩ := hg.attServers a ha' loc' rem' har
          cases (DnsEffect.Reply.route_server_effect s slot _ server).mp pick.server_eq with
          | udp read' hserver =>
            rw [pick.read, ok.injEq] at read'
            subst read'
            obtain ⟨k, hsat⟩ := DnsEngineTakeReplyServer.server_at_spec row rem
            have hk := hsat.run
            have hkr := hsat.bound
            have hbefore := hsat.ne_before
            rw [hserver, ok_eq_ok] at hk
            subst hk
            rw [hiv n count] at outside
            have hkc : (if row.request.server_count < S then row.request.server_count else S).val ≤
                server.val := by
              scalar_tac
            rw [hcnt] at hkc
            exact hbefore j hj (by omega) (by have := hje.symm.trans hre; exact this)
    | .again (row := row') (n := n) (read := read) (count := count) (inside := inside) (tcp := tcp) .. =>
      rw [pick.read, ok.injEq] at read
      subst read
      refine retry_tcp_J s at_ slot server h hp hS (fun p' hp' => ?_) s' tcp
      rw [hpl] at hp'; cases hp'
      rw [hiv n count] at inside
      have : server.val < (if row.request.server_count < S then row.request.server_count else S).val := by
        scalar_tac
      rw [hcnt] at this; exact this
  | .classic (slot := slot) (server := server) (row := row) (pick := pick) (again := again) .. =>
    have hpl := pick_live h.inv.slots pick
    have hp : LivePos s at_ slot := ⟨pick.listed, pick.slot_eq⟩
    have hpm : row ∈ live s.lookups := List.mem_of_getElem? hpl
    have hg := h.inv.rowsGood row hpm
    have hat : at_.val < s.lookups.count.val := pick.listed
    obtain ⟨-, -, hfE⟩ := classify_facts inst row route msg _ pick.header
    match (DnsEffect.Reply.again_classic_effect s at_ slot server t s').mp again with
    | .again (row := row') (s1 := s1) (read := read) (optional := optional) (classic := classic)
        (replied := replied) .. =>
      rw [pick.read, ok.injEq] at read
      subst read
      have hr0 : ReqAt s at_ row.request := ⟨_, hpl, rfl⟩
      have hopt : row.request.edns ≠ .Required := by rw [optional]; intro he; cases he
      have hck := retry_classic_J s at_ slot h hp _ hr0 hopt s1 classic
      have h1 := hck.inv; have hp1 := hck.pos; have hr1 := hck.req
      obtain ⟨hi2, hn2⟩ := replied_inv2 s1 at_ slot server h1.inv h1.noq hp1.1 hp1.2 (by
        intro p2 hp2 hk hkc
        obtain ⟨p3, hp3, hp3r⟩ := hr1
        rw [hp2] at hp3; cases hp3
        rw [hp3r] at hkc ⊢
        exact hrep _ hpl slot server pick.slot_eq pick.server_eq hk hkc) s' replied
      have hout : s'.output = s1.output :=
        ((DnsEffect.Reply.replied_effect s1 s' slot server).mp replied).same .output (by decide)
      exact ⟨hi2, hn2, by unfold QHolds; rw [hout]; exact h1.holds⟩
    | .ended (row := row') (read := read) (stop := stop) (finish := finish) .. =>
      -- RFC 6891 6.2.2: EDNS required, and the server failed it
      rw [pick.read, ok.injEq] at read
      subst read
      refine finish_J s at_ _ h hat (fun p' hp' => ?_) s' finish
      rw [hpl] at hp'; cases hp'
      obtain ⟨hon, hrc⟩ := hfE rfl
      have hreq : row.request.edns = .Required := by
        have hoff := hg.asked hon
        cases hm : row.request.edns with
        | Off => exact absurd hm hoff
        | Required => rfl
        | Optional => exact absurd ⟨hon, hm⟩ stop
      obtain ⟨xs, hxs⟩ := h.holds
      have hbeg := (h.inv.begun row hpm).1
      refine FailReason.rests (List.prefix_refl tr) hbeg ⟨hreq, (h.inv.optOk xs hxs row hpm hreq).1, ?_⟩
      have hrc' := hrc.imp id And.left
      exact ⟨_, _, _, by exact ⟨hev row hpl, hrc'⟩⟩
  | .fault_kept (slot := slot) (server := server) (row := row) (pick := pick) (fault := fault) ..
      | .fault_ended (slot := slot) (server := server) (row := row) (pick := pick)
      (fault := fault) .. =>
    -- RFC 1035 7.2: a server fault
    have hpl := pick_live h.inv.slots pick
    have hp : LivePos s at_ slot := ⟨pick.listed, pick.slot_eq⟩
    obtain ⟨-, hfS, -⟩ := classify_facts inst row route msg _ pick.header
    exact server_fault_J s at_ slot server route _ h hp (fun p' hp' hk hkc => by
      rw [hpl] at hp'; cases hp'
      obtain ⟨h0, h3⟩ := hfS rfl
      have hs := hsrc row hpl slot server pick.slot_eq pick.server_eq hk hkc
      have he := hev row hpl
      rw [hs] at he
      exact ⟨s.now, _, { mem := he, not_ok := h0, not_nx := h3 }⟩) s' fault
  | .answer (rtt := rtt) .. => exact record_rtt_J s _ route h s' rtt

end DnsResolverLog
