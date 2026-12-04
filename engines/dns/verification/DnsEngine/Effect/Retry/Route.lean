import DnsEngine.Effect.Retry.Select

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineRetry
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
local macro "epOf(" e:term ")" : term =>
  `(Dns.Endpoint.mk
    ((($e).addr.val.take (if ($e).wide then 16 else 4)).map (fun b : Std.U8 => UInt8.ofBitVec b.bv))
    (Fin.mk ($e).port.bv.toNat ($e).port.bv.isLt))
local macro "portOf(" p:term ")" : term =>
  `(Fin.mk ($p).bv.toNat ($p).bv.isLt)

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem bind_eq_ok {α : Type u} {β : Type v} {m : Result α} {f : α → Result β} {y : β}
    (h : Aeneas.Std.bind m f = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm, bind_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩


/-! ## `tick.Dns.udp_route` and `tick.Dns.expire` -/

private theorem udp_source_loop_sound {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (id port : Std.U16) (remote : Endpoint) (wanted : Address) :
    ∀ (k : Nat) (src : Std.Usize), src.val + k = self.config.source_count.val →
      ∀ r, tick.Dns.udp_source_loop self.now self.connection_count self.opening_count
        self.client_credits self.draw self.server_idle self.output
        self.config self.lookups.rows self.lookups.order
        self.lookups.count self.rtts self.connections self.opening id port remote wanted src =
          ok (some r) →
      ∃ loc, r = .Udp loc remote ∧ loc.port = port ∧
        Dns.Endpoint.SameFamily epOf(loc) epOf(remote) ∧
        tick.Dns.fresh self r id = ok true := by
  intro k
  induction k with
  | zero =>
    intro src hk r hok
    have hge : ¬ (src < self.config.source_count) := by scalar_tac
    unfold tick.Dns.udp_source_loop at hok; simp [hge] at hok
  | succ k ih =>
    intro src hk r hok
    have hlt : src < self.config.source_count := by scalar_tac
    unfold tick.Dns.udp_source_loop at hok
    simp only [hlt, ↓reduceIte] at hok
    obtain ⟨src1, hsrc1, hsrc1v⟩ := usize_add_ok src 1#usize (by scalar_tac)
    by_cases hP : src < P
    · simp only [hP, ↓reduceIte] at hok
      have hPv : src.val < P.val := by scalar_tac
      have hidx : Array.index_usize self.config.sources src =
          ok (self.config.sources.val[src.val]'(by rw [self.config.sources.property]; exact hPv)) := by
        simp [Array.index_usize, Slice.index_usize,
          List.getElem?_eq_getElem (by rw [self.config.sources.property]; exact hPv)]
      simp only [hidx, bind_ok] at hok
      set from_ := self.config.sources.val[src.val]'(by rw [self.config.sources.property]; exact hPv)
      obtain ⟨bfit, hfit, hok⟩ := bind_eq_ok hok
      cases bfit with
      | true =>
        have hw : from_.wide = remote.wide := by
          unfold tick.fits at hfit
          by_contra hne
          simp [hne] at hfit
        simp only [↓reduceIte] at hok
        obtain ⟨bf, hfr, hok⟩ := bind_eq_ok hok
        cases bf with
        | true =>
          simp only [↓reduceIte, ok.injEq, Option.some.injEq] at hok
          subst hok
          refine ⟨{ from_ with port }, by simp [hw], rfl, ?_, hfr⟩
          simp [Dns.Endpoint.SameFamily, hw, List.length_map, List.length_take,
            from_.addr.property, remote.addr.property]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, hsrc1, bind_ok] at hok
          exact ih src1 (by simp at hsrc1v; omega) r hok
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hsrc1, bind_ok] at hok
        exact ih src1 (by simp at hsrc1v; omega) r hok
    · simp only [hP, ↓reduceIte, hsrc1, bind_ok] at hok
      exact ih src1 (by simp at hsrc1v; omega) r hok

private theorem udp_route_loop_sound {L S A C Q P X : Std.Usize}
    (self : Dns L S A C Q P X) (slot : Std.Usize) (all_in : Bool) (id port : Std.U16)
    (count : Std.Usize) (hslot : slot.val < L.val) :
    ∀ (k : Nat) (srv : Std.Usize), srv.val + k = count.val →
      ∀ res, tick.Dns.udp_route_loop self.now self.connection_count self.opening_count
        self.client_credits self.draw self.server_idle self.output
        self.config.work_limit self.config.max_retained
        self.config.max_lookups self.config.udp_receive self.config.udp_minimum
        self.config.no_history self.config.retry_limit self.config.tcp_wait
        self.config.server_idle self.config.sources self.config.source_count
        self.config.excluded self.config.excluded_count
        self.config.unicast self.config.unicast_count self.lookups.rows
        self.lookups.order self.lookups.count self.rtts self.connections self.opening
        slot all_in id port self.config.retry_limit count srv = ok (some res) →
      ∃ loc rem, res.2 = .Udp loc rem ∧ loc.port = port ∧
        Dns.Endpoint.SameFamily epOf(loc) epOf(rem) ∧
        tick.Dns.fresh self res.2 id = ok true := by
  intro k
  induction k with
  | zero =>
    intro srv hk res hok
    have hge : ¬ (srv < count) := by scalar_tac
    unfold tick.Dns.udp_route_loop at hok; simp [hge] at hok
  | succ k ih =>
    intro srv hk res hok
    have hlt : srv < count := by scalar_tac
    have hidx : Array.index_usize self.lookups.rows slot =
        ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot)]
    obtain ⟨srv1, hsrv1, hsrv1v⟩ := usize_add_ok srv 1#usize (by scalar_tac)
    unfold tick.Dns.udp_route_loop at hok
    simp only [hlt, ↓reduceIte, hidx, bind_ok] at hok
    set prow := self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)
    obtain ⟨b, his, hok⟩ := bind_eq_ok hok
    obtain ⟨b1, hrdy, hok⟩ := bind_eq_ok hok
    cases hbb : (b && b1) with
    | false =>
      simp only [hbb, Bool.false_eq_true, ↓reduceIte, hsrv1, bind_ok] at hok
      exact ih srv1 (by simp at hsrv1v; omega) res hok
    | true =>
      simp only [hbb, ↓reduceIte] at hok
      obtain ⟨oroute, hsrc, hok⟩ := bind_eq_ok hok
      cases oroute with
      | none =>
        simp only [hsrv1, bind_ok] at hok
        exact ih srv1 (by simp at hsrv1v; omega) res hok
      | some route =>
        simp only [ok.injEq, Option.some.injEq] at hok
        subst hok
        unfold tick.Dns.udp_source at hsrc
        split at hsrc
        · simp at hsrc
        rename_i hnsrv
        have hltS : srv.val < S.val := by scalar_tac
        have hrem_idx : Array.index_usize prow.request.servers srv =
            ok (prow.request.servers.val[srv.val]'(by rw [prow.request.servers.property]; exact hltS)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [prow.request.servers.property]; exact hltS)]
        have hwant_idx : Array.index_usize prow.request.sources srv =
            ok (prow.request.sources.val[srv.val]'(by rw [prow.request.sources.property]; exact hltS)) := by
          simp [Array.index_usize, Slice.index_usize,
            List.getElem?_eq_getElem (by rw [prow.request.sources.property]; exact hltS)]
        simp only [hidx, bind_ok, hrem_idx, hwant_idx] at hsrc
        obtain ⟨loc, hloc⟩ := udp_source_loop_sound self id port _ _ self.config.source_count.val 0#usize (by simp) route hsrc
        exact ⟨loc, _, hloc⟩

/-- RFC 5452 9.2, RFC 791 3.1, RFC 8200 3: when `tick::Dns::udp_route` selects
a UDP route, its source port lies in `Dns.QueryPortRange`, is not in the
configured exclusions, has `Dns.Endpoint.SameFamily` with the server, and is
fresh (`tick::Dns::fresh`) for `id`. -/
theorem udp_route_rfc {L S A C Q P X : Std.Usize}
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
  obtain ⟨bu, hbu, hbu_iff, -⟩ := DnsEngineConfig.usable_port_rfc self.config port hx
  unfold tick.Dns.udp_route at hroute
  simp only [hbu, bind_ok] at hroute
  cases bu with
  | false => simp at hroute
  | true =>
    simp only [↓reduceIte] at hroute
    have hidx : Array.index_usize self.lookups.rows slot =
        ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot)]
    simp only [hidx, bind_ok] at hroute
    set prow := self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot)
    obtain ⟨bpt, hpt, hroute⟩ := bind_eq_ok hroute
    cases bpt with
    | true => simp at hroute
    | false =>
      have hcnt : lookup.server_count prow.request =
          ok (if prow.request.server_count < S then prow.request.server_count else S) := by
        unfold lookup.server_count; split <;> rfl
      set cnt := if prow.request.server_count < S then prow.request.server_count else S
      simp only [Bool.false_eq_true, ↓reduceIte, hcnt, bind_ok] at hroute
      obtain ⟨hrange, hnex⟩ := hbu_iff.mp rfl
      refine ⟨hrange, hnex, ?_⟩
      exact udp_route_loop_sound self slot all_in id port cnt hslot cnt.val 0#usize (by simp) (srv, route) hroute

/-- RFC 1035 7.1: when a lookup's work counter has reached 0 (`remaining = 0`,
having used all `lim.work` units of `Dns.Resolver.RequestLimits`) after its last
transmission, while `self.now < row.next` (the reply to its last send is still in
flight) and `self.now < row.request.deadline`, `tick::Dns::expire` returns
`(false, self)` and waits for the in-flight reply instead of exhausting the
lookup prematurely. -/
theorem expire_waits_in_flight_rfc {L S A C Q P X : Std.Usize}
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
  have hidx : Array.index_usize self.lookups.rows slot =
      ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)) := by
    simp [Array.index_usize, Slice.index_usize,
      List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot_lt)]
  have hndl : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now) := by
    scalar_tac
  have hnnxt : ¬ ((self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now) := by
    scalar_tac
  refine ⟨?_, ?_⟩
  · unfold tick.Dns.expire
    simp only [hslot_eq, bind_ok, hnslot, ↓reduceIte, hidx, hndl, hrem, hnnxt,
      decide_true, decide_false, Bool.and_false, Bool.false_eq_true]
  · simp [hrem, hlim]

/-- RFC 1035 7.1, RFC 1123 6.1.3.3, RFC 1034 5.2.3: when a lookup's work
counter reaches zero (`remaining = 0`) and its wait timer has elapsed
(`row.next ≤ self.now`), `tick::Dns::expire` stops the lookup (`stopped = true`)
and finishes it with `Failure.Timeout` or `Failure.Exhausted` (the actual failure
`why` passed to `tick::Dns::finish`), whose `Dns.Resolver.Result` meets
`Dns.Resolver.RetryExhaustionOk` (for the engine's configured `work_limit` and
`retry_limit`) and `Dns.Resolver.TemporaryFailureNotAbsence`. -/
theorem expire_exhausted_rfc {L S A C Q P X : Std.Usize}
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
  have hidx : Array.index_usize self.lookups.rows slot =
      ok (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)) := by
    simp [Array.index_usize, Slice.index_usize,
      List.getElem?_eq_getElem (by rw [self.lookups.rows.property]; exact hslot_lt)]
  have hnxt : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).next <= self.now := by
    scalar_tac
  unfold tick.Dns.expire
  simp only [hslot_eq, bind_ok, hnslot, ↓reduceIte, hidx]
  by_cases hdl : (self.lookups.rows.val[slot.val]'(by rw [self.lookups.rows.property]; exact hslot_lt)).request.deadline <= self.now
  · obtain ⟨s', hs'⟩ := hfin .Timeout
    refine ⟨true, .Timeout, s', by simp [hdl, hs'], hs', ?_, fun _ => ⟨by decide, by decide⟩⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero, decide_true]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨s', hs'⟩ := hfin .Exhausted
    refine ⟨true, .Exhausted, s', by simp [hdl, hrem, hnxt, hs'], hs', ?_, fun _ => ⟨by decide, by decide⟩⟩
    simp only [hrem, show (0#u32).val = 0 from rfl, Nat.sub_zero, decide_true]
    exact ⟨Nat.le_refl _, hret, fun _ _ => ⟨rfl, rfl⟩⟩

/-- Server `j` is removed when bit `j` of the row's mask is set. -/
theorem removed_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) :
    lookup.removed p j = ok (decide (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1)) := by
  unfold lookup.removed
  by_cases hj : j >= 64#usize
  · have : ¬ (j.val < 64) := by scalar_tac
    simp [hj, this]
  · have hjv : j.val < 64 := by scalar_tac
    obtain ⟨z, hz, hzv, -⟩ := ok_of_spec
      (UScalar.ShiftRight_spec (x := p.removed) (y := j) (by scalar_tac))
    have hand : (z &&& 1#u64).val = p.removed.val / 2 ^ j.val % 2 := by
      rw [UScalar.val_and, show (1#u64).val = 1 from rfl, Nat.and_one_is_mod, hzv,
        Nat.shiftRight_eq_div_pow]
    simp only [hj, ↓reduceIte, hz, lift, bind_ok, bind_tc_ok]
    rcases Nat.mod_two_eq_zero_or_one (p.removed.val / 2 ^ j.val) with h | h
    · have hne : ¬ (z &&& 1#u64 = 1#u64) := fun he => by
        have := congrArg UScalar.val he
        rw [hand, h] at this
        simp at this
      simp [hne, h]
    · have he : z &&& 1#u64 = 1#u64 := UScalar.eq_of_val_eq (by rw [hand, h]; rfl)
      simp [he, h, hjv]

/-- The sends to server `j` a row counts on transport `tcp`: none past the table. -/
def sentOn {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) (tcp : Bool) : Nat :=
  if tcp then (p.tcp_sends.val.getD j.val 0#u32).val else (p.udp_sends.val.getD j.val 0#u32).val

theorem sends_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) (tcp : Bool) :
    ∃ v, lookup.sends p j tcp = ok v ∧ v.val = sentOn p j tcp := by
  unfold lookup.sends sentOn
  by_cases hj : j >= S
  · have hn : ¬ (j.val < S.val) := by scalar_tac
    refine ⟨0#u32, by simp [hj], ?_⟩
    have h1 : p.tcp_sends.val.length = S.val := p.tcp_sends.property
    have h2 : p.udp_sends.val.length = S.val := p.udp_sends.property
    cases tcp <;> simp [List.getD, List.getElem?_eq_none_iff.mpr (by omega : p.tcp_sends.val.length ≤ j.val),
      List.getElem?_eq_none_iff.mpr (by omega : p.udp_sends.val.length ≤ j.val)]
  · have hlt : j.val < S.val := by scalar_tac
    have h1 : j.val < p.tcp_sends.val.length := by rw [p.tcp_sends.property]; exact hlt
    have h2 : j.val < p.udp_sends.val.length := by rw [p.udp_sends.property]; exact hlt
    cases tcp
    · exact ⟨p.udp_sends.val[j.val]'h2, by simp [hj, Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem h2], by simp [List.getD, List.getElem?_eq_getElem h2]⟩
    · exact ⟨p.tcp_sends.val[j.val]'h1, by simp [hj, Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem h1], by simp [List.getD, List.getElem?_eq_getElem h1]⟩

/-- RFC 1035 7.1 (`eligibleServers`): server `j` is not removed and was sent
to fewer than `retry` times on the row's transport. -/
theorem eligible_spec {S A : Std.Usize} (p : Pending S A) (j : Std.Usize) (retry : Std.U32) :
    lookup.eligible p j retry =
      ok (decide (¬ (j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1) ∧
        sentOn p j p.tcp < retry.val)) := by
  unfold lookup.eligible
  rw [removed_spec, bind_ok]
  by_cases hr : j.val < 64 ∧ p.removed.val / 2 ^ j.val % 2 = 1
  · simp [hr]
  · obtain ⟨v, hv, hvv⟩ := sends_spec p j p.tcp
    simp only [hr, decide_false, Bool.false_eq_true, ↓reduceIte, hv, bind_ok, not_false_eq_true,
      true_and]
    rw [← hvv]
    congr 1

/-- The server a TCP retry waits for (`retryTcp`, board ruling (ii)): the one
that truncated while it is eligible over TCP, otherwise none. -/
def tcpPref {S A : Std.Usize} (p : Pending S A) (server : Std.Usize) (retry : Std.U32) : Option Std.U8 :=
  if ¬ (server.val < 64 ∧ p.removed.val / 2 ^ server.val % 2 = 1) ∧ sentOn p server true < retry.val
  then some (UScalar.cast .U8 server) else none

/-- `retryTcp`, unfolded: after `restart`, the row goes over TCP and waits for
`tcpPref`, and one unit of work is spent. -/
theorem retry_tcp_eq {L S A C Q P X : Std.Usize} (self : Dns L S A C Q P X) (slot server : Std.Usize)
    (hslot : slot.val < L.val) :
    retry.Dns.retry_tcp self slot server = (do
      let self1 ← retry.Dns.restart self slot
      retry.Dns.spend { self1 with lookups := { self1.lookups with
        rows := Aeneas.Std.Array.set self1.lookups.rows slot
          { (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot)) with
            tcp := true,
            preferred := tcpPref (self1.lookups.rows.val[slot.val]'(by
              rw [self1.lookups.rows.property]; exact hslot)) server self1.config.retry_limit } } }
        slot) := by
  unfold retry.Dns.retry_tcp
  congr 1
  funext self1
  · have hm : Array.index_usize self1.lookups.rows slot =
        ok (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot)) := by
      simp [Array.index_usize, Slice.index_usize,
        List.getElem?_eq_getElem (by rw [self1.lookups.rows.property]; exact hslot)]
    simp only [Array.index_mut_usize, hm, bind_ok, bind_tc_ok]
    change (do
      let keep ← lookup.eligible { (self1.lookups.rows.val[slot.val]'(by
        rw [self1.lookups.rows.property]; exact hslot)) with tcp := true } server self1.config.retry_limit
      let o ← (if keep then (do let i ← lift (UScalar.cast .U8 server); ok (some i)) else ok none)
      retry.Dns.spend { self1 with lookups := { self1.lookups with
        rows := Aeneas.Std.Array.set self1.lookups.rows slot
          { (self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot)) with
            tcp := true, preferred := o } } } slot) = _
    simp only [eligible_spec, bind_tc_ok]
    split
    · rename_i hk
      have hp : tcpPref (self1.lookups.rows.val[slot.val]'(by
          rw [self1.lookups.rows.property]; exact hslot)) server self1.config.retry_limit =
          some (UScalar.cast .U8 server) := by
        unfold tcpPref; exact ite_eq_left_of_eq_true _ _ (eq_true (of_decide_eq_true hk))
      rw [hp]; simp [lift]
      try rfl
    · rename_i hk
      have hp : tcpPref (self1.lookups.rows.val[slot.val]'(by
          rw [self1.lookups.rows.property]; exact hslot)) server self1.config.retry_limit = none := by
        unfold tcpPref
        exact ite_eq_right_of_eq_false _ _ (eq_false (of_decide_eq_false (Bool.of_not_eq_true hk)))
      rw [hp]; simp

/-- RFC 2181 9 and RFC 7766 5: after a truncated UDP reply `r` (`r.header.tc = true`,
`replyLimit < Dns.tcpMessageLimit`), `retry::Dns::retry_tcp` switches the lookup in
`slot` to TCP (`row.tcp = true`), clearing in-flight UDP attempts and scheduling an
immediate retry (`next = self.now`) on a TCP channel whose limit (`Dns.tcpMessageLimit`)
satisfies `Dns.TcReplyHandling`. -/
theorem retry_tcp_rfc {L S A C Q P X : Std.Usize}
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
  have hmut : ∀ (arr : Array (Pending S A) L),
      Array.index_mut_usize arr slot =
        ok (arr.val[slot.val]'(by rw [arr.property]; exact hslot_lt),
          fun v => Aeneas.Std.Array.set arr slot v) := by
    intro arr
    simp [Array.index_mut_usize, Array.index_usize, Slice.index_usize,
      List.getElem?_eq_getElem (by rw [arr.property]; exact hslot_lt)]
  set row0 := self1.lookups.rows.val[slot.val]'(by rw [self1.lookups.rows.property]; exact hslot_lt)
  set row1 : Pending S A := { row0 with attempt_count := 0#usize, next := self1.now }
  set arr1 := Aeneas.Std.Array.set self1.lookups.rows slot row1
  have harr1_get : arr1.val[slot.val]'(by rw [arr1.property]; exact hslot_lt) = row1 := by
    simp [arr1, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]
  set row2 : Pending S A := { row1 with tcp := true, preferred := tcpPref row1 server self1.config.retry_limit }
  set arr2 := Aeneas.Std.Array.set arr1 slot row2
  have harr2_get : arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt) = row2 := by
    simp [arr2, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]
  have hgt0 : row2.remaining > 0#u32 := by
    change row0.remaining > 0#u32; scalar_tac
  obtain ⟨rem1, hrem1, -⟩ := ok_of_spec (UScalar.sub_spec (x := row2.remaining) (y := 1#u32) (by scalar_tac))
  obtain ⟨cred1, hcred1, -⟩ := ok_of_spec (UScalar.sub_spec (x := self1.client_credits) (y := 2#u64) (by scalar_tac))
  set row3 : Pending S A := { row2 with remaining := rem1 }
  set arr3 := Aeneas.Std.Array.set arr2 slot row3
  have harr3_get : arr3.val[slot.val]'(by rw [arr3.property]; exact hslot_lt) = row3 := by
    simp [arr3, Aeneas.Std.Array.set_val_eq, List.getElem_set_self]
  have hrestart : retry.Dns.restart self slot =
      ok { self1 with lookups := { self1.lookups with rows := arr1 } } := by
    unfold retry.Dns.restart
    rw [hclear, bind_ok, hmut self1.lookups.rows, bind_ok]
    rfl
  have hspend : retry.Dns.spend { self1 with lookups := { self1.lookups with rows := arr2 } } slot =
      ok { self1 with client_credits := cred1, lookups := { self1.lookups with rows := arr3 } } := by
    unfold retry.Dns.spend
    rw [hmut arr2, bind_ok]
    change (if (arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt)).remaining > 0#u32 then do
        let i ← (arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt)).remaining - 1#u32
        let i1 ← self1.client_credits - 2#u64
        let a := Aeneas.Std.Array.set arr2 slot
          { (arr2.val[slot.val]'(by rw [arr2.property]; exact hslot_lt)) with remaining := i }
        ok { self1 with client_credits := i1, lookups := { self1.lookups with rows := a } }
      else _) = _
    simp only [harr2_get, hgt0, ↓reduceIte, hrem1, hcred1, bind_ok, bind_tc_ok]
    rfl
  refine ⟨{ self1 with client_credits := cred1, lookups := { self1.lookups with rows := arr3 } }, ?_, ?_, ?_, ?_, ?_⟩
  · rw [retry_tcp_eq self slot server hslot_lt, hrestart, bind_ok]
    simp only [harr1_get]
    exact hspend
  · simp [harr3_get, row3, row2]
  · simp [harr3_get, row3, row2, row1]
  · simp [harr3_get, row3, row2, row1]
  · simp only [harr3_get, row3, row2, ↓reduceIte]
    exact ⟨Nat.le_of_lt hlim, fun n hn => by cases hn; exact le_refl _,
      fun _ => ⟨rfl, fun _ => ⟨Dns.tcpMessageLimit, rfl, hlim⟩⟩⟩

end DnsEngineRetry
