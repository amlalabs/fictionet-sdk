import FictionetEngineDns
import Library
import DnsEngine.Effect.Lib.Scalar
import DnsEngine.Effect.Endpoint.Same
import DnsEngine.Effect.Endpoint.SameAddr
import DnsEngine.Effect.Rtt.IsFor
import DnsEngine.Effect.Rtt.RttForTest
import DnsEngine.Effect.Rtt.Remember
import DnsEngine.Effect.Rtt.Remembered
import DnsEngine.Effect.Rtt.RttMean
import DnsEngine.Effect.Rtt.RecordRtt
import DnsEngine.Effect.Slots.Find
import DnsEngine.Effect.Slots.FindFrom
import DnsEngine.Effect.Slots.Slot
import DnsEngine.Effect.Slots.RemoveAt
import DnsEngine.Effect.Slots.RemoveAll
import DnsEngine.Effect.Slots.PushFront
import DnsEngine.Effect.Constants.RttRows
import DnsEngine.Lemmas.Resolver.Select
import DnsEngine.Lemmas.Resolver.TakeReply.Retry

/-! # `recordRtt`: the RTT sample a reply gives

A reply on UDP to a lookup with exactly one transmission on its route gives a
sample (`rtt::sole_send`, RFC 1035 7.3, `DnsEngineRetry.sole_send_rtt_rfc`);
the RTT cache then keeps the mean of the sample and the remembered value for
that pair (`remember`). `record_rtt_spec` says the step always ends and
changes nothing but the RTT cache, for an RTT table whose order entries name
its rows (`count ≤ 1024`, every entry below 1024), a clock below `2 ^ 63` and
remembered values below `2 ^ 63`. Every call is read through its effect
lemma; the runs are built with them. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns DnsEffect.Lib

namespace DnsEngineTakeReplyRtt

variable {L S A C Q P X : Std.Usize}

/-- Whether a cache row is for the pair `loc`, `rem`: what `Rtt::is_for`
answers. -/
def rttHit (loc rem : Endpoint) (row : Rtt) : Bool :=
  if endpointSameAddr row.local loc then endpointSame row.remote rem else false

/-- The cache key's test answers `rttHit`. -/
theorem rtt_test_hit (loc rem : Endpoint) (row : Rtt) :
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test (DnsEffect.Rtt.rttForKey loc rem) row =
      ok (rttHit loc rem row) := by
  rw [DnsEffect.Rtt.rtt_for_test_key, rtt_is_for_effect]
  unfold rttHit
  cases h : endpointSameAddr row.local loc with
  | true => exact .sameAddr (by rw [endpoint_same_addr_eq, h]) (endpoint_same_eq _ _)
  | false => exact .otherAddr (by rw [endpoint_same_addr_eq, h])

/-- The rounds of `remove_all` from position `at_` on a table that fits run,
and keep the order's entries among the old ones. -/
private theorem remove_all_from (loc rem : Endpoint) :
    ∀ (n : Nat) (s : slots.Slots Rtt 1024#usize) (at_ : Usize), s.count.val = n →
      s.count.val ≤ 1024 →
      ∃ s', DnsEffect.Slots.RemoveAllFrom Rtt.Insts.CoreMarkerCopy
          rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt (DnsEffect.Rtt.rttForKey loc rem)
          s at_ s' ∧
        ∀ v ∈ s'.order.val, v ∈ s.order.val := by
  intro n
  induction n with
  | zero => intro s at_ hn _; exact ⟨s, .done (by omega), fun v hv => hv⟩
  | succ n ih =>
    intro s at_ hn hc
    by_cases hlt : at_.val < s.count.val
    · obtain ⟨s1, hrm⟩ := DnsEffect.Slots.remove_at_ok Rtt.Insts.CoreMarkerCopy s at_
      have run := (DnsEffect.Slots.remove_at_effect _ _ _ _).mp hrm
      have hc1 := run.count_val hlt (le_of_le_of_eq hc rfl)
      obtain ⟨at1, hat1⟩ := usize_of_le (DnsEffect.Slots.findFrom_le s1 (rttHit loc rem) at_.val)
      have hfind := (DnsEffect.Slots.find_from_effect Rtt.Insts.CoreMarkerCopy
        rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s1 (DnsEffect.Rtt.rttForKey loc rem)
        (rttHit loc rem) (fun x _ => rtt_test_hit loc rem x) at_ at1).mpr hat1
      obtain ⟨s', hrest, hsub⟩ := ih s1 at1 (by omega) (by omega)
      exact ⟨s', .step hlt hrm hfind hrest, fun v hv => run.order_sub v (hsub v hv)⟩
    · exact ⟨s, .done (by omega), fun v hv => hv⟩

/-- `push_front` answers on a table whose order entries name its rows. -/
private theorem push_front_ok (s : slots.Slots Rtt 1024#usize) (entry : Rtt)
    (hent : ∀ v ∈ s.order.val, v.val < 1024) :
    ∃ s', slots.Slots.push_front Rtt.Insts.CoreMarkerCopy s entry = ok s' := by
  by_cases hfull : 1024 ≤ s.count.val
  · exact ⟨s, (DnsEffect.Slots.push_front_effect _ _ _ _).mpr (.full hfull)⟩
  · have hlt : s.count.val < (1024#usize).val := by show s.count.val < 1024; omega
    have hl : s.count.val < s.order.val.length := by rw [s.order.property]; exact hlt
    have hfree : (DnsEffect.Slots.firstFree s).val < (1024#usize).val := by
      unfold DnsEffect.Slots.firstFree
      rw [List.getD_eq_getElem _ _ hl]
      exact hent _ (List.getElem_mem hl)
    obtain ⟨c, hc, -⟩ := Library.usize_add_ok s.count 1#usize (by scalar_tac)
    exact ⟨_, (DnsEffect.Slots.push_front_effect _ _ _ _).mpr (.room hlt hfree hc)⟩

/-- `remember` answers and changes only the RTT cache. -/
private theorem remember_ok (self : Dns L S A C Q P X) (loc rem : Endpoint) (value : Std.U64)
    (hcnt : self.rtts.count.val ≤ 1024)
    (hent : ∀ v ∈ self.rtts.order.val, v.val < 1024) :
    ∃ s', rtt.Dns.remember self loc rem value = ok { self with rtts := s' } := by
  obtain ⟨at0, hat0⟩ := usize_of_le (DnsEffect.Slots.findFrom_le self.rtts (rttHit loc rem) 0)
  have hfind := (DnsEffect.Slots.find_from_effect Rtt.Insts.CoreMarkerCopy
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt self.rtts (DnsEffect.Rtt.rttForKey loc rem)
    (rttHit loc rem) (fun x _ => rtt_test_hit loc rem x) 0#usize at0).mpr hat0
  obtain ⟨s0, hrun, hsub0⟩ := remove_all_from loc rem _ self.rtts at0 rfl hcnt
  have hclear := (DnsEffect.Slots.remove_all_effect _ _ self.rtts s0 _).mpr ⟨at0, hfind, hrun⟩
  have hent0 : ∀ v ∈ s0.order.val, v.val < 1024 := fun v hv => hent v (hsub0 v hv)
  by_cases hfull : s0.count ≥ RTT_ROWS
  · obtain ⟨last, hlast, -⟩ := Library.sub_ok RTT_ROWS 1#usize (by rw [rtt_rows_val]; decide)
    obtain ⟨s1, hdrop⟩ := DnsEffect.Slots.remove_at_ok Rtt.Insts.CoreMarkerCopy s0 last
    have hent1 : ∀ v ∈ s1.order.val, v.val < 1024 := fun v hv =>
      hent0 v (((DnsEffect.Slots.remove_at_effect _ _ _ _).mp hdrop).order_sub v hv)
    obtain ⟨s2, hpush⟩ := push_front_ok s1 (DnsEffect.Rtt.rememberRow loc rem value) hent1
    exact ⟨s2, (DnsEffect.Rtt.remember_effect _ _ _ _ _).mpr
      (.full hclear hfull hlast hdrop hpush)⟩
  · obtain ⟨s2, hpush⟩ := push_front_ok s0 (DnsEffect.Rtt.rememberRow loc rem value) hent0
    exact ⟨s2, (DnsEffect.Rtt.remember_effect _ _ _ _ _).mpr (.fits hclear hfull hpush)⟩

/-- `remembered` answers; the value, when there is one, is a row's value. -/
private theorem remembered_ok (self : Dns L S A C Q P X) (loc rem : Endpoint) :
    ∃ o, rtt.Dns.remembered self loc rem = ok o ∧
      ∀ v, o = some v → ∃ x ∈ self.rtts.rows.val, x.value = v := by
  obtain ⟨at0, hat0⟩ := usize_of_le (DnsEffect.Slots.findFrom_le self.rtts (rttHit loc rem) 0)
  have hfind := (DnsEffect.Slots.find_effect Rtt.Insts.CoreMarkerCopy
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt self.rtts (DnsEffect.Rtt.rttForKey loc rem)
    (rttHit loc rem) (fun x _ => rtt_test_hit loc rem x) at0).mpr hat0
  by_cases hlt : at0 < self.rtts.count
  · have hslot := DnsEffect.Slots.slot_eq Rtt.Insts.CoreMarkerCopy self.rtts at0
    by_cases hs : DnsEffect.Slots.slotAt self.rtts at0 < RTT_ROWS
    · have hl2 : (DnsEffect.Slots.slotAt self.rtts at0).val < self.rtts.rows.val.length := by
        rw [self.rtts.rows.property]
        rw [rtt_rows_eq] at hs
        scalar_tac
      exact ⟨_, (DnsEffect.Rtt.remembered_effect _ _ _ _).mpr
          (.found hfind hlt hslot hs (array_index_ok _ _ hl2)),
        fun v hv => ⟨_, List.getElem_mem hl2, Option.some.inj hv⟩⟩
    · exact ⟨none, (DnsEffect.Rtt.remembered_effect _ _ _ _).mpr (.outside hfind hlt hslot hs),
        fun v hv => by cases hv⟩
  · exact ⟨none, (DnsEffect.Rtt.remembered_effect _ _ _ _).mpr (.absent hfind hlt),
      fun v hv => by cases hv⟩

/-- `recordRtt` always ends and changes nothing but the RTT cache; without a
sample (a TCP reply, or not exactly one transmission on the route) it changes
nothing. -/
structure RecordRttSpec (s0 : Dns L S A C Q P X) (slot : Std.Usize) (route : Route)
    (p : Pending S A) (s' : Dns L S A C Q P X) : Prop where
  ok_eq : rtt.Dns.record_rtt s0 slot route = ok s'
  lookups : s'.lookups = s0.lookups
  output : s'.output = s0.output
  client_credits : s'.client_credits = s0.client_credits
  now : s'.now = s0.now
  connections : s'.connections = s0.connections
  connection_count : s'.connection_count = s0.connection_count
  on_none : rtt.sole_send p route = ok none → s' = s0

theorem record_rtt_spec (self : Dns L S A C Q P X)
    (slot : Std.Usize) (route : Route) (p : Pending S A)
    (hrow : self.lookups.rows.val[slot.val]? = some p) (hac : p.attempt_count.val ≤ A.val)
    (hnow : self.now.val < 2 ^ 63)
    (hval : ∀ x ∈ self.rtts.rows.val, x.value.val < 2 ^ 63)
    (hcnt : self.rtts.count.val ≤ 1024)
    (hent : ∀ v ∈ self.rtts.order.val, v.val < 1024) :
    ∃ self', RecordRttSpec self slot route p self' := by
  obtain ⟨hsl, hidx⟩ := DnsEngineTakeReplyRetry.row_index self.lookups.rows slot p hrow
  have hslL : ¬ (slot ≥ L) := by scalar_tac
  obtain ⟨ss, hss, -⟩ := DnsEngineRetry.sole_send_rtt_rfc p route self.now hac
  cases route with
  | Tcp key =>
    exact ⟨self, {
      ok_eq := (DnsEffect.Rtt.record_rtt_effect _ _ _ _).mpr (.tcp key),
      lookups := rfl, output := rfl, client_credits := rfl, now := rfl,
      connections := rfl, connection_count := rfl, on_none := fun _ => rfl }⟩
  | Udp loc rem =>
    cases ss with
    | none =>
      exact ⟨self, {
        ok_eq := (DnsEffect.Rtt.record_rtt_effect _ _ _ _).mpr
          (.noMean ((DnsEffect.Rtt.rtt_mean_effect _ _ _ _ _ _).mpr (.noSample hslL hidx hss))),
        lookups := rfl, output := rfl, client_credits := rfl, now := rfl,
        connections := rfl, connection_count := rfl, on_none := fun _ => rfl }⟩
    | some sent =>
      obtain ⟨o, ho, hov⟩ := remembered_ok self loc rem
      obtain ⟨mean, hmean⟩ : ∃ mean,
          rtt.Dns.rtt_mean self slot (.Udp loc rem) loc rem = ok (some mean) := by
        cases o with
        | none =>
          exact ⟨_, (DnsEffect.Rtt.rtt_mean_effect _ _ _ _ _ _).mpr (.first hslL hidx hss ho)⟩
        | some old =>
          obtain ⟨x, hx, hxv⟩ := hov old rfl
          have hold : old.val < 2 ^ 63 := by rw [← hxv]; exact hval x hx
          have hsample := DnsEffect.Rtt.rttMeanSample_val self sent
          obtain ⟨sum, hsum, -⟩ := ok_of_spec (UScalar.add_spec (x := old)
            (y := DnsEffect.Rtt.rttMeanSample self sent) (by rw [hsample]; scalar_tac))
          obtain ⟨half, hhalf, -⟩ := UScalar.div_spec sum (y := 2#u64) (by decide)
          exact ⟨half, (DnsEffect.Rtt.rtt_mean_effect _ _ _ _ _ _).mpr
            (.mean hslL hidx hss ho hsum hhalf)⟩
      obtain ⟨s', hrem⟩ := remember_ok self loc rem mean hcnt hent
      refine ⟨{ self with rtts := s' }, {
        ok_eq := (DnsEffect.Rtt.record_rtt_effect _ _ _ _).mpr (.remembered hmean hrem),
        lookups := rfl, output := rfl, client_credits := rfl, now := rfl,
        connections := rfl, connection_count := rfl, on_none := fun h => ?_ }⟩
      rw [hss] at h; simp at h

end DnsEngineTakeReplyRtt
