import FictionetEngineDns
import DnsEngine.Lemmas.Resolver.Endpoint
import DnsEngine.Lemmas.Resolver.UsablePort
import DnsEngine.Effect.Lib.DnsNew
import DnsEngine.Effect.Config.TablesValid
import DnsEngine.Effect.Lib.ConfigUdpDelay
import DnsEngine.Lemmas.Resolver.Select
import DnsEngine.Record.Clause.Expire
import DnsEngine.Effect.Tick.Expire
import DnsEngine.Effect.Retry.Spend
import DnsEngine.Effect.Retry.RetryTcp
import DnsEngine.Effect.Lookup.Removed
import DnsEngine.Effect.Cancel
import DnsEngine.Effect.TakeReply.Retry

/-! # `recordRtt`: the RTT sample a reply gives, one spec per function

A reply on UDP to a lookup with exactly one transmission on its route gives a
sample (`rtt::sole_send`, RFC 1035 7.3, `DnsEngineRetry.sole_send_rtt_rfc`);
the RTT cache then keeps the mean of the sample and the remembered value for
that pair (`remember`). These specs show the step always ends and changes
nothing but the RTT cache, for an RTT table whose order entries name its rows
(`count ≤ 1024`, every entry below 1024), a clock below `2 ^ 63` and
remembered values below `2 ^ 63`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsEngineTakeReplyRtt

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

variable {L S A C Q P X : Std.Usize}

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_ok (a b : Std.Usize) (h : a.val + b.val ≤ Usize.max) :
    ∃ z : Std.Usize, a + b = ok z ∧ z.val = a.val + b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv⟩

private theorem usize_sub_ok (a b : Std.Usize) (h : b.val ≤ a.val) :
    ∃ z : Std.Usize, a - b = ok z ∧ z.val = a.val - b.val := by
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.sub_spec (x := a) (y := b) (by scalar_tac))
  exact ⟨z, hz, by simpa using hzv.1⟩

theorem index_ok {α : Type} {n : Std.Usize} (v : Array α n) (i : Std.Usize)
    (h : i.val < v.val.length) : Array.index_usize v i = ok (v.val[i.val]'h) := by
  simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem h]

theorem endpoint_same_total (a b : Endpoint) : ∃ r, Endpoint.same a b = ok r := by
  obtain ⟨ra, hra, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc a b
  unfold Endpoint.same
  by_cases hp : a.port = b.port
  · exact ⟨ra, by simp [hp, hra]⟩
  · exact ⟨false, by simp [bne_iff_ne, hp]⟩

theorem rtt_test_total (k : rtt.RttFor) (x : Rtt) :
    ∃ b, rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test k x = ok b := by
  obtain ⟨ra, hra, -⟩ := DnsEngineConfig.endpoint_same_addr_rfc x.local k.local
  obtain ⟨rs, hrs⟩ := endpoint_same_total x.remote k.remote
  unfold rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt.test Rtt.is_for
  cases ra with
  | false => exact ⟨false, by simp [hra]⟩
  | true => exact ⟨rs, by simp [hra, hrs]⟩

/-- `slot` always ends. -/
theorem slot_total {T : Type} {N : Std.Usize} (cp : core.marker.Copy T) (s : slots.Slots T N)
    (at_ : Std.Usize) : ∃ r, slots.Slots.slot cp s at_ = ok r := by
  unfold slots.Slots.slot
  by_cases h : at_ < N
  · have hl : at_.val < s.order.val.length := by rw [s.order.property]; scalar_tac
    exact ⟨UScalar.cast .Usize (s.order.val[at_.val]'hl), by simp only [h, ↓reduceIte, index_ok s.order at_ hl, bind_ok, bind_tc_ok, lift]⟩
  · exact ⟨0#usize, by simp only [h, ↓reduceIte]⟩

/-- `find_from` always ends. -/
theorem find_from_loop_total {T K : Type} {N : Std.Usize} (inst : table.Test K T)
    (s : slots.Slots T N) (test : K) (htot : ∀ x, ∃ b, inst.test test x = ok b) :
    ∀ (n : Nat) (at_ : Std.Usize), s.count.val - at_.val = n →
      ∃ r, slots.Slots.find_from_loop inst s test at_ = ok r := by
  intro n
  induction n with
  | zero =>
    intro at_ hn
    have hge : ¬ (at_ < s.count) := by scalar_tac
    exact ⟨s.count, by unfold slots.Slots.find_from_loop; simp only [hge, ↓reduceIte]⟩
  | succ n ih =>
    intro at_ hn
    have hlt : at_ < s.count := by scalar_tac
    obtain ⟨a1, ha1, ha1v⟩ := usize_add_ok at_ 1#usize (by scalar_tac)
    obtain ⟨r, hr⟩ := ih a1 (by simp at ha1v; omega)
    by_cases hN : at_ < N
    · have hl : at_.val < s.order.val.length := by rw [s.order.property]; scalar_tac
      obtain ⟨i, hi⟩ : ∃ i : Std.Usize, i = UScalar.cast .Usize (s.order.val[at_.val]'hl) :=
        ⟨_, rfl⟩
      by_cases hs : i < N
      · have hl2 : i.val < s.rows.val.length := by rw [s.rows.property]; scalar_tac
        obtain ⟨b, hb⟩ := htot (s.rows.val[i.val]'hl2)
        cases b with
        | true =>
          refine ⟨at_, ?_⟩
          unfold slots.Slots.find_from_loop
          simp only [hlt, hN, ↓reduceIte, index_ok s.order at_ hl, lift, bind_ok, bind_tc_ok,
            ← hi, hs, index_ok s.rows i hl2, hb]
        | false =>
          refine ⟨r, ?_⟩
          unfold slots.Slots.find_from_loop
          simp only [hlt, hN, ↓reduceIte, index_ok s.order at_ hl, lift, bind_ok, bind_tc_ok,
            ← hi, hs, index_ok s.rows i hl2, hb, Bool.false_eq_true, ha1, hr]
      · refine ⟨r, ?_⟩
        unfold slots.Slots.find_from_loop
        simp only [hlt, hN, ↓reduceIte, index_ok s.order at_ hl, lift, bind_ok, bind_tc_ok,
          ← hi, hs, ha1, hr]
    · refine ⟨r, ?_⟩
      unfold slots.Slots.find_from_loop
      simp only [hlt, hN, ↓reduceIte, ha1, bind_ok, bind_tc_ok, hr]

/-- `remove_all_loop` always ends, and keeps the order entries among the old
ones and the count within the table. -/
theorem remove_all_loop_spec {T K : Type} {N : Std.Usize} (cp : core.marker.Copy T)
    (inst : table.Test K T) (test : K) (htot : ∀ x, ∃ b, inst.test test x = ok b) :
    ∀ (n : Nat) (s : slots.Slots T N) (at_ : Std.Usize), s.count.val = n → s.count.val ≤ N.val →
      ∃ res, slots.Slots.remove_all_loop cp inst s test at_ = ok res ∧
        res.2.2.val ≤ N.val ∧ ∀ v ∈ res.2.1.val, v ∈ s.order.val := by
  intro n
  induction n with
  | zero =>
    intro s at_ hn hc
    have hge : ¬ (at_ < s.count) := by scalar_tac
    exact ⟨(s.rows, s.order, s.count),
      by unfold slots.Slots.remove_all_loop; simp only [hge, ↓reduceIte], hc, fun v hv => hv⟩
  | succ n ih =>
    intro s at_ hn hc
    by_cases hlt : at_ < s.count
    · obtain ⟨s1, _hrm⟩ := DnsEngineCancel.remove_at_spec cp s at_
        (by scalar_tac) hc
      have hs1 := _hrm.ok_eq; have hcnt1 := _hrm.count_pred; have hmem1 := _hrm.order_sub
      obtain ⟨at1, hat1⟩ := find_from_loop_total inst s1 test htot _ at_ rfl
      obtain ⟨res, hres, hres1, hres2⟩ := ih s1 at1 (by omega) (by omega)
      refine ⟨res, ?_, hres1, fun v hv => hmem1 v (hres2 v hv)⟩
      unfold slots.Slots.remove_all_loop
      simp only [hlt, ↓reduceIte, hs1, bind_ok, bind_tc_ok, slots.Slots.find_from, hat1, hres]
    · exact ⟨(s.rows, s.order, s.count),
        by unfold slots.Slots.remove_all_loop; simp only [hlt, ↓reduceIte], hc, fun v hv => hv⟩

/-- `shift_down` always ends, for any count. -/
theorem shift_down_loop_total {N : Std.Usize} :
    ∀ (k : Nat) (order : Array Std.U16 N) (kk : Std.Usize), kk.val = k →
      ∃ r, slots.shift_down_loop order kk = ok r := by
  intro k
  induction k with
  | zero =>
    intro order kk hk
    have hng : ¬ (kk > 0#usize) := by scalar_tac
    exact ⟨order, by unfold slots.shift_down_loop; simp only [hng, ↓reduceIte]⟩
  | succ k ih =>
    intro order kk hk
    have hpos : kk > 0#usize := by scalar_tac
    obtain ⟨k1, hk1, hk1v⟩ := usize_sub_ok kk 1#usize (by scalar_tac)
    by_cases hN : kk < N
    · have hl : k1.val < order.val.length := by rw [order.property]; scalar_tac
      obtain ⟨o1, ho1, -⟩ := ok_of_spec (Array.update_spec order kk (order.val[k1.val]'hl)
        (by scalar_tac))
      obtain ⟨r, hr⟩ := ih o1 k1 (by simp at hk1v; omega)
      refine ⟨r, ?_⟩
      unfold slots.shift_down_loop
      simp only [hpos, hN, ↓reduceIte, hk1, bind_ok, bind_tc_ok, index_ok order k1 hl, ho1, hr]
    · obtain ⟨r, hr⟩ := ih order k1 (by simp at hk1v; omega)
      refine ⟨r, ?_⟩
      unfold slots.shift_down_loop
      simp only [hpos, hN, ↓reduceIte, hk1, bind_ok, bind_tc_ok, hr]

/-- `push_front` always ends on a table whose order entries name its rows. -/
theorem push_front_total {T : Type} {N : Std.Usize} (cp : core.marker.Copy T)
    (s : slots.Slots T N) (entry : T) (hent : ∀ v ∈ s.order.val, v.val < N.val) :
    ∃ s', slots.Slots.push_front cp s entry = ok s' := by
  unfold slots.Slots.push_front
  by_cases hfull : s.count >= N
  · exact ⟨s, by simp only [hfull, ↓reduceIte]⟩
  · have hcl : s.count.val < s.order.val.length := by rw [s.order.property]; scalar_tac
    have hlt := hent _ (List.getElem_mem hcl)
    obtain ⟨i, hi⟩ : ∃ i : Std.Usize, i = UScalar.cast .Usize (s.order.val[s.count.val]'hcl) :=
      ⟨_, rfl⟩
    have hiv : i.val < N.val := by rw [hi]; scalar_tac
    obtain ⟨rows1, hrows1, -⟩ := ok_of_spec (Array.update_spec s.rows i entry (by scalar_tac))
    obtain ⟨o1, ho1⟩ := shift_down_loop_total s.count.val s.order s.count rfl
    have hN0 : 0 < N.val := by scalar_tac
    obtain ⟨o2, ho2, -⟩ := ok_of_spec (Array.update_spec o1 0#usize
      (s.order.val[s.count.val]'hcl) (by scalar_tac))
    obtain ⟨c1, hc1, -⟩ := usize_add_ok s.count 1#usize (by scalar_tac)
    refine ⟨{ s with rows := rows1, order := o2, count := c1 }, ?_⟩
    simp only [hfull, ↓reduceIte, index_ok s.order s.count hcl, bind_ok, bind_tc_ok, lift, ← hi,
      hrows1, slots.shift_down, ho1, ho2, hc1]

/-- `remove_all` of any key always ends, and keeps the count and the order
entries within the cache's rows. -/
theorem remove_all_total (s : slots.Slots Rtt 1024#usize) (k : rtt.RttFor)
    (hcnt : s.count.val ≤ 1024) (hent : ∀ v ∈ s.order.val, v.val < 1024) :
    ∃ s1, slots.Slots.remove_all Rtt.Insts.CoreMarkerCopy
      rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt s k = ok s1 ∧ s1.count.val ≤ 1024 ∧
      ∀ v ∈ s1.order.val, v.val < 1024 := by
  have hN : (1024#usize : Std.Usize).val = 1024 := rfl
  obtain ⟨at0, hat0⟩ := find_from_loop_total rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt
    s k (rtt_test_total k) _ 0#usize rfl
  obtain ⟨res, hres, hcnt1, hmem1⟩ := remove_all_loop_spec
    Rtt.Insts.CoreMarkerCopy rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt
    k (rtt_test_total k) _ s at0 rfl (by rw [hN]; exact hcnt)
  refine ⟨{ s with rows := res.fst, order := res.snd.fst, count := res.snd.snd }, ?_,
    le_of_le_of_eq hcnt1 hN, fun v hv => hent v (hmem1 v hv)⟩
  unfold slots.Slots.remove_all
  simp only [slots.Slots.find_from, hat0, bind_ok, bind_tc_ok, hres]
  try rfl

/-- `remember` always ends and changes only the RTT cache. -/
theorem remember_spec (self : Dns L S A C Q P X)
    (loc rem : Endpoint) (value : Std.U64)
    (hcnt : self.rtts.count.val ≤ 1024)
    (hent : ∀ v ∈ self.rtts.order.val, v.val < 1024) :
    ∃ s', rtt.Dns.remember self loc rem value = ok { self with rtts := s' } := by
  have hN : (1024#usize : Std.Usize).val = 1024 := rfl
  have hR : RTT_ROWS = 1024#usize := by simp [RTT_ROWS]
  unfold rtt.Dns.remember
  -- The key the code removes: `loc` and `rem`.
  generalize hrm : slots.Slots.remove_all Rtt.Insts.CoreMarkerCopy
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt self.rtts _ = rm
  obtain ⟨s1, hremall, hcnt1, hent1⟩ : ∃ s1, rm = ok s1 ∧ s1.count.val ≤ 1024 ∧
      ∀ v ∈ s1.order.val, v.val < 1024 := by
    rw [← hrm]; exact remove_all_total self.rtts _ hcnt hent
  by_cases hfull : s1.count >= RTT_ROWS
  · have hc1024 : s1.count.val = 1024 := by
      have : (1024 : Nat) ≤ s1.count.val := by rw [hR] at hfull; scalar_tac
      omega
    obtain ⟨m1, hm1, hm1v⟩ := usize_sub_ok RTT_ROWS 1#usize (by rw [hR]; decide)
    have hm1val : m1.val = 1023 := by rw [hR] at hm1v; simpa using hm1v
    obtain ⟨s2, _hrm⟩ := DnsEngineCancel.remove_at_spec Rtt.Insts.CoreMarkerCopy
      s1 m1 (by omega) (by rw [hN]; omega)
    have hs2 := _hrm.ok_eq; have hmem2 := _hrm.order_sub
    simp only [hremall, bind_ok, bind_tc_ok, hfull, ↓reduceIte, hm1, hs2]
    -- The row the code puts in front: `loc`, `rem` and `value`.
    generalize hpf : slots.Slots.push_front Rtt.Insts.CoreMarkerCopy s2 _ = pf
    obtain ⟨s3, hs3⟩ : ∃ s3, pf = ok s3 := by
      rw [← hpf]
      exact push_front_total Rtt.Insts.CoreMarkerCopy s2 _
        (fun v hv => by rw [hN]; exact hent1 v (hmem2 v hv))
    exact ⟨s3, by simp only [hs3, bind_ok]⟩
  · simp only [hremall, bind_ok, bind_tc_ok, hfull, ↓reduceIte]
    generalize hpf : slots.Slots.push_front Rtt.Insts.CoreMarkerCopy s1 _ = pf
    obtain ⟨s3, hs3⟩ : ∃ s3, pf = ok s3 := by
      rw [← hpf]
      exact push_front_total Rtt.Insts.CoreMarkerCopy s1 _ (fun v hv => by rw [hN]; exact hent1 v hv)
    exact ⟨s3, by simp only [hs3, bind_ok]⟩

/-- `remembered`: the value, when there is one, is a row's value. -/
theorem remembered_spec (self : Dns L S A C Q P X)
    (loc rem : Endpoint) :
    ∃ o, rtt.Dns.remembered self loc rem = ok o ∧
      ∀ v, o = some v → ∃ x ∈ self.rtts.rows.val, x.value = v := by
  have hR : RTT_ROWS = 1024#usize := by simp [RTT_ROWS]
  unfold rtt.Dns.remembered
  -- The key the code looks up: `loc` and `rem`.
  generalize hfd : slots.Slots.find Rtt.Insts.CoreMarkerCopy
    rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt self.rtts _ = fd
  obtain ⟨at0, hfind⟩ : ∃ at0, fd = ok at0 := by
    rw [← hfd]
    unfold slots.Slots.find slots.Slots.find_from
    exact find_from_loop_total rtt.RttFor.Insts.Fictionet_engine_dnsTableTestRtt
      self.rtts _ (rtt_test_total _) _ 0#usize rfl
  by_cases hlt : at0 < self.rtts.count
  · obtain ⟨slot, hslot⟩ := slot_total Rtt.Insts.CoreMarkerCopy self.rtts at0
    by_cases hs : slot < RTT_ROWS
    · have hl2 : slot.val < self.rtts.rows.val.length := by
        rw [self.rtts.rows.property]; rw [hR] at hs; scalar_tac
      refine ⟨some (self.rtts.rows.val[slot.val]'hl2).value, ?_,
        fun v hv => ⟨_, List.getElem_mem hl2, Option.some.inj hv⟩⟩
      simp only [hfind, bind_ok, bind_tc_ok, hlt, ↓reduceIte, hslot, hs,
        index_ok self.rtts.rows slot hl2]
    · exact ⟨none, by simp only [hfind, bind_ok, bind_tc_ok, hlt, ↓reduceIte, hslot, hs],
        fun v hv => by cases hv⟩
  · exact ⟨none, by simp only [hfind, bind_ok, bind_tc_ok, hlt, ↓reduceIte],
      fun v hv => by cases hv⟩

theorem saturating_sub_val (a b : Std.U64) :
    (core.num.U64.saturating_sub a b).val = a.val - b.val := by
  have ha : a.val < 2 ^ 64 := by scalar_tac
  show (BitVec.ofNat 64 (max 0 (a.val - b.val))).toNat = a.val - b.val
  rw [BitVec.toNat_ofNat, Nat.zero_max]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) ha)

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
  have hslL : ¬ (slot >= L) := by scalar_tac
  obtain ⟨ss, hss, -⟩ := DnsEngineRetry.sole_send_rtt_rfc p route self.now hac
  cases route with
  | Tcp key =>
    exact ⟨self, {
      ok_eq := by unfold rtt.Dns.record_rtt; rfl,
      lookups := rfl, output := rfl, client_credits := rfl, now := rfl,
      connections := rfl, connection_count := rfl, on_none := fun _ => rfl }⟩
  | Udp loc rem =>
    cases ss with
    | none =>
      refine ⟨self, {
        ok_eq := ?_, lookups := rfl, output := rfl, client_credits := rfl, now := rfl,
        connections := rfl, connection_count := rfl, on_none := fun _ => rfl }⟩
      unfold rtt.Dns.record_rtt rtt.Dns.rtt_mean
      simp only [hslL, ↓reduceIte, hidx, bind_ok, bind_tc_ok, hss]
    | some sent =>
      obtain ⟨o, ho, hov⟩ := remembered_spec self loc rem
      have hsample := saturating_sub_val self.now sent
      obtain ⟨mean, hmean⟩ : ∃ mean,
          rtt.Dns.rtt_mean self slot (.Udp loc rem) loc rem = ok (some mean) := by
        cases o with
        | none =>
          refine ⟨core.num.U64.saturating_sub self.now sent, ?_⟩
          unfold rtt.Dns.rtt_mean
          simp only [hslL, ↓reduceIte, hidx, bind_ok, bind_tc_ok, hss, lift, ho]
        | some old =>
          obtain ⟨x, hx, hxv⟩ := hov old rfl
          have hold : old.val < 2 ^ 63 := by rw [← hxv]; exact hval x hx
          obtain ⟨sum, hsum, -⟩ := ok_of_spec (UScalar.add_spec (x := old)
            (y := core.num.U64.saturating_sub self.now sent) (by rw [hsample]; scalar_tac))
          obtain ⟨half, hhalf, -⟩ := UScalar.div_spec sum (y := 2#u64) (by decide)
          refine ⟨half, ?_⟩
          unfold rtt.Dns.rtt_mean
          simp only [hslL, ↓reduceIte, hidx, bind_ok, bind_tc_ok, hss, lift, ho, hsum, hhalf]
      obtain ⟨s', hrem⟩ := remember_spec self loc rem mean hcnt hent
      refine ⟨{ self with rtts := s' }, {
        ok_eq := ?_, lookups := rfl, output := rfl, client_credits := rfl, now := rfl,
        connections := rfl, connection_count := rfl, on_none := fun h => ?_ }⟩
      · unfold rtt.Dns.record_rtt
        simp only [hmean, bind_ok, bind_tc_ok, hrem]
      · rw [hss] at h; simp at h

end DnsEngineTakeReplyRtt
