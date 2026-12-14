import RfcFormLinkCalls.Routers
import LinkLayer.Lemmas.Progress.Agree
import LinkLayer.Lemmas.Progress.Encode
import LinkLayer.Record.Clause.Calls
import LinkLayer.Lemmas.Progress.StateAgree
import LinkLayer.Lemmas.Progress.NdBuild

/-! # Progress, recoverability, `wake`, quiescence, and `linkRank` for `Link<Arrays>`

This file: `FlushArpTablePost`, `flush_arp_table`, `SimInv`, `SimInv.mem_of_test`, `SimInv.test_of_mem`, `SimInv.sender_wf`, and more. -/
open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerProgress

/-- What `flush_arp_table` gives about `ext`, `q'`. -/
structure FlushArpTablePost (c : _root_.Link.Calls.Config) (cur_t : Nat) (q : _root_.Link.Calls.State) (ext : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  own : (∀ e ∈ ext, (_root_.Link.Calls.rfc c).Own e)
  from_at : (_root_.Link.Calls.rfc c).From cur_t ext
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) ext q'
  owed_eq : q'.arp.owed = q.arp.owed
  clock_eq : q'.arp.clock = cur_t
  addrs4_eq : q'.addrs4 = q.addrs4
  dups_eq : q'.dups = q.dups
  nd_eq : q'.nd = q.nd
  fresh : (∀ ea ∈ q'.arp.table, cur_t < ea.2 + c.station.timeout)

theorem flush_arp_table {c : _root_.Link.Calls.Config} (hbare : c.bareIp = false) (cur_t : Nat) :
    ∀ (n : Nat) (q : _root_.Link.Calls.State),
      q.arp.table.length = n →
      q.arp.clock = cur_t →
      q.nd.missedDeadline = false →
      ¬ q.nd.Overdue c cur_t →
      ∃ ext q', FlushArpTablePost c cur_t q ext q' := by
  intro n
  induction n with
  | zero =>
    intro q hlen hclk hnm hnod
    have hnil : q.arp.table = [] := List.eq_nil_of_length_eq_zero hlen
    exact ⟨[], q, (fun _ h => by cases h), (fun _ h => by cases h), Machines.Rfc.Runs.nil rfl,
      rfl, hclk, rfl, rfl, rfl, (fun ea hea => by rw [hnil] at hea; cases hea)⟩
  | succ n ih =>
    intro q hlen hclk hnm hnod
    by_cases hexp : ∃ ea ∈ q.arp.table, ea.2 + c.station.timeout ≤ cur_t
    · obtain ⟨⟨e, a⟩, hmem, hle⟩ := hexp
      let q1 : _root_.Link.Calls.State :=
        { q with arp := { q.arp with table := q.arp.table.erase (e, a), clock := cur_t },
                 nd := { q.nd with missedDeadline := false } }
      have hnd_eq : { q.nd with missedDeadline := false } = q.nd := by
        cases q with
        | mk arp addrs4 dups nd =>
          cases nd; simp only at hnm; subst hnm; rfl
      have hstep : _root_.Link.Calls.Step c q (.station (.flush cur_t e a)) q1 := by
        refine LinkStep.station_iff.mpr ⟨{ q.arp with table := q.arp.table.erase (e, a), clock := cur_t }, false, { station := ?_, missed := ?_, next := rfl, ip_not_nd := (fun _ _ _ h => by cases h), medium := Or.inr hbare }⟩
        · exact ⟨by omega, hmem, hle, rfl⟩
        · simp [_root_.Link.Calls.missedAt, hnm, hnod]
      have hlen1 : q1.arp.table.length = n := by
        simp only [q1]
        have he := List.length_erase_of_mem hmem
        omega
      have hq1_nd : q1.nd = q.nd := hnd_eq
      obtain ⟨ext, q', hown, hfrom, hrun, howed, hclk', h4, hdups, hnd', hfresh⟩ :=
        ih q1 hlen1 rfl (by rw [hq1_nd]; exact hnm) (by rw [hq1_nd]; exact hnod)
      refine ⟨.station (.flush cur_t e a) :: ext, q', ?_, ?_, ?_, howed, hclk', h4, hdups, by rw [hnd', hq1_nd], hfresh⟩
      · intro ev hev; rcases List.mem_cons.mp hev with rfl | hev'
        · exact ⟨rfl, rfl⟩
        · exact hown ev hev'
      · intro ev hev t' ht; rcases List.mem_cons.mp hev with rfl | hev'
        · simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega
        · exact hfrom ev hev' t' ht
      · exact runs_append (runs_single_step hstep) hrun
    · push Not at hexp
      exact ⟨[], q, (fun _ h => by cases h), (fun _ h => by cases h), Machines.Rfc.Runs.nil rfl,
        rfl, hclk, rfl, rfl, rfl, hexp⟩

/-- What `SimInv` says of each own address `o` of the RFC record, by name. -/
structure OwnValid (o : _root_.Link.Nd.Host.OwnAddress) : Prop where
  specified : isUnspecified o.address = false
  not_loopback : isLoopback o.address = false
  not_multicast : isMulticast o.address = false
  valid_none : o.validUntil = none
  preferred_none : o.preferredUntil = none
  not_optimistic : ∀ b, o.status = .assigned b → b = false

/-- Simulation invariant for constructive `Recoverable` (`sim_finish`). -/
structure SimInv (c : _root_.Link.Calls.Config) (dom rdom : List Ip6)
    (q : _root_.Link.Calls.State) (cur_t : Nat) : Prop where
  dom_nodup : dom.Nodup
  dom_valid : ∀ a ∈ dom, isUnspecified a = false ∧ isLoopback a = false ∧ isMulticast a = false
  arp_owed_nil : q.arp.owed = []
  clock_le : q.arp.clock ≤ cur_t
  ipv6_enabled : q.nd.ipv6Disabled = false
  missed_false : q.nd.missedDeadline = false
  not_overdue : ¬ q.nd.Overdue c cur_t
  transmits_one : c.transmits = 1
  bareIp_false : c.bareIp = false
  mtu_bounds : minLinkMtu ≤ q.nd.vars.linkMtu ∧ q.nd.vars.linkMtu ≤ c.deviceMtu
  own_nodup : (q.nd.own.map (·.address)).Nodup
  own_valid : ∀ o ∈ q.nd.own, OwnValid o
  dad_inv : ∀ o ∈ q.nd.own, ∀ d, o.status = .tentative d → d.sent ≤ 1
  cache_dom : ∀ a en, q.nd.cache a = some en →
    (en.reach = .incomplete ∨ en.reach = .delay ∨ en.reach = .probe) → a ∈ dom
  cache_link : ∀ a en, q.nd.cache a = some en → en.reach ≠ .incomplete → ∃ m, en.linkAddr = some m
  sent_le : ∀ a en, q.nd.cache a = some en →
    (en.reach = .incomplete ∨ en.reach = .probe) → q.nd.sent a ≤ 3
  owedNs_nodup : q.nd.owedNs.Nodup
  owedNs_uniq : ∀ a act₁ act₂, (a, act₁) ∈ q.nd.owedNs → (a, act₂) ∈ q.nd.owedNs → act₁ = act₂
  owedNs_inv : ∀ a act, (a, act) ∈ q.nd.owedNs →
    a ∈ dom ∧ q.nd.sent a < 3 ∧
    ((act = .multicastNs ∧ ∃ en, q.nd.cache a = some en ∧ en.reach = .incomplete) ∨
     (act = .unicastNs ∧ ∃ en, q.nd.cache a = some en ∧ en.reach = .probe))
  owedNa_inv : ∀ s ∈ q.nd.owedNa,
    s.received ≤ cur_t ∧ q.nd.assigned s.target = true ∧
    isLoopback s.ip.src = false ∧ isMulticast s.ip.src = false ∧
    (isUnspecified s.ip.src = false → s.ip.src ∈ dom) ∧
    _root_.Link.byteAt s.icmp 0 = Kind.neighborSolicitation.type ∧
    commonBroken .neighborSolicitation s.ip s.icmp = [] ∧
    ip6At s.icmp 8 = s.target ∧
    (c.answerOnlyKnownNs = true → isUnspecified s.ip.src = false → s.replyMac.isSome = true)
  routers_dom : ∀ a d, q.nd.routers a = some d → a ∈ rdom
  /-- The places of the Default Router List hold exactly the routers listed. -/
  places_agree : q.nd.PlacesAgree

theorem SimInv.mem_of_test {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (_si : SimInv c dom rdom q cur_t)
    {a : Ip6} {d : Dad} (ht : q.nd.test a = some d) :
    ∃ o ∈ q.nd.own, o.address = a ∧ o.status = .tentative d := by
  unfold _root_.Link.Calls.NdState.test at ht
  rw [List.findSome?_eq_some_iff] at ht
  obtain ⟨l₁, o, l₂, hown, ho, -⟩ := ht
  have hmem : o ∈ q.nd.own := by rw [hown]; simp
  split at ho
  · rename_i ha
    cases hst : o.status with
    | tentative d' => rw [hst] at ho; cases ho; exact ⟨o, hmem, ha, hst⟩
    | assigned _ => rw [hst] at ho; cases ho
  · cases ho

theorem SimInv.test_of_mem {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) :
    q.nd.test o.address = some d := by
  unfold _root_.Link.Calls.NdState.test
  have haux : ∀ l : List OwnAddress, o ∈ l → (l.map (·.address)).Nodup →
      l.findSome? (fun u => if u.address = o.address then
        (match u.status with | .tentative d => some d | .assigned _ => none) else none) = some d := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons x xs ih =>
      intro hm hnodup
      rw [List.map_cons, List.nodup_cons] at hnodup
      rcases List.mem_cons.mp hm with rfl | hxs
      · simp [hst]
      · have hne : x.address ≠ o.address := fun he =>
          hnodup.1 (he ▸ List.mem_map.mpr ⟨o, hxs, rfl⟩)
        simp only [List.findSome?_cons, hne, ↓reduceIte]
        exact ih hxs hnodup.2
  exact haux q.nd.own ho si.own_nodup

theorem SimInv.sender_wf {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t) :
    (q.nd.sender c).WellFormedUpTo c.deviceMtu := by
  refine ⟨si.mtu_bounds.1, si.mtu_bounds.2, c.station.recog.station_individual, ?_, ?_⟩
  · intro a ha
    rcases ha with hass | hprox | hdad
    · simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.assigned, List.any_eq_true] at hass
      obtain ⟨o, ho, hmatch⟩ := hass
      simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
      have hv := si.own_valid o ho
      rw [← hmatch.1]; exact ⟨hv.specified, hv.not_loopback, hv.not_multicast⟩
    · cases hprox
    · simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.tentative, Option.isSome_iff_exists] at hdad
      obtain ⟨d, hd⟩ := hdad
      obtain ⟨o, ho, haeq, -⟩ := si.mem_of_test hd
      have hv := si.own_valid o ho
      rw [← haeq]; exact ⟨hv.specified, hv.not_loopback, hv.not_multicast⟩
  · intro a hdad hass
    simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.tentative, Option.isSome_iff_exists] at hdad
    obtain ⟨d, hd⟩ := hdad
    obtain ⟨o₁, ho₁, ha₁, hst₁⟩ := si.mem_of_test hd
    simp only [_root_.Link.Calls.NdState.sender, _root_.Link.Calls.NdState.assigned, List.any_eq_true] at hass
    obtain ⟨o₂, ho₂, hmatch⟩ := hass
    simp only [Bool.and_eq_true, beq_iff_eq] at hmatch
    have hnodup := si.own_nodup
    have ho_eq : o₁ = o₂ := by
      obtain ⟨i₁, hi₁, hg₁⟩ := List.getElem_of_mem ho₁
      obtain ⟨i₂, hi₂, hg₂⟩ := List.getElem_of_mem ho₂
      have heq_addr : (q.nd.own.map (·.address))[i₁]'(by simpa using hi₁) =
                      (q.nd.own.map (·.address))[i₂]'(by simpa using hi₂) := by
        simp [hg₁, hg₂, ha₁, hmatch.1]
      have hi_eq := (List.Nodup.getElem_inj_iff hnodup).mp heq_addr
      subst hi_eq; rw [← hg₁, ← hg₂]
    subst ho_eq
    rw [hst₁] at hmatch; cases hmatch.2

def simOwnWeight (o : OwnAddress) : Nat :=
  match o.status with
  | .tentative d => 10 * (2 - d.sent) + 10
  | .assigned _ => 0

def simCacheWeight (q : _root_.Link.Calls.State) (a : Ip6) : Nat :=
  match q.nd.cache a with
  | none => 0
  | some en =>
    match en.reach with
    | .reachable | .stale => 0
    | .delay => 200
    | .incomplete | .probe =>
      20 * (4 - q.nd.sent a) +
        (if (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs then 0 else 10)

def simNaWeight (q : _root_.Link.Calls.State) (s : _root_.Link.Calls.Solicited) : Nat :=
  if isUnspecified s.ip.src = false ∧ q.nd.cache s.ip.src = none then 200 else 100

def simRank (dom : List Ip6) (q : _root_.Link.Calls.State) : Nat :=
  q.nd.owedUp.length +
  (q.nd.own.map simOwnWeight).sum +
  (dom.map (simCacheWeight q)).sum +
  (q.nd.owedNa.map (simNaWeight q)).sum

/-- What a notice pull gives about the log and next state. -/
structure SimStepUpPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6)
    (q : _root_.Link.Calls.State) (cur_t : Nat) (es : List _root_.Link.Calls.Ev)
    (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : ∀ e ∈ es, (_root_.Link.Calls.rfc c).Own e
  from_at : (_root_.Link.Calls.rfc c).From cur_t es
  inv : SimInv c dom rdom q' cur_t
  rank_lt : simRank dom q' < simRank dom q

/-- Consume the head notice. If the first pop queues a router report,
consume the next head too, so the queue is shorter. -/
theorem sim_step_up {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {u : _root_.Link.Calls.Up} {rest : List _root_.Link.Calls.Up}
    (hu : q.nd.owedUp = u :: rest) :
    ∃ es q', SimStepUpPost c dom rdom q cur_t es q' := by
  suffices ∃ es q', Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
      (∀ e ∈ es, ∃ (notice : _root_.Link.Calls.Up) (selected : Option Ip6), e = .up notice selected) ∧
      ∃ queue router, queue.length = rest.length ∧
        q' = { q with nd := { q.nd with owedUp := queue, routerTold := router } } by
    obtain ⟨es, q', runs, events, queue, router, length, rfl⟩ := this
    refine ⟨es, _, runs, rfl, ?_, ?_, ?_, ?_⟩
    · intro e he
      obtain ⟨_, _, rfl⟩ := events e he
      exact ⟨rfl, rfl⟩
    · intro e he t ht
      obtain ⟨_, _, rfl⟩ := events e he
      cases ht
    · exact
        { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid, arp_owed_nil := si.arp_owed_nil
          clock_le := si.clock_le, ipv6_enabled := si.ipv6_enabled, missed_false := si.missed_false
          not_overdue := si.not_overdue, transmits_one := si.transmits_one, bareIp_false := si.bareIp_false,
          mtu_bounds := si.mtu_bounds, own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
          cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
          owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
          owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom, places_agree := si.places_agree }
    · change queue.length + _ + (dom.map (simCacheWeight q)).sum +
          (q.nd.owedNa.map (simNaWeight q)).sum < simRank dom q
      unfold simRank
      rw [hu, length]
      simp only [List.length_cons]
      omega
  let popped : _root_.Link.Calls.State := { q with nd := { q.nd with owedUp := rest } }
  by_cases full : c.bareIp = false ∧ c.maxOwedUp = some q.nd.owedUp.length
  · obtain ⟨router, allowed⟩ := q.nd.exists_defaultRouter si.places_agree
    by_cases same : router = q.nd.routerTold
    · have step : _root_.Link.Calls.Step c q (.up u router) popped := by
        refine ⟨[], rest, hu, ?_⟩
        simp only [ite_eq_left full, ite_eq_left same]
        exact ⟨allowed, rfl⟩
      exact ⟨_, popped, runs_single_step step, by simp, rest, _, rfl, rfl⟩
    · let report := _root_.Link.Calls.Up.parameters (q.nd.vars.parameters router)
      let queued := { popped with nd := { popped.nd with owedUp := rest ++ [report], routerTold := router } }
      have room : ¬ q.nd.owedUp.length ≤ rest.length := by rw [hu]; simp
      have first : _root_.Link.Calls.Step c q (.up u router) queued := by
        refine ⟨[], rest, hu, ?_⟩
        rw [ite_eq_left full, ite_eq_right same]
        refine ⟨allowed, ?_⟩
        simp [queued, popped, report, _root_.Link.Calls.NdState.tell, full.2, room]
      obtain ⟨next, queue, head⟩ : ∃ next queue, rest ++ [report] = next :: queue := by
        cases rest with
        | nil => exact ⟨report, [], rfl⟩
        | cons next rest => exact ⟨next, rest ++ [report], rfl⟩
      let final := { popped with nd := { popped.nd with owedUp := queue, routerTold := router } }
      have second : _root_.Link.Calls.Step c queued (.up next router) final := by
        refine ⟨[], queue, head, ?_⟩
        split
        · exact ⟨allowed, by simp [queued, final, popped]⟩
        · simp [queued, final, popped]
      have length : queue.length = rest.length := by
        have lengths := congrArg List.length head
        simp at lengths
        omega
      refine ⟨[.up u router, .up next router], final,
        runs_append (runs_single_step first) (runs_single_step second), ?_, queue, router, length, rfl⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨u, router, rfl⟩
      · obtain rfl := List.mem_singleton.mp he
        exact ⟨next, router, rfl⟩
  · have step : _root_.Link.Calls.Step c q (.up u) popped := by
      refine ⟨[], rest, hu, ?_⟩
      rw [ite_eq_right full]
      rfl
    exact ⟨_, popped, runs_single_step step, by simp, rest, _, rfl, rfl⟩

/-- What `sim_step_na` gives about `es`, `q'`. -/
structure SimStepNaPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (cur_t : Nat) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : ∀ e ∈ es, (_root_.Link.Calls.rfc c).Own e
  from_time : (_root_.Link.Calls.rfc c).From cur_t es
  inv : SimInv c dom rdom q' cur_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 2: emit a ready solicited Neighbor Advertisement at `cur_t`.
Under `answerOnlyKnownNs`, if the neighbor cache currently holds a resolved
entry whose link address differs from `s.replyMac`, emit one `.retargetNa` step
first so the emitted frame matches the cache entry. -/
theorem sim_step_na {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hany_bound : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true →
      cur_t ≤ s.received + maxAnycastDelayTime ∨
        q.nd.Moved cur_t (s.received + maxAnycastDelayTime) (fun _ => True))
    (hsrc_ready : c.answerOnlyKnownNs = true ∨ isUnspecified s.ip.src = true ∨
      (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true) :
    ∃ es q', SimStepNaPost c dom rdom q cur_t es q' := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  obtain ⟨hrecv, hass, hloop, hmcast, hdom_s, htype, hok, htgt, hreply_mac⟩ := si.owedNa_inv s hs
  let anyc : Bool := q.nd.own.any fun o => o.address == s.target && o.anycast
  -- Step 1 (optional): choose `dstMac`, target `s1` (possibly retargeted), and prefix run `es_pre` to `q_mid`
  have hprep : ∃ (dstMac : Mac) (s1 : _root_.Link.Calls.Solicited)
      (es_pre : List _root_.Link.Calls.Ev) (q_mid : _root_.Link.Calls.State),
      s1.received = s.received ∧ s1.ip = s.ip ∧ s1.icmp = s.icmp ∧ s1.target = s.target ∧
      Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es_pre q_mid ∧
      (∀ e ∈ es_pre, (_root_.Link.Calls.rfc c).Own e) ∧
      (_root_.Link.Calls.rfc c).From cur_t es_pre ∧
      q_mid.arp.clock ≤ cur_t ∧ q_mid.nd.ipv6Disabled = false ∧ q_mid.nd.missedDeadline = false ∧
      ¬ q_mid.nd.Overdue c cur_t ∧
      q_mid.nd.owedNa = pre ++ s1 :: post ∧
      q_mid.nd.own = q.nd.own ∧ q_mid.nd.cache = q.nd.cache ∧ q_mid.nd.vars = q.nd.vars ∧
      q_mid.nd.routers = q.nd.routers ∧
      { q_mid.at cur_t with nd := { q_mid.nd with owedNa := pre ++ post, missedDeadline := false } } =
        { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } } ∧
      (isMulticast (if isUnspecified s.ip.src then allNodes else s.ip.src) = true →
        dstMac = multicastMac (if isUnspecified s.ip.src then allNodes else s.ip.src)) ∧
      (isMulticast (if isUnspecified s.ip.src then allNodes else s.ip.src) = false →
        if c.answerOnlyKnownNs then
          s1.replyMac = some dstMac ∧
          ∀ en m, q.nd.cache (if isUnspecified s.ip.src then allNodes else s.ip.src) = some en →
            en.reach ≠ .incomplete → en.linkAddr = some m → dstMac = m
        else ∃ en, q.nd.cache (if isUnspecified s.ip.src then allNodes else s.ip.src) = some en ∧
          en.reach ≠ .incomplete ∧ en.linkAddr = some dstMac) := by
    cases hu : isUnspecified s.ip.src with
    | true =>
      refine ⟨multicastMac allNodes, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
        (fun _ h => by cases h), (fun _ h => by cases h),
        si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
        (fun _ => rfl), (fun h => by simp only [] at h; cases h)⟩
    | false =>
      by_cases hkn : c.answerOnlyKnownNs = true
      · cases hc : q.nd.cache s.ip.src with
        | none =>
          cases hrm : s.replyMac with
          | none =>
            have hs_some := hreply_mac hkn hu
            rw [hrm] at hs_some; cases hs_some
          | some m =>
            refine ⟨m, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
              (fun _ h => by cases h), (fun _ h => by cases h),
              si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
              (fun h => by simp [hmcast] at h), (fun _ => by
                simp only [hkn, ↓reduceIte, hrm, true_and]
                intro en m' hc'
                simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                rw [hc] at hc'; cases hc')⟩
        | some en =>
          by_cases hinc : en.reach = .incomplete
          · cases hrm : s.replyMac with
            | none =>
              have hs_some := hreply_mac hkn hu
              rw [hrm] at hs_some; cases hs_some
            | some m =>
              refine ⟨m, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
                (fun _ h => by cases h), (fun _ h => by cases h),
                si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
                (fun h => by simp [hmcast] at h), (fun _ => by
                  simp only [hkn, ↓reduceIte, hrm, true_and]
                  intro en' m' hc' hne'
                  simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                  rw [hc, Option.some.injEq] at hc'; subst hc'
                  exact absurd hinc hne')⟩
          · obtain ⟨m, hm⟩ := si.cache_link s.ip.src en hc hinc
            let s1 : _root_.Link.Calls.Solicited := { s with replyMac := some m }
            let q_mid : _root_.Link.Calls.State :=
              { q with nd := { q.nd with owedNa := pre ++ s1 :: post } }
            have hstep_rt : _root_.Link.Calls.Step c q (.retargetNa s m) q_mid :=
              LinkStep.retargetNa_iff.mpr ⟨pre, post,
                { known_only := hkn, ipv6_on := si.ipv6_enabled,
                  owed_split := hsplit,
                  specified := hu, resolved := ⟨en, hc, hinc, hm⟩, next := rfl }⟩
            have hnod_mid : ¬ q_mid.nd.Overdue c cur_t := by
              rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
              · rcases List.mem_append.mp hs' with hpre | hcons
                · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl
                    ⟨s', by rw [hsplit]; exact List.mem_append_left _ hpre, hany', hready', hlt'⟩)))⟩
                · rcases List.mem_cons.mp hcons with rfl | hpost
                  · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨s, hs, hany', hready', hlt'⟩)))⟩
                  · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl
                      ⟨s', by rw [hsplit]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hpost),
                        hany', hready', hlt'⟩)))⟩
              · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
            refine ⟨m, s1, [.retargetNa s m], q_mid, rfl, rfl, rfl, rfl, runs_single_step hstep_rt,
              (fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩),
              (fun e he t' ht => by
                simp only [List.mem_singleton] at he; subst he
                simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht),
              si.clock_le, si.ipv6_enabled, si.missed_false, hnod_mid, rfl, rfl, rfl, rfl, rfl,
              (by simp [q_mid, _root_.Link.Calls.State.at]),
              (fun h => by simp [hmcast] at h), (fun _ => by
                simp only [hkn, ↓reduceIte, s1, true_and]
                intro en' m' hc' _ hm'
                simp only [Bool.false_eq_true, ↓reduceIte] at hc'
                rw [hc, Option.some.injEq] at hc'; subst hc'
                rw [hm, Option.some.injEq] at hm'; exact hm')⟩
      · have hkn_f : c.answerOnlyKnownNs = false := Bool.eq_false_iff.mpr hkn
        have hres : (q.nd.cache s.ip.src).any (·.reach != .incomplete) = true := by
          rcases hsrc_ready with h0 | h1 | h2
          · exact absurd h0 hkn
          · rw [hu] at h1; cases h1
          · exact h2
        cases hc : q.nd.cache s.ip.src with
        | none => rw [hc] at hres; cases hres
        | some en =>
          rw [hc] at hres
          simp only [Option.any_some, bne_iff_ne] at hres
          obtain ⟨m, hm⟩ := si.cache_link s.ip.src en hc hres
          refine ⟨m, s, [], q, rfl, rfl, rfl, rfl, .nil rfl,
            (fun _ h => by cases h), (fun _ h => by cases h),
            si.clock_le, si.ipv6_enabled, si.missed_false, si.not_overdue, hsplit, rfl, rfl, rfl, rfl, rfl,
            (fun h => by simp [hmcast] at h), (fun _ => by
              simp only [hkn_f, Bool.false_eq_true, ↓reduceIte]
              exact ⟨en, hc, hres, hm⟩)⟩
  obtain ⟨dstMac, s1, es_pre, q_mid, hs1_recv, hs1_ip, hs1_icmp, hs1_tgt, hrun_pre, hown_pre, hfrom_pre,
    hmid_clk, hmid_en, hmid_md, hmid_nod, hmid_split, hmid_own, hmid_cache, hmid_vars, hmid_routers,
    hmid_next, hdm1, hdm2⟩ := hprep
  have hsnd : q_mid.nd.sender c = q.nd.sender c := by
    unfold _root_.Link.Calls.NdState.sender
    rw [hmid_vars]
    congr 1
    · funext a
      simp [_root_.Link.Calls.NdState.assigned, hmid_own]
    · funext a
      simp [_root_.Link.Calls.NdState.tentative, _root_.Link.Calls.NdState.test, hmid_own]
  have hwf : (q_mid.nd.sender c).WellFormedUpTo c.deviceMtu := by
    rw [hsnd]; exact si.sender_wf
  obtain ⟨opts, ip, icmp, r, w, hip_dst, hr_dst, hopt, heie⟩ :=
    build_na_encodes hwf rfl (fun _ => id) s1 anyc dstMac
      (by rw [hsnd, hs1_tgt]; exact hass)
      (by rw [hs1_ip]; exact hloop) (fun _ => by rw [hs1_ip]; exact hmcast)
      (by rw [hs1_icmp]; exact htype) (by rw [hs1_ip, hs1_icmp]; exact hok)
      (by rw [hs1_icmp, hs1_tgt]; exact htgt) (by rw [hs1_ip]; exact hdm1)
  set rep := naReply false (q_mid.nd.sender c).mac s1.ip.src s1.ip.dst s1.target anyc false true
  have hrep_dst : rep.destination = (if isUnspecified s.ip.src then allNodes else s.ip.src) := by
    simp only [rep, naReply, hs1_ip]
    by_cases hu : s.ip.src = unspecified
    · have hut := (isUnspecified_iff_eq _).mpr hu
      rw [ite_eq_left_of_eq_true _ _ (eq_true hu), ite_eq_left_of_eq_true _ _ (eq_true hut)]
    · have huf : isUnspecified s.ip.src = false := by
        cases h : isUnspecified s.ip.src
        · rfl
        · exact absurd ((isUnspecified_iff_eq _).mp h) hu
      rw [ite_eq_right_of_eq_false _ _ (eq_false hu), ite_eq_right_of_eq_false _ _ (by simp [huf])]
  -- The reply answers `s1` at any time from its receipt to the end of its
  -- window; past the window only as one a deferral moved (`NaAnswers`).
  have hans_at : ∀ tt, s1.received ≤ tt → (anyc = true → tt ≤ s1.received + maxAnycastDelayTime) →
      Answers false c.station.recog.station
        (fun a => q_mid.nd.own.any fun o => o.address == a && o.anycast)
        (fun _ => false) [(s1.received, s1.ip.src, s1.ip.dst, s1.target)] [(tt, rep)] := by
    intro tt hle hwin
    refine ⟨id, fun _ _ h => h, fun i => ?_⟩
    have hi : i = ⟨0, by simp⟩ := Fin.ext (by
      have hlt : i.val < 1 := by exact i.isLt
      change i.val = 0; omega)
    subst hi
    refine ⟨hle, fun h => ?_, true, ?_⟩
    · simp only [Bool.or_false, hmid_own, hs1_tgt] at h
      exact hwin h
    · change rep = naReply false c.station.recog.station s1.ip.src s1.ip.dst s1.target
        (q_mid.nd.own.any fun o => o.address == s1.target && o.anycast) false true
      simp only [rep, _root_.Link.Calls.NdState.sender, hmid_own, hs1_tgt, anyc]
  have hdef : q_mid.nd.deferrals = q.nd.deferrals := by
    have h := congrArg (fun x : _root_.Link.Calls.State => x.nd.deferrals) hmid_next
    simpa [_root_.Link.Calls.State.at] using h
  have hans : _root_.Link.Calls.NaAnswers c q_mid.nd s1 cur_t rep := by
    by_cases hwin : anyc = true → cur_t ≤ s.received + maxAnycastDelayTime
    · exact Or.inl (hans_at _ (by rw [hs1_recv]; exact hrecv) (fun h => by rw [hs1_recv]; exact hwin h))
    · have ha : anyc = true := Classical.byContradiction fun hna => hwin (fun h => absurd h hna)
      have hmv : q.nd.Moved cur_t (s.received + maxAnycastDelayTime) (fun _ => True) := by
        rcases hany_bound ha with h | h
        · exact absurd (fun _ => h) hwin
        · exact h
      obtain ⟨b, hb, hd, -⟩ := hmv
      refine Or.inr ⟨⟨b, by rw [hdef]; exact hb, by rw [hs1_recv]; exact hd, trivial⟩,
        hans_at _ (Nat.le_add_right _ _) (fun _ => le_refl _)⟩
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q_mid (.na cur_t s1 rep opts ip icmp r w) q' := by
    refine LinkStep.na_iff.mpr ⟨pre, post, false, { clock_le := hmid_clk, ethernet := si.bareIp_false, ipv6_on := hmid_en, owed_split := hmid_split, missed := by simp [_root_.Link.Calls.missedAt, hmid_md, hmid_nod], answers := hans, encodes := heie, dst_eq := hip_dst, unicast_resolved := ?_, tlla := hopt, next := hmid_next.symm }⟩
    intro hnmc
    rw [hip_dst, hrep_dst] at hnmc ⊢
    rw [hmid_cache]
    have hdm := hdm2 hnmc
    by_cases hkn : c.answerOnlyKnownNs = true
    · simp only [hkn, ↓reduceIte] at hdm ⊢
      exact ⟨by rw [hr_dst]; exact hdm.1, fun en m hc' hne' hm' => hr_dst.trans (hdm.2 en m hc' hne' hm')⟩
    · have hkn_f : c.answerOnlyKnownNs = false := Bool.eq_false_iff.mpr hkn
      simp only [hkn_f, Bool.false_eq_true, ↓reduceIte] at hdm ⊢
      obtain ⟨en, hc, hne, hm⟩ := hdm
      exact ⟨en, dstMac, hc, hne, hm, hr_dst⟩
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hs'_mem : s' ∈ q.nd.owedNa := by
        rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
        rcases hs' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs'_mem, hany', hready', hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  refine ⟨es_pre ++ [.na cur_t s1 rep opts ip icmp r w], q',
    runs_append hrun_pre (runs_single_step hstep), rfl,
    own_append hown_pre (fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩),
    from_append hfrom_pre (fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega),
    ?_, ?_⟩
  · refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          apply si.owedNa_inv s'
          rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
          rcases hs' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        routers_dom := si.routers_dom, places_agree := si.places_agree }
  · unfold simRank
    have hna_lt : (q'.nd.owedNa.map (simNaWeight q')).sum < (q.nd.owedNa.map (simNaWeight q)).sum := by
      have hfn : simNaWeight q' = simNaWeight q := rfl
      rw [hfn, hsplit]
      simp only [q', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hpos : 0 < simNaWeight q s := by unfold simNaWeight; split <;> omega
      omega
    have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
    simp only [q', hc_eq] at hna_lt ⊢
    omega

/-- Drop an expired unresolved anycast solicited NA at `cur_t`. -/
theorem sim_step_expire_anycast {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hany : (q.nd.own.any fun o => o.address == s.target && o.anycast) = true)
    (hexp : s.received + maxAnycastDelayTime < cur_t)
    (hspec : isUnspecified s.ip.src = false)
    (hunres : (q.nd.cache s.ip.src).all (·.reach == .incomplete) = true) :
    ∃ es q', SimStepNaPost c dom rdom q cur_t es q' := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hs
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with owedNa := pre ++ post, missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.expireUnresolvedAnycastNa cur_t s) q' :=
    LinkStep.expireUnresolvedAnycastNa_iff.mpr ⟨pre, post, false,
      { clock_le := si.clock_le, ipv6_on := si.ipv6_enabled, owed_split := hsplit,
        missed := by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue],
        anycast := hany, delay_passed := hexp, src_specified := hspec, src_unresolved := hunres, next := rfl }⟩
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, h1 | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hs'_mem : s' ∈ q.nd.owedNa := by
        rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
        rcases hs' with h | h
        · exact Or.inl h
        · exact Or.inr (List.mem_cons_of_mem _ h)
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs'_mem, hany', hready', hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  refine ⟨[.expireUnresolvedAnycastNa cur_t s], q', runs_single_step hstep, rfl,
    fun e he => by simp at he; subst he; exact ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    ?_, ?_⟩
  · refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          apply si.owedNa_inv s'
          rw [hsplit]; simp only [q', List.mem_append] at hs' ⊢
          rcases hs' with h | h
          · exact Or.inl h
          · exact Or.inr (List.mem_cons_of_mem _ h)
        routers_dom := si.routers_dom, places_agree := si.places_agree }
  · unfold simRank
    have hna_lt : (q'.nd.owedNa.map (simNaWeight q')).sum < (q.nd.owedNa.map (simNaWeight q)).sum := by
      have hfn : simNaWeight q' = simNaWeight q := rfl
      rw [hfn, hsplit]
      simp only [q', List.map_append, List.map_cons, List.sum_append, List.sum_cons]
      have hpos : 0 < simNaWeight q s := by unfold simNaWeight; split <;> omega
      omega
    have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
    simp only [q', hc_eq] at hna_lt ⊢
    omega

/-- The simulation invariant holds at any later time `next_t` at which no
timer is overdue. -/
theorem SimInv.advance {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t)
    (hnod_next : ¬ q.nd.Overdue c next_t) : SimInv c dom rdom q next_t :=
  { si with
    clock_le := Nat.le_trans si.clock_le hle
    not_overdue := hnod_next
    owedNa_inv := fun s hs => by
      obtain ⟨h1, h2⟩ := si.owedNa_inv s hs
      exact ⟨Nat.le_trans h1 hle, h2⟩ }

/-- The simulation invariant does not read the failure cooldowns. -/
theorem SimInv.with_failedUntil {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) (f : Ip6 → Option Nat) :
    SimInv c dom rdom { q with nd := { q.nd with failedUntil := f } } cur_t :=
  { si with }

/-- What is owed to IP, the router IP was told of and where selection in turn
starts are not read by `SimInv`. -/
theorem SimInv.with_told {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) (k : Nat) (o : List _root_.Link.Calls.Up) (r : Option Ip6) :
    SimInv c dom rdom { q with nd := { q.nd with routerNext := k, owedUp := o, routerTold := r } } cur_t :=
  { si with }

/-- The rank after only what is owed to IP, the router IP was told of and
where selection in turn starts change. -/
theorem simRank_told (dom : List Ip6) (q : _root_.Link.Calls.State) (k : Nat)
    (o : List _root_.Link.Calls.Up) (r : Option Ip6) :
    simRank dom { q with nd := { q.nd with routerNext := k, owedUp := o, routerTold := r } } +
        q.nd.owedUp.length = simRank dom q + o.length := by
  have cache : simCacheWeight { q with nd := { q.nd with routerNext := k, owedUp := o, routerTold := r } } =
      simCacheWeight q := rfl
  have na : simNaWeight { q with nd := { q.nd with routerNext := k, owedUp := o, routerTold := r } } =
      simNaWeight q := rfl
  unfold simRank
  rw [cache, na]
  dsimp only
  omega

/-- What `sim_step_resolve` gives about `q'`. -/
structure SimStepResolvePost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (cur_t : Nat) (s : _root_.Link.Calls.Solicited) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.resolve cur_t s.ip.src) q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own (.resolve cur_t s.ip.src)
  from_at : (_root_.Link.Calls.rfc c).From cur_t [.resolve cur_t s.ip.src]
  inv : SimInv c dom rdom q' cur_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 3: start address resolution for an unresolved `s ∈ owedNa` whose `s.ip.src` has no
cache entry and no failure cooldown running (RFC 4861 section 7.2.2). -/
theorem sim_step_resolve {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {s : _root_.Link.Calls.Solicited}
    (hs : s ∈ q.nd.owedNa)
    (hunspec : isUnspecified s.ip.src = false)
    (hc_none : q.nd.cache s.ip.src = none)
    (hcool : ¬ q.nd.CoolingDown s.ip.src cur_t)
    (room : q.nd.resolutionSerial < 2 ^ 64 - 1) :
    ∃ q', SimStepResolvePost c dom rdom q cur_t s q' := by
  obtain ⟨-, -, hloop, hmcast, hdom_f, -, -, -⟩ := si.owedNa_inv s hs
  have ha_dom : s.ip.src ∈ dom := hdom_f hunspec
  let a := s.ip.src
  let r := nudStep none (.send (q.nd.routers a).isSome)
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { (q.nd.setEntry cur_t a r.1 false).act a r.2 with missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.resolve cur_t a) q' :=
    LinkStep.resolve_iff.mpr ⟨false, { clock_le := si.clock_le, ethernet := si.bareIp_false, ipv6_on := si.ipv6_enabled, uncached := hc_none, not_cooling := hcool, resolution_room := room, specified := hunspec, not_loopback := hloop, not_multicast := hmcast, missed := by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue], next := rfl }⟩
  have hnot_in_ns : ∀ act, (a, act) ∉ q.nd.owedNs := by
    intro act hmem
    obtain ⟨-, -, hcas⟩ := si.owedNs_inv a act hmem
    rcases hcas with ⟨-, en, hc, -⟩ | ⟨-, en, hc, -⟩ <;> (rw [hc_none] at hc; cases hc)
  have hcache' : ∀ x, q'.nd.cache x = if x = a then some ⟨.incomplete, none, (q.nd.routers a).isSome⟩ else q.nd.cache x := by
    intro x; simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hsince' : ∀ x, q'.nd.since x = if x = a then cur_t else q.nd.since x := by
    intro x
    simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, a, hc_none]
  have hsent' : ∀ x, q'.nd.sent x = if x = a then 0 else q.nd.sent x := by
    intro x
    simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry, a, hc_none]
  have howedNs' : q'.nd.owedNs = q.nd.owedNs ++ [(a, .multicastNs)] := by
    have hfilt : (q.nd.owedNs.filter fun p =>
        if p.1 = a then (p.2 == .multicastNs && true) || (p.2 == .unicastNs && false) else true) = q.nd.owedNs := by
      apply List.filter_eq_self.mpr
      intro p hp
      have hne : p.1 ≠ a := fun h => hnot_in_ns p.2 (h ▸ hp)
      simp [hne]
    simpa [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry] using
      congrArg (· ++ [(a, Action.multicastNs)]) hfilt
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, ⟨x, d, htest, hcase⟩ | ⟨x, en, hcx, hcase⟩ | ⟨x, act, hxmem, hlt⟩ | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl ⟨x, d, htest, hcase⟩⟩
    · rw [hcache'] at hcx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx
        rcases hcase with ⟨h1, -⟩ | ⟨-, hnm, -, -⟩
        · cases h1
        · exact hnm (by rw [howedNs']; simp)
      · simp only [hxa, ↓reduceIte] at hcx
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hxa]
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · rw [hsi_x] at h2
          exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · rw [hsi_x] at hlt
          rw [howedNs'] at hnm hnu
          exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inr ⟨h1,
            fun h => hnm (List.mem_append_left _ h), fun h => hnu (List.mem_append_left _ h), hlt⟩⟩)⟩
    · rw [howedNs', List.mem_append, List.mem_singleton] at hxmem
      rcases hxmem with hmem | heq
      · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hmem)
        have hsi_x : q'.nd.since x = q.nd.since x := by rw [hsince']; simp [hne]
        rw [hsi_x] at hlt
        exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act, hmem, hlt⟩))⟩
      · cases heq
        have hsi_a : q'.nd.since a = cur_t := by rw [hsince']; simp
        rw [hsi_a] at hlt; omega
    · have hready0 : isUnspecified s'.ip.src = true ∨ (q.nd.cache s'.ip.src).any (·.reach != .incomplete) = true := by
        rcases hready' with h1 | h2
        · exact Or.inl h1
        · rw [hcache'] at h2
          by_cases hxa : s'.ip.src = a
          · simp [hxa] at h2
          · simp only [hxa, ↓reduceIte] at h2; exact Or.inr h2
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany', hready0, hlt'⟩)))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hsi' : SimInv c dom rdom q' cur_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := fun x en hcx hr => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; exact ha_dom
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_dom x en hcx hr
        cache_link := fun x en hcx hne => by
          rw [hcache'] at hcx
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte, Option.some.injEq] at hcx; subst hcx; exact absurd rfl hne
          · simp only [hxa, ↓reduceIte] at hcx; exact si.cache_link x en hcx hne
        sent_le := fun x en hcx hr => by
          rw [hcache'] at hcx; rw [hsent']
          by_cases hxa : x = a
          · simp [hxa]
          · simp only [hxa, ↓reduceIte] at hcx ⊢; exact si.sent_le x en hcx hr
        owedNs_nodup := by
          rw [howedNs', List.nodup_append]
          exact ⟨si.owedNs_nodup, List.nodup_singleton _, fun p hp p' hp' heq => by
            simp only [List.mem_singleton] at hp'; subst hp'; subst heq; exact hnot_in_ns .multicastNs hp⟩
        owedNs_uniq := fun x act₁ act₂ h1 h2 => by
          rw [howedNs', List.mem_append, List.mem_singleton] at h1 h2
          rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
          · exact si.owedNs_uniq x act₁ act₂ h1 h2
          · cases h2; exact absurd h1 (hnot_in_ns act₁)
          · cases h1; exact absurd h2 (hnot_in_ns act₂)
          · cases h1; cases h2; rfl
        owedNs_inv := fun x act hx => by
          rw [howedNs', List.mem_append, List.mem_singleton] at hx
          rcases hx with hm | heq
          · have hne : x ≠ a := fun h => hnot_in_ns act (h ▸ hm)
            obtain ⟨hd, hse, hcas⟩ := si.owedNs_inv x act hm
            refine ⟨hd, by rw [hsent']; simp [hne]; exact hse, ?_⟩
            rcases hcas with ⟨hact, en, hc, hr⟩ | ⟨hact, en, hc, hr⟩
            · exact Or.inl ⟨hact, en, by rw [hcache']; simp [hne]; exact hc, hr⟩
            · exact Or.inr ⟨hact, en, by rw [hcache']; simp [hne]; exact hc, hr⟩
          · cases heq
            refine ⟨ha_dom, by rw [hsent']; simp,
              Or.inl ⟨rfl, ⟨.incomplete, none, (q.nd.routers a).isSome⟩, by rw [hcache']; simp, rfl⟩⟩
        owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom, places_agree := si.places_agree }
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := by
    simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
  have hown_eq : (q'.nd.own.map simOwnWeight).sum = (q.nd.own.map simOwnWeight).sum := rfl
  have hc_add : (dom.map (simCacheWeight q')).sum ≤ (dom.map (simCacheWeight q)).sum + 80 := by
    apply list_sum_map_add dom (simCacheWeight q) (simCacheWeight q') a 80 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      rw [hcache', hsent', howedNs']
      simp only [hne, ↓reduceIte, List.mem_append, List.mem_singleton, Prod.mk.injEq, false_and, or_false]
      exact le_refl _
    · unfold simCacheWeight
      rw [hcache', hsent', howedNs']
      simp [a, hc_none]
  have hna_sub : (q'.nd.owedNa.map (simNaWeight q')).sum + 100 ≤ (q.nd.owedNa.map (simNaWeight q)).sum := by
    have howedNa_eq : q'.nd.owedNa = q.nd.owedNa := by
      simp [q', r, nudStep, _root_.Link.Calls.NdState.act, _root_.Link.Calls.NdState.setEntry]
    rw [howedNa_eq]
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem hs
    rw [hsp]
    simp only [List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    have hle_fn : ∀ s', simNaWeight q' s' ≤ simNaWeight q s' := by
      intro s'
      unfold simNaWeight
      rw [hcache']
      by_cases hxa : s'.ip.src = a
      · simp [hxa]; split <;> omega
      · simp [hxa]
    have hpre := list_sum_map_le pre (simNaWeight q') (simNaWeight q) (fun x _ => hle_fn x)
    have hpost := list_sum_map_le post (simNaWeight q') (simNaWeight q) (fun x _ => hle_fn x)
    have hs_drop : simNaWeight q' s + 100 ≤ simNaWeight q s := by
      unfold simNaWeight
      rw [hcache']
      simp [a, hunspec, hc_none]
    omega
  omega

/-- What `sim_step_nsUnsendable` gives about `q'`. -/
structure SimStepNsUnsendablePost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (cur_t : Nat) (a : Ip6) (act : Action) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.nsUnsendable cur_t a act) q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own (.nsUnsendable cur_t a act)
  from_at : (_root_.Link.Calls.rfc c).From cur_t [.nsUnsendable cur_t a act]
  inv : SimInv c dom rdom q' cur_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 4: drop an unsendable owed NS when the interface has no assigned address. -/
theorem sim_step_nsUnsendable {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat}
    (si : SimInv c dom rdom q cur_t) {a : Ip6} {act : Action}
    (hmem : (a, act) ∈ q.nd.owedNs)
    (hno_ass : ¬ ∃ x, q.nd.assigned x = true) :
    ∃ q', SimStepNsUnsendablePost c dom rdom q cur_t a act q' := by
  obtain ⟨ha_dom, hsent_lt, hact_cas⟩ := si.owedNs_inv a act hmem
  let q' : _root_.Link.Calls.State :=
    { q.at cur_t with nd := { q.nd with
      owedNs := q.nd.owedNs.erase (a, act)
      sent := fun x => if x = a then q.nd.sent x + 1 else q.nd.sent x
      since := fun x => if x = a then cur_t else q.nd.since x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.nsUnsendable cur_t a act) q' :=
    LinkStep.nsUnsendable_iff.mpr ⟨false, { clock_le := si.clock_le, ipv6_on := si.ipv6_enabled, owed := hmem, unassigned := hno_ass, missed := by simp [_root_.Link.Calls.missedAt, si.missed_false, si.not_overdue], next := rfl }⟩
  have hnot_in' : ∀ act', (a, act') ∉ q'.nd.owedNs := by
    intro act' h
    have hmem0 := List.mem_of_mem_erase h
    have heq := si.owedNs_uniq a act' act hmem0 hmem
    subst heq
    exact (List.Nodup.not_mem_erase si.owedNs_nodup) h
  have hnod' : ¬ q'.nd.Overdue c cur_t := by
    rintro ⟨-, h1 | ⟨x, en, hcx, hcase⟩ | ⟨x, act', hxmem, hlt⟩ | h4⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inl h1⟩
    · by_cases hxa : x = a
      · subst hxa
        rcases hcase with ⟨hr, -⟩ | ⟨-, -, -, hlt⟩
        · rcases hact_cas with ⟨-, en', hc', hr'⟩ | ⟨-, en', hc', hr'⟩ <;>
            (rw [hc'] at hcx; cases hcx; rw [hr'] at hr; cases hr)
        · simp [q'] at hlt; omega
      · simp only [q', hxa, ↓reduceIte] at hcase
        rcases hcase with ⟨h1, h2⟩ | ⟨h1, hnm, hnu, hlt⟩
        · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inl ⟨h1, h2⟩⟩)⟩
        · have hnm0 : (x, .multicastNs) ∉ q.nd.owedNs := fun h =>
            hnm ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          have hnu0 : (x, .unicastNs) ∉ q.nd.owedNs := fun h =>
            hnu ((List.mem_erase_of_ne (fun he => hxa (congrArg Prod.fst he))).mpr h)
          exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inl ⟨x, en, hcx, Or.inr ⟨h1, hnm0, hnu0, hlt⟩⟩)⟩
    · have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hxmem)
      have hm0 := List.mem_of_mem_erase hxmem
      simp only [q', hne, ↓reduceIte] at hlt
      exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl ⟨x, act', hm0, hlt⟩))⟩
    · exact si.not_overdue ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr h4))⟩
  have hsi' : SimInv c dom rdom q' cur_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := si.own_nodup, own_valid := si.own_valid, dad_inv := si.dad_inv
        cache_dom := si.cache_dom, cache_link := si.cache_link
        sent_le := fun x en hcx hr => by
          dsimp only [q']
          by_cases hxa : x = a
          · subst hxa; simp only [↓reduceIte]; omega
          · simp only [hxa, ↓reduceIte]; exact si.sent_le x en hcx hr
        owedNs_nodup := si.owedNs_nodup.erase _
        owedNs_uniq := fun x a₁ a₂ h1 h2 =>
          si.owedNs_uniq x a₁ a₂ (List.mem_of_mem_erase h1) (List.mem_of_mem_erase h2)
        owedNs_inv := fun x act' hx => by
          have hne : x ≠ a := fun h => hnot_in' act' (h ▸ hx)
          obtain ⟨hd, hs, hcas⟩ := si.owedNs_inv x act' (List.mem_of_mem_erase hx)
          exact ⟨hd, by simp [q', hne, hs], hcas⟩
        owedNa_inv := si.owedNa_inv, routers_dom := si.routers_dom, places_agree := si.places_agree }
  refine ⟨q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hc_sub : (dom.map (simCacheWeight q')).sum + 10 ≤ (dom.map (simCacheWeight q)).sum := by
    apply list_sum_map_sub dom (simCacheWeight q) (simCacheWeight q') a 10 si.dom_nodup ha_dom
    · intro x _ hne
      unfold simCacheWeight
      simp only [q', hne, ↓reduceIte]
      have hm_iff : (x, .multicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .multicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      have hu_iff : (x, .unicastNs) ∈ q.nd.owedNs.erase (a, act) ↔ (x, .unicastNs) ∈ q.nd.owedNs :=
        List.mem_erase_of_ne (fun h => hne (congrArg Prod.fst h))
      simp only [hm_iff, hu_iff]
      exact le_refl _
    · unfold simCacheWeight
      rcases hact_cas with ⟨rfl, en, hc, hr⟩ | ⟨rfl, en, hc, hr⟩
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inl hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
      · rw [hc]; dsimp only; rw [hr]
        have h1 : ¬ ((a, .multicastNs) ∈ q'.nd.owedNs ∨ (a, .unicastNs) ∈ q'.nd.owedNs) := by
          rintro (h | h) <;> exact hnot_in' _ h
        have h2 : (a, .multicastNs) ∈ q.nd.owedNs ∨ (a, .unicastNs) ∈ q.nd.owedNs := Or.inr hmem
        simp only [h1, ↓reduceIte, h2, q']
        omega
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  simp only [q', hna_eq] at hc_sub ⊢
  omega

/-- What `sim_step_dadNs` gives about `e`, `q'`. -/
structure SimStepDadNsPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (e : _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q e q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own e
  from_time : (_root_.Link.Calls.rfc c).From next_t [e]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

/-- Priority 5a-0: send a DAD NS at `next_t` for a tentative address with `d.sent = 0`. -/
theorem sim_step_dadNs {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t next_t : Nat}
    (si : SimInv c dom rdom q cur_t) (hle : cur_t ≤ next_t) (hnod_next : ¬ q.nd.Overdue c next_t)
    {o : OwnAddress} (ho : o ∈ q.nd.own) {d : Dad} (hst : o.status = .tentative d) (hs0 : d.sent = 0)
    (hdue : max (match (q.nd.dadTimes o.address).getLast? with
      | none => q.nd.started o.address
      | some prev => prev + q.nd.vars.retransTimer) (q.nd.dadRetryAt o.address) ≤ next_t) :
    ∃ e q', SimStepDadNsPost c dom rdom q next_t e q' := by
  have htest := si.test_of_mem ho hst
  have htent : q.nd.tentative o.address = true := by simp [_root_.Link.Calls.NdState.tentative, htest]
  let nonceOpt := if c.enhancedDad then q.nd.dadNonce o.address else none
  let opts := _root_.Link.Nd.Host.dadNonceOptions nonceOpt
  obtain ⟨ip, icmp, r, w, build_dadNs_encodes_post⟩ := build_dadNs_encodes si.sender_wf htent nonceOpt
  have hsrc := build_dadNs_encodes_post.src_eq
  have hdst := build_dadNs_encodes_post.dst_eq
  have heie := build_dadNs_encodes_post.encodes
  let a := o.address
  let q' : _root_.Link.Calls.State :=
    { q.at next_t with nd := { q.nd.setTest a { d with sent := d.sent + 1 } with
      dadTimes := fun x => if x = a then q.nd.dadTimes x ++ [next_t] else q.nd.dadTimes x
      dadRefused := fun x => if x = a then none else q.nd.dadRefused x
      missedDeadline := false } }
  have hstep : _root_.Link.Calls.Step c q (.dadNs next_t a opts ip icmp r w) q' :=
    LinkStep.dadNs_iff.mpr ⟨d, false, { clock_le := Nat.le_trans si.clock_le hle, ethernet := si.bareIp_false, ipv6_on := si.ipv6_enabled, test_eq := htest, sent_lt := by rw [si.transmits_one, hs0]; omega, due_le := hdue, src_eq := hsrc, dst_eq := hdst, encodes := heie, enhanced_opts := fun hed => by dsimp only [opts, nonceOpt, a]; rw [hed]; rfl, missed := by simp [_root_.Link.Calls.missedAt, si.missed_false, hnod_next], next := rfl }⟩
  have hown_map : q'.nd.own.map (·.address) = q.nd.own.map (·.address) := by
    simp only [q', _root_.Link.Calls.NdState.setTest, List.map_map]
    congr 1; funext x; dsimp only [Function.comp_def]
    split
    · cases x.status <;> rfl
    · rfl
  have htest' : ∀ x, q'.nd.test x = if x = a then some { d with sent := d.sent + 1 } else q.nd.test x := by
    intro x
    by_cases hxa : x = a
    · subst hxa
      simp only [↓reduceIte]
      have hmem' : { o with status := .tentative { d with sent := d.sent + 1 } } ∈ q'.nd.own := by
        simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map]
        exact ⟨o, ho, by simp [a, hst]⟩
      have hnodup' : (q'.nd.own.map (·.address)).Nodup := by rw [hown_map]; exact si.own_nodup
      -- Direct findSome? on own'
      unfold _root_.Link.Calls.NdState.test
      have hfind : ∀ l : List OwnAddress, (l.map (·.address)).Nodup →
          ∀ y ∈ l, y.address = a → y.status = .tentative { d with sent := d.sent + 1 } →
          l.findSome? (fun u => if u.address = a then
            (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
            some { d with sent := d.sent + 1 } := by
        intro l hl y hy hya hyst
        induction l with
        | nil => cases hy
        | cons z zs ih =>
          rw [List.map_cons, List.nodup_cons] at hl
          rcases List.mem_cons.mp hy with rfl | hzs
          · simp [hya, hyst]
          · have hne : z.address ≠ a := fun h => hl.1 (h ▸ hya ▸ List.mem_map.mpr ⟨y, hzs, rfl⟩)
            simp only [List.findSome?_cons, hne, ↓reduceIte]
            exact ih hl.2 hzs
      exact hfind q'.nd.own hnodup' _ hmem' rfl rfl
    · simp only [hxa, ↓reduceIte]
      unfold _root_.Link.Calls.NdState.test
      simp only [q', _root_.Link.Calls.NdState.setTest]
      have hfeq : ∀ l : List OwnAddress,
          (l.map fun u => if u.address = a then (match u.status with | .tentative _ => { u with status := .tentative { d with sent := d.sent + 1 } } | .assigned _ => u) else u).findSome?
            (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) =
          l.findSome? (fun u => if u.address = x then (match u.status with | .tentative d => some d | .assigned _ => none) else none) := by
        intro l; induction l with
        | nil => rfl
        | cons z zs ih =>
          simp only [List.map_cons, List.findSome?_cons]
          by_cases hza : z.address = a
          · have hax : a ≠ x := fun h => hxa h.symm
            cases z.status <;> simp [hza, hax, ih]
          · simp only [hza, ↓reduceIte]
            split
            · cases z.status <;> simp
            · exact ih
      exact hfeq q.nd.own
  have hnod' : ¬ q'.nd.Overdue c next_t := by
    rintro ⟨-, ⟨x, d', htx, hcas⟩ | h2 | h3 | ⟨s', hs', hany', hready', hlt'⟩ | h5⟩
    · rw [htest'] at htx
      by_cases hxa : x = a
      · subst hxa; simp only [↓reduceIte, Option.some.injEq] at htx; subst htx
        rcases hcas with ⟨hlt1, -⟩ | ⟨-, hlt2⟩
        · dsimp only at hlt1; rw [si.transmits_one, hs0] at hlt1; omega
        · simp only [q', ↓reduceIte] at hlt2
          have hgl : (q.nd.dadTimes a ++ [next_t]).getLast? = some next_t := by simp
          rw [hgl] at hlt2
          simp only [Option.getD_some] at hlt2
          omega
      · simp only [hxa, ↓reduceIte] at htx
        exact hnod_next ⟨si.ipv6_enabled, Or.inl ⟨x, d', htx,
          by simpa [q', hxa, _root_.Link.Calls.NdState.setTest] using hcas⟩⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inl h2)⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inl h3))⟩
    · have hany0 : (q.nd.own.any fun u => u.address == s'.target && u.anycast) = true := by
        simp only [q', _root_.Link.Calls.NdState.setTest, List.any_map, List.any_eq_true] at hany' ⊢
        obtain ⟨u, hu, hm⟩ := hany'
        refine ⟨u, hu, ?_⟩
        dsimp only [Function.comp_def] at hm
        split at hm
        · cases hst0 : u.status <;> simp only [hst0] at hm <;> exact hm
        · exact hm
      exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inl ⟨s', hs', hany0, hready', hlt'⟩)))⟩
    · exact hnod_next ⟨si.ipv6_enabled, Or.inr (Or.inr (Or.inr (Or.inr h5)))⟩
  have hass' : ∀ x, q'.nd.assigned x = q.nd.assigned x := by
    intro x
    simp only [q', _root_.Link.Calls.NdState.assigned, _root_.Link.Calls.NdState.setTest, List.any_map]
    congr 1; funext u; dsimp only [Function.comp_def]
    split
    · cases hst0 : u.status <;> simp [hst0]
    · rfl
  have hsi' : SimInv c dom rdom q' next_t := by
    refine
      { dom_nodup := si.dom_nodup, dom_valid := si.dom_valid
        arp_owed_nil := si.arp_owed_nil, clock_le := le_refl _
        ipv6_enabled := si.ipv6_enabled, missed_false := rfl, not_overdue := hnod'
        transmits_one := si.transmits_one, bareIp_false := si.bareIp_false, mtu_bounds := si.mtu_bounds
        own_nodup := by rw [hown_map]; exact si.own_nodup
        own_valid := fun u hu => by
          simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          have hv := si.own_valid u0 hu0
          split
          · cases hst0 : u0.status with
            | tentative _ => exact { hv with not_optimistic := fun b hb => by cases hb }
            | assigned _ => exact hv
          · exact hv
        dad_inv := fun u hu d' hst' => by
          simp only [q', _root_.Link.Calls.NdState.setTest, List.mem_map] at hu
          obtain ⟨u0, hu0, rfl⟩ := hu
          split at hst'
          · cases hst0 : u0.status with
            | tentative _ => simp only [hst0] at hst'; cases hst'; dsimp only; omega
            | assigned _ => simp only [hst0] at hst'; cases hst'
          · exact si.dad_inv u0 hu0 d' hst'
        cache_dom := si.cache_dom, cache_link := si.cache_link, sent_le := si.sent_le
        owedNs_nodup := si.owedNs_nodup, owedNs_uniq := si.owedNs_uniq, owedNs_inv := si.owedNs_inv
        owedNa_inv := fun s' hs' => by
          obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := si.owedNa_inv s' hs'
          exact ⟨Nat.le_trans h1 hle, by rw [hass']; exact h2, h3, h4, h5, h6, h7, h8⟩
        routers_dom := si.routers_dom, places_agree := si.places_agree }
  refine ⟨.dadNs next_t a opts ip icmp r w, q', hstep, rfl, ⟨rfl, rfl⟩,
    fun e he t' ht => by
      simp only [List.mem_singleton] at he; subst he
      simp [_root_.Link.Calls.rfc, Machines.Rfc.ofSteps] at ht; omega,
    hsi', ?_⟩
  unfold simRank
  have hown_lt : (q'.nd.own.map simOwnWeight).sum < (q.nd.own.map simOwnWeight).sum := by
    simp only [q', _root_.Link.Calls.NdState.setTest, List.map_map]
    have hnd : q.nd.own.Nodup := List.Nodup.of_map _ si.own_nodup
    have huniq : ∀ u ∈ q.nd.own, u ≠ o → u.address ≠ a := by
      intro u hu hne haddr
      obtain ⟨i1, hi1, hg1⟩ := List.getElem_of_mem hu
      obtain ⟨i2, hi2, hg2⟩ := List.getElem_of_mem ho
      have heq : (q.nd.own.map (·.address))[i1]'(by simpa using hi1) =
                 (q.nd.own.map (·.address))[i2]'(by simpa using hi2) := by
        simp [hg1, hg2, haddr, a]
      have hie := (List.Nodup.getElem_inj_iff si.own_nodup).mp heq
      subst hie; exact hne (by rw [← hg1, ← hg2])
    have hsub := list_sum_map_sub q.nd.own simOwnWeight
      (simOwnWeight ∘ fun u => if u.address = a then
        (match u.status with | .tentative _ => { u with status := .tentative { d with sent := d.sent + 1 } } | .assigned _ => u)
        else u) o 10 hnd ho
      (fun u hu hne => by
        simp only [Function.comp_def, huniq u hu hne, ↓reduceIte]; exact le_refl _)
      (by simp only [Function.comp_def, a, ↓reduceIte, hst, simOwnWeight, hs0]; omega)
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 10)) hsub
  have hc_eq : (dom.map (simCacheWeight q')).sum = (dom.map (simCacheWeight q)).sum := rfl
  have hna_eq : (q'.nd.owedNa.map (simNaWeight q')).sum = (q.nd.owedNa.map (simNaWeight q)).sum := rfl
  have hup_eq : q'.nd.owedUp.length = q.nd.owedUp.length := rfl
  rw [hup_eq, hc_eq, hna_eq]
  omega

/-- What `sim_step_dadEnd` gives about `q'`. -/
structure SimStepDadEndPost (c : _root_.Link.Calls.Config) (dom : List Ip6) (rdom : List Ip6) (q : _root_.Link.Calls.State) (next_t : Nat) (o : OwnAddress) (q' : _root_.Link.Calls.State) : Prop where
  step : _root_.Link.Calls.Step c q (.dadEnd next_t o.address) q'
  routers_eq : q'.nd.routers = q.nd.routers
  own : (_root_.Link.Calls.rfc c).Own (.dadEnd next_t o.address)
  from_at : (_root_.Link.Calls.rfc c).From next_t [.dadEnd next_t o.address]
  sim_inv : SimInv c dom rdom q' next_t
  rank_lt : simRank dom q' < simRank dom q

end LinkLayerProgress
