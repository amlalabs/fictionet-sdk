import LinkLayer.Lemmas.Progress.Encode

/-! # Simulation invariant and rank for `Link<Arrays>` progress proofs -/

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
  fresh : (∀ ea ∈ q'.arp.table, cur_t < ea.2.merged + c.station.timeout)

theorem flush_arp_table {c : _root_.Link.Calls.Config} (hbare : c.bareIp = false) (cur_t : Nat) :
    ∀ (n : Nat) (q : _root_.Link.Calls.State),
      q.arp.table.length = n →
      q.arp.clock = cur_t →
      q.nd.missedDeadline = false →
      ¬ Late c q.nd cur_t →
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
    by_cases hexp : ∃ ea ∈ q.arp.table, ea.2.merged + c.station.timeout ≤ cur_t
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
        · exact missedAt_of_not_late hnm hnod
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
  not_overdue : ¬ Late c q.nd cur_t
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
  /-- Every un-owed INCOMPLETE or PROBE entry has its timer no later than its three-`RetransTimer` base. -/
  unsendable : ∀ a en, q.nd.cache a = some en → (en.reach = .incomplete ∨ en.reach = .probe) →
    (a, .multicastNs) ∉ q.nd.owedNs → (a, .unicastNs) ∉ q.nd.owedNs →
    q.nd.since a ≤ q.nd.unsendableBase a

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

theorem SimInv.solicitationSender_wf {c : _root_.Link.Calls.Config} {dom rdom : List Ip6}
    {q : _root_.Link.Calls.State} {cur_t : Nat} (si : SimInv c dom rdom q cur_t) :
    (q.nd.solicitationSender c).WellFormedUpTo c.deviceMtu := by
  have hwf := si.sender_wf
  have hsub : ∀ a, q.nd.assignedUnicast a = true → q.nd.assigned a = true := by
    intro a ha
    unfold _root_.Link.Calls.NdState.assignedUnicast at ha
    unfold _root_.Link.Calls.NdState.assigned
    rw [List.any_eq_true] at ha ⊢
    obtain ⟨o, ho, hp⟩ := ha
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hp
    exact ⟨o, ho, by simp [hp.1.1, hp.2]⟩
  refine ⟨hwf.1, hwf.2.1, hwf.2.2.1, fun a ha => hwf.2.2.2.1 a ?_, fun a ht ha => hwf.2.2.2.2 a ht (hsub a ha)⟩
  rcases ha with ha | hf | ht
  · exact Or.inl (hsub a ha)
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr ht)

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


end LinkLayerProgress
