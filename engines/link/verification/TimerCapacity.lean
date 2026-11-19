import LinkEngineSpec
import WorkCapacity

namespace LinkTimerCapacity

open LinkEngineSpec

theorem emit_out (s : State) (o : Output) :
    (emit s o).out.length = s.out.length + 1 := by
  simp [emit]

theorem markArp_out (s : State) (a : Bytes) :
    (markArp s a).out.length = s.out.length := by
  rfl

theorem markNs_out (s : State) (a : Ip6) :
    (markNs s a).out.length = s.out.length := by
  rfl

theorem markArp_neighbors (s : State) (a : Bytes) :
    (markArp s a).neighbors = s.neighbors := by
  rfl

theorem removeNeighbor_out (s : State) (a : Ip6) :
    (removeNeighbor s a).out.length = s.out.length := by
  rfl

theorem removeRouter_out (s : State) (a : Ip6) :
    (removeRouter s a).out.length = s.out.length := by
  rfl

theorem putNeighbor_out (s : State) (n : Neighbor) :
    (putNeighbor s n).out.length = s.out.length := by
  rfl

theorem removeAddress_out (s : State) (a : Ip6) :
    (removeAddress s a).out.length ≤ s.out.length + 1 := by
  have kept := List.length_filter_le (fun o : Output => !o.controlUsesAddress a) s.out
  simp only [removeAddress]
  split
  · simpa using kept.trans (Nat.le_add_right s.out.length 1)
  · simpa only [emit_out] using Nat.add_le_add_right kept 1

theorem reportAssigned_out (s : State) (a : LocalAddress) :
    (reportAssigned s a).out.length ≤ s.out.length + 2 := by
  have kept := List.length_filter_le (fun o : Output => !o.obsoleteOnAssignment a.address) s.out
  simp only [reportAssigned]
  split
  · simpa only [emit_out] using Nat.add_le_add_right kept 2
  · simp only [emit_out]
    omega

theorem serviceArp_out (s : State) (p : Packet4) :
    (serviceArp s p).out.length ≤ s.out.length + 1 := by
  simp only [serviceArp]
  split
  · simp
  · simp [emit_out, markArp_out]

theorem serviceArp_neighbors (s : State) (p : Packet4) :
    (serviceArp s p).neighbors = s.neighbors := by
  simp only [serviceArp]
  split_ifs <;> simp [emit, markArp_eq]

theorem validateArpEntry_out (s : State) (a : Bytes) :
    (validateArpEntry s a).out.length ≤ s.out.length + 1 := by
  simp only [validateArpEntry]
  split
  all_goals try split_ifs
  all_goals try split
  all_goals simp_all [emit, markArp_eq]

theorem validateArpEntry_neighbors (s : State) (a : Bytes) :
    (validateArpEntry s a).neighbors = s.neighbors := by
  simp only [validateArpEntry]
  split
  all_goals try split_ifs
  all_goals try split
  all_goals simp_all [emit, markArp_eq]

theorem expireAddress_out (s : State) (a : Ip6) :
    (expireAddress s a).out.length ≤ s.out.length + 2 := by
  simp only [expireAddress]
  split
  · omega
  · split_ifs
    · have h := removeAddress_out s a
      simp only [emit_out]
      omega
    · simp [emit_out]
    · omega

theorem serviceRs_out (s : State) :
    (serviceRs s).out.length ≤ s.out.length + 1 := by
  simp only [serviceRs]
  split_ifs <;> simp [emit_out]

theorem serviceRs_neighbors (s : State) :
    (serviceRs s).neighbors = s.neighbors := by
  simp only [serviceRs]
  split_ifs <;> simp [emit]

theorem serviceAnnouncement_out (s : State) (a : Ip6) :
    (serviceAnnouncement s a).out.length ≤ s.out.length + 1 := by
  simp only [serviceAnnouncement_eq]
  split
  all_goals try split_ifs
  all_goals simp_all [emit]

theorem serviceAnnouncement_neighbors (s : State) (a : Ip6) :
    (serviceAnnouncement s a).neighbors = s.neighbors := by
  simp only [serviceAnnouncement_eq]
  split
  all_goals try split_ifs
  all_goals simp_all [emit]

theorem serviceDad_out (s : State) (a : Ip6) :
    (serviceDad s a).out.length ≤ s.out.length + 2 := by
  simp only [serviceDad]
  split
  all_goals try split_ifs
  all_goals first
  | exact reportAssigned_out _ _
  | simp_all [emit, markNs_eq]

theorem fold_emit_out (s : State) (xs : List Packet6) :
    (xs.foldl (fun acc p => emit acc (.addressUnreachable p 3)) s).out.length =
      s.out.length + xs.length := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.length_cons, ih, emit_out]
    omega

theorem failNeighbor_out (s : State) (a : Ip6) :
    (failNeighbor s a).out.length = s.out.length +
      ((neighbor s a).map (·.queue) |>.getD []).length := by
  simp only [failNeighbor, removeNeighbor_out, fold_emit_out]

theorem serviceNeighbor_out (s : State) (a : Ip6) (q : Nat)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ q) :
    (serviceNeighbor s a).out.length ≤ s.out.length + q + 1 := by
  cases found : neighbor s a with
  | none => simp only [serviceNeighbor, found]; omega
  | some original =>
    have bound : original.queue.length ≤ q :=
      queues original (List.mem_of_find?_eq_some found)
    let n := if original.nud == .delay && original.due ≤ s.now then
      { original with nud := .probe, probes := 0, due := s.now } else original
    simp only [serviceNeighbor, found]
    change (if n.nud == Nud.reachable && n.confirmedAt + s.reachableTime ≤ s.now then
      putNeighbor s { n with nud := .stale } else
      if (n.nud == .incomplete || n.nud == .probe) && n.due ≤ s.now then
        if n.probes ≥ 3 then failNeighbor s a else
        if !nsAllowed s a then putNeighbor s n else
        match solicitationSource s n.source with
        | none => s
        | some src =>
          let p := nsPacket s src a (n.nud == .probe)
          let mac := if n.nud == .probe then n.mac else some (Link.Nd.multicastMac p.destination)
          match mac with
          | none => s
          | some m =>
            let s := emit (markNs s a) (.ipv6 m p)
            putNeighbor s { n with probes := n.probes + 1, due := s.now + s.retransTimer }
      else s).out.length ≤ s.out.length + q + 1
    split
    · simp only [putNeighbor_out]
      omega
    · split
      · split
        · rw [failNeighbor_out, found]
          simp only [Option.map_some, Option.getD_some]
          omega
        · split
          · simp only [putNeighbor_out]
            omega
          · split
            · omega
            · split
              · cases n.mac <;> simp_all [putNeighbor_out, emit_out, markNs_out]
                omega
              · simp_all [putNeighbor_out, emit_out, markNs_out]
      · omega

theorem enqueue_length_le (q : Nat) (xs : List Packet6) (p : Packet6) :
    (enqueue q xs p).length ≤ q := by
  simp only [enqueue_eq, List.length_drop, List.length_append, List.length_singleton]
  omega

theorem queues_putNeighbor (s : State) (n : Neighbor) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q)
    (new : n.queue.length ≤ q) :
    ∀ m ∈ (putNeighbor s n).neighbors, m.queue.length ≤ q := by
  intro m member
  simp only [putNeighbor_eq, List.mem_append, List.mem_filter, List.mem_singleton] at member
  rcases member with member | rfl
  · exact old m member.1
  · exact new

theorem queues_removeNeighbor (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (removeNeighbor s a).neighbors, m.queue.length ≤ q := by
  intro m member
  exact old m (List.mem_of_mem_filter member)

theorem queues_filterPackets (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (s.neighbors.map fun n =>
      { n with queue := n.queue.filter (fun p => p.source != a) }),
      m.queue.length ≤ q := by
  intro m member
  obtain ⟨n, belongs, rfl⟩ := List.mem_map.mp member
  have shortened := List.length_filter_le (fun p => p.source != a) n.queue
  exact shortened.trans (old n belongs)

theorem queues_removeAddress (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (removeAddress s a).neighbors, m.queue.length ≤ q := by
  have h : (removeAddress s a).neighbors =
      s.neighbors.map (fun n =>
        { n with queue := n.queue.filter (fun p => p.source != a) }) := by
    simp only [removeAddress]
    split_ifs <;> rfl
  rw [h]
  exact queues_filterPackets s a q old

theorem queues_expireAddress (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (expireAddress s a).neighbors, m.queue.length ≤ q := by
  simp only [expireAddress]
  split
  · exact old
  · split_ifs
    · simpa only [emit] using queues_removeAddress s a q old
    · simpa only [emit] using old
    · exact old

theorem serviceDad_neighbors (s : State) (a : Ip6) :
    (serviceDad s a).neighbors = s.neighbors := by
  simp only [serviceDad]
  split
  all_goals try split_ifs
  all_goals simp_all [reportAssigned, emit, markNs_eq]

theorem queues_serviceDad (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (serviceDad s a).neighbors, m.queue.length ≤ q := by
  simpa only [serviceDad_neighbors] using old

theorem fold_emit_neighbors (s : State) (xs : List Packet6) :
    (xs.foldl (fun acc p => emit acc (.addressUnreachable p 3)) s).neighbors = s.neighbors := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    rfl

theorem queues_failNeighbor (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (failNeighbor s a).neighbors, m.queue.length ≤ q := by
  simp only [failNeighbor]
  apply queues_removeNeighbor
  simpa only [fold_emit_neighbors] using old

theorem queues_serviceNeighbor (s : State) (a : Ip6) (q : Nat)
    (old : ∀ m ∈ s.neighbors, m.queue.length ≤ q) :
    ∀ m ∈ (serviceNeighbor s a).neighbors, m.queue.length ≤ q := by
  cases found : neighbor s a with
  | none => simpa only [serviceNeighbor, found] using old
  | some original =>
    have qoriginal := old original (List.mem_of_find?_eq_some found)
    simp only [serviceNeighbor, found]
    generalize hn : (if original.nud == .delay && original.due ≤ s.now then
      { original with nud := .probe, probes := 0, due := s.now } else original) = n
    have qn : n.queue.length ≤ q := by
      rw [← hn]
      split <;> simpa using qoriginal
    split
    · apply queues_putNeighbor s _ q old
      simpa only using qn
    · split
      · split
        · exact queues_failNeighbor s a q old
        · split
          · exact queues_putNeighbor s n q old qn
          · split
            · exact old
            · split
              · exact old
              · apply queues_putNeighbor
                · intro m member
                  exact old m member
                · simpa only using qn
      · exact old

theorem sendToHop_out (s : State) (p : Packet6) (hop : Ip6)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    (sendToHop s p hop).out.length ≤ s.out.length + s.config.queueCapacity + 1 := by
  simp only [sendToHop]
  split
  · simp only [emit_out]
    omega
  · split
    · let isRouter := s.routers.any (fun r => r.address == hop) ||
        s.destinations.any (fun d => d.nextHop == hop && d.address != hop)
      let n : Neighbor := { address := hop, source := p.source, due := s.now,
                            queue := [p], isRouter, lastUsed := some s.now }
      have qn : n.queue.length ≤ s.config.queueCapacity := by
        simp only [n, List.length_singleton]
        omega
      have safe := queues_putNeighbor s n s.config.queueCapacity queues qn
      have bound := serviceNeighbor_out (putNeighbor s n) hop s.config.queueCapacity safe
      simpa only [putNeighbor_out] using bound
    · rename_i n found
      split
      · let n' := { n with queue := enqueue s.config.queueCapacity n.queue p,
                            lastUsed := some s.now }
        have qn : n'.queue.length ≤ s.config.queueCapacity := by
          simpa only [n'] using enqueue_length_le s.config.queueCapacity n.queue p
        have safe := queues_putNeighbor s n' s.config.queueCapacity queues qn
        have bound := serviceNeighbor_out (putNeighbor s n') hop s.config.queueCapacity safe
        simpa only [putNeighbor_out] using bound
      · simp only [emit_out, putNeighbor_out]
        omega

theorem queues_sendToHop (s : State) (p : Packet6) (hop : Ip6)
    (old : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    ∀ n ∈ (sendToHop s p hop).neighbors,
      n.queue.length ≤ s.config.queueCapacity := by
  simp only [sendToHop]
  split
  · simpa only [emit] using old
  · split
    · let isRouter := s.routers.any (fun r => r.address == hop) ||
        s.destinations.any (fun d => d.nextHop == hop && d.address != hop)
      let n : Neighbor := { address := hop, source := p.source, due := s.now,
                            queue := [p], isRouter, lastUsed := some s.now }
      have qn : n.queue.length ≤ s.config.queueCapacity := by
        simp only [n, List.length_singleton]
        omega
      have safe := queues_putNeighbor s n s.config.queueCapacity old qn
      simpa only [putNeighbor_eq] using
        queues_serviceNeighbor (putNeighbor s n) hop s.config.queueCapacity safe
    · rename_i n found
      have qn := old n (List.mem_of_find?_eq_some found)
      split
      · let n' := { n with queue := enqueue s.config.queueCapacity n.queue p,
                            lastUsed := some s.now }
        have qnew : n'.queue.length ≤ s.config.queueCapacity := by
          simpa only [n'] using enqueue_length_le s.config.queueCapacity n.queue p
        have safe := queues_putNeighbor s n' s.config.queueCapacity old qnew
        simpa only [putNeighbor_eq] using
          queues_serviceNeighbor (putNeighbor s n') hop s.config.queueCapacity safe
      · simp only [emit]
        apply queues_putNeighbor
        · exact old
        · split_ifs <;> simpa using qn

theorem sendToHop_announcements (s : State) (p : Packet6) (hop : Ip6) :
    (sendToHop s p hop).announcements.length ≤ s.announcements.length := by
  unfold sendToHop
  split
  · rfl
  · split
    · simpa only [putNeighbor_eq] using
        (LinkWorkCapacity.serviceNeighbor_below (putNeighbor s
          { address := hop, source := p.source, due := s.now,
            queue := [p],
            isRouter := s.routers.any (fun r => r.address == hop) ||
              s.destinations.any (fun d => d.nextHop == hop && d.address != hop),
            lastUsed := some s.now }) hop).announcements
    · rename_i n found
      split
      ·
        simpa only [putNeighbor_eq] using
          (LinkWorkCapacity.serviceNeighbor_below (putNeighbor s
            { n with queue := enqueue s.config.queueCapacity n.queue p,
                     lastUsed := some s.now }) hop).announcements
      · rfl

theorem fold_delayed_announcements (s : State) (xs : List Delayed) :
    (xs.foldl (fun acc d => if assigned acc d.packet.source then
      sendToHop acc d.packet d.packet.destination else acc) s).announcements.length ≤
      s.announcements.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons d xs ih =>
    simp only [List.foldl_cons]
    have rest := ih (if assigned s d.packet.source then
      sendToHop s d.packet d.packet.destination else s)
    by_cases h : assigned s d.packet.source = true
    · simp only [h, ite_true] at rest ⊢
      exact rest.trans (sendToHop_announcements s d.packet d.packet.destination)
    · simp only [h] at rest ⊢
      exact rest

theorem fold_out {α : Type} (f : State → α → State) (xs : List α)
    (s : State) (cost : Nat)
    (step : ∀ t x, (f t x).out.length ≤ t.out.length + cost) :
    (xs.foldl f s).out.length ≤ s.out.length + xs.length * cost := by
  induction xs generalizing s with
  | nil => simp
  | cons x xs ih =>
    have first := step s x
    have rest := ih (f s x)
    simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
    omega

theorem fold_neighbors {α : Type} (f : State → α → State) (xs : List α)
    (s : State) (same : ∀ t x, (f t x).neighbors = t.neighbors) :
    (xs.foldl f s).neighbors = s.neighbors := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, same]

theorem fold_out_invariant {α : Type} (f : State → α → State) (xs : List α)
    (s : State) (cost : Nat) (P : State → Prop) (initial : P s)
    (step : ∀ t x, P t → P (f t x) ∧
      (f t x).out.length ≤ t.out.length + cost) :
    P (xs.foldl f s) ∧
      (xs.foldl f s).out.length ≤ s.out.length + xs.length * cost := by
  induction xs generalizing s with
  | nil => simp [initial]
  | cons x xs ih =>
    obtain ⟨safe, first⟩ := step s x initial
    obtain ⟨safeRest, rest⟩ := ih (f s x) safe
    constructor
    · exact safeRest
    · simp only [List.foldl_cons, List.length_cons, Nat.succ_mul]
      omega

theorem fold_serviceNeighbor_out (s : State) (xs : List Neighbor) (q : Nat)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ q) :
    (∀ n ∈ (xs.foldl (fun acc n => serviceNeighbor acc n.address) s).neighbors,
      n.queue.length ≤ q) ∧
    (xs.foldl (fun acc n => serviceNeighbor acc n.address) s).out.length ≤
      s.out.length + xs.length * (q + 1) := by
  apply fold_out_invariant (fun acc n => serviceNeighbor acc n.address) xs s (q + 1)
    (fun t => ∀ n ∈ t.neighbors, n.queue.length ≤ q) queues
  intro t n bound
  constructor
  · exact queues_serviceNeighbor t n.address q bound
  · have h := serviceNeighbor_out t n.address q bound
    omega

theorem fold_expireAddress_out (s : State) (xs : List LocalAddress) (q : Nat)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ q) :
    (∀ n ∈ (xs.foldl (fun acc a => expireAddress acc a.address) s).neighbors,
      n.queue.length ≤ q) ∧
    (xs.foldl (fun acc a => expireAddress acc a.address) s).out.length ≤
      s.out.length + xs.length * 2 := by
  apply fold_out_invariant (fun acc a => expireAddress acc a.address) xs s 2
    (fun t => ∀ n ∈ t.neighbors, n.queue.length ≤ q) queues
  intro t a bound
  exact ⟨queues_expireAddress t a.address q bound, expireAddress_out t a.address⟩

theorem fold_serviceDad_out (s : State) (xs : List LocalAddress) (q : Nat)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ q) :
    (∀ n ∈ (xs.foldl (fun acc a => serviceDad acc a.address) s).neighbors,
      n.queue.length ≤ q) ∧
    (xs.foldl (fun acc a => serviceDad acc a.address) s).out.length ≤
      s.out.length + xs.length * 2 := by
  apply fold_out_invariant (fun acc a => serviceDad acc a.address) xs s 2
    (fun t => ∀ n ∈ t.neighbors, n.queue.length ≤ q) queues
  intro t a bound
  exact ⟨queues_serviceDad t a.address q bound, serviceDad_out t a.address⟩

theorem fold_serviceArp_out (s : State) (xs : List Packet4) :
    (xs.foldl serviceArp s).out.length ≤ s.out.length + xs.length := by
  simpa only [Nat.mul_one] using
    fold_out serviceArp xs s 1 (fun t p => serviceArp_out t p)

theorem fold_serviceAnnouncement_out (s : State) (xs : List Announcement) :
    (xs.foldl (fun acc a => serviceAnnouncement acc a.target) s).out.length ≤
      s.out.length + xs.length := by
  let step : State → Announcement → State := fun acc a => serviceAnnouncement acc a.target
  have bound := fold_out step xs s 1 (fun t a => serviceAnnouncement_out t a.target)
  simpa only [step, Nat.mul_one] using bound

theorem fold_delayed_out (s : State) (xs : List Delayed)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    ((xs.foldl (fun acc d => if assigned acc d.packet.source then
        sendToHop acc d.packet d.packet.destination else acc) s).config = s.config ∧
      ∀ n ∈ (xs.foldl (fun acc d => if assigned acc d.packet.source then
        sendToHop acc d.packet d.packet.destination else acc) s).neighbors,
        n.queue.length ≤ s.config.queueCapacity) ∧
    (xs.foldl (fun acc d => if assigned acc d.packet.source then
      sendToHop acc d.packet d.packet.destination else acc) s).out.length ≤
      s.out.length + xs.length * (s.config.queueCapacity + 1) := by
  let send : State → Delayed → State := fun acc d =>
    if assigned acc d.packet.source then sendToHop acc d.packet d.packet.destination else acc
  let q := s.config.queueCapacity
  have result := fold_out_invariant send xs s (q + 1)
    (fun t => t.config = s.config ∧ ∀ n ∈ t.neighbors, n.queue.length ≤ q)
    ⟨rfl, queues⟩ (by
      intro t d bound
      obtain ⟨same, safe⟩ := bound
      dsimp only [send]
      split
      · have pos : 0 < t.config.queueCapacity := by simpa only [same] using positive
        have sent := sendToHop_out t d.packet d.packet.destination
          (by simpa only [same] using safe) pos
        have preserved := queues_sendToHop t d.packet d.packet.destination
          (by simpa only [same] using safe) pos
        constructor
        · exact ⟨(LinkWorkCapacity.sendToHop_config _ _ _).trans same,
            by simpa only [same] using preserved⟩
        · simpa only [same, q, Nat.add_assoc] using sent
      · exact ⟨⟨same, safe⟩, by omega⟩)
  simpa only [send, q] using result

theorem expireHistory_out (s : State) :
    (expireHistory s).out.length = s.out.length := by
  rfl

theorem expireHistory_neighbors (s : State) :
    (expireHistory s).neighbors = s.neighbors := by
  rfl

theorem expireCaches_neighbors (s : State) :
    (expireCaches s).neighbors = s.neighbors := by
  let afterArp := s.arp.foldl (fun acc e => validateArpEntry acc e.spa) s
  let afterPrefix := { afterArp with
    prefixes := afterArp.prefixes.filter (fun p => alive afterArp.now p.expires) }
  let expired := afterPrefix.routers.filter (fun r => r.expires ≤ afterPrefix.now)
  have arpSame : afterArp.neighbors = s.neighbors :=
    fold_neighbors _ _ _ (fun t e => validateArpEntry_neighbors t e.spa)
  have routerSame :
      (expired.foldl (fun acc r => removeRouter acc r.address) afterPrefix).neighbors =
        afterPrefix.neighbors :=
    fold_neighbors _ _ _ (fun t r => by rfl)
  change (expired.foldl (fun acc r => removeRouter acc r.address) afterPrefix).neighbors = _
  exact routerSame.trans arpSame

theorem expireCaches_out (s : State) :
    (expireCaches s).out.length ≤ s.out.length + s.arp.length := by
  let afterArp := s.arp.foldl (fun acc e => validateArpEntry acc e.spa) s
  let afterPrefix := { afterArp with
    prefixes := afterArp.prefixes.filter (fun p => alive afterArp.now p.expires) }
  let expired := afterPrefix.routers.filter (fun r => r.expires ≤ afterPrefix.now)
  have arpBound : afterArp.out.length ≤ s.out.length + s.arp.length := by
    simpa only [afterArp, Nat.mul_one] using
      fold_out (fun acc (e : ArpEntry) => validateArpEntry acc e.spa)
        s.arp s 1 (fun t e => validateArpEntry_out t e.spa)
  have routerBound :
      (expired.foldl (fun acc r => removeRouter acc r.address) afterPrefix).out.length ≤
        afterPrefix.out.length := by
    have h := fold_out (fun acc r => removeRouter acc r.address) expired afterPrefix 0
      (fun t r => by simpa only [removeRouter_out, Nat.add_zero] using Nat.le_refl t.out.length)
    simpa using h
  change (expired.foldl (fun acc r => removeRouter acc r.address) afterPrefix).out.length ≤ _
  have unchanged : afterPrefix.out.length = afterArp.out.length := rfl
  omega

theorem tick_out (s : State) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    (tick s c).out.length ≤ s.out.length + workReserve s := by
  let q := s.config.queueCapacity
  let advanced := { s with now := s.now + 1 }
  let cached := expireCaches (expireHistory advanced)
  have cacheSafe : LinkWorkCapacity.Below cached s :=
    (LinkWorkCapacity.expireCaches_below _).trans
      ((LinkWorkCapacity.expireHistory_below _).trans (by constructor <;> rfl))
  have cacheOut : cached.out.length ≤ s.out.length + s.arp.length := by
    have h := expireCaches_out (expireHistory advanced)
    have outSame : (expireHistory advanced).out.length = s.out.length := rfl
    have arpSame : (expireHistory advanced).arp.length = s.arp.length := rfl
    simpa only [cached, outSame, arpSame] using h
  have cacheQueues : ∀ n ∈ cached.neighbors, n.queue.length ≤ q := by
    simpa only [cached, expireCaches_neighbors, expireHistory_neighbors, advanced]
      using queues
  let arp := cached.arpPending.foldl serviceArp cached
  have arpSafe : LinkWorkCapacity.Below arp s :=
    (LinkWorkCapacity.foldArp_below cached cached.arpPending (by rfl)).trans cacheSafe
  have arpOut : arp.out.length ≤ cached.out.length + cached.arpPending.length :=
    fold_serviceArp_out cached cached.arpPending
  have arpQueues : ∀ n ∈ arp.neighbors, n.queue.length ≤ q := by
    have same := fold_neighbors serviceArp cached.arpPending cached
      (fun t p => serviceArp_neighbors t p)
    simpa only [arp, same] using cacheQueues
  unfold tick
  change (if !arp.ipv6Enabled then arp else _).out.length ≤ _
  by_cases disabled : (!arp.ipv6Enabled) = true
  · simp only [disabled, ite_true]
    simp only [workReserve]
    have pending := cacheSafe.arpPending
    omega
  · simp only [disabled]
    let randomized := if arp.randomizeAt ≤ arp.now then
      { arp with reachableTime := reachableSample c arp.baseReachableTime, randomizeAt := arp.now + 7200000 }
      else arp
    have randomSafe : LinkWorkCapacity.Below randomized arp := by
      dsimp only [randomized]
      split <;> constructor <;> rfl
    have randomOut : randomized.out.length = arp.out.length := by
      dsimp only [randomized]
      split <;> rfl
    have randomQueues : ∀ n ∈ randomized.neighbors, n.queue.length ≤ q := by
      dsimp only [randomized]
      split <;> exact arpQueues
    let expired := randomized.addresses.foldl
      (fun acc a => expireAddress acc a.address) randomized
    have expirySafe : LinkWorkCapacity.Below expired randomized :=
      LinkWorkCapacity.fold_below _
        (fun acc (a : LocalAddress) => LinkWorkCapacity.expireAddress_below acc a.address)
        randomized randomized.addresses
    obtain ⟨expiredQueues, expiredOut⟩ :=
      fold_expireAddress_out randomized randomized.addresses q randomQueues
    let dad := expired.addresses.foldl (fun acc a => serviceDad acc a.address) expired
    have dadSafe : LinkWorkCapacity.Below dad expired :=
      LinkWorkCapacity.fold_below _
        (fun acc (a : LocalAddress) => LinkWorkCapacity.serviceDad_below acc a.address)
        expired expired.addresses
    obtain ⟨dadQueues, dadOut⟩ := fold_serviceDad_out expired expired.addresses q expiredQueues
    let neighbors := dad.neighbors.foldl (fun acc n => serviceNeighbor acc n.address) dad
    have neighborSafe : LinkWorkCapacity.Below neighbors dad :=
      LinkWorkCapacity.fold_below _
        (fun acc (n : Neighbor) => LinkWorkCapacity.serviceNeighbor_below acc n.address)
        dad dad.neighbors
    obtain ⟨neighborQueues, neighborOut⟩ :=
      fold_serviceNeighbor_out dad dad.neighbors q dadQueues
    let rs := serviceRs neighbors
    have rsSafe : LinkWorkCapacity.Below rs s :=
      (LinkWorkCapacity.serviceRs_below neighbors).trans
        (neighborSafe.trans (dadSafe.trans (expirySafe.trans (randomSafe.trans arpSafe))))
    have rsOut := serviceRs_out neighbors
    have rsQueues : ∀ n ∈ rs.neighbors, n.queue.length ≤ q := by
      simpa only [rs, serviceRs_neighbors] using neighborQueues
    let due := rs.delayed.filter (fun d => d.due ≤ rs.now)
    let waiting := { rs with delayed := rs.delayed.filter (fun d => d.due > rs.now) }
    let send := fun (acc : State) (d : Delayed) => if assigned acc d.packet.source then
      sendToHop acc d.packet d.packet.destination else acc
    let sent := due.foldl send waiting
    have waitingQueues : ∀ n ∈ waiting.neighbors, n.queue.length ≤ waiting.config.queueCapacity := by
      simpa only [waiting, rsSafe.config] using rsQueues
    have waitingPositive : 0 < waiting.config.queueCapacity := by
      simpa only [waiting, rsSafe.config] using positive
    have sentOut : sent.out.length ≤ waiting.out.length + due.length * (q + 1) := by
      have h := (fold_delayed_out waiting due waitingQueues waitingPositive).2
      simpa only [sent, send, q, waiting, rsSafe.config] using h
    have sentAnnouncements : sent.announcements.length ≤ rs.announcements.length := by
      simpa only [sent, send, waiting] using fold_delayed_announcements waiting due
    let finished := sent.announcements.foldl
      (fun acc a => serviceAnnouncement acc a.target) sent
    have finishedOut := fold_serviceAnnouncement_out sent sent.announcements
    change finished.out.length ≤ s.out.length + workReserve s
    change expired.out.length ≤ randomized.out.length + randomized.addresses.length * 2 at expiredOut
    change dad.out.length ≤ expired.out.length + expired.addresses.length * 2 at dadOut
    change neighbors.out.length ≤ dad.out.length + dad.neighbors.length * (q + 1) at neighborOut
    change rs.out.length ≤ neighbors.out.length + 1 at rsOut
    change finished.out.length ≤ sent.out.length + sent.announcements.length at finishedOut
    have waitingOut : waiting.out.length = rs.out.length := rfl
    have addressCount : randomized.addresses.length ≤ s.addresses.length :=
      (randomSafe.trans arpSafe).addresses
    have dadCount : expired.addresses.length ≤ s.addresses.length :=
      (expirySafe.trans (randomSafe.trans arpSafe)).addresses
    have neighborCount : dad.neighbors.length ≤ s.neighbors.length :=
      (dadSafe.trans (expirySafe.trans (randomSafe.trans arpSafe))).neighbors
    have dueCount : due.length ≤ s.delayed.length :=
      (List.length_filter_le _ _).trans rsSafe.delayed
    have scaled : dad.neighbors.length * (q + 1) + due.length * (q + 1) ≤
        (s.neighbors.length + s.delayed.length) * (q + 1) := by
      rw [← Nat.add_mul]
      exact Nat.mul_le_mul_right _ (Nat.add_le_add neighborCount dueCount)
    have announcementCount : sent.announcements.length ≤ s.announcements.length :=
      sentAnnouncements.trans rsSafe.announcements
    have pendingCount := cacheSafe.arpPending
    have scaleSame : (s.neighbors.length + s.delayed.length) * (q + 1) =
        (s.neighbors.length + s.delayed.length) * (s.config.queueCapacity + 1) := rfl
    simp only [workReserve]
    omega

theorem tick_queues (s : State) (c : Choices)
    (queues : ∀ n ∈ s.neighbors, n.queue.length ≤ s.config.queueCapacity)
    (positive : 0 < s.config.queueCapacity) :
    ∀ n ∈ (tick s c).neighbors, n.queue.length ≤ s.config.queueCapacity := by
  let q := s.config.queueCapacity
  let advanced := { s with now := s.now + 1 }
  let cached := expireCaches (expireHistory advanced)
  have cacheQueues : ∀ n ∈ cached.neighbors, n.queue.length ≤ q := by
    simpa only [cached, expireCaches_neighbors, expireHistory_neighbors, advanced]
      using queues
  let arp := cached.arpPending.foldl serviceArp cached
  have arpQueues : ∀ n ∈ arp.neighbors, n.queue.length ≤ q := by
    have same := fold_neighbors serviceArp cached.arpPending cached
      (fun t p => serviceArp_neighbors t p)
    simpa only [arp, same] using cacheQueues
  have arpConfig : arp.config = s.config :=
    ((LinkWorkCapacity.foldArp_below cached cached.arpPending (by rfl)).trans
      ((LinkWorkCapacity.expireCaches_below _).trans
        ((LinkWorkCapacity.expireHistory_below _).trans (by constructor <;> rfl)))).config
  unfold tick
  change ∀ n ∈ (if !arp.ipv6Enabled then arp else _).neighbors,
    n.queue.length ≤ s.config.queueCapacity
  by_cases disabled : (!arp.ipv6Enabled) = true
  · simpa only [disabled, ite_true, q] using arpQueues
  · simp only [disabled]
    let randomized := if arp.randomizeAt ≤ arp.now then
      { arp with reachableTime := reachableSample c arp.baseReachableTime, randomizeAt := arp.now + 7200000 }
      else arp
    have randomQueues : ∀ n ∈ randomized.neighbors, n.queue.length ≤ q := by
      dsimp only [randomized]
      split <;> exact arpQueues
    let expired := randomized.addresses.foldl
      (fun acc a => expireAddress acc a.address) randomized
    have expiredQueues := (fold_expireAddress_out randomized randomized.addresses q randomQueues).1
    let dad := expired.addresses.foldl (fun acc a => serviceDad acc a.address) expired
    have dadQueues := (fold_serviceDad_out expired expired.addresses q expiredQueues).1
    let neighbors := dad.neighbors.foldl (fun acc n => serviceNeighbor acc n.address) dad
    have neighborQueues := (fold_serviceNeighbor_out dad dad.neighbors q dadQueues).1
    let rs := serviceRs neighbors
    have rsQueues : ∀ n ∈ rs.neighbors, n.queue.length ≤ q := by
      simpa only [rs, serviceRs_neighbors] using neighborQueues
    have rsConfig : rs.config = s.config := by
      have randomConfig : randomized.config = arp.config := by
        dsimp only [randomized]
        split <;> rfl
      have expiryConfig : expired.config = randomized.config :=
        (LinkWorkCapacity.fold_below _
          (fun acc (a : LocalAddress) => LinkWorkCapacity.expireAddress_below acc a.address)
          randomized randomized.addresses).config
      have dadConfig : dad.config = expired.config :=
        (LinkWorkCapacity.fold_below _
          (fun acc (a : LocalAddress) => LinkWorkCapacity.serviceDad_below acc a.address)
          expired expired.addresses).config
      have neighborConfig : neighbors.config = dad.config :=
        (LinkWorkCapacity.fold_below _
          (fun acc (n : Neighbor) => LinkWorkCapacity.serviceNeighbor_below acc n.address)
          dad dad.neighbors).config
      exact (LinkWorkCapacity.serviceRs_below neighbors).config.trans
        (neighborConfig.trans (dadConfig.trans (expiryConfig.trans (randomConfig.trans arpConfig))))
    let due := rs.delayed.filter (fun d => d.due ≤ rs.now)
    let waiting := { rs with delayed := rs.delayed.filter (fun d => d.due > rs.now) }
    let send := fun (acc : State) (d : Delayed) => if assigned acc d.packet.source then
      sendToHop acc d.packet d.packet.destination else acc
    let sent := due.foldl send waiting
    have waitingQueues : ∀ n ∈ waiting.neighbors, n.queue.length ≤ waiting.config.queueCapacity := by
      simpa only [waiting, rsConfig] using rsQueues
    have waitingPositive : 0 < waiting.config.queueCapacity := by
      simpa only [waiting, rsConfig] using positive
    have sentQueues : ∀ n ∈ sent.neighbors, n.queue.length ≤ q := by
      have result := (fold_delayed_out waiting due waitingQueues waitingPositive).1.2
      simpa only [sent, send, q, waiting, rsConfig] using result
    let finished := sent.announcements.foldl
      (fun acc a => serviceAnnouncement acc a.target) sent
    change ∀ n ∈ finished.neighbors, n.queue.length ≤ s.config.queueCapacity
    have same := fold_neighbors (fun acc (a : Announcement) =>
      serviceAnnouncement acc a.target) sent.announcements sent
      (fun t a => serviceAnnouncement_neighbors t a.target)
    simpa only [finished, same, q] using sentQueues

#print axioms tick_out
#print axioms tick_queues

end LinkTimerCapacity
