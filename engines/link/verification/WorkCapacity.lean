import LinkEngineSpec

/-! Timer service spends only the storage reserved by admitted live work.
These proofs do not change the protocol transition relation. -/

namespace LinkWorkCapacity

open LinkEngineSpec

theorem eraseDups_nodup {α : Type} [BEq α] [LawfulBEq α] (xs : List α) :
    xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: xs =>
    rw [List.eraseDups_cons]
    constructor
    · intro y member same
      have rejected := (List.mem_filter.mp (List.mem_eraseDups.mp member)).2
      subst y
      simp at rejected
    · exact eraseDups_nodup _
termination_by xs.length
decreasing_by have := List.length_filter_le (fun y => !(y == x)) xs; simp_all

/-- Componentwise storage containment, independent of time and queued
outputs. Cooldown sets include keys reserved by future timer work. -/
structure Below (t s : State) : Prop where
  config : t.config = s.config
  arp : t.arp.length ≤ s.arp.length
  arpPending : t.arpPending.length ≤ s.arpPending.length
  addresses : t.addresses.length ≤ s.addresses.length
  neighbors : t.neighbors.length ≤ s.neighbors.length
  delayed : t.delayed.length ≤ s.delayed.length
  announcements : t.announcements.length ≤ s.announcements.length
  destinations : t.destinations.length ≤ s.destinations.length
  prefixes : t.prefixes.length ≤ s.prefixes.length
  routers : t.routers.length ≤ s.routers.length
  routerTried : t.routerTried.length ≤ s.routerTried.length
  arpKeys : arpReservations t ⊆ arpReservations s
  nsKeys : nsReservations t ⊆ nsReservations s
  naKeys : naReservations t ⊆ naReservations s

theorem Below.refl (s : State) : Below s s := by constructor <;> rfl

theorem Below.trans {u t s : State} (left : Below u t) (right : Below t s) : Below u s := by
  constructor
  · exact left.config.trans right.config
  · exact left.arp.trans right.arp
  · exact left.arpPending.trans right.arpPending
  · exact left.addresses.trans right.addresses
  · exact left.neighbors.trans right.neighbors
  · exact left.delayed.trans right.delayed
  · exact left.announcements.trans right.announcements
  · exact left.destinations.trans right.destinations
  · exact left.prefixes.trans right.prefixes
  · exact left.routers.trans right.routers
  · exact left.routerTried.trans right.routerTried
  · exact fun _ member => right.arpKeys (left.arpKeys member)
  · exact fun _ member => right.nsKeys (left.nsKeys member)
  · exact fun _ member => right.naKeys (left.naKeys member)

theorem Below.reserve {t s : State} (h : Below t s) : workReserve t ≤ workReserve s := by
  have arp : (arpReservations t).length ≤ (arpReservations s).length :=
    (eraseDups_nodup _).length_le_of_subset h.arpKeys
  have ns : (nsReservations t).length ≤ (nsReservations s).length :=
    (eraseDups_nodup _).length_le_of_subset h.nsKeys
  have na : (naReservations t).length ≤ (naReservations s).length :=
    (eraseDups_nodup _).length_le_of_subset h.naKeys
  have queues := Nat.mul_le_mul_right (s.config.queueCapacity + 1) (Nat.add_le_add h.neighbors h.delayed)
  simp only [workReserve, h.config]
  have := h.arp
  have := h.arpPending
  have := h.addresses
  have := h.announcements
  have := h.destinations
  have := h.prefixes
  have := h.routers
  have := h.routerTried
  omega

theorem emit_below (s : State) (o : Output) : Below (emit s o) s := by
  constructor <;> rfl

theorem fold_below {α : Type} (f : State → α → State)
    (safe : ∀ s x, Below (f s x) s) (s : State) (xs : List α) :
    Below (xs.foldl f s) s := by
  induction xs generalizing s with
  | nil => exact Below.refl _
  | cons x xs ih => exact (ih _).trans (safe _ _)

theorem removeRouter_below (s : State) (a : Ip6) : Below (removeRouter s a) s := by
  constructor <;> simp only [removeRouter]
  all_goals first
  | rfl
  | exact Admission.length_eraseKey_le _ _ _

theorem removeNeighbor_below (s : State) (a : Ip6) : Below (removeNeighbor s a) s := by
  constructor <;> simp only [removeNeighbor]
  all_goals first
  | rfl
  | exact Admission.length_eraseKey_le _ _ _
  | (intro key member; simp only [nsReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map] at member ⊢; aesop)

theorem failNeighbor_below (s : State) (a : Ip6) : Below (failNeighbor s a) s := by
  exact (removeNeighbor_below _ _).trans (fold_below _ (fun s p => emit_below s (.addressUnreachable p 3)) _ _)

theorem markArp_below (s : State) (a : Bytes) (reserved : a ∈ arpReservations s) :
    Below (markArp s a) s := by
  constructor <;> simp only [markArp_eq]
  all_goals first
  | rfl
  | (intro key member; simp only [arpReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        ] at member reserved ⊢; aesop)

theorem markNs_below (s : State) (a : Ip6) (reserved : a ∈ nsReservations s) :
    Below (markNs s a) s := by
  constructor <;> simp only [markNs_eq]
  all_goals first
  | rfl
  | (intro key member; simp only [nsReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        ] at member reserved ⊢; aesop)

theorem putNeighbor_below (s : State) (n : Neighbor)
    (present : n.address ∈ s.neighbors.map (·.address)) : Below (putNeighbor s n) s := by
  obtain ⟨old, member, same⟩ := List.mem_map.mp present
  have shorter : (s.neighbors.filter (fun x => x.address != n.address)).length < s.neighbors.length := by
    apply List.length_filter_lt_length_iff_exists.mpr
    exact ⟨old, member, by simp [same]⟩
  constructor <;> simp only [putNeighbor_eq]
  all_goals first
  | rfl
  | (simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | (intro key found; simp only [nsReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at found ⊢; aesop)

theorem expireHistory_below (s : State) : Below (expireHistory s) s := by
  constructor <;> simp only [expireHistory_eq]
  all_goals first
  | rfl
  | (intro key member; simp only [arpReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter] at member ⊢; aesop)
  | (intro key member; simp only [nsReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter] at member ⊢; aesop)
  | (intro key member; simp only [naReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter] at member ⊢; aesop)

theorem serviceNeighbor_below (s : State) (a : Ip6) : Below (serviceNeighbor s a) s := by
  cases found : neighbor s a with
  | none => simp only [serviceNeighbor, found]; exact Below.refl _
  | some original =>
    have member : original ∈ s.neighbors := List.mem_of_find?_eq_some found
    have same : original.address = a := by
      have := List.find?_some found
      simpa only [beq_iff_eq] using this
    simp only [serviceNeighbor, found]
    generalize hn : (if original.nud == .delay && original.due ≤ s.now then
      { original with nud := .probe, probes := 0, due := s.now } else original) = n
    have address : n.address = a := by rw [← hn]; split <;> exact same
    have present : n.address ∈ s.neighbors.map (·.address) :=
      List.mem_map.mpr ⟨original, member, same.trans address.symm⟩
    split
    · exact putNeighbor_below _ _ present
    · split
      · split
        · exact failNeighbor_below _ _
        · split
          · exact putNeighbor_below _ _ present
          · split
            · exact Below.refl _
            · split
              · exact Below.refl _
              · apply Below.trans (putNeighbor_below _ _ ?_)
                  ((emit_below _ _).trans (markNs_below s a ?_))
                · exact present
                · simp only [nsReservations, List.mem_eraseDups, List.mem_append]
                  exact Or.inl (Or.inl (Or.inr (address ▸ present)))
      · exact Below.refl _

theorem mapAddresses_below (s : State) (f : LocalAddress → LocalAddress)
    (keys : ∀ a, (f a).address = a.address) :
    Below { s with addresses := s.addresses.map f } s := by
  have mapped : (s.addresses.map f).map (·.address) = s.addresses.map (·.address) := by
    simp only [List.map_map]
    congr 1
    funext a
    exact keys a
  constructor <;> first
  | rfl
  | (simp only [List.length_map]; rfl)
  | (simp only [nsReservations, mapped]; rfl)
  | (simp only [naReservations, mapped]; rfl)

theorem reportAssigned_below (s : State) (a : LocalAddress) : Below (reportAssigned s a) s := by
  have cleared : Below { s with
      out := s.out.filter (fun o => !o.obsoleteOnAssignment a.address) } s := by constructor <;> rfl
  unfold reportAssigned
  split
  · exact (emit_below _ _).trans ((emit_below _ _).trans cleared)
  · exact (emit_below _ _).trans cleared

theorem serviceDad_below (s : State) (address : Ip6) : Below (serviceDad s address) s := by
  unfold serviceDad
  split
  · exact Below.refl _
  · rename_i a found
    have member : a ∈ s.addresses := List.mem_of_find?_eq_some found
    have same : a.address = address := by
      have := List.find?_some found
      simpa only [beq_iff_eq] using this
    have reserved : address ∈ nsReservations s := by
      simp only [nsReservations, List.mem_eraseDups, List.mem_append]
      exact Or.inl (Or.inr (List.mem_map.mpr ⟨a, member, same⟩))
    split
    · exact Below.refl _
    · split
      · apply (reportAssigned_below _ _).trans (mapAddresses_below s _ ?_)
        intro x
        split <;> simp_all
      · split
        · exact Below.refl _
        · dsimp only
          split
          all_goals
            apply (emit_below _ _).trans ((markNs_below _ address ?_).trans ?_)
          all_goals first
          | (simp only [nsReservations, List.mem_eraseDups, List.mem_append, emit]
             apply Or.inl ∘ Or.inr
             apply List.mem_map.mpr
             refine ⟨_, List.mem_map.mpr ⟨a, member, rfl⟩, ?_⟩
             simp [same])
          | (apply (mapAddresses_below _ _ ?_).trans ?_
             · intro x; split <;> simp_all
             · first | exact emit_below _ _ | exact Below.refl _)

theorem removeAddress_below (s : State) (a : Ip6) : Below (removeAddress s a) s := by
  let kept := s.addresses.filter (fun old => old.address != a)
  let transfer := fun old : LocalAddress =>
    if (s.addresses.any fun old => old.address == a && old.joined) &&
        Link.Nd.solicitedNode old.address == Link.Nd.solicitedNode a
    then { old with joined := true } else old
  have keys : ∀ old, (transfer old).address = old.address := by
    intro old
    dsimp only [transfer]
    split <;> rfl
  have mapped : (kept.map transfer).map (·.address) = kept.map (·.address) := by
    simp only [List.map_map]
    congr 1
    funext old
    exact keys old
  have shrunk : Below
      { s with
        addresses := kept.map transfer,
        out := s.out.filter (fun o => !o.controlUsesAddress a),
        neighbors := s.neighbors.map (fun n => { n with queue := n.queue.filter (fun p => p.source != a) }),
        announcements := s.announcements.filter (fun announcement => announcement.target != a),
        delayed := s.delayed.filter (fun d => d.packet.source != a) } s := by
    constructor
    all_goals first
    | rfl
    | (simp only [List.length_map, kept]; exact List.length_filter_le _ _)
    | (simp only [List.length_map]; rfl)
    | (intro key member; simp only [nsReservations, mapped, kept, List.map_map,
          List.mem_eraseDups, List.mem_append, List.mem_map, List.mem_filter,
          Function.comp_apply] at member ⊢; aesop; done)
    | (intro key member; simp only [naReservations, mapped, kept,
          List.mem_eraseDups, List.mem_append, List.mem_map, List.mem_filter] at member ⊢; aesop)
  unfold removeAddress
  dsimp only
  split
  · exact shrunk
  · exact (emit_below _ _).trans shrunk

theorem expireAddress_below (s : State) (address : Ip6) : Below (expireAddress s address) s := by
  unfold expireAddress
  split
  · exact Below.refl _
  · split
    · exact (emit_below _ _).trans (removeAddress_below _ _)
    · split
      · apply (emit_below _ _).trans (mapAddresses_below s _ ?_)
        intro x
        split <;> rfl
      · exact Below.refl _

theorem serviceRs_below (s : State) : Below (serviceRs s) s := by
  unfold serviceRs
  split_ifs <;> constructor <;> rfl

theorem serviceArp_below (s : State) (p : Packet4)
    (reserved : p.destination ∈ arpReservations s) : Below (serviceArp s p) s := by
  unfold serviceArp
  split
  · exact Below.refl _
  · exact (emit_below _ _).trans (markArp_below _ _ reserved)

theorem filterArp_below (s : State) (keep : ArpEntry → Bool) :
    Below { s with arp := s.arp.filter keep } s := by
  constructor
  all_goals first
  | rfl
  | exact List.length_filter_le _ _
  | (intro key member; simp only [arpReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter] at member ⊢; aesop)

theorem mapArp_below (s : State) (f : ArpEntry → ArpEntry)
    (keys : ∀ entry, (f entry).spa = entry.spa) :
    Below { s with arp := s.arp.map f } s := by
  have mapped : (s.arp.map f).map (·.spa) = s.arp.map (·.spa) := by
    simp only [List.map_map]
    congr 1
    funext entry
    exact keys entry
  constructor <;> first
  | rfl
  | (simp only [List.length_map]; rfl)
  | (simp only [arpReservations, mapped]; rfl)

theorem validateArpEntry_below (s : State) (address : Bytes) :
    Below (validateArpEntry s address) s := by
  unfold validateArpEntry
  split
  · split
    · exact filterArp_below _ _
    · exact Below.refl _
  · rename_i attempts entry aging found
    have member : entry ∈ s.arp := List.mem_of_find?_eq_some found
    have same : entry.spa = address := by
      have := List.find?_some found
      simpa only [beq_iff_eq] using this
    split
    · exact Below.refl _
    · split
      · exact filterArp_below _ _
      · split
        · exact Below.refl _
        · split
          · exact filterArp_below _ _
          · apply (emit_below _ _).trans ((markArp_below _ address ?_).trans (mapArp_below s _ ?_))
            · simp only [arpReservations, List.mem_eraseDups, List.mem_append]
              apply Or.inl ∘ Or.inr
              apply List.mem_map.mpr
              refine ⟨_, List.mem_map.mpr ⟨entry, member, rfl⟩, ?_⟩
              simp [same]
            · intro x
              split <;> rfl
  · exact Below.refl _

theorem expireCaches_below (s : State) : Below (expireCaches s) s := by
  let checked := s.arp.foldl (fun acc e => validateArpEntry acc e.spa) s
  have first : Below checked s := fold_below _ (fun acc (e : ArpEntry) => validateArpEntry_below acc e.spa) _ _
  let retained := { checked with prefixes := checked.prefixes.filter (fun p => alive checked.now p.expires) }
  have prefixes : Below retained checked := by
    constructor <;> first | rfl | exact List.length_filter_le _ _
  let expired := retained.routers.filter (fun r => r.expires ≤ retained.now)
  change Below (expired.foldl (fun acc r => removeRouter acc r.address) retained) s
  exact (fold_below _ (fun acc (r : Router) => removeRouter_below acc r.address) retained expired).trans (prefixes.trans first)

theorem serviceArp_pending (s : State) (p : Packet4) : (serviceArp s p).arpPending = s.arpPending := by
  unfold serviceArp
  split <;> rfl

theorem foldArp_below (s : State) (waiting : List Packet4) (present : waiting ⊆ s.arpPending) :
    Below (waiting.foldl serviceArp s) s := by
  induction waiting generalizing s with
  | nil => exact Below.refl _
  | cons p waiting ih =>
    have reserved : p.destination ∈ arpReservations s := by
      simp only [arpReservations, List.mem_eraseDups, List.mem_append]
      exact Or.inr (List.mem_map.mpr ⟨p, present (by simp), rfl⟩)
    apply (ih (serviceArp s p) ?_).trans (serviceArp_below s p reserved)
    rw [serviceArp_pending]
    intro packet member
    exact present (by simp [member])

theorem mapAnnouncements_below (s : State) (f : Announcement → Announcement)
    (keys : ∀ a, (f a).target = a.target) :
    Below { s with announcements := s.announcements.map f } s := by
  have mapped : (s.announcements.map f).map (·.target) = s.announcements.map (·.target) := by
    simp only [List.map_map]
    congr 1
    funext a
    exact keys a
  constructor <;> first
  | rfl
  | (simp only [List.length_map]; rfl)
  | (simp only [naReservations, mapped]; rfl)

theorem markNa_below (s : State) (a : Ip6) (time : Nat) (reserved : a ∈ naReservations s) :
    Below { s with lastNa := s.lastNa.filter (fun x => x.1 != a) ++ [(a, time)] } s := by
  constructor
  all_goals first
  | rfl
  | (intro key member; simp only [naReservations, List.mem_eraseDups, List.mem_append,
        List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at member reserved ⊢; aesop)

theorem serviceAnnouncement_below (s : State) (target : Ip6) :
    Below (serviceAnnouncement s target) s := by
  rw [serviceAnnouncement_eq]
  split
  · exact Below.refl _
  · rename_i a found
    have member : a ∈ s.announcements := List.mem_of_find?_eq_some found
    have same : a.target = target := by
      have := List.find?_some found
      simpa only [beq_iff_eq] using this
    dsimp only
    split
    all_goals split
    all_goals first
    | exact Below.refl _
    | (apply (emit_below _ _).trans ((markNa_below _ target s.now ?_).trans (mapAnnouncements_below s _ ?_))
       · simp only [naReservations, List.mem_eraseDups, List.mem_append]
         apply Or.inr
         apply List.mem_map.mpr
         refine ⟨_, List.mem_map.mpr ⟨a, member, rfl⟩, ?_⟩
         simp [same]
       · intro x
         split <;> simp_all)

/-- Unprocessed delayed replies stay in the proof's accounting until
their timer effect has finished; this is not an additional runtime queue. -/
def pending (s : State) (owed : List Delayed) : State :=
  { s with delayed := s.delayed ++ owed }

theorem pending_ns (s : State) (owed : List Delayed) (key : Ip6) :
    key ∈ nsReservations (pending s owed) ↔
      key ∈ nsReservations s ∨ key ∈ owed.map (·.packet.destination) := by
  simp [pending, nsReservations, List.map_append, or_assoc]

theorem Below.pending {t s : State} (h : Below t s) (owed : List Delayed) :
    Below (pending t owed) (pending s owed) := by
  constructor
  · exact h.config
  · exact h.arp
  · exact h.arpPending
  · exact h.addresses
  · exact h.neighbors
  · simp only [LinkWorkCapacity.pending, List.length_append]
    exact Nat.add_le_add_right h.delayed _
  · exact h.announcements
  · exact h.destinations
  · exact h.prefixes
  · exact h.routers
  · exact h.routerTried
  · exact h.arpKeys
  · intro key member
    rw [pending_ns] at member ⊢
    exact member.elim (fun old => Or.inl (h.nsKeys old)) Or.inr
  · exact h.naKeys

theorem pending_tail_below (s : State) (d : Delayed) (owed : List Delayed) :
    Below (pending s owed) (pending s (d :: owed)) := by
  constructor
  all_goals first
  | rfl
  | (simp only [pending, List.length_append, List.length_cons]; omega)
  | (intro key member; rw [pending_ns] at member ⊢
     exact member.elim Or.inl (fun old => Or.inr (by simp [old])))

/-- The delayed row pays for a newly created neighbor and its cooldown
key. No timer allocates an unreserved extra work slot. -/
theorem moveDelayed_reserve (s : State) (d : Delayed) (owed : List Delayed) (n : Neighbor)
    (same : n.address = d.packet.destination) :
    workReserve (pending (putNeighbor s n) owed) ≤ workReserve (pending s (d :: owed)) := by
  have keys : nsReservations (pending (putNeighbor s n) owed) ⊆ nsReservations (pending s (d :: owed)) := by
    intro key member
    simp only [pending, putNeighbor_eq, nsReservations, List.mem_eraseDups,
      List.mem_append, List.mem_map, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
    aesop
  have keyLength : (nsReservations (pending (putNeighbor s n) owed)).length ≤
      (nsReservations (pending s (d :: owed))).length :=
    (eraseDups_nodup _).length_le_of_subset keys
  have fewer := List.length_filter_le (fun x : Neighbor => x.address != n.address) s.neighbors
  have combined : (pending (putNeighbor s n) owed).neighbors.length +
      (pending (putNeighbor s n) owed).delayed.length ≤
      (pending s (d :: owed)).neighbors.length + (pending s (d :: owed)).delayed.length := by
    simp only [pending, putNeighbor_eq, List.length_append, List.length_cons, List.length_nil]
    omega
  have scaled := Nat.mul_le_mul_right (s.config.queueCapacity + 1) combined
  simp only [workReserve, pending, putNeighbor_eq, arpReservations, naReservations,
    List.length_append, List.length_cons, List.length_nil] at keyLength scaled ⊢
  omega

theorem sendDelayed_reserve (s : State) (d : Delayed) (owed : List Delayed) :
    workReserve (pending (sendToHop s d.packet d.packet.destination) owed) ≤
      workReserve (pending s (d :: owed)) := by
  unfold sendToHop
  split
  · exact ((emit_below _ _).pending owed).reserve.trans (pending_tail_below s d owed).reserve
  · split
    · exact ((serviceNeighbor_below _ _).pending owed).reserve.trans (moveDelayed_reserve s d owed _ rfl)
    · rename_i n found
      have member : n ∈ s.neighbors := List.mem_of_find?_eq_some found
      have same : n.address = d.packet.destination := by
        have := List.find?_some found
        simpa only [beq_iff_eq] using this
      have present : n.address ∈ s.neighbors.map (·.address) := List.mem_map.mpr ⟨n, member, rfl⟩
      split
      · let queued := { n with queue := enqueue s.config.queueCapacity n.queue d.packet, lastUsed := some s.now }
        have put := putNeighbor_below s queued present
        have serviced := serviceNeighbor_below (putNeighbor s queued) d.packet.destination
        exact ((serviced.trans put).pending owed).reserve.trans (pending_tail_below s d owed).reserve
      · rename_i mac hmac
        let active := if n.nud == .stale || (n.nud == .reachable && n.confirmedAt + s.reachableTime ≤ s.now)
          then { n with nud := .delay, due := s.now + 5000, probes := 0, lastUsed := some s.now }
          else { n with lastUsed := some s.now }
        have activePresent : active.address ∈ s.neighbors.map (·.address) := by
          dsimp only [active]
          split <;> exact present
        have put := putNeighbor_below s active activePresent
        have sent := emit_below (putNeighbor s active) (.ipv6 mac d.packet)
        exact ((sent.trans put).pending owed).reserve.trans (pending_tail_below s d owed).reserve

theorem foldDelayed_reserve (s : State) (owed : List Delayed) :
    workReserve (owed.foldl (fun acc d =>
      if assigned acc d.packet.source then sendToHop acc d.packet d.packet.destination else acc) s) ≤
      workReserve (pending s owed) := by
  induction owed generalizing s with
  | nil => simp only [List.foldl_nil, pending, List.append_nil]; rfl
  | cons d owed ih =>
    simp only [List.foldl_cons]
    split
    · exact (ih _).trans (sendDelayed_reserve s d owed)
    · exact (ih _).trans (pending_tail_below s d owed).reserve

theorem filter_partition_length {α : Type} (xs : List α) (keep : α → Bool) :
    (xs.filter keep).length + (xs.filter (fun x => !keep x)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h] <;> omega

theorem partitionDelayed_below (s : State) :
    Below (pending { s with delayed := s.delayed.filter (fun d => d.due > s.now) }
      (s.delayed.filter (fun d => d.due ≤ s.now))) s := by
  constructor
  case delayed =>
    simp only [pending, List.length_append]
    have partition := filter_partition_length s.delayed (fun d => decide (d.due > s.now))
    simp only [← decide_not, Nat.not_lt] at partition
    omega
  all_goals first
  | rfl
  | (intro key member; simp only [pending, nsReservations, List.mem_eraseDups,
       List.mem_append, List.mem_map, List.mem_filter] at member ⊢; aesop)

theorem sendToHop_config (s : State) (p : Packet6) (hop : Ip6) :
    (sendToHop s p hop).config = s.config := by
  unfold sendToHop
  split
  · rfl
  · split
    · exact (serviceNeighbor_below _ _).config
    · split
      · exact (serviceNeighbor_below _ _).config
      · rfl

theorem fold_config {α : Type} (f : State → α → State)
    (same : ∀ s x, (f s x).config = s.config) (s : State) (xs : List α) :
    (xs.foldl f s).config = s.config := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact (ih _).trans (same _ _)

/-- Every complete tick fits the work already reserved, including a
delayed reply becoming a neighbor. This holds independently of queue
occupancy, clock values and the nondeterministic timer choices. -/
theorem tick_storage (s : State) (c : Choices) :
    (tick s c).config = s.config ∧ workReserve (tick s c) ≤ workReserve s := by
  let advanced := { s with now := s.now + 1 }
  have time : Below advanced s := by constructor <;> rfl
  let cached := expireCaches (expireHistory advanced)
  have cache : Below cached s :=
    (expireCaches_below _).trans ((expireHistory_below _).trans time)
  let arp := cached.arpPending.foldl serviceArp cached
  have arpSafe : Below arp s := (foldArp_below cached cached.arpPending (by rfl)).trans cache
  unfold tick
  change (if !arp.ipv6Enabled then arp else _).config = s.config ∧
    workReserve (if !arp.ipv6Enabled then arp else _) ≤ workReserve s
  by_cases disabled : (!arp.ipv6Enabled) = true
  · simp only [disabled, ite_true]
    exact ⟨arpSafe.config, arpSafe.reserve⟩
  · simp only [disabled]
    let randomized := if arp.randomizeAt ≤ arp.now then
      { arp with reachableTime := reachableSample c arp.baseReachableTime, randomizeAt := arp.now + 7200000 }
      else arp
    have randomSafe : Below randomized arp := by
      dsimp only [randomized]
      split <;> constructor <;> rfl
    let expired := randomized.addresses.foldl (fun acc a => expireAddress acc a.address) randomized
    have expirySafe : Below expired randomized :=
      fold_below _ (fun acc (a : LocalAddress) => expireAddress_below acc a.address) randomized randomized.addresses
    let dad := expired.addresses.foldl (fun acc a => serviceDad acc a.address) expired
    have dadSafe : Below dad expired :=
      fold_below _ (fun acc (a : LocalAddress) => serviceDad_below acc a.address) expired expired.addresses
    let neighbors := dad.neighbors.foldl (fun acc n => serviceNeighbor acc n.address) dad
    have neighborSafe : Below neighbors dad :=
      fold_below _ (fun acc (n : Neighbor) => serviceNeighbor_below acc n.address) dad dad.neighbors
    let rs := serviceRs neighbors
    have rsSafe : Below rs s := (serviceRs_below neighbors).trans
      (neighborSafe.trans (dadSafe.trans (expirySafe.trans (randomSafe.trans arpSafe))))
    let due := rs.delayed.filter (fun d => d.due ≤ rs.now)
    let waiting := { rs with delayed := rs.delayed.filter (fun d => d.due > rs.now) }
    let send := fun (acc : State) (d : Delayed) => if assigned acc d.packet.source then
      sendToHop acc d.packet d.packet.destination else acc
    let sent := due.foldl send waiting
    have sentReserve : workReserve sent ≤ workReserve rs :=
      (foldDelayed_reserve waiting due).trans (partitionDelayed_below rs).reserve
    have sentConfig : sent.config = rs.config := by
      apply fold_config send _ waiting due
      intro acc d
      dsimp only [send]
      split
      · exact sendToHop_config _ _ _
      · rfl
    let finished := sent.announcements.foldl (fun acc a => serviceAnnouncement acc a.target) sent
    have finalSafe : Below finished sent :=
      fold_below _ (fun acc (a : Announcement) => serviceAnnouncement_below acc a.target) sent sent.announcements
    change finished.config = s.config ∧ workReserve finished ≤ workReserve s
    exact ⟨finalSafe.config.trans (sentConfig.trans rsSafe.config),
      finalSafe.reserve.trans (sentReserve.trans rsSafe.reserve)⟩

#print axioms tick_storage

end LinkWorkCapacity
