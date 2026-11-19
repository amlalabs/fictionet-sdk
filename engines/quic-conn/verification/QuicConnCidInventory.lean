import QuicConnBound

/-!
# QUIC connection: the connection ID inventory (review finding S8)

RFC 9000 sections 5.1.1, 5.1.2, 19.15 and 19.16. `ActivePeerCount`,
`RetireBacklog` and `usableCid` are defined over `List.range peerSeqBound`, and
one NEW_CONNECTION_ID with a sparse sequence number raises `peerSeqBound` as
far as it likes while at most `active_connection_id_limit + 1` IDs are live.
The definitions keep their meaning; this file gives the executable equivalent
over a finite inventory, in any physical order.

* `CidInventory`, `BacklogInventory`: the active peer IDs and the retirements
  not yet acknowledged, as lists. `active_count_inventory`,
  `backlog_inventory`, `usable_inventory`, `usable_destination_inventory`: the
  three definitions read off them.
* `reachable_inventory`: every reachable state has both, of at most
  `limit + 1` rows and `3 * limit + 1` retirements.
* `addRows`/`addSeqs` (`addPeerId`), `retireRows`/`retireSeqs` (`retirePeer`),
  and the RETIRE_CONNECTION_ID send, loss and acknowledgment: the inventory
  after each step, from the one before, in one pass. The retirement half needs
  `PeerBounded` (a stored ID below the floor would otherwise be missed).
* `reachable_send_inspections`, `reachable_receive_inspections`,
  `new_connection_id_inventory_work`: row inspections on a send's path filter
  and on a NEW_CONNECTION_ID, bounded by the ID and path limits. Lookups in
  the machine's function fields count as one inspection each.
* `sparse_*`: two hand-built machines (not claimed reachable) with the same two
  active IDs, one with `peerSeqBound = 6` and one with `2 ^ 61`: the same
  counts and usability, a range of `2 ^ 61` against an inventory of 2.

`new_connection_id_work` (QuicConnBound) stays as the semantic bound on
changed keys.
-/

namespace QuicConnSpec

open QuicSpec

/-- The active peer IDs, with one row per sequence number. -/
def CidInventory (s : Machine) (rows : List (Nat × List UInt8)) : Prop :=
  (rows.map Prod.fst).Nodup ∧
    ∀ n cid, (n, cid) ∈ rows ↔ ActivePeer s n = true ∧ PeerCid s n = some cid

/-- Retirements still queued or awaiting acknowledgment. -/
def BacklogInventory (s : Machine) (seqs : List Nat) : Prop :=
  seqs.Nodup ∧ ∀ n, n ∈ seqs ↔ (s.retireQueue n || s.retireInFlight n) = true

def activeCount (rows : List (Nat × List UInt8)) : Nat := rows.length

def backlogCount (seqs : List Nat) : Nat := seqs.length

def usableFrom (rows : List (Nat × List UInt8)) (cid : List UInt8) : Bool :=
  rows.any (fun row => row.2 == cid)

private theorem inventory_keys (h : CidInventory s rows) :
    n ∈ rows.map Prod.fst ↔ ActivePeer s n = true := by
  constructor
  · intro member
    obtain ⟨⟨k, cid⟩, member, same⟩ := List.mem_map.mp member
    simp only at same
    subst k
    exact (h.2 n cid).mp member |>.1
  · intro active
    cases present : PeerCid s n with
    | none => simp [ActivePeer, present] at active
    | some cid => exact List.mem_map.mpr ⟨(n, cid), (h.2 n cid).mpr ⟨active, present⟩, rfl⟩

theorem activeCount_eq (bounded : PeerBounded s) (h : CidInventory s rows) :
    activeCount rows = ActivePeerCount s := by
  have perm := (List.perm_ext_iff_of_nodup h.1
    (List.nodup_range.filter (ActivePeer s))).mpr (fun n => by
      rw [inventory_keys h]
      simp only [List.mem_filter, List.mem_range]
      exact ⟨fun a => ⟨bounded.active_below a, a⟩, And.right⟩)
  simpa [activeCount, ActivePeerCount] using perm.length_eq

theorem backlogCount_eq (bounded : PeerBounded s) (h : BacklogInventory s seqs) :
    backlogCount seqs = RetireBacklog s := by
  have perm := (List.perm_ext_iff_of_nodup h.1
    (List.nodup_range.filter
      (fun n => s.retireQueue n || s.retireInFlight n))).mpr (fun n => by
      rw [h.2]
      simp only [List.mem_filter, List.mem_range]
      exact ⟨fun a => ⟨bounded.queued n (by simpa only [QueuedPeer, Bool.or_eq_true] using a), a⟩, And.right⟩)
  exact perm.length_eq

theorem usableFrom_iff (h : CidInventory s rows) :
    usableFrom rows cid = true ↔ UsableDestination s cid := by
  simp only [usableFrom, List.any_eq_true, beq_iff_eq, UsableDestination]
  constructor
  · rintro ⟨⟨n, c⟩, member, same⟩
    simp only at same
    subst c
    exact ⟨n, (h.2 n cid).mp member⟩
  · rintro ⟨n, active, present⟩
    exact ⟨(n, cid), (h.2 n cid).mpr ⟨active, present⟩, rfl⟩

theorem usableCid_iff (bounded : PeerBounded s) :
    usableCid s cid = true ↔ UsableDestination s cid := by
  simp only [usableCid, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq,
    UsableDestination]
  exact ⟨fun ⟨n, _, a⟩ => ⟨n, a⟩, fun ⟨n, a⟩ => ⟨n, bounded.active_below a.1, a⟩⟩

theorem usableFrom_eq (bounded : PeerBounded s) (h : CidInventory s rows) :
    usableFrom rows cid = usableCid s cid := by
  exact Bool.eq_iff_iff.mpr ((usableFrom_iff h).trans (usableCid_iff bounded).symm)

theorem active_count_inventory (bounded : PeerBounded s) (h : CidInventory s rows) :
    ActivePeerCount s = rows.length := (activeCount_eq bounded h).symm

theorem backlog_inventory (bounded : PeerBounded s) (h : BacklogInventory s seqs) :
    RetireBacklog s = seqs.length := (backlogCount_eq bounded h).symm

theorem usable_inventory (bounded : PeerBounded s) (h : CidInventory s rows) :
    usableCid s cid = rows.any (fun row => row.2 == cid) := (usableFrom_eq bounded h).symm

theorem usable_destination_inventory (h : CidInventory s rows) :
    UsableDestination s cid ↔ ∃ n, (n, cid) ∈ rows := by
  exact exists_congr (fun n => (h.2 n cid).symm)

private def selectKeys (rows : List (Nat × List UInt8)) (p : Nat → Bool) : List Nat :=
  rows.filterMap (fun row => if p row.1 then some row.1 else none)

private theorem selectKeys_eq (rows : List (Nat × List UInt8)) (p : Nat → Bool) :
    selectKeys rows p = (rows.map Prod.fst).filter p := by
  induction rows with
  | nil => rfl
  | cons row rows ih =>
    change List.filterMap _ (row :: rows) = _
    cases hp : p row.1 <;> simp [hp, selectKeys] at ih ⊢ <;> exact ih

private theorem selectKeys_mem :
    n ∈ selectKeys rows p ↔ n ∈ rows.map Prod.fst ∧ p n = true := by
  rw [selectKeys_eq, List.mem_filter]

private theorem selectKeys_nodup (distinct : (rows.map Prod.fst).Nodup) :
    (selectKeys rows p).Nodup := by rw [selectKeys_eq]; exact distinct.filter p

private theorem selectKeys_length : (selectKeys rows p).length ≤ rows.length := by
  exact List.length_filterMap_le _ _

private def singleRow (s : Machine) (seq : Nat) : List (Nat × List UInt8) :=
  if ActivePeer s seq then [(seq, (PeerCid s seq).getD [])] else []

private theorem singleRow_mem :
    (n, cid) ∈ singleRow s seq ↔ n = seq ∧ ActivePeer s n = true ∧ PeerCid s n = some cid := by
  by_cases a : ActivePeer s seq = true
  · cases c : PeerCid s seq with
    | none => simp [ActivePeer, c] at a
    | some c => simp [singleRow, a, c]; grind
  · simp [singleRow, a]; grind

/-- One pass over the old rows, and one sequence lookup. -/
def addRows (s : Machine) (rows : List (Nat × List UInt8)) (seq retire : Nat)
    (cid token : List UInt8) : List (Nat × List UInt8) :=
  singleRow (addPeerId s seq retire cid token) seq ++
    rows.filter (fun row => decide (max s.retirePriorTo retire ≤ row.1) && row.1 != seq)

/-- Keep the old backlog and collect newly retired active rows once. -/
def addSeqs (s : Machine) (rows : List (Nat × List UInt8)) (seqs : List Nat)
    (seq retire : Nat) (_cid _token : List UInt8) : List Nat :=
  let floor := max s.retirePriorTo retire
  seqs ++ ((if decide (seq < floor) &&
      !(s.retireQueue seq || s.retireInFlight seq) then [seq] else []) ++
    selectKeys rows (fun n => decide (n < floor) &&
      !(s.retireQueue n || s.retireInFlight n) && n != seq))

theorem addRows_length : (addRows s rows seq retire cid token).length ≤ rows.length + 1 := by
  have h := List.length_filter_le
    (fun row : Nat × List UInt8 => decide (max s.retirePriorTo retire ≤ row.1) && row.1 != seq) rows
  simp only [addRows, singleRow, List.length_append]
  split <;> simp only [List.length_singleton, List.length_nil] <;> omega

theorem addSeqs_length :
    (addSeqs s rows seqs seq retire cid token).length ≤ rows.length + seqs.length + 2 := by
  have h := selectKeys_length (rows := rows)
    (p := fun n => decide (n < max s.retirePriorTo retire) &&
      !(s.retireQueue n || s.retireInFlight n) && n != seq)
  simp only [addSeqs, List.length_append]
  split <;> simp only [List.length_singleton, List.length_nil] <;> omega

private theorem add_cid_above (above : max s.retirePriorTo retire ≤ n) (other : n ≠ seq) :
    PeerCid (addPeerId s seq retire cid token) n = PeerCid s n := by
  simp [PeerCid, addPeerId, Nat.not_lt.mpr above, other]

private theorem active_cid (present : PeerCid s n = some cid) :
    ActivePeer s n = true ↔ s.retirePriorTo ≤ n := by
  simp [ActivePeer, present]

theorem addRows_inventory (h : CidInventory s rows) :
    CidInventory (addPeerId s seq retire cid token) (addRows s rows seq retire cid token) := by
  let t := addPeerId s seq retire cid token
  let p := fun n => decide (max s.retirePriorTo retire ≤ n) && n != seq
  have filtered : ((rows.filter (fun row => p row.1)).map Prod.fst).Nodup := by
    change ((rows.filter (p ∘ Prod.fst)).map Prod.fst).Nodup
    rw [← List.filter_map]
    exact h.1.filter p
  constructor
  · change ((singleRow t seq ++ rows.filter (fun row => p row.1)).map Prod.fst).Nodup
    rw [List.map_append, List.nodup_append]
    refine ⟨?_, filtered, ?_⟩
    · unfold singleRow; split <;> simp
    · intro a ha b hb same
      obtain ⟨⟨k, c⟩, hm, hk⟩ := List.mem_map.mp ha
      have key := (singleRow_mem.mp hm).1
      obtain ⟨⟨j, d⟩, hm', hj⟩ := List.mem_map.mp hb
      have neq := (List.mem_filter.mp hm').2
      simp only [p, Bool.and_eq_true, bne_iff_ne] at neq
      simp only at hk hj
      exact neq.2 (by omega)
  · intro n c
    change (n, c) ∈ singleRow t seq ++ rows.filter (fun row => p row.1) ↔ _
    rw [List.mem_append, singleRow_mem, List.mem_filter, h.2]
    constructor
    · rintro (⟨_, active, present⟩ | ⟨⟨_, present⟩, keep⟩)
      · exact ⟨active, present⟩
      · simp only [p, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at keep
        have same := add_cid_above (cid := cid) (token := token) keep.1 keep.2
        refine ⟨?_, same.trans present⟩
        exact (active_cid (same.trans present)).mpr keep.1
    · rintro ⟨active, present⟩
      by_cases key : n = seq
      · exact .inl ⟨key, active, present⟩
      · have above : max s.retirePriorTo retire ≤ n := (active_cid present).mp active
        have same := add_cid_above (cid := cid) (token := token) above key
        have old : PeerCid s n = some c := same.symm.trans present
        refine .inr ⟨⟨(active_cid old).mpr (by omega), old⟩, ?_⟩
        simp [p, above, key]

private theorem add_backlog_mono (old : (s.retireQueue n || s.retireInFlight n) = true) :
    ((addPeerId s seq retire cid token).retireQueue n ||
      (addPeerId s seq retire cid token).retireInFlight n) = true := by
  simp only [addPeerId, Bool.or_eq_true] at old ⊢
  grind

private theorem add_backlog_support (bounded : PeerBounded s)
    (new : ((addPeerId s seq retire cid token).retireQueue n ||
      (addPeerId s seq retire cid token).retireInFlight n) = true) :
    (s.retireQueue n || s.retireInFlight n) = true ∨ ActivePeer s n = true ∨ n = seq := by
  simp only [addPeerId, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    beq_iff_eq, Bool.not_eq_true'] at new
  rcases new with (((old | ⟨_, stored⟩) | ⟨⟨zero, prior⟩, _⟩) | ⟨⟨same, _⟩, _⟩) | flight
  · exact .inl (by simp [old])
  · exact .inr (.inl (bounded.stored_active stored))
  · exact .inr (.inl (by rw [active_eq]; simp [zero, prior]))
  · exact .inr (.inr same)
  · exact .inl (by simp [flight])

private theorem newly_pending_active (active : ActivePeer s n = true) :
    (((addPeerId s seq retire cid token).retireQueue n ||
      (addPeerId s seq retire cid token).retireInFlight n) &&
      !(s.retireQueue n || s.retireInFlight n)) =
    (decide (n < max s.retirePriorTo retire) && !(s.retireQueue n || s.retireInFlight n)) := by
  rw [active_eq] at active
  apply Bool.eq_iff_iff.mpr
  simp only [addPeerId, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq] at active ⊢
  cases q : s.retireQueue n <;> cases f : s.retireInFlight n <;> simp_all <;> grind

private theorem newly_pending_sequence :
    (((addPeerId s seq retire cid token).retireQueue seq ||
      (addPeerId s seq retire cid token).retireInFlight seq) &&
      !(s.retireQueue seq || s.retireInFlight seq)) =
    (decide (seq < max s.retirePriorTo retire) && !(s.retireQueue seq || s.retireInFlight seq)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [addPeerId, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, beq_iff_eq]
  cases q : s.retireQueue seq <;> cases f : s.retireInFlight seq <;> simp_all <;> omega

private theorem addSeqs_semantics (h : CidInventory s rows) :
    addSeqs s rows seqs seq retire cid token =
      seqs ++ ((if ((addPeerId s seq retire cid token).retireQueue seq ||
        (addPeerId s seq retire cid token).retireInFlight seq) &&
        !(s.retireQueue seq || s.retireInFlight seq) then [seq] else []) ++
        selectKeys rows (fun n => ((addPeerId s seq retire cid token).retireQueue n ||
          (addPeerId s seq retire cid token).retireInFlight n) &&
          !(s.retireQueue n || s.retireInFlight n) && n != seq)) := by
  simp only [addSeqs, newly_pending_sequence]
  congr 2
  rw [selectKeys_eq, selectKeys_eq]
  apply List.filter_congr
  intro n member
  rw [newly_pending_active ((inventory_keys h).mp member)]

private theorem fresh_backlog (old new : Nat → Bool) (seqs keys : List Nat) (seq : Nat)
    (oldInv : seqs.Nodup ∧ ∀ n, n ∈ seqs ↔ old n = true)
    (keysDistinct : keys.Nodup)
    (mono : ∀ n, old n = true → new n = true)
    (support : ∀ n, new n = true → old n = true ∨ n ∈ keys ∨ n = seq) :
    let fresh := keys.filter (fun n => new n && !old n && n != seq)
    let extra := if new seq && !old seq then [seq] else []
    (seqs ++ fresh ++ extra).Nodup ∧
      ∀ n, n ∈ seqs ++ fresh ++ extra ↔ new n = true := by
  dsimp only
  have freshDistinct := keysDistinct.filter (fun n => new n && !old n && n != seq)
  have apart : ∀ a ∈ seqs, ∀ b ∈ keys.filter (fun n => new n && !old n && n != seq), a ≠ b := by
    intro a ha b hb same
    subst b
    have yes := (oldInv.2 a).mp ha
    simpa [yes] using (List.mem_filter.mp hb).2
  have first := List.nodup_append.mpr ⟨oldInv.1, freshDistinct, apart⟩
  constructor
  · by_cases e : (new seq && !old seq) = true
    · rw [ite_eq_left e, List.nodup_append]
      refine ⟨first, by simp, ?_⟩
      intro a ha b hb same
      have bs : b = seq := List.mem_singleton.mp hb
      subst b
      subst a
      rcases List.mem_append.mp ha with ha | ha
      · have yes := (oldInv.2 seq).mp ha
        simp [yes] at e
      · have neq := (List.mem_filter.mp ha).2
        simp at neq
    · rw [ite_eq_right e, List.append_nil]
      exact first
  · intro n
    by_cases o : old n = true
    · have yes := mono n o
      simp [List.mem_append, oldInv.2, o, yes]
    · by_cases ne : n = seq
      · subst n
        simp [List.mem_append, oldInv.2, List.mem_filter, o]
      · have cover : new n = true → n ∈ keys := by
          intro yes
          rcases support n yes with old | member | same
          · exact False.elim (o old)
          · exact member
          · exact False.elim (ne same)
        by_cases yes : new n = true
        · simp [List.mem_append, oldInv.2, List.mem_filter, o, ne, yes, cover yes]
        · simp [List.mem_append, oldInv.2, List.mem_filter, o, ne, yes]

theorem addSeqs_inventory (bounded : PeerBounded s) (h : CidInventory s rows)
    (backlog : BacklogInventory s seqs) :
    BacklogInventory (addPeerId s seq retire cid token)
      (addSeqs s rows seqs seq retire cid token) := by
  have result := fresh_backlog (fun n => s.retireQueue n || s.retireInFlight n)
    (fun n => (addPeerId s seq retire cid token).retireQueue n ||
      (addPeerId s seq retire cid token).retireInFlight n) seqs (rows.map Prod.fst) seq
    backlog h.1 (fun _ => add_backlog_mono) (fun n yes => by
      rcases add_backlog_support bounded yes with old | active | same
      · exact .inl old
      · exact .inr (.inl ((inventory_keys h).mpr active))
      · exact .inr (.inr same))
  simp only [List.append_assoc] at result
  rw [addSeqs_semantics h]
  constructor
  · change (seqs ++ (_ ++ selectKeys rows _)).Nodup
    rw [selectKeys_eq]
    exact (List.perm_append_comm.append_left seqs).nodup result.1
  · intro n
    simpa only [selectKeys_eq, List.mem_append, or_comm, or_left_comm, or_assoc] using result.2 n

theorem inventories_exist (bounded : PeerBounded s) :
    ∃ rows seqs, CidInventory s rows ∧ BacklogInventory s seqs := by
  let keys := (List.range s.peerSeqBound).filter (ActivePeer s)
  let rows := keys.map (fun n => (n, (PeerCid s n).getD []))
  let seqs := (List.range s.peerSeqBound).filter (fun n => s.retireQueue n || s.retireInFlight n)
  refine ⟨rows, seqs, ⟨?_, ?_⟩, ⟨List.nodup_range.filter _, ?_⟩⟩
  · dsimp only [rows]
    rw [List.map_map]
    change (keys.map id).Nodup
    rw [List.map_id]
    exact List.nodup_range.filter _
  · intro n cid
    constructor
    · intro mem
      obtain ⟨k, member, same⟩ := List.mem_map.mp mem
      have key : k = n := congrArg Prod.fst same
      subst k
      have active := (List.mem_filter.mp member).2
      refine ⟨active, ?_⟩
      have value := congrArg Prod.snd same
      cases at_ : PeerCid s n with
      | none => simp [ActivePeer, at_] at active
      | some c => simpa [at_] using value
    · rintro ⟨active, present⟩
      exact List.mem_map.mpr ⟨n, List.mem_filter.mpr
        ⟨List.mem_range.mpr (bounded.active_below active), active⟩, by simp [present]⟩
  · intro n
    simp only [seqs, List.mem_filter, List.mem_range]
    exact ⟨And.right, fun yes => ⟨bounded.queued n (by simpa only [QueuedPeer, Bool.or_eq_true] using yes), yes⟩⟩

theorem inventory_length_bound (bounded : PeerBounded s) (h : CidInventory s rows) :
    rows.length ≤ s.config.activeIdLimit + PeerExtra s := by
  have bound := bounded.active (rows.map Prod.fst) h.1
    (fun _ member => (inventory_keys h).mp member)
  simpa using bound

theorem backlog_length_bound (bounded : PeerBounded s) (h : BacklogInventory s seqs) :
    seqs.length ≤ 3 * s.config.activeIdLimit + PeerExtra s := by
  exact bounded.held seqs h.1 (fun n member =>
    .inr (by simpa only [QueuedPeer, Bool.or_eq_true] using (h.2 n).mp member))

theorem reachable_inventories (r : Reachable s) :
    ∃ rows seqs, CidInventory s rows ∧ BacklogInventory s seqs ∧
      rows.length ≤ s.config.activeIdLimit + 1 ∧
      seqs.length ≤ 3 * s.config.activeIdLimit + 1 := by
  have bounded := (reachable_bounded r).peers
  obtain ⟨rows, seqs, active, backlog⟩ := inventories_exist bounded
  have extra : PeerExtra s ≤ 1 := by unfold PeerExtra; split <;> omega
  have a := inventory_length_bound bounded active
  have b := backlog_length_bound bounded backlog
  exact ⟨rows, seqs, active, backlog, by omega, by omega⟩

theorem reachable_inventory (r : Reachable s) :
    ∃ rows seqs, CidInventory s rows ∧ BacklogInventory s seqs ∧
      rows.length ≤ s.config.activeIdLimit + 1 ∧
      seqs.length ≤ 3 * s.config.activeIdLimit + 1 := reachable_inventories r

/-- Retirement keeps only the suffix of the active inventory. -/
def retireRows (rows : List (Nat × List UInt8)) (seq : Nat) : List (Nat × List UInt8) :=
  rows.filter (fun row => decide (seq < row.1))

def retireSeqs (s : Machine) (rows : List (Nat × List UInt8)) (seqs : List Nat)
    (seq : Nat) : List Nat :=
  seqs ++ selectKeys rows (fun n => decide (n ≤ seq) && !(s.retireQueue n || s.retireInFlight n))

theorem retireRows_inventory (bounded : PeerBounded s) (h : CidInventory s rows) :
    CidInventory (retirePeer s seq) (retireRows rows seq) := by
  constructor
  · change ((rows.filter ((fun n => decide (seq < n)) ∘ Prod.fst)).map Prod.fst).Nodup
    rw [← List.filter_map]
    exact h.1.filter _
  · intro n cid
    rw [retireRows, List.mem_filter, h.2]
    simp only [decide_eq_true_eq]
    constructor
    · rintro ⟨⟨_, present⟩, above⟩
      have nz : n ≠ 0 := by omega
      have same : PeerCid (retirePeer s seq) n = PeerCid s n := by
        simp [PeerCid, retirePeer, nz, Nat.not_le.mpr above]
      exact ⟨(active_cid (same.trans present)).mpr (by change seq + 1 ≤ n; omega), same.trans present⟩
    · rintro ⟨active, present⟩
      have above : seq < n := by
        have := (active_cid present).mp active
        change seq + 1 ≤ n at this
        omega
      have nz : n ≠ 0 := by omega
      have same : PeerCid (retirePeer s seq) n = PeerCid s n := by
        simp [PeerCid, retirePeer, nz, Nat.not_le.mpr above]
      have old := same.symm.trans present
      have stored : (s.peerIds n).isSome = true := by
        simp only [PeerCid, nz, ite_false] at old
        cases at_ : s.peerIds n <;> simp_all
      exact ⟨⟨bounded.stored_active stored, old⟩, above⟩

theorem retireSeqs_inventory (h : CidInventory s rows) (backlog : BacklogInventory s seqs) :
    BacklogInventory (retirePeer s seq) (retireSeqs s rows seqs seq) := by
  constructor
  · rw [retireSeqs, List.nodup_append]
    refine ⟨backlog.1, selectKeys_nodup h.1, ?_⟩
    intro a ha b hb same
    subst b
    have old := (backlog.2 a).mp ha
    have fresh := (selectKeys_mem.mp hb).2
    simp [old] at fresh
  · intro n
    simp only [retireSeqs, List.mem_append, selectKeys_mem, inventory_keys h,
      retirePeer, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
    have old := backlog.2 n
    simp only [Bool.or_eq_true] at old
    cases q : s.retireQueue n <;> cases f : s.retireInFlight n <;> simp_all <;> grind

theorem retireRows_length : (retireRows rows seq).length ≤ rows.length :=
  List.length_filter_le _ _

theorem retireSeqs_length :
    (retireSeqs s rows seqs seq).length ≤ rows.length + seqs.length := by
  have bound := selectKeys_length (rows := rows)
    (p := fun n => decide (n ≤ seq) && !(s.retireQueue n || s.retireInFlight n))
  simp only [retireSeqs, List.length_append]
  omega

theorem send_retire_inventory (h : BacklogInventory s seqs)
    (pending : (s.retireQueue seq || s.retireInFlight seq) = true) :
    BacklogInventory (sendFrameState address s (.retireConnectionId seq)) seqs := by
  refine ⟨h.1, fun n => ?_⟩
  rw [h.2]
  by_cases same : n = seq
  · subst n
    simp [sendFrameState, setAt, pending]
  · simp [sendFrameState, setAt, same]

theorem lose_retire_inventory (h : BacklogInventory s seqs) :
    BacklogInventory (loseFrame s (.retireConnectionId seq)) seqs := by
  refine ⟨h.1, fun n => ?_⟩
  rw [h.2]
  by_cases same : n = seq
  · subst n
    simp [loseFrame, setAt]
  · simp [loseFrame, setAt, same]

theorem acknowledge_retire_inventory (h : BacklogInventory s seqs) :
    BacklogInventory (acknowledgeFrame s space (.retireConnectionId seq))
      (seqs.filter (· != seq)) := by
  refine ⟨h.1.filter _, fun n => ?_⟩
  rw [List.mem_filter, h.2]
  by_cases same : n = seq
  · subst n
    simp [acknowledgeFrame, setAt]
  · simp [acknowledgeFrame, setAt, same]

/-- The replacement filter in the sending path. -/
def sentPathsFrom (s : Machine) (rows : List (Nat × List UInt8))
    (cid : List UInt8) (address : Address) : List (List UInt8 × Address) :=
  (cid, address) :: s.sentPaths.filter (fun entry =>
    usableFrom rows entry.1 && entry != (cid, address))

theorem sentPathsFrom_eq (bounded : PeerBounded s) (h : CidInventory s rows) :
    sentPathsFrom s rows cid address =
      (cid, address) :: s.sentPaths.filter
        (fun entry => usableCid s entry.1 && entry != (cid, address)) := by
  simp only [sentPathsFrom, usableFrom_eq bounded h]

theorem recordSend_sentPathsFrom (bounded : PeerBounded s) (h : CidInventory s rows) :
    (recordSend s space number bytes header frames).sentPaths =
      sentPathsFrom s rows header.destinationId header.address := by
  rw [sentPathsFrom_eq bounded h]
  simp only [recordSend]
  split <;> rfl

/-- Counts CID comparisons made by the short circuit membership scan. -/
def usableInspections : List (Nat × List UInt8) → List UInt8 → Nat
  | [], _ => 0
  | row :: rows, cid => 1 + if row.2 == cid then 0 else usableInspections rows cid

theorem usableInspections_le : usableInspections rows cid ≤ rows.length := by
  induction rows with
  | nil => exact Nat.le_refl _
  | cons row rows ih =>
    simp only [usableInspections, List.length_cons]
    split <;> omega

/-- Sum the scans actually performed for every old sent path. -/
def sentPathInspections (rows : List (Nat × List UInt8))
    (paths : List (List UInt8 × Address)) : Nat :=
  (paths.map (fun entry => usableInspections rows entry.1)).sum

theorem sentPathInspections_le :
    sentPathInspections rows paths ≤ paths.length * rows.length := by
  induction paths with
  | nil => simp [sentPathInspections]
  | cons entry paths ih =>
    have scan := usableInspections_le (rows := rows) (cid := entry.1)
    simp only [sentPathInspections, List.map_cons, List.sum_cons] at ih ⊢
    simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

theorem reachable_send_inspections (r : Reachable s) (h : CidInventory s rows) :
    sentPathInspections rows s.sentPaths ≤
      ((s.config.activeIdLimit + 1) * s.config.pathLimit) * (s.config.activeIdLimit + 1) := by
  have a := inventory_length_bound (reachable_bounded r).peers h
  have extra : PeerExtra s ≤ 1 := by unfold PeerExtra; split <;> omega
  have rowBound : rows.length ≤ s.config.activeIdLimit + 1 := by omega
  exact Nat.le_trans sentPathInspections_le (Nat.mul_le_mul (reachable_sent_paths r) rowBound)

/-- Two active row scans, one backlog copy, and two distinguished slots.
These are row inspections, with function fields treated as point lookups.
The old pending fields are separate point probes; CID bytes are not counted. -/
def receiveInspections (rows : List (Nat × List UInt8)) (seqs : List Nat) : Nat :=
  2 * rows.length + seqs.length + 2

theorem reachable_receive_inspections (r : Reachable s) (h : CidInventory s rows)
    (backlog : BacklogInventory s seqs) :
    receiveInspections rows seqs ≤ 5 * s.config.activeIdLimit + 5 := by
  have a := inventory_length_bound (reachable_bounded r).peers h
  have b := backlog_length_bound (reachable_bounded r).peers backlog
  have extra : PeerExtra s ≤ 1 := by unfold PeerExtra; split <;> omega
  unfold receiveInspections
  omega

/-- The changed slots bound is semantic; the finite scans have their own bound. -/
theorem new_connection_id_inventory_work (r : Reachable s) (h : CidInventory s rows)
    (backlog : BacklogInventory s seqs)
    (frame : FrameStep s p (.newConnectionId seq retire cid token) out t) :
    AtMost (fun n => t.peerIds n ≠ s.peerIds n ∨ t.retireQueue n ≠ s.retireQueue n)
      (s.config.activeIdLimit + 2) ∧
    receiveInspections rows seqs ≤ 5 * s.config.activeIdLimit + 5 :=
  ⟨new_connection_id_work r frame, reachable_receive_inspections r h backlog⟩

theorem new_connection_id_inventories (r : Reachable s) (h : CidInventory s rows)
    (backlog : BacklogInventory s seqs)
    (frame : FrameStep s p (.newConnectionId seq retire cid token) out t) :
    CidInventory t (addRows s rows seq retire cid token) ∧
    BacklogInventory t (addSeqs s rows seqs seq retire cid token) ∧
    activeCount (addRows s rows seq retire cid token) ≤ s.config.activeIdLimit ∧
    backlogCount (addSeqs s rows seqs seq retire cid token) ≤ 2 * s.config.activeIdLimit := by
  cases frame with
  | stream kind => cases kind
  | newConnectionId _nonzero limit queued =>
    have active := addRows_inventory h (seq := seq) (retire := retire) (cid := cid) (token := token)
    have back := addSeqs_inventory (reachable_bounded r).peers h backlog
      (seq := seq) (retire := retire) (cid := cid) (token := token)
    have before := (reachable_bounded r).peers
    have activeBelow : ∀ n, ActivePeer (addPeerId s seq retire cid token) n = true →
        n < (addPeerId s seq retire cid token).peerSeqBound := by
      intro n a
      rw [active_eq] at a
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at a
      rcases a.1 with zero | stored
      · have positive := before.positive
        simp only [addPeerId]
        omega
      · simp only [addPeerId] at stored
        split at stored
        · simp at stored
        · split at stored
          · rename_i fresh
            simp only [Bool.and_eq_true, beq_iff_eq] at fresh
            simp only [addPeerId]
            omega
          · have old := (before.stored n stored).2
            simp only [addPeerId]
            omega
    have queueBelow : ∀ n, ((addPeerId s seq retire cid token).retireQueue n ||
        (addPeerId s seq retire cid token).retireInFlight n) = true →
        n < (addPeerId s seq retire cid token).peerSeqBound := by
      intro n new
      rcases add_backlog_support before new with old | oldActive | same
      · have oldBelow := before.queued n (by simpa only [QueuedPeer, Bool.or_eq_true] using old)
        simp only [addPeerId]; omega
      · have oldBelow := before.active_below oldActive
        simp only [addPeerId]; omega
      · simp only [addPeerId]; omega
    have activeBound := AtMost.of_range activeBelow limit
    have queueBound := AtMost.of_range queueBelow queued
    have a := activeBound ((addRows s rows seq retire cid token).map Prod.fst) active.1
      (fun _ mem => (inventory_keys active).mp mem)
    have b := queueBound (addSeqs s rows seqs seq retire cid token) back.1
      (fun n mem => (back.2 n).mp mem)
    exact ⟨active, back, by simpa [activeCount] using a, b⟩

private def sparseConfig : Local :=
  { maxIdleTimeout := 10000, maxAckDelay := 25, activeIdLimit := 2,
    protocols := [[104, 51]], largeConfidentiality := false, smallPackets := false }

private def sparseAddress : Address := ⟨[127, 0, 0, 1], 443⟩

/-- Initial record fixtures with two active IDs and a varying sequence bound.
These records are not asserted to be reachable. -/
def sparseMachine (bound : Nat) : Machine :=
  { initial .server .aes128Gcm sparseConfig [9] [9] [10] [] sparseAddress false with
    peerSeqBound := bound,
    peerIds := fun n => if n = 5 then some ([11], [12]) else none }

def sparseRows : List (Nat × List UInt8) := [(0, [10]), (5, [11])]

theorem sparse_inventory (bound : Nat) : CidInventory (sparseMachine bound) sparseRows := by
  constructor
  · decide
  · intro n cid
    by_cases zero : n = 0
    · subst n
      simp [sparseRows, sparseMachine, initial, ActivePeer, PeerCid, eq_comm]
    · by_cases five : n = 5
      · subst n
        simp [sparseRows, sparseMachine, initial, ActivePeer, PeerCid, eq_comm]
      · simp [sparseRows, sparseMachine, initial, ActivePeer, PeerCid, zero, five]

theorem sparse_backlog (bound : Nat) : BacklogInventory (sparseMachine bound) [] := by
  simp [BacklogInventory, sparseMachine, initial]

theorem sparse_peer_bounded (bound : Nat) (large : 6 ≤ bound) :
    PeerBounded (sparseMachine bound) := by
  have active : AtMost (fun n => ActivePeer (sparseMachine bound) n = true) 2 := by
    intro items distinct members
    have sub : items ⊆ sparseRows.map Prod.fst := fun n member =>
      (inventory_keys (sparse_inventory bound)).mpr (members n member)
    have size := List.Nodup.length_le_of_subset distinct sub
    simpa [sparseRows] using size
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n stored
    by_cases five : n = 5
    · subst n
      simp [sparseMachine, initial]
      omega
    · simp [sparseMachine, five] at stored
  · simp only [sparseMachine]
    omega
  · intro n queued
    simp [QueuedPeer, sparseMachine, initial] at queued
  · simpa [sparseMachine, initial, PeerExtra, sparseConfig] using active
  · apply AtMost.le (n := 2) (by simp [sparseMachine, initial, PeerExtra, sparseConfig])
    apply AtMost.mono (P := fun n => ActivePeer (sparseMachine bound) n = true) _ active
    intro n either
    rcases either with a | queued
    · exact a
    · simp [QueuedPeer, sparseMachine, initial] at queued

theorem sparse_same_inventory :
    CidInventory (sparseMachine 6) sparseRows ∧
    CidInventory (sparseMachine (2 ^ 61)) sparseRows :=
  ⟨sparse_inventory 6, sparse_inventory (2 ^ 61)⟩

theorem sparse_count : activeCount sparseRows = 2 := by decide

theorem sparse_spec_counts :
    ActivePeerCount (sparseMachine 6) = 2 ∧
    ActivePeerCount (sparseMachine (2 ^ 61)) = 2 := by
  constructor
  · exact (activeCount_eq (sparse_peer_bounded 6 (by decide)) (sparse_inventory 6)).symm.trans sparse_count
  · exact (activeCount_eq (sparse_peer_bounded (2 ^ 61) (by decide))
      (sparse_inventory (2 ^ 61))).symm.trans sparse_count

theorem sparse_usable :
    usableFrom sparseRows [10] = true ∧ usableFrom sparseRows [11] = true ∧
      usableFrom sparseRows [12] = false := by decide

theorem sparse_range_lengths :
    (List.range (sparseMachine 6).peerSeqBound).length = 6 ∧
    (List.range (sparseMachine (2 ^ 61)).peerSeqBound).length = 2 ^ 61 := by
  simp [sparseMachine]

theorem sparse_scan_bound :
    usableInspections sparseRows cid ≤ 2 := usableInspections_le

theorem sparse_spec_usable :
    usableCid (sparseMachine 6) [10] = true ∧
    usableCid (sparseMachine 6) [11] = true ∧
    usableCid (sparseMachine (2 ^ 61)) [10] = true ∧
    usableCid (sparseMachine (2 ^ 61)) [11] = true := by
  simp only [← usableFrom_eq (sparse_peer_bounded 6 (by decide)) (sparse_inventory 6),
    ← usableFrom_eq (sparse_peer_bounded (2 ^ 61) (by decide)) (sparse_inventory (2 ^ 61))]
  decide

theorem sparse_same_usability (cid : List UInt8) :
    usableCid (sparseMachine 6) cid = usableCid (sparseMachine (2 ^ 61)) cid := by
  rw [usable_inventory (sparse_peer_bounded 6 (by decide)) (sparse_inventory 6),
    usable_inventory (sparse_peer_bounded (2 ^ 61) (by decide)) (sparse_inventory (2 ^ 61))]

theorem sparse_duplicate :
    addRows (sparseMachine 6) sparseRows 5 0 [99] [98] = [(5, [11]), (0, [10])] ∧
    addSeqs (sparseMachine 6) sparseRows [] 5 0 [99] [98] = [] := by decide

theorem sparse_cutoff :
    addRows (sparseMachine 6) sparseRows 7 6 [13] [14] = [(7, [13])] ∧
    addSeqs (sparseMachine 6) sparseRows [] 7 6 [13] [14] = [0, 5] := by decide

theorem sparse_late_copy :
    let s := retirePeer (sparseMachine 6) 5
    addRows s [] 5 0 [11] [12] = [] ∧ addSeqs s [] [0, 5] 5 0 [11] [12] = [0, 5] := by decide

theorem sparse_late_inflight :
    let s := sendFrameState sparseAddress (retirePeer (sparseMachine 6) 5) (.retireConnectionId 5)
    addRows s [] 5 0 [11] [12] = [] ∧ addSeqs s [] [0, 5] 5 0 [11] [12] = [0, 5] ∧
      (addPeerId s 5 0 [11] [12]).retireQueue 5 = false := by decide

theorem sparse_late_cutoff :
    addRows (sparseMachine 6) sparseRows 3 6 [13] [14] = [] ∧
    addSeqs (sparseMachine 6) sparseRows [] 3 6 [13] [14] = [3, 0, 5] := by decide

theorem sparse_zero_cutoff :
    addRows (sparseMachine 6) sparseRows 0 1 [13] [14] = [(5, [11])] ∧
    addSeqs (sparseMachine 6) sparseRows [] 0 1 [13] [14] = [0] := by decide

#print axioms inventory_keys
#print axioms activeCount_eq
#print axioms backlogCount_eq
#print axioms usableFrom_iff
#print axioms usableCid_iff
#print axioms usableFrom_eq
#print axioms active_count_inventory
#print axioms backlog_inventory
#print axioms usable_inventory
#print axioms usable_destination_inventory
#print axioms selectKeys_eq
#print axioms selectKeys_mem
#print axioms selectKeys_nodup
#print axioms selectKeys_length
#print axioms singleRow_mem
#print axioms addRows_length
#print axioms addSeqs_length
#print axioms add_cid_above
#print axioms active_cid
#print axioms addRows_inventory
#print axioms add_backlog_mono
#print axioms add_backlog_support
#print axioms newly_pending_active
#print axioms newly_pending_sequence
#print axioms addSeqs_semantics
#print axioms fresh_backlog
#print axioms addSeqs_inventory
#print axioms inventories_exist
#print axioms inventory_length_bound
#print axioms backlog_length_bound
#print axioms reachable_inventories
#print axioms reachable_inventory
#print axioms retireRows_inventory
#print axioms retireSeqs_inventory
#print axioms retireRows_length
#print axioms retireSeqs_length
#print axioms send_retire_inventory
#print axioms lose_retire_inventory
#print axioms acknowledge_retire_inventory
#print axioms sentPathsFrom_eq
#print axioms recordSend_sentPathsFrom
#print axioms usableInspections_le
#print axioms sentPathInspections_le
#print axioms reachable_send_inspections
#print axioms reachable_receive_inspections
#print axioms new_connection_id_inventory_work
#print axioms new_connection_id_inventories
#print axioms sparse_inventory
#print axioms sparse_backlog
#print axioms sparse_peer_bounded
#print axioms sparse_same_inventory
#print axioms sparse_count
#print axioms sparse_spec_counts
#print axioms sparse_usable
#print axioms sparse_range_lengths
#print axioms sparse_scan_bound
#print axioms sparse_spec_usable
#print axioms sparse_same_usability
#print axioms sparse_duplicate
#print axioms sparse_cutoff
#print axioms sparse_late_copy
#print axioms sparse_late_inflight
#print axioms sparse_late_cutoff
#print axioms sparse_zero_cutoff

end QuicConnSpec
