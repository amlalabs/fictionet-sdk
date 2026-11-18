import QuicEndpointEngineSpec
import Batteries.Data.List.Perm
import Std.Tactic

/-!
# QUIC endpoint: collection bounds toward spec done check 1

The admission tables, token caches, CID inventories and path tables stay
under their configuration or protocol limits in every reachable state.
The theorem holds for every input sequence and does not constrain the
poststate to force a bound.

Each connection keeps amplification counts (RFC 9000 8.1) for at most
`ledgerCapacity` remote addresses, one entry per address (`BindingBounded.ledger`,
`BindingBounded.note`), whatever source addresses the peer puts on its datagrams.

Not covered, because the specification still lets them grow (see the report):
`State.issued` (the history of every issued connection ID, RFC 9000 5.1 and
10.3.2), notices, pending authenticated frames, and byte sizes of retained
datagrams and tokens. `State.now` and `State.next` are single numbers. This is
not the complete memory check.
-/

namespace QuicEndpointSpec

/-- The states an endpoint can be in: `initialState` with a valid
configuration, then any sequence of `Step`. `history` says the accepted-token
memory handed over from the previous run fits the configured storage. -/
inductive Reachable (crypto : Crypto) (port : ConnectionPort) : State → Prop where
  | start (instanceId : Nat) (config : Config) (selection : Selection)
      (issued usedTokens : List (Bytes × Nat)) (clientUsedTokens : List Bytes)
      (clientTokensFull : Bool)
      (now next resetRemaining : Nat) (valid : ConfigValid config)
      (history : usedTokens.length ≤ config.replayCapacity) :
      Reachable crypto port (initialState instanceId config selection issued usedTokens
        clientUsedTokens clientTokensFull now next resetRemaining)
  | step {s after : State} {action : Action} {output : Output} :
      Reachable crypto port s → Step crypto port s action output after →
      Reachable crypto port after

/-! ## Limits -/

/-- Per-connection storage. `routeIds`, `usedKeys` and `unchecked` are the
facts that keep the route and used-path tables inside the peer ID table. -/
structure BindingBounded (config : Config) (b : Binding) : Prop where
  localIds : b.localIds.length ≤ config.localIdLimit
  peerIds : b.peerIds.length ≤ 2
  unchecked : b.parametersChecked = false → b.peerIds.length ≤ 1
  routes : b.routes.length ≤ 2
  routeIds : b.phase = .active ∨ b.phase = .pending →
    (b.routes.map Route.peerId).Nodup ∧ ∀ r ∈ b.routes, ∃ i ∈ b.peerIds, i.id = r.peerId
  usedKeys : (b.usedPeerPaths.map Prod.fst).Nodup
  usedPeerPaths : b.usedPeerPaths.length ≤ 2
  resetAddresses : b.resetAddresses.length ≤ 2
  authenticatedPaths : b.authenticatedPaths.length ≤ config.pathMemory
  retirePending : b.retirePending.length ≤ 4
  /-- RFC 9000 8.1: amplification counts for at most `ledgerCapacity` addresses, one entry each. -/
  ledger : b.ledger.length ≤ ledgerCapacity config
  ledgerKeys : (b.ledger.map Prod.fst).Nodup

/-- The independently bounded socket collections. -/
structure StateBounded (s : State) : Prop where
  admission : s.connections.length + s.retries.length + s.refusals.length +
    s.resets.length + s.negotiations.length + s.early.length ≤ s.config.capacity
  network : s.network.length ≤ 1
  resetOutput : s.resetOutput.length ≤ 1
  cache : s.cache.length ≤ s.config.tokenCapacity
  clientUsedTokens : s.clientUsedTokens.length ≤ s.config.tokenCapacity
  usedTokens : s.usedTokens.length ≤ s.config.replayCapacity
  resetRemaining : s.resetRemaining ≤ s.config.resetBudget
  localIdLimit : 1 ≤ s.config.localIdLimit
  bindings : ∀ b ∈ s.connections, BindingBounded s.config b
  /-- RFC 9000 8.1: room for at least one non-route address count. -/
  pathMemory : 1 ≤ s.config.pathMemory

/-- The proved admission, token, CID and path collection limits. -/
abbrev Bounded (s : State) : Prop := StateBounded s

/-! ## List facts -/

theorem recent_length {α : Type} (limit : Nat) (entries : List α) :
    (recent limit entries).length ≤ limit := by
  simp only [recent, List.length_drop]
  omega

theorem rememberTokens_length (limit : Nat) (entries : List Bytes) :
    (rememberTokens limit entries).length ≤ limit := by
  unfold rememberTokens
  split
  · assumption
  · exact Nat.zero_le _

theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] {l m : List α}
    (distinct : l.Nodup) (sub : ∀ x ∈ l, x ∈ m) : l.length ≤ m.length :=
  (List.subperm_of_subset distinct sub).length_le

theorem length_filter_succ_le {α : Type} {l : List α} {p : α → Bool}
    (dropped : ∃ x ∈ l, p x = false) : (l.filter p).length + 1 ≤ l.length := by
  have := List.length_filter_lt_length_iff_exists.mpr
    (by obtain ⟨x, mem, no⟩ := dropped; exact ⟨x, mem, by simp [no]⟩ : ∃ x ∈ l, ¬ p x = true)
  omega

theorem peerId_map_validated (c : Route → Prop) [DecidablePred c] (l : List Route) :
    (l.map (fun r => if c r then { r with validated := true } else r)).map Route.peerId =
      l.map Route.peerId := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp]
  split <;> rfl

theorem peerId_of_mem_map_validated (c : Route → Prop) [DecidablePred c] {l : List Route}
    {r : Route} (mem : r ∈ l.map (fun r => if c r then { r with validated := true } else r)) :
    ∃ old ∈ l, old.peerId = r.peerId := by
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
  refine ⟨old, oldMem, ?_⟩
  split <;> rfl

/-- A route table with distinct peer IDs that are all stored peer IDs is no
longer than the peer ID table. -/
theorem routes_le_peerIds {routes : List Route} {peerIds : List PeerId}
    (distinct : (routes.map Route.peerId).Nodup)
    (stored : ∀ r ∈ routes, ∃ i ∈ peerIds, i.id = r.peerId) :
    routes.length ≤ peerIds.length := by
  have := length_le_of_nodup_subset (m := peerIds.map PeerId.id) distinct (by
    intro x mem
    obtain ⟨r, rMem, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, iMem, same⟩ := stored r rMem
    exact List.mem_map.mpr ⟨i, iMem, same⟩)
  simpa using this

theorem PeerUpdate_length_existing (b : Binding) (seq rpt : Nat) (id token : Bytes)
    {old : PeerId} (mem : old ∈ b.peerIds) (same : old.sequence = seq) :
    (PeerUpdate b seq rpt id token).length ≤ b.peerIds.length := by
  have := length_filter_succ_le (l := b.peerIds) (p := fun i => i.sequence != seq)
    ⟨old, mem, by simp [same]⟩
  simp only [PeerUpdate, List.length_append, List.length_map, List.length_cons, List.length_nil]
  omega

theorem usedAfter_keys (b : Binding) (d : Datagram)
    (distinct : (b.usedPeerPaths.map Prod.fst).Nodup) :
    ((usedAfter b d).map Prod.fst).Nodup := by
  simp only [usedAfter, List.map_append, List.map_cons, List.map_nil]
  refine List.Nodup.append (distinct.sublist (List.filter_sublist.map _)) (List.nodup_singleton _) ?_
  intro key inOld inNew
  obtain ⟨used, usedMem, rfl⟩ := List.mem_map.mp inOld
  have kept := (List.mem_filter.mp usedMem).2
  simp only [List.mem_singleton] at inNew
  simp [inNew] at kept

theorem usedAfter_length (b : Binding) (d : Datagram)
    (distinct : (b.usedPeerPaths.map Prod.fst).Nodup)
    (stored : ∃ i ∈ b.peerIds, i.id = d.header.dcid) :
    (usedAfter b d).length ≤ b.peerIds.length := by
  have := length_le_of_nodup_subset (m := b.peerIds.map PeerId.id) (usedAfter_keys b d distinct) (by
    intro key mem
    simp only [usedAfter, List.map_append, List.map_cons, List.map_nil, List.mem_append,
      List.mem_singleton] at mem
    rcases mem with inOld | rfl
    · obtain ⟨used, usedMem, rfl⟩ := List.mem_map.mp inOld
      have kept := (List.mem_filter.mp usedMem).2
      simp only [Bool.and_eq_true, List.any_eq_true, beq_iff_eq] at kept
      obtain ⟨_, i, iMem, same⟩ := kept
      exact List.mem_map.mpr ⟨i, iMem, same⟩
    · obtain ⟨i, iMem, same⟩ := stored
      exact List.mem_map.mpr ⟨i, iMem, same⟩)
  simpa using this

/-! ## Per-connection storage -/

/-- Closing, a new phase reached from pending, or an unchanged phase. -/
macro "keep_phase" : tactic =>
  `(tactic| (intro p; first
    | exact p
    | exact Or.inr ‹_›
    | exact Or.inl ‹_›
    | (exfalso; revert p; simp [drained])))

/-- A binding update that leaves the stored collections alone keeps their bounds. -/
theorem BindingBounded.keep {config : Config} {b b' : Binding} (h : BindingBounded config b)
    (localIds : b'.localIds = b.localIds := by rfl)
    (peerIds : b'.peerIds = b.peerIds := by rfl)
    (checked : b'.parametersChecked = b.parametersChecked := by rfl)
    (routes : b'.routes = b.routes := by rfl)
    (phase : b'.phase = .active ∨ b'.phase = .pending → b.phase = .active ∨ b.phase = .pending := by
      keep_phase)
    (used : b'.usedPeerPaths = b.usedPeerPaths := by rfl)
    (resets : b'.resetAddresses = b.resetAddresses := by rfl)
    (paths : b'.authenticatedPaths = b.authenticatedPaths := by rfl)
    (pending : b'.retirePending = b.retirePending := by rfl)
    (ledger : b'.ledger = b.ledger := by rfl) :
    BindingBounded config b' where
  localIds := localIds ▸ h.localIds
  peerIds := peerIds ▸ h.peerIds
  unchecked := by rw [peerIds, checked]; exact h.unchecked
  routes := routes ▸ h.routes
  routeIds := by rw [peerIds, routes]; exact fun p => h.routeIds (phase p)
  usedKeys := used ▸ h.usedKeys
  usedPeerPaths := used ▸ h.usedPeerPaths
  resetAddresses := resets ▸ h.resetAddresses
  authenticatedPaths := paths ▸ h.authenticatedPaths
  retirePending := pending ▸ h.retirePending
  ledger := ledger ▸ h.ledger
  ledgerKeys := ledger ▸ h.ledgerKeys

/-- RFC 9000 8.1: counting bytes for an address keeps one entry per address
and at most `capacity` entries, whatever address the datagram names, as long
as the capacity exceeds the two route addresses. -/
theorem noteLedger_bounded {b : Binding} {capacity : Nat} {p : Peer} {r s : Nat}
    (keys : (b.ledger.map Prod.fst).Nodup) (len : b.ledger.length ≤ capacity)
    (routes : b.routes.length ≤ 2) (room : 3 ≤ capacity) :
    (b.noteLedger capacity p r s).length ≤ capacity ∧
      ((b.noteLedger capacity p r s).map Prod.fst).Nodup := by
  unfold Binding.noteLedger
  split
  · have same : (b.ledger.map (fun e : Peer × Nat × Nat =>
        if e.1 = p then (e.1, e.2.1 + r, e.2.2 + s) else e)).map Prod.fst =
          b.ledger.map Prod.fst := by
      rw [List.map_map]
      apply List.map_congr_left
      intro e _
      simp only [Function.comp]
      split <;> rfl
    exact ⟨by simpa using len, by rw [same]; exact keys⟩
  · rename_i absent
    have fresh : p ∉ b.ledger.map Prod.fst := by
      intro mem
      obtain ⟨e, eMem, same⟩ := List.mem_map.mp mem
      exact absent (List.any_eq_true.mpr ⟨e, eMem, by simp [same]⟩)
    -- What is kept is a sublist of the ledger and leaves room for one entry.
    have kept : ∀ kept : List (Peer × Nat × Nat), kept.Sublist b.ledger →
        kept.length + 1 ≤ capacity →
        (kept ++ [(p, r, s)]).length ≤ capacity ∧ ((kept ++ [(p, r, s)]).map Prod.fst).Nodup := by
      intro kept sub fits
      refine ⟨by simpa using fits, ?_⟩
      rw [List.map_append]
      refine List.Nodup.append (sub.map Prod.fst |>.nodup keys) (by simp) ?_
      intro a ha hb
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
      subst hb
      exact fresh ((sub.map Prod.fst).subset ha)
    dsimp only
    split
    · exact kept _ (List.Sublist.refl _) (by omega)
    · rename_i full
      split
      · rename_i i found
        obtain ⟨below, _, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
        refine kept _ (List.eraseIdx_sublist _ _) ?_
        rw [List.length_eraseIdx_of_lt below]
        omega
      · rename_i none
        exfalso
        have all := List.findIdx?_eq_none_iff.mp none
        have inRoutes : ∀ k ∈ b.ledger.map Prod.fst, k ∈ b.routes.map (fun x => x.path.remote) := by
          intro k mem
          obtain ⟨e, eMem, rfl⟩ := List.mem_map.mp mem
          have stay := all e eMem
          simp only [Binding.evictable, Bool.not_eq_false', List.any_eq_true,
            decide_eq_true_eq] at stay
          obtain ⟨route, routeMem, same⟩ := stay
          exact List.mem_map.mpr ⟨route, routeMem, same⟩
        have := length_le_of_nodup_subset keys inRoutes
        simp only [List.length_map] at this
        omega

/-- Erasing an entry the search skips leaves the search's result. -/
theorem find?_eraseIdx_skip {α : Type} {l : List α} {p : α → Bool} {i : Nat} (h : i < l.length)
    (skip : p l[i] = false) : (l.eraseIdx i).find? p = l.find? p := by
  rw [List.eraseIdx_eq_take_drop_succ]
  have e : l.find? p = (l.take i ++ l[i] :: l.drop (i + 1)).find? p := by
    congr 1
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons h]
  rw [e]
  simp only [List.find?_append, List.find?_cons, skip]

/-- RFC 9000 8.1: counting bytes for one address never changes the counts of
another address a route sends to. A route address is never displaced, so
the anti-amplification budget of an address the connection sends on is
always its full history. -/
theorem note_keeps_route {b : Binding} {capacity : Nat} {p q : Peer} {r s : Nat}
    (route : ∃ x ∈ b.routes, x.path.remote = q) (other : q ≠ p) :
    (b.note capacity p r s).received q = b.received q ∧
      (b.note capacity p r s).sent q = b.sent q := by
  have same : (b.note capacity p r s).ledger.find? (fun e => decide (e.1 = q)) =
      b.ledger.find? (fun e => decide (e.1 = q)) := by
    simp only [Binding.note, Binding.noteLedger]
    split
    · rw [List.find?_map]
      have keys : ((fun e : Peer × Nat × Nat => decide (e.1 = q)) ∘
          (fun e : Peer × Nat × Nat => if e.1 = p then (e.1, e.2.1 + r, e.2.2 + s) else e)) =
          (fun e => decide (e.1 = q)) := by
        funext e
        simp only [Function.comp]
        split <;> rfl
      rw [keys]
      cases found : b.ledger.find? (fun e => decide (e.1 = q)) with
      | none => rfl
      | some e =>
        have key := List.find?_some found
        simp only [decide_eq_true_eq] at key
        simp [key, other]
    · rw [List.find?_append]
      have last : [(p, r, s)].find? (fun e : Peer × Nat × Nat => decide (e.1 = q)) = none := by
        simp [Ne.symm other]
      rw [last, Option.or_none]
      split
      · rfl
      · split
        · rename_i i found
          obtain ⟨below, evict, _⟩ := List.findIdx?_eq_some_iff_getElem.mp found
          apply find?_eraseIdx_skip below
          simp only [Binding.evictable, Bool.not_eq_true', List.any_eq_false,
            decide_eq_true_eq] at evict
          obtain ⟨x, xMem, xSame⟩ := route
          simp only [decide_eq_false_iff_not]
          intro key
          exact evict x xMem (xSame.trans key.symm)
        · rfl
  simp [Binding.received, Binding.sent, same]

/-- Counting bytes for any address keeps a connection's storage bounds. -/
theorem BindingBounded.note {config : Config} {b : Binding} (h : BindingBounded config b)
    (paths : 1 ≤ config.pathMemory) (p : Peer) (r s : Nat) :
    BindingBounded config (b.note (ledgerCapacity config) p r s) := by
  obtain ⟨len, keys⟩ := noteLedger_bounded (p := p) (r := r) (s := s) h.ledgerKeys h.ledger h.routes
    (by unfold ledgerCapacity; omega)
  exact { h with ledger := len, ledgerKeys := keys }

theorem forall_replace {P : Binding → Prop} {s : State} {b : Binding}
    (all : ∀ x ∈ s.connections, P x) (new : P b) : ∀ x ∈ (replace s b).connections, P x := by
  intro x mem
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
  split
  · exact new
  · exact all old oldMem

theorem closingWith_bindings {config : Config} {port : ConnectionPort} {s : State} {b : Binding}
    {error : CloseReason} (all : ∀ x ∈ s.connections, BindingBounded config x)
    (one : BindingBounded config b) :
    ∀ x ∈ (closingWith port s b error).connections, BindingBounded config x := by
  refine forall_replace all ?_
  exact one.keep

theorem resetAll_bindings {config : Config} {crypto : Crypto} {port : ConnectionPort} {s : State}
    {d : Datagram} (all : ∀ x ∈ s.connections, BindingBounded config x) :
    ∀ x ∈ (resetAll crypto port s d).connections, BindingBounded config x := by
  intro x mem
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
  split
  · exact (all old oldMem).keep
  · exact all old oldMem

theorem account_bindings {s : State} {d : Datagram} (paths : 1 ≤ s.config.pathMemory)
    (all : ∀ x ∈ s.connections, BindingBounded s.config x) :
    ∀ x ∈ (account s d).connections, BindingBounded s.config x := by
  intro x mem
  obtain ⟨old, oldMem, rfl⟩ := List.mem_map.mp mem
  split
  · exact (all old oldMem).note paths _ _ _
  · exact all old oldMem

theorem binding_bounded {config : Config} (limit : 1 ≤ config.localIdLimit) (s : State) (conn : Nat)
    (localAddress peer : Peer) (server : Bytes) (client : Bool) (v : Version)
    (id original remote token : Bytes) (retryId : Option Bytes) (validated : Bool) (pto : Nat) :
    BindingBounded config (binding s conn localAddress peer server client v id original remote
      token retryId validated pto) where
  localIds := by simpa [binding] using limit
  peerIds := by simp [binding]
  unchecked := by simp [binding]
  routes := by simp [binding]
  routeIds := by simp [binding]
  usedKeys := by simp [binding]
  usedPeerPaths := by simp [binding]
  resetAddresses := by simp [binding]
  authenticatedPaths := by simp [binding]
  retirePending := by simp [binding]
  ledger := by simp [binding]
  ledgerKeys := by simp [binding]

theorem forall_append {P : Binding → Prop} {l : List Binding} {b : Binding}
    (all : ∀ x ∈ l, P x) (new : P b) : ∀ x ∈ l ++ [b], P x := by
  intro x mem
  rcases List.mem_append.mp mem with old | last
  · exact all x old
  · rw [List.mem_singleton.mp last]; exact new

/-- Every transition keeps each connection's storage inside its limits. -/
theorem operation_bindings {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {output : Output} (op : Operation crypto port s action output after)
    (limit : 1 ≤ s.config.localIdLimit) (pathsRoom : 1 ≤ s.config.pathMemory)
    (all : ∀ b ∈ s.connections, BindingBounded s.config b) :
    ∀ b ∈ after.connections, BindingBounded after.config b := by
  cases op with
  | «open» localAddress peer server v cached pto id destination space fresh owner retryFree
      destinationSource length unusedToken token positivePto current b bEq =>
    subst bEq
    exact forall_append all (binding_bounded limit ..)
  | admit d v dcid scid token id claims pto listening space initial unmatched notReset fresh owner
      reserved destination assessment replaySpace positivePto current original originalEq retryId retryEq b bEq =>
    subst bEq
    refine forall_append all ?_
    have base := binding_bounded limit s s.next d.path.localAddress d.path.remote [] false v id
      original scid [] retryId ((claims.map (fun c => tokenValidates c d)).getD false) pto
    exact (base.note pathsRoom _ _ _).keep
  | processed b receipt packets present active outstanding subset contents serverFailure first
      failedReset firstInitial firstEq remote remoteEq firstRoute routeEq =>
    subst routeEq
    have h := all b present
    refine forall_replace all ?_
    refine { h with
      peerIds := ?_, unchecked := ?_, routes := ?_, routeIds := ?_, authenticatedPaths := ?_ }
    · dsimp only; split
      · simp
      · exact h.peerIds
    · dsimp only; intro unchecked; split
      · simp
      · exact h.unchecked unchecked
    · dsimp only; split
      · simp
      · simpa using h.routes
    · dsimp only; intro phase; split
      · simp
      · obtain ⟨distinct, stored⟩ := h.routeIds phase
        refine ⟨by rw [peerId_map_validated]; exact distinct, ?_⟩
        intro r mem
        obtain ⟨old, oldMem, same⟩ := peerId_of_mem_map_validated _ mem
        obtain ⟨i, iMem, iSame⟩ := stored old oldMem
        exact ⟨i, iMem, iSame.trans same⟩
    · dsimp only; split
      · exact h.authenticatedPaths
      · exact recent_length _ _
  | retryClient b d p route notReset first canRetry valid after afterEq =>
    subst afterEq
    have h := all b route.1
    refine forall_replace all ?_
    exact { h with
      peerIds := by simp, unchecked := by simp, routes := by simp, routeIds := by simp }
  | negotiateClient b d unused dcid scid versions v destination localId route notReset first valid
      selected source localFresh retryFree owner length after afterEq =>
    subst afterEq
    refine forall_replace all ?_
    exact {
      localIds := limit, peerIds := by simp, unchecked := by simp,
      routes := by simp, routeIds := by simp, usedKeys := by simp, usedPeerPaths := by simp,
      resetAddresses := by simp, authenticatedPaths := by simp, retirePending := by simp,
      ledger := by simp, ledgerKeys := by simp }
  | parameters b ids info limit pto present active ready unchecked reported current idsValid
      infoValid limitValid =>
    have h := all b present
    have one := h.unchecked unchecked
    refine forall_replace all ?_
    refine { h with
      peerIds := ?_, unchecked := ?_, routeIds := ?_ }
    · dsimp only
      simp only [List.length_append, List.length_map]
      split
      · cases ids.preferredAddress <;> simp <;> omega
      · simp; omega
    · dsimp only; simp
    · dsimp only; intro phase
      obtain ⟨distinct, stored⟩ := h.routeIds phase
      refine ⟨distinct, ?_⟩
      intro r mem
      obtain ⟨i, iMem, same⟩ := stored r mem
      refine ⟨_, List.mem_append_left _ (List.mem_map.mpr ⟨i, iMem, rfl⟩), ?_⟩
      split <;> exact same
  | issueId b rpt id present active checked nonzero source owner length notReserved notAlias fresh
      rptOrder priorRetired limit storage idState idEq after afterEq =>
    subst afterEq idEq
    have h := all b present
    refine forall_replace all ?_
    exact { h with
      localIds := by
        show (b.localIds ++ [_]).length ≤ s.config.localIdLimit
        simp only [List.length_append, List.length_cons, List.length_nil]; omega }
  | preferred b id present server beforeSending nonzero first storage source owner length
      notReserved notAlias fresh =>
    have h := all b present
    refine forall_replace all ?_
    exact { h with
      localIds := by
        show (b.localIds ++ [_]).length ≤ s.config.localIdLimit
        simp only [List.length_append, List.length_cons, List.length_nil]; omega }
  | retireId b seq packetDcid packet present active received dcid issued nonzero =>
    have h := all b present
    refine forall_replace all ?_
    exact { h with
      localIds := (List.length_filter_le _ _).trans h.localIds }
  | peerId b seq rpt id token present active checked received valid =>
    have h := all b present
    have within := valid .connectionIdLimitError
    simp only [PeerError, and_true, reduceCtorEq, and_false, false_or, not_or, not_lt] at within
    refine forall_replace all ?_
    refine { h with
      peerIds := within.1, unchecked := ?_, routes := ?_, routeIds := ?_,
      retirePending := within.2 }
    · dsimp only; intro unchecked; rw [checked] at unchecked; cases unchecked
    · dsimp only; split
      · exact h.routes
      · exact (List.length_filter_le _ _).trans h.routes
    · dsimp only; intro phase
      have open_ : (b.phase == Phase.closing) = false := by
        rcases phase with p | p <;> simp [p]
      simp only [open_, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨distinct, _⟩ := h.routeIds phase
      refine ⟨distinct.sublist (List.filter_sublist.map _), ?_⟩
      intro r mem
      have kept := (List.mem_filter.mp mem).2
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at kept
      obtain ⟨i, iMem, same, live⟩ := kept
      exact ⟨i, List.mem_filter.mpr ⟨iMem, by simp [live]⟩, same⟩
  | retainInconsistentPeerId b seq rpt id token old present active received existing nonzero
      frameValid inconsistent limit retirementLimit =>
    have h := all b present
    refine forall_replace all ?_
    refine { h with
      peerIds := limit, unchecked := ?_, routes := ?_, routeIds := ?_,
      retirePending := retirementLimit }
    · dsimp only; intro unchecked
      exact (List.length_filter_le _ _).trans
        ((PeerUpdate_length_existing b seq rpt _ _ existing.1 existing.2).trans
          (h.unchecked unchecked))
    · dsimp only; split
      · exact h.routes
      · exact (List.length_filter_le _ _).trans h.routes
    · dsimp only; intro phase
      have open_ : (b.phase == Phase.closing) = false := by
        rcases phase with p | p <;> simp [p]
      simp only [open_, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨distinct, _⟩ := h.routeIds phase
      refine ⟨distinct.sublist (List.filter_sublist.map _), ?_⟩
      intro r mem
      have kept := (List.mem_filter.mp mem).2
      simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at kept
      obtain ⟨i, iMem, same, live⟩ := kept
      exact ⟨i, List.mem_filter.mpr ⟨iMem, by simp [live]⟩, same⟩
  | retirePeerId b seq present active existsId unused limit =>
    have h := all b present
    refine forall_replace all ?_
    refine { h with
      peerIds := (List.length_filter_le _ _).trans h.peerIds,
      unchecked := fun unchecked => (List.length_filter_le _ _).trans (h.unchecked unchecked),
      routeIds := ?_, retirePending := limit }
    dsimp only; intro phase
    obtain ⟨distinct, stored⟩ := h.routeIds phase
    refine ⟨distinct, ?_⟩
    intro r mem
    obtain ⟨i, iMem, same⟩ := stored r mem
    refine ⟨i, List.mem_filter.mpr ⟨iMem, ?_⟩, same⟩
    have := unused r mem i iMem
    simp only [decide_eq_true_eq]
    by_contra low
    exact this (by omega) same.symm
  | retirementAck b seq present acknowledged =>
    have h := all b present
    refine forall_replace all ?_
    exact { h with
      retirePending := (List.length_filter_le _ _).trans h.retirePending }
  | path b path seq validated id present active closingPath checked clientAddress peerId singlePath
      previousUse validation =>
    have h := all b present
    refine forall_replace all ?_
    have ids : b.phase = .active ∨ b.phase = .pending →
        ((b.routes.filter (fun r : Route => r.path != path) ++ [(⟨path, id.id, validated⟩ : Route)]).map
            Route.peerId).Nodup ∧
          ∀ r ∈ b.routes.filter (fun r : Route => r.path != path) ++ [(⟨path, id.id, validated⟩ : Route)],
            ∃ i ∈ b.peerIds, i.id = r.peerId := by
      intro phase
      obtain ⟨distinct, stored⟩ := h.routeIds phase
      constructor
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.Nodup.append (distinct.sublist (List.filter_sublist.map _))
          (List.nodup_singleton _) ?_
        intro key inOld inNew
        obtain ⟨r, rMem, rfl⟩ := List.mem_map.mp inOld
        obtain ⟨rOld, moved⟩ := List.mem_filter.mp rMem
        have same := singlePath r rOld (List.mem_singleton.mp inNew)
        simp [same] at moved
      · intro r mem
        rcases List.mem_append.mp mem with old | new
        · exact stored r (List.mem_filter.mp old).1
        · rw [List.mem_singleton.mp new]; exact ⟨id, peerId.1, rfl⟩
    refine { h with routes := ?_, routeIds := ids }
    dsimp only
    rcases active with open_ | closing
    · obtain ⟨distinct, stored⟩ := ids (Or.inl open_)
      exact (routes_le_peerIds distinct stored).trans h.peerIds
    · obtain ⟨route, routeMem, same⟩ := closingPath closing
      have := length_filter_succ_le (l := b.routes) (p := fun r : Route => r.path != path)
        ⟨route, routeMem, by simp [same]⟩
      have := h.routes
      simp only [List.length_append, List.length_cons, List.length_nil]
      omega
  | validatedPath b path present active existsPath validated =>
    have h := all b present
    refine forall_replace all ?_
    refine { h with routes := by simpa using h.routes, routeIds := ?_ }
    dsimp only; intro phase
    obtain ⟨distinct, stored⟩ := h.routeIds phase
    refine ⟨by rw [peerId_map_validated]; exact distinct, ?_⟩
    intro r mem
    obtain ⟨old, oldMem, same⟩ := peerId_of_mem_map_validated _ mem
    obtain ⟨i, iMem, iSame⟩ := stored old oldMem
    exact ⟨i, iMem, iSame.trans same⟩
  | recentAddresses b addresses present distinct recent =>
    have h := all b present
    refine forall_replace all ?_
    refine { h with resetAddresses := ?_ }
    have := length_le_of_nodup_subset (m := b.usedPeerPaths.map (fun used => used.2.remote))
      distinct (by
        intro address mem
        obtain ⟨used, usedMem, same⟩ := recent address mem
        exact List.mem_map.mpr ⟨used, usedMem, same⟩)
    have := h.usedPeerPaths
    simp only [List.length_map] at *
    omega
  | network pending rest b send held owner present phase allowed rate handoff =>
    have h := all b present
    refine forall_replace all ?_
    have stored : ∃ i ∈ b.peerIds, i.id = pending.datagram.header.dcid := by
      obtain ⟨_, _, nonempty, _, _, each, _⟩ := allowed
      obtain ⟨p, rest, shape⟩ := List.exists_cons_of_ne_nil nonempty
      obtain ⟨_, same, _, _, _, ⟨peer, peerMem, peerSame, _⟩, _⟩ := each p (by simp [shape])
      exact ⟨peer, peerMem, peerSame.trans same⟩
    have short := (usedAfter_length b pending.datagram h.usedKeys stored).trans h.peerIds
    exact { h.note pathsRoom pending.datagram.path.remote 0 pending.datagram.bytes.length with
      usedKeys := usedAfter_keys b pending.datagram h.usedKeys
      usedPeerPaths := short
      resetAddresses := by simpa using short }
  | rebind b path id oldPath localId present active server peerId oldRoute sameLocal oldPacket
      newPacket =>
    have h := all b present
    refine forall_replace all ?_
    obtain ⟨distinct, stored⟩ := h.routeIds (Or.inl active)
    have ids : ((b.routes.filter (fun route : Route => route.path != oldPath && route.path != path) ++
          [(⟨path, id.id, false⟩ : Route)]).map Route.peerId).Nodup ∧
        ∀ r ∈ b.routes.filter (fun route : Route => route.path != oldPath && route.path != path) ++
            [(⟨path, id.id, false⟩ : Route)], ∃ i ∈ b.peerIds, i.id = r.peerId := by
      constructor
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.Nodup.append (distinct.sublist (List.filter_sublist.map _))
          (List.nodup_singleton _) ?_
        intro key inOld inNew
        obtain ⟨r, rMem, rfl⟩ := List.mem_map.mp inOld
        obtain ⟨rOld, moved⟩ := List.mem_filter.mp rMem
        obtain ⟨route, routeMem, routePath, routeId⟩ := oldRoute
        have same : r = route := List.inj_on_of_nodup_map distinct rOld routeMem
          ((List.mem_singleton.mp inNew).trans routeId.symm)
        simp [same, routePath] at moved
      · intro r mem
        rcases List.mem_append.mp mem with old | new
        · exact stored r (List.mem_filter.mp old).1
        · rw [List.mem_singleton.mp new]; exact ⟨id, peerId.1, rfl⟩
    exact { h with
      routes := (routes_le_peerIds ids.1 ids.2).trans h.peerIds
      routeIds := fun _ => ids }
  | abandon b d unused dcid scid versions route notReset first valid unsupported after afterEq =>
    subst afterEq
    refine forall_replace all ?_
    exact (all b route.1).keep
  | receive b d packets route notReset active settled packetsExact nonempty receipt receiptEq =>
    refine forall_replace all ?_
    exact (all b route.1).keep
  | bufferedPull b index d deadline packets present =>
    refine forall_replace all ?_
    exact ((all b present).note pathsRoom _ _ _).keep
  | socketClosed => exact fun _ impossible => nomatch impossible
  | reset d hit => exact resetAll_bindings all
  | failedReset b receipt present outstanding hit => exact resetAll_bindings all
  | idleExpired b present active expired => exact fun x mem => all x (List.mem_of_mem_filter mem)
  | tick now => exact fun x mem => all x (List.mem_of_mem_filter mem)
  | _ =>
    first
      | exact all
      | (refine forall_replace all ?_; exact (all _ ‹_›).keep)

/-! ## Socket storage -/

section Socket

variable {crypto : Crypto} {port : ConnectionPort} {s after : State} {action : Action}
  {output : Output}

/-- No transition changes a storage limit. -/
theorem operation_config (op : Operation crypto port s action output after) :
    after.config.capacity = s.config.capacity ∧
    after.config.tokenCapacity = s.config.tokenCapacity ∧
    after.config.replayCapacity = s.config.replayCapacity ∧
    after.config.resetBudget = s.config.resetBudget ∧
    after.config.localIdLimit = s.config.localIdLimit ∧
    after.config.pathMemory = s.config.pathMemory := by
  cases op <;> (try subst_vars) <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem operation_admission (op : Operation crypto port s action output after)
    (h : s.connections.length + s.retries.length + s.refusals.length + s.resets.length +
      s.negotiations.length + s.early.length ≤ s.config.capacity) :
    after.connections.length + after.retries.length + after.refusals.length +
      after.resets.length + after.negotiations.length + after.early.length ≤
        s.config.capacity := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | (simp only [queue, replace, closing, closingWith, resetAll, room, List.length_map,
        List.length_append, List.length_cons, List.length_nil, List.length_set] at *
       omega)
    | (simp only [queue, replace, room, List.length_map,
        List.length_append, List.length_cons, List.length_nil] at *
       grind [List.length_filter_le, List.length_eraseIdx_le])

theorem operation_network (op : Operation crypto port s action output after)
    (h : s.network.length ≤ 1) : after.network.length ≤ 1 := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | exact (List.length_filter_le _ _).trans h
    | simp_all [queue, replace]

theorem operation_resetOutput (op : Operation crypto port s action output after)
    (h : s.resetOutput.length ≤ 1) : after.resetOutput.length ≤ 1 := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | simp_all

theorem operation_cache (op : Operation crypto port s action output after)
    (h : s.cache.length ≤ s.config.tokenCapacity) :
    after.cache.length ≤ s.config.tokenCapacity := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | exact (List.length_filter_le _ _).trans h
    | exact recent_length _ _
    | (split <;> first | exact Nat.zero_le _ | exact (List.length_filter_le _ _).trans h)

theorem operation_clientUsedTokens (op : Operation crypto port s action output after)
    (h : s.clientUsedTokens.length ≤ s.config.tokenCapacity) :
    after.clientUsedTokens.length ≤ s.config.tokenCapacity := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | exact rememberTokens_length _ _

theorem operation_usedTokens (op : Operation crypto port s action output after)
    (h : s.usedTokens.length ≤ s.config.replayCapacity) :
    after.usedTokens.length ≤ s.config.replayCapacity := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | exact (List.length_filter_le _ _).trans h
    | (dsimp only; split <;> simp_all)

theorem operation_resetRemaining (op : Operation crypto port s action output after)
    (h : s.resetRemaining ≤ s.config.resetBudget) :
    after.resetRemaining ≤ s.config.resetBudget := by
  cases op <;> (try subst_vars) <;>
    first
    | exact h
    | (dsimp only; split <;> omega)

end Socket

theorem operation_bounded {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {output : Output} (op : Operation crypto port s action output after)
    (h : StateBounded s) : StateBounded after := by
  obtain ⟨capacity, tokens, replay, reset, localIds, paths⟩ := operation_config op
  exact {
    admission := capacity ▸ operation_admission op h.admission
    network := operation_network op h.network
    resetOutput := operation_resetOutput op h.resetOutput
    cache := tokens ▸ operation_cache op h.cache
    clientUsedTokens := tokens ▸ operation_clientUsedTokens op h.clientUsedTokens
    usedTokens := replay ▸ operation_usedTokens op h.usedTokens
    resetRemaining := reset ▸ operation_resetRemaining op h.resetRemaining
    localIdLimit := localIds ▸ h.localIdLimit
    bindings := operation_bindings op h.localIdLimit h.pathMemory h.bindings
    pathMemory := paths ▸ h.pathMemory }

theorem account_bounded {s : State} {d : Datagram} (h : StateBounded s) :
    StateBounded (account s d) where
  admission := by simpa [account] using h.admission
  network := h.network
  resetOutput := h.resetOutput
  cache := h.cache
  clientUsedTokens := h.clientUsedTokens
  usedTokens := h.usedTokens
  resetRemaining := h.resetRemaining
  localIdLimit := h.localIdLimit
  bindings := account_bindings h.pathMemory h.bindings
  pathMemory := h.pathMemory

theorem beforeInput_bounded {port : ConnectionPort} {s : State} {action : Action}
    (h : Bounded s) : Bounded (beforeInput port s action) := by
  cases action <;> try exact h
  simp only [beforeInput]
  split
  · exact account_bounded h
  · exact h

theorem step_bounded {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {action : Action} {output : Output} (step : Step crypto port s action output after)
    (h : Bounded s) : Bounded after := by
  cases step with
  | perform _ _ op => exact operation_bounded op (beforeInput_bounded h)
  | ignore _ => exact beforeInput_bounded h

theorem initial_bounded (instanceId : Nat) (config : Config) (selection : Selection)
    (issued usedTokens : List (Bytes × Nat)) (clientUsedTokens : List Bytes)
    (clientTokensFull : Bool)
    (now next resetRemaining : Nat) (valid : ConfigValid config)
    (history : usedTokens.length ≤ config.replayCapacity) :
    Bounded (initialState instanceId config selection issued usedTokens clientUsedTokens clientTokensFull
      now next resetRemaining) := by
  refine {
      admission := by simp [initialState]
      network := by simp [initialState]
      resetOutput := by simp [initialState]
      cache := by simp [initialState]
      clientUsedTokens := rememberTokens_length _ _
      usedTokens := history
      resetRemaining := Nat.min_le_right _ _
      localIdLimit := ?_
      bindings := by simp [initialState]
      pathMemory := ?_ }
  · have := valid.2.2.2.2.2.2.1
    change 1 ≤ config.localIdLimit
    omega
  · have := valid.2.2.2.2.2.2.2
    change 1 ≤ config.pathMemory
    omega

/-- Every reachable state satisfies the proved collection-count limits.
The handoff queues, issued-ID history and byte sizes are separate
remaining memory obligations; this is not the full spec-done check. -/
theorem reachable_bounded {crypto : Crypto} {port : ConnectionPort} {s : State}
    (reachable : Reachable crypto port s) : Bounded s := by
  induction reachable with
  | start instanceId config selection issued usedTokens clientUsedTokens full now next budget valid history =>
    exact initial_bounded instanceId config selection issued usedTokens clientUsedTokens full now next
      budget valid history
  | step _ step ih => exact step_bounded step ih

#print axioms reachable_bounded
#print axioms note_keeps_route

/-- Saturating the optional token cache is permanent, including after a
Retry or socket closure. `initialState` takes this bit from persistent state. -/
theorem operation_clientTokensFull {crypto : Crypto} {port : ConnectionPort}
    {s after : State} {action : Action} {output : Output}
    (op : Operation crypto port s action output after) (full : s.clientTokensFull = true) :
    after.clientTokensFull = true := by
  cases op <;> (try subst_vars) <;> first | exact full | simp_all

/-- While optional token caching remains open, no used token is forgotten. -/
theorem operation_tokenHistory {crypto : Crypto} {port : ConnectionPort}
    {s after : State} {action : Action} {output : Output} {token : Bytes}
    (op : Operation crypto port s action output after)
    (used : token ∈ s.clientUsedTokens) (open_ : after.clientTokensFull = false) :
    token ∈ after.clientUsedTokens := by
  cases op <;> (try subst_vars) <;>
    first
    | exact used
    | (simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not] at open_
       simp only [rememberTokens, ite_eq_left (Nat.le_of_not_gt open_.2)]
       exact List.mem_append_left _ used)

/-- A full client-token history cannot cause a mandatory NEW_TOKEN callback
to be silently ignored: its frame is explicitly discarded (RFC 9000 8.1.3). -/
theorem saturated_token_callback {crypto : Crypto} {port : ConnectionPort} {s : State}
    {b : Binding} {token : Bytes} (present : b ∈ s.connections)
    (client : b.client = true) (received : ∃ p, (p, Frame.newToken token) ∈ b.pendingFrames)
    (full : s.clientTokensFull = true) :
    ∃ after, Operation crypto port s (.receiveToken b.conn token) .consumed after :=
  ⟨_, .discardUsedToken s b token present client received (Or.inr full)⟩

theorem beforeInput_tokenHistory {port : ConnectionPort} {s : State} (action : Action) :
    (beforeInput port s action).clientTokensFull = s.clientTokensFull ∧
    (beforeInput port s action).clientUsedTokens = s.clientUsedTokens := by
  cases action <;> try exact ⟨rfl, rfl⟩
  simp only [beforeInput]
  split <;> exact ⟨rfl, rfl⟩

theorem step_clientTokensFull {crypto : Crypto} {port : ConnectionPort}
    {s after : State} {action : Action} {output : Output}
    (edge : Step crypto port s action output after) (full : s.clientTokensFull = true) :
    after.clientTokensFull = true := by
  cases edge with
  | perform _ _ op =>
    exact operation_clientTokensFull op ((beforeInput_tokenHistory action).1.trans full)
  | ignore _ => exact (beforeInput_tokenHistory action).1.trans full

theorem step_tokenHistory {crypto : Crypto} {port : ConnectionPort}
    {s after : State} {action : Action} {output : Output} {token : Bytes}
    (edge : Step crypto port s action output after)
    (used : token ∈ s.clientUsedTokens) (open_ : after.clientTokensFull = false) :
    token ∈ after.clientUsedTokens := by
  cases edge with
  | perform _ _ op =>
    exact operation_tokenHistory op ((beforeInput_tokenHistory action).2.symm ▸ used) open_
  | ignore _ => exact (beforeInput_tokenHistory action).2.symm ▸ used

/-- Every successful use of a cached token checks both the permanent
saturation flag and the remembered used-token set. -/
theorem cached_token_fresh {crypto : Crypto} {port : ConnectionPort} {s after : State}
    {localAddress peer : Peer} {server : Bytes} {v : Version} {cached : CachedToken} {pto : Nat}
    (edge : Step crypto port s (.open localAddress peer server v (some cached) pto)
      .consumed after) :
    cached.value ∉ s.clientUsedTokens ∧ s.clientTokensFull = false := by
  cases edge with
  | perform _ _ op =>
    cases op
    constructor
    · exact (by assumption : ∀ entry, some cached = some entry →
        entry.value ∉ s.clientUsedTokens) cached rfl
    · simp_all [beforeInput]

#print axioms operation_clientTokensFull
#print axioms operation_tokenHistory
#print axioms saturated_token_callback
#print axioms step_clientTokensFull
#print axioms step_tokenHistory
#print axioms cached_token_fresh

end QuicEndpointSpec
