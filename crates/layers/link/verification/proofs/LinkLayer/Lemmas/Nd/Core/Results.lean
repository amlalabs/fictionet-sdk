import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring

/-! # Results of the Neighbor Discovery core specs that `NdRecvDeps` names

The result structures of `own_place_spec`, `found_duplicate_spec`,
`refresh_deadlines_spec` and `set_dest_pure`. They sit below both those specs
and `LinkLayerNdRecv.NdRecvDeps`, which states the same results. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

abbrev LinkStateFields :=
  Medium × Usize × U32 × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array U32 4#usize × Usize × Usize × lm.Neighbours × Usize × NeighbourHint ×
    U64 × U64 × lm.NdState × Std.Array Owed 8#usize ×
    Usize × Usize × lm.Notices × Usize × Usize × Usize × U64 × U64 × U64 × When × When × When

/-- What `own_place_spec` gives about `idx`. -/
structure OwnPlaceSpecPost (n : lm.NdState) (addr : U128) (idx : Aeneas.Std.Usize) : Prop where
  run : nd.Nd.own_place lm.mem n addr = ok idx
  le : idx.val ≤ n.own_len.val
  before : (∀ j < idx.val, (n.own.val[j]?).map nd.Own.address ≠ some addr)
  found : (idx.val < n.own_len.val → ∃ o, n.own.val[idx.val]? = some o ∧ o.address = addr)

/-- What `found_duplicate_spec` gives about `s'`. -/
structure FoundDuplicateSpecPost (s : lm.State) (at' : Usize) (o : nd.Own) (s' : lm.State) : Prop where
  run : discovery.Link.found_duplicate lm.mem s at' = ok s'
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, generation := s'.nd.generation }
      owed_up := s'.owed_up, owed_up_len := s'.owed_up_len, due := s'.due }
  bound : dueBound s'
  own_set : s'.nd.own.val = s.nd.own.val.set at'.val { o with state := .Duplicate, deadline := core.num.U64.MAX }
  len_le : s'.owed_up_len.val ≤ s'.owed_up.val.length
  ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
        ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp)
        [readOwedUp (OwedUp.Address (.Duplicate o.address false))]
  places : tablePlaces s' = tablePlaces s

/-- What `refresh_deadlines_spec` gives about `s'`. -/
structure RefreshDeadlinesSpecPost (s : lm.State) (s' : lm.State) : Prop where
  run : discovery.Link.refresh_deadlines lm.mem s = ok s'
  frame : s' = { s with nd := { s.nd with own := s'.nd.own, cache := s'.nd.cache } }
  cache_size : s'.nd.cache.val.length = s.nd.cache.val.length
  own_deadlines : (∀ j < 4, ∀ o, s.nd.own.val[j]? = some o →
      ∃ o', s'.nd.own.val[j]? = some o' ∧
        o' = { o with deadline := o'.deadline } ∧
        (j < s.nd.own_len.val ∧ o.state = .Tentative →
          o'.deadline.val = dadDeadlineVal o s.nd.retrans_ms) ∧
        (¬ (j < s.nd.own_len.val ∧ o.state = .Tentative) → o' = o))
  cache_deadlines : (∀ j < s.nd.cache.val.length, ∀ n, s.nd.cache.val[j]? = some n →
      ∃ n', s'.nd.cache.val[j]? = some n' ∧
        n' = { n with deadline := n'.deadline } ∧
        (n.address ≠ 0#u128 ∧ n.failed = false → n'.deadline.val = cacheDeadline s.nd n) ∧
        (n.address = 0#u128 ∨ n.failed = true → n' = n))

/-- What `set_dest_pure` gives about `n'`, `at2`. -/
structure SetDestPurePost (n : lm.NdState) (dst : U128) (hop : U128) (n' : lm.NdState) (at2 : Usize) : Prop where
  run : nd.Nd.set_dest lm.mem n dst hop = ok n'
  at_lt : at2.val < 8
  frame : n' = { n with dests := n'.dests, dest_next := n'.dest_next }
  next_lt : n'.dest_next.val < 8
  dests_set : n'.dests.val = n.dests.val.set at2.val { destination := dst, hop := hop }
  others_ne : (∀ j < 8, j ≠ at2.val → ∀ d, n.dests.val[j]? = some d → d.destination ≠ dst)
  case : ((∃ d, n.dests.val[at2.val]? = some d ∧ (d.destination = dst ∨ d.destination = 0#u128)) ∨
      (∃ d, n.dests.val[at2.val]? = some d ∧ d.destination ≠ 0#u128 ∧ d.destination ≠ dst))

/-- What `install_spec` knows of the own address `o` it writes for
`address`. -/
structure InstalledOwn (transmits now : Nat) (address : U128) (anycast : Bool) (o : nd.Own) : Prop where
  address_eq : o.address = address
  anycast_eq : o.anycast = anycast
  tentative_or_assigned : o.state = .Tentative ∨ o.state = .Assigned
  tentative_iff : o.state = .Tentative ↔ _root_.Link.Nd.Host.NeedsDad transmits anycast = true
  assigned_iff : o.state = .Assigned ↔ _root_.Link.Nd.Host.NeedsDad transmits anycast = false
  fresh : o.state = .Tentative → o.dad = ⟨0#u32⟩ ∧ o.deadline.val = activeAt now ∧
    o.refused = .Never

/-- A refused fresh observation leaves its input state intact. The receive
uses this witness to avoid proposing an entry in the first place. -/
structure Apply6Refusal (c : _root_.Link.Calls.Config) (s : lm.State)
    (q : _root_.Link.Calls.State) (address : U128) (after : Option nd.Entry) (m : Bool)
    (s' : lm.State) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  fresh : ∀ nb ∈ s.nd.cache.val, nb.address ≠ address
  canDecline : q.nd.CanDecline c (ip6Of address) (after.map readEntry)
  nativeEq : s' = s
  eventsEq : es = []
  modelEq : q' = { q with nd := { q.nd with missedDeadline := m } }

theorem Apply6Refusal.no_proposal {c : _root_.Link.Calls.Config} {s s' : lm.State}
    {q q' : _root_.Link.Calls.State} {address : U128} {m : Bool}
    {es : List _root_.Link.Calls.Ev}
    (refusal : Apply6Refusal c s q address none m s' es q') : False := by
  obtain ⟨_, notEmpty, _⟩ := refusal.canDecline.2.2.1
  cases notEmpty

/-- The reading observes the test of a tentative address in the native array. -/
theorem own_test_some {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (at' : Nat) (hat : at' < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at']? = some o) (hst : o.state = .Tentative) :
    q.nd.test (ip6Of o.address) = some ⟨o.dad.sent.val, 0⟩ := by
  unfold _root_.Link.Calls.NdState.test
  rw [inv.own_eq]
  have hmem : o ∈ s.nd.own.val.take s.nd.own_len.val := by
    have h1 : (s.nd.own.val.take s.nd.own_len.val)[at']? = some o := by
      rw [List.getElem?_take_of_lt hat]; exact ho
    exact List.mem_of_getElem? h1
  have hnodup := inv.own_nodup
  let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
    match x.state with
    | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
    | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
    | .Duplicate => none
  suffices h : ∀ l : List nd.Own, (l.map nd.Own.address).Nodup → o ∈ l →
      ((l.filterMap f).findSome? fun (x : _root_.Link.Nd.Host.OwnAddress) =>
          if x.address = ip6Of o.address then
            match x.status with | .tentative d => some d | .assigned _ => none
          else none) = some ⟨o.dad.sent.val, 0⟩ by
    exact h _ hnodup hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    intro hnd hm
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hm with rfl | htail
    · simp [f, hst]
    · have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem htail)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      cases hx : x.state <;> simp [f, hx, hne_ip, ih hnd.2 htail]

end LinkLayerNdCore
