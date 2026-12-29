import LinkLayer.Inv.State.FrameTactic
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.KeptPlaces
import LinkLayer.Lemmas.Nd.HostRfc
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.OweUp
import LinkLayer.Effect.Discovery.Apply6

/-! # Neighbor Discovery core proofs for a host's link

This file: `schedule_spec`, `owe_up_any_spec`, `owedArps_append`, `owedNds_append`, `ndNaRel_non_allNodes_src`, `perm_replace_mid`, `retarget_na_step`, `resolve_owed_na_loop_spec`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Part 2: Owed and owed-up queue helpers -/

theorem schedule_spec (s : lm.State) (at' : U64) :
    fictionet_layer_link.Link.schedule lm.mem s at' =
      ok { s with due := if at' < s.due then at' else s.due } := by
  unfold fictionet_layer_link.Link.schedule
  split <;> rfl

theorem note_ns_evicted_spec (s : lm.State) (row : nd.Neighbour6) :
    discovery.Link.note_ns_evicted lm.mem s row =
      ok { s with nd := { s.nd with ns_unheld := noted s.nd.ns_unheld row } } := by
  unfold discovery.Link.note_ns_evicted
  rw [unheld_note_eq, Std.bind_ok]

/-- `discovery.Link.forget6` notes when the neighbor of place `at'` was asked, and empties the place. -/
theorem forget6_spec (s : lm.State) (at' : Usize) {row : nd.Neighbour6} (read : s.nd.cache.val[at'.val]? = some row) :
    ∃ cache : lm.Neighbours6, cache.val = s.nd.cache.val.set at'.val nd.NO_NEIGHBOUR6 ∧
      discovery.Link.forget6 lm.mem s at' =
        ok { s with nd := { s.nd with ns_unheld := noted s.nd.ns_unheld row, cache } } := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨_, index, found⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice at' (by simpa [Slice.length, cache_slice_val] using inside))
  obtain ⟨rows, update, written⟩ := LinkStationSend.ok_of_spec
    (Slice.update_spec s.nd.cache.to_slice at' nd.NO_NEIGHBOUR6 (by simpa [Slice.length, cache_slice_val] using inside))
  have set : rows.val = s.nd.cache.val.set at'.val nd.NO_NEIGHBOUR6 := by rw [written, slice_set_val, cache_slice_val]
  refine ⟨s.nd.cache.back rows, by rw [Neighbours6.back_val _ _ (by simp [set]), set], ?_⟩
  obtain rfl : row = _ := value.symm.trans (by simpa [cache_slice_val] using found.symm)
  unfold discovery.Link.forget6
  rw [mem_cache_ref, Std.bind_ok, index, Std.bind_ok, note_ns_evicted_spec, Std.bind_ok, mem_cache_mut,
    Std.bind_ok, uncurry_apply_pair, update, Std.bind_ok]

/-- A row of the cache says whether its lookup failed. -/
theorem row_failed (s : lm.State) {at' : Usize} {row : nd.Neighbour6} (read : s.nd.cache.val[at'.val]? = some row) :
    LinkEffect.RowFailed lm.mem s at' row.failed := by
  obtain ⟨inside, value⟩ := List.getElem?_eq_some_iff.mp read
  obtain ⟨_, index, found⟩ := LinkStationSend.ok_of_spec
    (Slice.index_usize_spec s.nd.cache.to_slice at' (by simpa [Slice.length, cache_slice_val] using inside))
  obtain rfl : row = _ := value.symm.trans (by simpa [cache_slice_val] using found.symm)
  exact ⟨_, _, mem_cache_ref _, index, rfl⟩

/-- `apply6` with no entry to write and nothing to tell forgets the live row it finds. -/
theorem apply6_forgets (s : lm.State) (now : U64) {address : U128} {place : Usize} {actions : nd.Actions}
    {row : nd.Neighbour6} (found : nd.Nd.place lm.mem s.nd address = ok place)
    (read : s.nd.cache.val[place.val]? = some row) (live : row.failed = false)
    (keeps : actions.routers = .Keep) (quiet : actions.queued ≠ .Unreachable) :
    discovery.Link.apply6 lm.mem s now address none actions .No = discovery.Link.forget6 lm.mem s place := by
  have inside : place < s.nd.cache.to_slice.len := by simpa using (List.getElem?_eq_some_iff.mp read).1
  obtain ⟨_, _, slice, index, failed⟩ := row_failed s read
  change lm.neighbours6Ref.as_ref s.nd.cache = _ at slice
  unfold discovery.Link.apply6
  cases queued : actions.queued <;>
    simp only [keeps, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, found, cache_len_eq, inside, slice, index,
      failed.trans live]
  exact absurd queued quiet

/-- The timer of a failed row forgets the row. -/
theorem neighbour_timer_forgets (s : lm.State) (now : U64) {row : nd.Neighbour6} {place : Usize}
    (found : nd.Nd.place lm.mem s.nd row.address = ok place) (inside : place.val < s.nd.cache.val.length) (failed : row.failed = true) :
    discovery.Link.neighbour_timer lm.mem s now row = discovery.Link.forget6 lm.mem s place := by
  have inside : place < s.nd.cache.to_slice.len := by scalar_tac
  unfold discovery.Link.neighbour_timer
  simp only [failed, ↓reduceIte, found, Std.bind_ok, cache_len_eq, inside]

export LinkLayerState (owe_up_spec)

/-- What `owe_up_any_spec` gives about `b`, `s'`. -/
structure OweUpAnySpecPost (s : lm.State) (item : OwedUp) (b : Bool) (s' : lm.State) : Prop where
  run : fictionet_layer_link.Link.owe_up lm.mem s item = ok (b, s')
  start_eq : s'.owed_up_start = s.owed_up_start
  len_le : s'.owed_up_len.val ≤ s'.owed_up.val.length
  owed_up_len_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  frame : s' = { s with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len }
  ring : (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length).map readOwedUp =
      _root_.Link.Calls.pushOwedUp (some s.upward_notices.val)
        ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp)
        [readOwedUp item]
  places : tablePlaces s' = tablePlaces s

theorem owe_up_any_spec (s : lm.State) (item : OwedUp)
    (hs : s.owed_up_start.val < s.owed_up.val.length) (hlen : s.owed_up_len.val ≤ s.owed_up.val.length)
    (hcap : s.upward_notices.val ≤ s.owed_up.val.length) :
    ∃ b s', OweUpAnySpecPost s item b s' := by
  by_cases hlt : s.owed_up_len.val < s.upward_notices.val
  · obtain ⟨s', owe_up_post⟩ := owe_up_spec s item hs hcap hlt
    have howe := owe_up_post.run
    have hst := owe_up_post.start_eq
    have hlen' := owe_up_post.len_eq
    have heq := owe_up_post.frame
    have hring := owe_up_post.ring
    have places := owe_up_places howe
    have rows := (tablePlaces_eq.mp places).2.2
    refine ⟨true, s', { run := howe,
                        start_eq := hst,
                        len_le := by omega,
                        owed_up_len_le := by omega,
                        frame := heq,
                        ring := ?_,
                        places }⟩
    rw [hring, List.map_append, List.map_singleton]
    have hrl : ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp).length =
        s.owed_up_len.val := by simp [ringElems]
    simp [_root_.Link.Calls.pushOwedUp, hrl, Nat.not_le.mpr hlt]
  · have hnot : ¬ (s.owed_up_len < s.upward_notices) := fun h => hlt (by scalar_tac)
    refine ⟨false, s, { run := ?_,
                        start_eq := rfl,
                        len_le := hlen,
                        owed_up_len_le := le_refl _,
                        frame := rfl,
                        ring := ?_,
                        places := rfl }⟩
    · exact (LinkEffect.owe_up_effect lm.mem _ _ _ _).mpr (.full (Nat.le_of_not_lt hnot))
    · have hrl :
          ((ringElems s.owed_up.val s.owed_up_start.val s.owed_up_len.val s.owed_up.val.length).map readOwedUp).length =
            s.owed_up_len.val := by simp [ringElems]
      simp [_root_.Link.Calls.pushOwedUp, hrl, Nat.le_of_not_gt hlt]

theorem owedArps_append (l1 l2 : List Owed) : owedArps (l1 ++ l2) = owedArps l1 ++ owedArps l2 :=
  List.filterMap_append

theorem owedNds_append (l1 l2 : List Owed) : owedNds (l1 ++ l2) = owedNds l1 ++ owedNds l2 :=
  List.filterMap_append

/-- A `NdOut` whose destination is not `ALL_NODES` has `sol.ip.src = ip6Of out.destination` and
`isUnspecified sol.ip.src = false`. -/
theorem ndNaRel_non_allNodes_src {clock : Nat} {own : List _root_.Link.Nd.Host.OwnAddress}
    {cache : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (hrel : NdNaRelFields clock own cache mac out sol) (hne : out.destination ≠ nd.ALL_NODES) :
    _root_.Link.Nd.isUnspecified sol.ip.src = false ∧
    ip6Of out.destination = sol.ip.src := by
  have hdst := hrel.destination_eq
  dsimp only [ndNaReplyOf, _root_.Link.Nd.Host.naReply] at hdst
  by_cases hunspec : sol.ip.src = _root_.Link.Nd.unspecified
  · simp only [hunspec, ↓reduceIte] at hdst
    exact absurd (ip6Of_inj (hdst.trans ip6Of_allNodes.symm)) hne
  · simp only [hunspec, ↓reduceIte] at hdst
    have hnu : _root_.Link.Nd.isUnspecified sol.ip.src = false := by
      rw [← hdst, LinkLayerState.isUnspecified_ip6Of]
      simp only [decide_eq_false_iff_not]
      intro e; exact hunspec (by rw [← hdst, e, LinkLayerState.ip6Of_zero])
    exact ⟨hnu, hdst⟩

theorem isMulticast_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isMulticast (ip6Of x) = true ↔ x.val / 2 ^ 120 = 0xff := by
  rw [LinkLayerState.isMulticast_ip6Of, decide_eq_true_eq]

theorem isMulticast_ip6Of_false (x : U128) (h : x.val / 2 ^ 120 ≠ 0xff) :
    _root_.Link.Nd.isMulticast (ip6Of x) = false := by
  rw [LinkLayerState.isMulticast_ip6Of, decide_eq_false_iff_not]; exact h

theorem isUnspecified_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isUnspecified (ip6Of x) = true ↔ x = 0#u128 := by
  rw [LinkLayerState.isUnspecified_ip6Of, decide_eq_true_eq]

theorem isLoopback_ip6Of_iff (x : U128) :
    _root_.Link.Nd.isLoopback (ip6Of x) = true ↔ x = 1#u128 := by
  rw [LinkLayerState.isLoopback_ip6Of, decide_eq_true_eq]

theorem list_forall2_append {α β : Type} {R : α → β → Prop} {l1 l2 : List α} {y1 y2 : List β}
    (h1 : List.Forall₂ R l1 y1) (h2 : List.Forall₂ R l2 y2) :
    List.Forall₂ R (l1 ++ l2) (y1 ++ y2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

theorem list_forall2_mem_left {α β : Type} {R : α → β → Prop} {l : List α} {ys : List β}
    (h : List.Forall₂ R l ys) {a : α} (ha : a ∈ l) : ∃ b ∈ ys, R a b := by
  induction h with
  | nil => cases ha
  | cons hr _ ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨b, hb, hrb⟩ := ih hm; exact ⟨b, List.mem_cons_of_mem _ hb, hrb⟩

/-- What `list_forall2_split_mid` gives about `y1`, `b`, `y2`. -/
structure ListForall2SplitMidPost (α : Type) (β : Type) (R : α → β → Prop)
    (l1 : List α) (l2 : List α) (a : α) (ys : List β) (y1 : List β) (b : β) (y2 : List β) : Prop where
  split : ys = y1 ++ b :: y2
  pre_rel : List.Forall₂ R l1 y1
  mid_rel : R a b
  post_rel : List.Forall₂ R l2 y2

theorem list_forall2_split_mid {α β : Type} {R : α → β → Prop} :
    ∀ {l1 l2 : List α} {a : α} {ys : List β},
      List.Forall₂ R (l1 ++ a :: l2) ys →
      ∃ y1 b y2, ListForall2SplitMidPost α β R l1 l2 a ys y1 b y2 := by
  intro l1
  induction l1 with
  | nil =>
    intro l2 a ys h
    cases h with
    | cons ha hrest =>
      exact ⟨[], _, _, { split := rfl, pre_rel := .nil, mid_rel := ha, post_rel := hrest }⟩
  | cons x xs ih =>
    intro l2 a ys h
    cases h with
    | cons h1 hrest =>
      obtain ⟨y1, b, y2, post⟩ := ih hrest
      exact ⟨_ :: y1, b, y2, { split := by rw [post.split]; rfl,
                               pre_rel := .cons h1 post.pre_rel,
                               mid_rel := post.mid_rel,
                               post_rel := post.post_rel }⟩

/-- Replacing one element in two permuted lists preserves permutation. -/
theorem perm_replace_mid {α : Type _} {l pre post a b : List α} {x y : α}
    (hl : l = pre ++ x :: post) (hperm : l.Perm (a ++ x :: b)) :
    (pre ++ y :: post).Perm (a ++ y :: b) := by
  rw [hl] at hperm
  have h1 : (x :: (pre ++ post)).Perm (x :: (a ++ b)) :=
    List.perm_middle.symm.trans (hperm.trans List.perm_middle)
  have h2 : (pre ++ post).Perm (a ++ b) := h1.cons_inv
  exact List.perm_middle.trans ((List.Perm.cons y h2).trans List.perm_middle.symm)

theorem ringElems_set_at {α : Type} [Inhabited α] (buf : List α) (start len cap k : Nat) (v : α)
    (hbuf : buf.length = cap) (hs : start < cap) (hlen : len ≤ cap) (hk : k < len) :
    ringElems (buf.set ((start + k) % cap) v) start len cap =
      (ringElems buf start len cap).set k v := by
  apply List.ext_getElem
  · simp [ringElems]
  · intro i hi1 hi2
    have hi : i < len := by simp [ringElems] at hi1; exact hi1
    simp only [ringElems, List.getElem_map, List.getElem_range, List.getElem_set]
    have hlt_b : (start + i) % cap < buf.length := by rw [hbuf]; exact Nat.mod_lt _ (by omega)
    have hlt_s : (start + i) % cap < (buf.set ((start + k) % cap) v).length := by
      rw [List.length_set]; exact hlt_b
    rw [LinkStationSend.getD_eq _ _ _ hlt_s, LinkStationSend.getD_eq _ _ _ hlt_b]
    rw [List.getElem_set]
    by_cases hik : k = i
    · subst hik; simp
    · have hmod_ne : (start + k) % cap ≠ (start + i) % cap := by
        intro heq
        have h1 : (start + k) % cap = if start + k < cap then start + k else start + k - cap := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2 : (start + i) % cap = if start + i < cap then start + i else start + i - cap := by
          split_ifs with h
          · exact Nat.mod_eq_of_lt h
          · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [h1, h2] at heq
        split_ifs at heq <;> omega
      simp [hik, hmod_ne]

theorem usize_add1_bound {k : Usize} (hk : k.val < 16) : k.val + (1#usize).val ≤ Usize.max := by
  scalar_tac

theorem nat_sub_sub_one {a b c m : Nat} (h1 : a = b - 1) (h2 : c ≤ b) (h3 : b - c = m + 1) :
    c ≤ a ∧ a - c = m := by omega

theorem nat_sub_succ {b c d m : Nat} (h1 : d = c + 1) (h2 : c ≤ b) (h3 : b - c = m + 1) :
    d ≤ b ∧ b - d = m := by omega

/-- Silent single-step model retarget for one queued unicast NA whose peer is
resolved in the Neighbor Cache at `mac`. -/
theorem retarget_na_step {c : _root_.Link.Calls.Config} {q : _root_.Link.Calls.State}
    {now : Nat} {dropped l1 l2 : List _root_.Link.Calls.Solicited}
    {sol : _root_.Link.Calls.Solicited} {mac : _root_.Link.Eth.Mac}
    (hknown : c.answerOnlyKnownNs = true)
    (hdis : q.nd.ipv6Disabled = false)
    (hperm : q.nd.owedNa.Perm (dropped ++ (l1 ++ sol :: l2)))
    (hspec : _root_.Link.Nd.isUnspecified sol.ip.src = false)
    (hres : ∃ en, q.nd.cache sol.ip.src = some en ∧ en.reach ≠ .incomplete ∧ en.linkAddr = some mac) :
    ∃ q',
      _root_.Link.Calls.Step c q (.retargetNa sol mac) q' ∧
      LinkSilentAt c now (.retargetNa sol mac) ∧
      q' = { q with nd := { q.nd with owedNa := q'.nd.owedNa } } ∧
      q'.nd.owedNa.Perm (dropped ++ (l1 ++ { sol with replyMac := some mac } :: l2)) := by
  have hmem : sol ∈ q.nd.owedNa :=
    hperm.mem_iff.mpr (List.mem_append_right dropped (List.mem_append_right l1 List.mem_cons_self))
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hmem
  let q' : _root_.Link.Calls.State :=
    { q with nd := { q.nd with owedNa := pre ++ { sol with replyMac := some mac } :: post } }
  have hstep : _root_.Link.Calls.Step c q (.retargetNa sol mac) q' :=
    LinkStep.retargetNa_iff.mpr ⟨pre, post, {
      known_only := hknown
      ipv6_on := hdis
      owed_split := hsplit
      specified := hspec
      resolved := hres
      next := rfl }⟩
  have hsil : LinkSilentAt c now (.retargetNa sol mac) :=
    { below_nil := rfl, above_nil := rfl, up_nil := rfl, down_nil := rfl, time_eq := Or.inl rfl }
  have hperm' : q'.nd.owedNa.Perm (dropped ++ (l1 ++ { sol with replyMac := some mac } :: l2)) := by
    have hperm_assoc : q.nd.owedNa.Perm ((dropped ++ l1) ++ sol :: l2) := by
      simpa [List.append_assoc] using hperm
    have := perm_replace_mid hsplit hperm_assoc (y := { sol with replyMac := some mac })
    simpa [q', List.append_assoc] using this
  exact ⟨q', hstep, hsil, rfl, hperm'⟩

/-- `NdNaRel` for the retargeted `(out', sol')` pair after updating `out.to := link`
and `sol.replyMac := some (macOf link)`. -/
theorem ndNaRel_retargeted {q q' : _root_.Link.Calls.State}
    {cache : _root_.Link.Nd.Ip6 → Option _root_.Link.Nd.Host.Entry}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    {link : Std.Array U8 6#usize} {w : When}
    (hrel : NdNaRelFields q.arp.clock q.nd.own cache mac out sol)
    (hw : w = out.anycast_at)
    (hnmc : _root_.Link.Nd.isMulticast (ndNaReplyOf q.nd.own mac sol).destination = false)
    (hclk : q'.arp.clock = q.arp.clock) (hown : q'.nd.own = q.nd.own)
    (resolved : ∀ en newLink, q'.nd.cache (ip6Of out.destination) = some en → en.reach ≠ .incomplete →
      en.linkAddr = some newLink → macOf link = newLink) :
    NdNaRelFields q'.arp.clock q'.nd.own q'.nd.cache mac { out with «to» := link, anycast_at := w }
      { sol with replyMac := some (macOf link) } := by
  have hrep : ndNaReplyOf q'.nd.own mac { sol with replyMac := some (macOf link) } =
      ndNaReplyOf q.nd.own mac sol := by
    simp [ndNaReplyOf, ndNaAnycastOf, hown]
  refine { hrel with
    received_le := by rw [hclk]; exact hrel.received_le
    header_source := by rw [hrep]; exact hrel.header_source
    destination_eq := by rw [hrep]; exact hrel.destination_eq
    option_eq := by rw [hrep]; exact hrel.option_eq
    reply_link_ok := by
      rw [hrep, hnmc]
      simp
    cache_agree := fun _ => resolved
    anycast_at_ok := by
      simpa [ndNaAnycastOf, hown, hw] using hrel.anycast_at_ok
    target_assigned := by rw [hown]; exact hrel.target_assigned }

end LinkLayerNdCore
