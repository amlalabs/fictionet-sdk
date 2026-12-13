import LinkLayer.Effect.Prepare
import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Nd.Core.Apply6Repair
import LinkLayer.Lemmas.Nd.Core.ExpireAnycastOwed
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.NeighbourTimer
import LinkLayer.Lemmas.Nd.Core.NextDue
import LinkLayer.Lemmas.Nd.Core.PruneOwed
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Progress.OnTime
import LinkLayer.Lemmas.Progress.Weight
import LinkLayer.Lemmas.StationSend
import LinkLayer.Lemmas.WakeProgress.Apply6
import LinkLayer.Lemmas.WakeProgress.NeighbourTimer
import LinkLayer.Lemmas.WakeProgress.PruneOwed
import LinkLayer.Lemmas.WakeProgress.Rank
import LinkLayer.Lemmas.WakeProgress.Timers

/-! # Progress rank, quiet non-overdue, and wake-step progress for `Link<Arrays>`

This file: `dadUnsentCount`, `rsBurst`, `arpSlotBurst`, `arpBurst`, `linkBurst`, `linkBurst_advance_eq`, and more. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerProgress
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerWakeProgress

/-! ## Section 6: Per-instant burst termination measure (`linkBurst`) -/

/-- Number of tentative own IPv6 addresses whose first DAD NS has not yet been sent. -/
def dadUnsentCount (s : ArrayLink) : Nat :=
  (s.nd.own.val.take s.nd.own_len.val).countP fun o =>
    match o.state with | .Tentative => o.dad.sent == 0#u32 | _ => false

/-- Remaining Router Solicitations permitted before `solicit_at` clears to `U64.MAX`. -/
def rsBurst (s : ArrayLink) : Nat :=
  if s.nd.solicit_at == core.num.U64.MAX then 0 else 3 - s.nd.solicitations.val

/-- Requests remaining for one unresolved ARP neighbor. -/
def arpSlotBurst (n : Neighbour) : Nat :=
  match n.kept, n.want with
  | .Unresolved, .Yes => 3 - n.sent.val
  | _, _ => 0

/-- Requests remaining across the ARP neighbor table. -/
def arpBurst (s : ArrayLink) : Nat :=
  (s.neighbours.val.map arpSlotBurst).sum

/-- Well-founded burst measure for `MeetsRfc.progress` (`emit` and `unsent`).
Non-increasing across `advance`, `timers`, `prune_owed`, `next_due`, and `request_header`;
strictly decreasing on every `emit` / `unsent` branch (`owed`, DAD NS, cache NS, RS, ARP request). -/
def linkBurst (s : ArrayLink) : Nat :=
  coreWakeRank s + s.owed_len.val + dadUnsentCount s + rsBurst s + arpBurst s

/-- Neighbor Solicitations a Neighbor Cache row of weight `w`
(`cacheSlotWeight`) can still send with no input: 3 from 16 up (a row
resolving or probing with none sent, or one `Reachable` or in `Delay`,
which may come to probe), 2 from 12, 1 from 8, else none. -/
def nsOfWeight (w : Nat) : Nat :=
  if 16 ≤ w then 3 else if 12 ≤ w then 2 else if 8 ≤ w then 1 else 0

theorem nsOfWeight_mono {a b : Nat} (h : a ≤ b) : nsOfWeight a ≤ nsOfWeight b := by
  unfold nsOfWeight
  split_ifs <;> omega

theorem nsOfWeight_le (w : Nat) : nsOfWeight w ≤ 3 := by
  unfold nsOfWeight
  split_ifs <;> omega

/-- Neighbor Solicitations the Neighbor Cache can still send with no input. -/
def nsSum (s : ArrayLink) : Nat :=
  (s.nd.cache.val.map fun n => nsOfWeight (cacheSlotWeight n)).sum

/-- A sum over a list no entry of which grew, place by place, did not grow. -/
theorem sum_map_le_of_places {α : Type} (f : α → Nat) (l : List α) :
    ∀ (l' : List α), l'.length = l.length →
      (∀ (j : Nat) x y, l[j]? = some x → l'[j]? = some y → f y ≤ f x) →
      (l'.map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil =>
    intro l' h _
    rw [List.length_nil, List.length_eq_zero_iff] at h
    subst h; exact le_refl _
  | cons x xs ih =>
    intro l' h hp
    cases l' with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.sum_cons]
      have h0 := hp 0 x y rfl rfl
      have ht := ih ys (by simpa using h)
        (fun j a b ha hb => hp (j + 1) a b (by simpa using ha) (by simpa using hb))
      omega

/-- `nsSum` did not grow if no row of the cache grew in weight. -/
theorem nsSum_le_of_rows {a b : ArrayLink}
    (h : ∀ j < 8, ∀ x y, a.nd.cache.val[j]? = some x → b.nd.cache.val[j]? = some y →
      cacheSlotWeight y ≤ cacheSlotWeight x) : nsSum b ≤ nsSum a := by
  have la : a.nd.cache.val.length = 8 := a.nd.cache.property
  have lb : b.nd.cache.val.length = 8 := b.nd.cache.property
  unfold nsSum
  refine sum_map_le_of_places _ _ _ (by rw [la, lb]) (fun j x y hx hy => ?_)
  have hj : j < 8 := by
    have := (List.getElem?_eq_some_iff.mp hx).1
    omega
  exact nsOfWeight_mono (h j hj x y hx hy)

/-- The frames the link can still offer at one time with no input, the
tentative addresses aside: frames owed, ARP requests left, Router
Solicitations left and Neighbor Solicitations left. -/
def tightCore (s : ArrayLink) : Nat :=
  s.owed_len.val + arpBurst s + rsBurst s + nsSum s

/-- A Neighbor Solicitation sent from a row with `k < 3` sent takes one off
what the row can still send. -/
theorem nsOfWeight_sent_lt (k : Nat) (hk : k < 3) :
    nsOfWeight (4 * (4 - (k + 1)) + 2) < nsOfWeight (4 * (4 - k)) := by
  unfold nsOfWeight
  split_ifs <;> omega

theorem linkBurst_advance_eq (s : ArrayLink) (now' : U64) :
    linkBurst { s with now := now' } = linkBurst s := rfl

theorem linkBurst_with_due_eq (s : ArrayLink) (d : U64) :
    linkBurst { s with due := d } = linkBurst s := rfl

theorem linkBurst_with_arp_due_eq (s : ArrayLink) (d : U64) :
    linkBurst { s with arp_due := d } = linkBurst s := rfl

private theorem dadUnsent_dad_timer_le {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative)
    (hdad : discovery.Link.dad_timer Mem s s.now at' = ok s') :
    dadUnsentCount s' ≤ dadUnsentCount s := by
  obtain ⟨s1, _, _, dad_timer_rank_post_post⟩ :=
    dad_timer_rank_post inv at' hat o ho hst
  have hdad1 := dad_timer_rank_post_post.run
  have hs1_eq := dad_timer_rank_post_post.frame
  have hcore1 := dad_timer_rank_post_post.rank_le
  have hother := dad_timer_rank_post_post.own_other
  have hceq1 := dad_timer_rank_post_post.rank_eq
  rw [hdad1, ok.injEq] at hdad; subst hdad
  by_cases hceq : coreWakeRank s1 = coreWakeRank s
  · have hown := hceq1 hceq
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    unfold dadUnsentCount; rw [hown, hownl]
  · -- `dad_timer` transitioned slot `at'` to `.Assigned` (hence not tentative) and left all other slots unchanged!
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown4' : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlen_le := inv.own_len_le
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4]; omega
    have htake_len' : (s1.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4']; omega
    obtain ⟨o', ho'⟩ : ∃ o', s1.nd.own.val[at'.val]? = some o' :=
      ⟨s1.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have htake_set : s1.nd.own.val.take s.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
      apply List.ext_getElem (by simp [htake_len, htake_len'])
      intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja; rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1; rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
    have ho'_not_tent : o'.state ≠ .Tentative := by
      intro ht
      have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
      have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hat, ho] at h; exact Option.some.inj h.symm
      rw [ho_take] at hcnt
      simp [isTentative, hst, ht] at hcnt
      apply hceq
      unfold coreWakeRank knownNdCount
      conv_lhs => rw [hs1_eq]
      rw [htake_set, hcnt]
    have hcnt_u := countP_set (fun x : nd.Own => match x.state with | .Tentative => x.dad.sent == 0#u32 | _ => false)
      (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    unfold dadUnsentCount; rw [hownl, htake_set]
    cases hs' : o'.state with
    | Tentative => exact absurd hs' ho'_not_tent
    | Assigned | Duplicate =>
      simp only [hs', Bool.false_eq_true, ↓reduceIte] at hcnt_u
      omega

private theorem dadUnsent_timers_loop0_le {c : _root_.Link.Calls.Config} :
    ∀ (k : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (_inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      discovery.Link.timers_loop0 Mem s s.now at' = ok
        (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
         s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
         s'.nd.generation, s'.nd.router_told, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
         s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
         s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
         s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) →
      dadUnsentCount s' ≤ dadUnsentCount s := by
  intro k; induction k with
  | zero =>
    intro s s' q _ at' hle hdiff hlp
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hlp
    cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
    cases s' with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ _ =>
    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hown, hownl, _⟩
    unfold dadUnsentCount; rw [hown, hownl]
  | succ k ih =>
    intro s s' q inv at' hle hdiff hlp
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0, ite_eq_left hlt, mem_own_ref, Std.bind_ok, ho, Std.bind_ok] at hlp
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, Bool.true_and] at hlp
      by_cases hdl : o.deadline ≤ s.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hlp
        obtain ⟨s1, _, q1, dad_timer_rank_post_post⟩ :=
          dad_timer_rank_post inv at' hlt_nat o ho_get hst
        have hdad := dad_timer_rank_post_post.run
        have hs1_eq := dad_timer_rank_post_post.frame
        have inv1 := dad_timer_rank_post_post.inv
        have hdu1 := dadUnsent_dad_timer_le inv at' hlt_nat o ho_get hst hdad
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        rw [hdad, Std.bind_ok, hat1, Std.bind_ok] at hlp
        have hdu2 := ih inv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega) (hs1_now ▸ hlp)
        omega
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hlp
        exact ih inv at1 (by omega) (by omega) hlp
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hlp
      exact ih inv at1 (by omega) (by omega) hlp

/-- What a tentative address with no solicitation sent weighs in the burst
measure: less after each refusal of its solicitation, later refusals weighing
less (a refusal at `t` leaves `2^64 - 1 - t`, `t` a 64-bit time). -/
def dadRetryWeight (o : nd.Own) : Nat :=
  match o.state with
  | .Tentative =>
    if o.dad.sent = 0#u32 then
      (match o.refused with
       | .Never => 2 ^ 64
       | .At t => 2 ^ 64 - 1 - t.val)
    else 0
  | _ => 0

/-- The tentative addresses' weights, summed. -/
def dadRetryRank (s : ArrayLink) : Nat :=
  ((s.nd.own.val.take s.nd.own_len.val).map dadRetryWeight).sum

/-- A weight of the own addresses that is zero on every address not tentative. -/
def TentOnly (f : nd.Own → Nat) : Prop :=
  ∀ o : nd.Own, o.state ≠ .Tentative → f o = 0

/-- The weights `f` of the own addresses, summed. `dadRetryRank` is
`ownSum dadRetryWeight`. -/
def ownSum (f : nd.Own → Nat) (s : ArrayLink) : Nat :=
  ((s.nd.own.val.take s.nd.own_len.val).map f).sum

/-- What sending or dropping one frame the link made does to the measures:
`linkBurst` and `tightCore` fall, the own addresses are kept. -/
structure EmitDrop (s s' : ArrayLink) : Prop where
  burst_lt : linkBurst s' < linkBurst s
  core_lt : tightCore s' < tightCore s
  own_eq : ∀ f, ownSum f s' = ownSum f s
  now_eq : s'.now = s.now

theorem dadRetryWeight_tentOnly : TentOnly dadRetryWeight := by
  intro o h
  unfold dadRetryWeight
  cases hs : o.state with
  | Tentative => exact absurd hs h
  | Assigned | Duplicate => rfl

theorem dadRetryWeight_le (o : nd.Own) : dadRetryWeight o ≤ 2 ^ 64 := by
  unfold dadRetryWeight
  split
  · split
    · split <;> omega
    · omega
  · omega

theorem dadRetryRank_lt (s : ArrayLink) : dadRetryRank s < 2 ^ 67 := by
  unfold dadRetryRank
  have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
  have h4 : (s.nd.own.val.take s.nd.own_len.val).length ≤ 4 := by
    rw [List.length_take, hown4]; omega
  have hle : ((s.nd.own.val.take s.nd.own_len.val).map dadRetryWeight).sum ≤
      (s.nd.own.val.take s.nd.own_len.val).length * 2 ^ 64 := by
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      have := dadRetryWeight_le x
      rw [Nat.succ_mul]; omega
  have : (s.nd.own.val.take s.nd.own_len.val).length * 2 ^ 64 ≤ 4 * 2 ^ 64 :=
    Nat.mul_le_mul_right _ h4
  omega

theorem sum_map_set_add {α : Type} (f : α → Nat) (l : List α) (i : Nat) (x : α)
    (hi : i < l.length) :
    ((l.set i x).map f).sum + f (l[i]'hi) = (l.map f).sum + f x := by
  induction l generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero => simp; omega
    | succ k =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
      have := ih k (by simp at hi; omega)
      omega

private theorem ownSum_dad_timer_le {c : _root_.Link.Calls.Config}
    {s s' : ArrayLink} {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (at' : Usize) (hat : at'.val < s.nd.own_len.val)
    (o : nd.Own) (ho : s.nd.own.val[at'.val]? = some o) (hst : o.state = .Tentative)
    (hdad : discovery.Link.dad_timer Mem s s.now at' = ok s')
    (f : nd.Own → Nat) (hf : TentOnly f) :
    ownSum f s' ≤ ownSum f s := by
  obtain ⟨s1, _, _, dad_timer_rank_post_post⟩ :=
    dad_timer_rank_post inv at' hat o ho hst
  have hdad1 := dad_timer_rank_post_post.run
  have hs1_eq := dad_timer_rank_post_post.frame
  have hcore1 := dad_timer_rank_post_post.rank_le
  have hother := dad_timer_rank_post_post.own_other
  have hceq1 := dad_timer_rank_post_post.rank_eq
  rw [hdad1, ok.injEq] at hdad; subst hdad
  by_cases hceq : coreWakeRank s1 = coreWakeRank s
  · have hown := hceq1 hceq
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    unfold ownSum; rw [hown, hownl]
  · -- `dad_timer` transitioned slot `at'` to `.Assigned` (hence not tentative) and left all other slots unchanged!
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hown4' : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlen_le := inv.own_len_le
    have hownl : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
    have htake_len : (s.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4]; omega
    have htake_len' : (s1.nd.own.val.take s.nd.own_len.val).length = s.nd.own_len.val := by
      rw [List.length_take, hown4']; omega
    obtain ⟨o', ho'⟩ : ∃ o', s1.nd.own.val[at'.val]? = some o' :=
      ⟨s1.nd.own.val[at'.val]'(by omega), List.getElem?_eq_getElem (by omega)⟩
    have htake_set : s1.nd.own.val.take s.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).set at'.val o' := by
      apply List.ext_getElem (by simp [htake_len, htake_len'])
      intro j hj1 hj2
      have hj_lt : j < s.nd.own_len.val := by omega
      by_cases hja : j = at'.val
      · subst hja; rw [List.getElem_set_self]
        have h := List.getElem?_eq_getElem hj1; rw [List.getElem?_take_of_lt hat, ho'] at h
        exact Option.some.inj h.symm
      · rw [List.getElem_set_ne (Ne.symm hja)]
        have h1 := List.getElem?_eq_getElem hj1
        have h2 := List.getElem?_eq_getElem (by omega : j < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hj_lt, hother j hj_lt hja] at h1
        rw [List.getElem?_take_of_lt hj_lt] at h2
        exact Option.some.inj (h1.symm.trans h2)
    have ho'_not_tent : o'.state ≠ .Tentative := by
      intro ht
      have hcnt := countP_set isTentative (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
      have ho_take : (s.nd.own.val.take s.nd.own_len.val)[at'.val]'(by omega) = o := by
        have h := List.getElem?_eq_getElem (by omega : at'.val < (s.nd.own.val.take s.nd.own_len.val).length)
        rw [List.getElem?_take_of_lt hat, ho] at h; exact Option.some.inj h.symm
      rw [ho_take] at hcnt
      simp [isTentative, hst, ht] at hcnt
      apply hceq
      unfold coreWakeRank knownNdCount
      conv_lhs => rw [hs1_eq]
      rw [htake_set, hcnt]
    have hsum := sum_map_set_add f
      (s.nd.own.val.take s.nd.own_len.val) at'.val o' (by omega)
    have hw0 : f o' = 0 := hf o' ho'_not_tent
    unfold ownSum; rw [hownl, htake_set]
    omega

private theorem ownSum_timers_loop0_le {c : _root_.Link.Calls.Config} (f : nd.Own → Nat) (hf : TentOnly f) :
    ∀ (k : Nat) {s s' : ArrayLink} {q : _root_.Link.Calls.State} (_inv : StateInv c s q) (at' : Usize),
      at'.val ≤ s.nd.own_len.val → s.nd.own_len.val - at'.val = k →
      discovery.Link.timers_loop0 Mem s s.now at' = ok
        (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
         s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.nd.own, s'.nd.own_len,
         s'.nd.cache, s'.nd.routers, s'.nd.base_reachable_ms,
         s'.nd.reachable_ms, s'.nd.retrans_ms, s'.nd.cur_hop_limit,
         s'.nd.link_mtu, s'.nd.dad_transmits,
         s'.nd.solicitations, s'.nd.solicit_at, s'.nd.random, s'.nd.nonces,
         s'.nd.generation, s'.nd.router_told, s'.nd.dests, s'.nd.enabled, s'.nd.enabled_at,
         s'.nd.rs_delay, s'.nd.last_rs, s'.nd.ns_unheld, s'.nd.dest_next,
         s'.owed, s'.owed_start, s'.owed_len, s'.owed_up,
         s'.owed_up_start, s'.owed_up_len, s'.upward_notices, s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) →
      ownSum f s' ≤ ownSum f s := by
  intro k; induction k with
  | zero =>
    intro s s' q _ at' hle hdiff hlp
    have hge : ¬ (at' < s.nd.own_len) := fun h => by have : at'.val < s.nd.own_len.val := h; omega
    rw [discovery.Link.timers_loop0, ite_eq_right_of_eq_false _ _ (eq_false hge), ok.injEq] at hlp
    cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ =>
    cases s' with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd1 _ _ _ _ _ _ _ _ _ _ _ =>
    cases nd0; cases nd1; simp only [Prod.mk.injEq] at hlp
    rcases hlp with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hown, hownl, _⟩
    unfold ownSum; rw [hown, hownl]
  | succ k ih =>
    intro s s' q inv at' hle hdiff hlp
    have hlt_nat : at'.val < s.nd.own_len.val := by omega
    have hlt : at' < s.nd.own_len := hlt_nat
    have hown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have hat4 : at'.val < 4 := by have := inv.own_len_le; omega
    obtain ⟨o, ho, hov⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.own.to_slice at' (by simp [Slice.length, Array.val_to_slice, hown4]; exact hat4))
    have ho_get : s.nd.own.val[at'.val]? = some o := by
      rw [List.getElem?_eq_getElem (by rw [hown4]; exact hat4)]; simp only [Array.val_to_slice] at hov; rw [hov]
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (usize_add1_bound (by omega)))
    have hat1_val : at1.val = at'.val + 1 := by simpa using hat1v
    rw [discovery.Link.timers_loop0, ite_eq_left hlt, mem_own_ref, Std.bind_ok, ho, Std.bind_ok] at hlp
    cases hst : o.state with
    | Tentative =>
      simp only [hst, Std.bind_ok, Bool.true_and] at hlp
      by_cases hdl : o.deadline ≤ s.now
      · simp only [decide_eq_true hdl, ↓reduceIte] at hlp
        obtain ⟨s1, _, q1, dad_timer_rank_post_post⟩ :=
          dad_timer_rank_post inv at' hlt_nat o ho_get hst
        have hdad := dad_timer_rank_post_post.run
        have hs1_eq := dad_timer_rank_post_post.frame
        have inv1 := dad_timer_rank_post_post.inv
        have hdu1 := ownSum_dad_timer_le inv at' hlt_nat o ho_get hst hdad f hf
        have hs1_now : s1.now = s.now := by rw [hs1_eq]
        have hs1_len : s1.nd.own_len = s.nd.own_len := by rw [hs1_eq]
        rw [hdad, Std.bind_ok, hat1, Std.bind_ok] at hlp
        have hdu2 := ih inv1 at1 (by rw [hs1_len]; omega) (by rw [hs1_len]; omega) (hs1_now ▸ hlp)
        omega
      · simp only [decide_eq_false hdl, Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hat1] at hlp
        exact ih inv at1 (by omega) (by omega) hlp
    | Assigned | Duplicate =>
      simp only [hst, Std.bind_ok, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hat1] at hlp
      exact ih inv at1 (by omega) (by omega) hlp

/-- What `discovery.Link.timers` and `prune_owed` do to the parts of the
measures of the work at one time: none of them grows, and the ARP table is
kept. -/
structure TimersParts (s s' : ArrayLink) : Prop where
  burst_le : linkBurst s' ≤ linkBurst s
  core_le : coreWakeRank s' ≤ coreWakeRank s
  owed_le : s'.owed_len.val ≤ s.owed_len.val
  own_le : ∀ f, TentOnly f → ownSum f s' ≤ ownSum f s
  rs_le : rsBurst s' ≤ rsBurst s
  arp_eq : arpBurst s' = arpBurst s
  ns_le : nsSum s' ≤ nsSum s

/-- `discovery.Link.timers` never increases the parts of the measures. -/
theorem timers_parts {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') : TimersParts s s' := by
  obtain ⟨s1, _, q1, timers_loop0_rank_post_post⟩ :=
    timers_loop0_rank_post s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp)
  have hl0 := timers_loop0_rank_post_post.run
  have hs1_eq := timers_loop0_rank_post_post.frame
  have hcore1 := timers_loop0_rank_post_post.rank_le
  have inv1 := timers_loop0_rank_post_post.inv
  have hdu1 := dadUnsent_timers_loop0_le s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0
  have hdr1 := fun f hf => ownSum_timers_loop0_le f hf s.nd.own_len.val inv 0#usize (Nat.zero_le _) (by simp) hl0
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_due : s1.due = s.due := by rw [hs1_eq]
  obtain ⟨s2, _, q2, timers_loop1_rank_post_post⟩ :=
    timers_loop1_rank_post 8 inv1 0#usize (by decide) rfl (by rw [hs1_due, hs1_now]; exact hdue)
  have hl1 := timers_loop1_rank_post_post.run
  have hs2_eq := timers_loop1_rank_post_post.frame
  have hol2 := timers_loop1_rank_post_post.owed_len_le
  have hcore2 := timers_loop1_rank_post_post.rank_le
  have inv2 := timers_loop1_rank_post_post.inv
  have hrows2 := timers_loop1_rank_post_post.rows_le
  have hs2_now : s2.now = s.now := by rw [hs2_eq, hs1_now]
  obtain ⟨n3, _, q3, timers_loop2_rank_post_post⟩ := timers_loop2_rank_post inv2
  have hl2 := timers_loop2_rank_post_post.run
  have hn3_eq := timers_loop2_rank_post_post.frame
  have hcore3 := timers_loop2_rank_post_post.rank_le
  have inv3 := timers_loop2_rank_post_post.inv
  have h1001 : nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64 = ok 1001#u64 := by
    obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec
      (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64)
        (by simp [nd.MAX_RTR_SOLICITATION_DELAY_MS]; have := u64_max_nat; omega))
    have : r = 1001#u64 := UScalar.eq_of_val_eq (by rw [hrv]; simp [nd.MAX_RTR_SOLICITATION_DELAY_MS])
    rwa [this] at hr
  have hel_rs : elapsed s.now n3.enabled_at 1001#u64 = ok (decide (n3.enabled_at.val + 1001 ≤ s.now.val)) := by
    simpa using elapsed_spec s.now n3.enabled_at 1001#u64
  let sol3 : U64 :=
    if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
    then core.num.U64.MAX else n3.solicit_at
  let s4_pre : ArrayLink := { s2 with nd := { n3 with solicit_at := sol3 } }
  obtain ⟨d4, hd4, -, -⟩ := LinkLayerNdCore.next_due_spec s4_pre (by change n3.own_len.val ≤ 4; exact inv3.own_len_le)
  let s_out : ArrayLink := { s4_pre with due := d4 }
  have ht_exec : discovery.Link.timers Mem s s.now = ok s_out := by
    have hs1_re : ({
      medium := s1.medium, receive_limit := s1.receive_limit, device_mtu := s1.device_mtu, address := s1.address, addresses := s1.addresses,
      addresses_len := s1.addresses_len, ipv4_broadcasts := s1.ipv4_broadcasts, broadcasts_capacity := s1.broadcasts_capacity, broadcasts_len := s1.broadcasts_len,
      neighbours := s1.neighbours, neighbours_used := s1.neighbours_used, neighbour_hint := s1.neighbour_hint, keep_ms := s1.keep_ms, unreachable_ms := s1.unreachable_ms,
      nd := {
        own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
        base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
        retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
        link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
        solicitations := s1.nd.solicitations,
        solicit_at := s1.nd.solicit_at, random := s1.nd.random, nonces := s1.nd.nonces,
        generation := s1.nd.generation,
        dests := s1.nd.dests, enabled := s1.nd.enabled, enabled_at := s1.nd.enabled_at,
        rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
        dest_next := s1.nd.dest_next },
      owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
      owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
      upward_notices := s1.upward_notices,
      now := s1.now, due := s1.due, arp_due := s1.arp_due, deferred := s1.deferred, last_deferral := s1.last_deferral, prior_deferral := s1.prior_deferral } : ArrayLink) = s1 := by
      cases s1 with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ => cases nd0; rfl
    unfold discovery.Link.timers
    rw [hl0, Std.bind_ok]; simp only [uncurry_apply_pair]
    rw [hs1_re, ← hs1_now, hl1, Std.bind_ok]; simp only [uncurry_apply_pair]
    rw [hs1_now, ← hs2_now, hl2, Std.bind_ok, hs2_now, h1001, Std.bind_ok, hel_rs, Std.bind_ok]
    have hsol_bind : (if ((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)
        then ok core.num.U64.MAX else ok n3.solicit_at) = ok sol3 := by
      dsimp only [sol3]; split_ifs <;> rfl
    rw [hsol_bind, Std.bind_ok, ← hs2_now]
    have hs4_re : ({
      medium := s2.medium, receive_limit := s2.receive_limit, device_mtu := s2.device_mtu, address := s2.address, addresses := s2.addresses,
      addresses_len := s2.addresses_len, ipv4_broadcasts := s2.ipv4_broadcasts, broadcasts_capacity := s2.broadcasts_capacity, broadcasts_len := s2.broadcasts_len,
      neighbours := s2.neighbours, neighbours_used := s2.neighbours_used, neighbour_hint := s2.neighbour_hint, keep_ms := s2.keep_ms, unreachable_ms := s2.unreachable_ms,
      nd := { n3 with solicit_at := sol3 }, owed := s2.owed, owed_start := s2.owed_start,
      owed_len := s2.owed_len, owed_up := s2.owed_up, owed_up_start := s2.owed_up_start,
      owed_up_len := s2.owed_up_len, upward_notices := s2.upward_notices, now := s2.now, due := s2.due,
      arp_due := s2.arp_due, deferred := s2.deferred, last_deferral := s2.last_deferral, prior_deferral := s2.prior_deferral } : ArrayLink) = s4_pre := by
      cases s2; rfl
    rw [hs4_re, hd4, Std.bind_ok]
  rw [ht_exec, ok.injEq] at htm; subst htm
  have hcore4_le : coreWakeRank s_out ≤ coreWakeRank { s2 with nd := n3 } := by
    have h1 : coreWakeRank s_out =
        (if sol3 == core.num.U64.MAX then 0 else 10) +
        10 * (n3.routers.val.countP fun r => r.address != 0#u128) +
        10 * ((n3.own.val.take n3.own_len.val).countP isTentative) +
        (n3.cache.val.map cacheSlotWeight).sum +
        100 * knownNdCount { s2 with nd := n3 } := by
      unfold coreWakeRank knownNdCount; rfl
    rw [h1]; unfold coreWakeRank; dsimp only [sol3]
    by_cases hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hcond, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hcond]; exact le_refl _
  have hol_all : s_out.owed_len.val ≤ s.owed_len.val := by
    change s2.owed_len.val ≤ s.owed_len.val
    have h1 : s1.owed_len.val = s.owed_len.val := by rw [hs1_eq]
    omega
  have hdu_all : dadUnsentCount s_out ≤ dadUnsentCount s := by
    have h1 : dadUnsentCount s_out = dadUnsentCount s1 := by
      unfold dadUnsentCount; change ((n3.own.val.take n3.own_len.val).countP _) = _
      rw [hn3_eq, hs2_eq]
    omega
  have hrs_all : rsBurst s_out ≤ rsBurst s := by
    unfold rsBurst; change (if sol3 == core.num.U64.MAX then 0 else 3 - n3.solicitations.val) ≤ _
    have h1 : n3.solicit_at = s.nd.solicit_at := by rw [hn3_eq, hs2_eq, hs1_eq]
    have h2 : n3.solicitations = s.nd.solicitations := by rw [hn3_eq, hs2_eq, hs1_eq]
    dsimp only [sol3]
    by_cases hcond : (((n3.solicit_at ≤ s.now) && (n3.solicitations = 0#u8)) && decide (n3.enabled_at.val + 1001 ≤ s.now.val)) = true
    · simp only [hcond, ↓reduceIte, beq_self_eq_true]; omega
    · simp only [hcond, Bool.false_eq_true, ↓reduceIte]; rw [h1, h2]
  have harp_all : arpBurst s_out = arpBurst s := by
    unfold arpBurst; change (s2.neighbours.val.map arpSlotBurst).sum = _; rw [hs2_eq, hs1_eq]
  have hdr_all : ∀ f, TentOnly f → ownSum f s_out ≤ ownSum f s := by
    intro f hf
    have h1 : ownSum f s_out = ownSum f s1 := by
      unfold ownSum; change ((n3.own.val.take n3.own_len.val).map _).sum = _
      rw [hn3_eq, hs2_eq]
    have := hdr1 f hf
    omega
  have hns_all : nsSum s_out ≤ nsSum s := by
    have e1 : s_out.nd.cache = s2.nd.cache := by
      change n3.cache = _
      rw [hn3_eq]
    have e2 : nsSum s1 = nsSum s := by unfold nsSum; rw [hs1_eq]
    have le2 : nsSum s2 ≤ nsSum s1 :=
      nsSum_le_of_rows fun j hj x y hx hy => hrows2 j (by simp) hj x y hx hy
    have e3 : nsSum s_out = nsSum s2 := by unfold nsSum; rw [e1]
    omega
  exact { burst_le := by unfold linkBurst; omega, core_le := by omega, owed_le := hol_all,
          own_le := hdr_all, rs_le := hrs_all, arp_eq := harp_all, ns_le := hns_all }

/-- `discovery.Link.timers` never increases `linkBurst`. -/
theorem linkBurst_timers_le {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) (hdue : s.due.val ≤ s.now.val)
    (htm : discovery.Link.timers Mem s s.now = ok s') :
    linkBurst s' ≤ linkBurst s ∧ coreWakeRank s' ≤ coreWakeRank s ∧ s'.owed_len.val ≤ s.owed_len.val ∧
      ∀ f, TentOnly f → ownSum f s' ≤ ownSum f s :=
  have parts := timers_parts inv hdue htm
  ⟨parts.burst_le, parts.core_le, parts.owed_le, parts.own_le⟩

/-- `discovery.Link.prune_owed` never increases the parts of the measures. -/
theorem prune_owed_parts {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') : TimersParts s s' := by
  have hst0 : ∃ s1 q1,
      (if s.now ≥ s.due then discovery.Link.timers Mem s s.now else ok s) = ok s1 ∧
      s1.now = s.now ∧ TimersParts s s1 ∧ StateInv c s1 q1 := by
    by_cases hdue : s.due ≤ s.now
    · obtain ⟨s1, _, q1, timers_post⟩ := timers_spec inv hdue
      have htm := timers_post.run
      have hnow1 := timers_post.now_eq
      have inv1 := timers_post.inv
      exact ⟨s1, q1, by rw [ite_eq_left hdue]; exact htm, hnow1, timers_parts inv hdue htm, inv1⟩
    · exact ⟨s, q, by rw [ite_eq_right hdue], rfl,
        { burst_le := le_refl _, core_le := le_refl _, owed_le := le_refl _,
          own_le := fun _ _ => le_refl _, rs_le := le_refl _, arp_eq := rfl, ns_le := le_refl _ }, inv⟩
  obtain ⟨s1, q1, hs1_exec, hnow1, parts1, inv1⟩ := hst0
  have hb1 := parts1.burst_le
  have hdr1 := parts1.own_le
  obtain ⟨s2, _, q2, expire_anycast_owed_post⟩ := expire_anycast_owed_spec inv1
  have hexp := expire_anycast_owed_post.run
  have hs2_eq := expire_anycast_owed_post.frame
  obtain ⟨-, hcore2_le, -⟩ := expire_anycast_owed_rank_post s1 inv1.owed_start_lt inv1.owed_len_le hexp
  have olen := expire_anycast_owed_post.owed_len_le
  have hb2 : linkBurst s2 ≤ linkBurst s1 := by
    have hdu : dadUnsentCount s2 = dadUnsentCount s1 := by unfold dadUnsentCount; rw [hs2_eq]
    have hrs : rsBurst s2 = rsBurst s1 := by unfold rsBurst; rw [hs2_eq]
    have harp : arpBurst s2 = arpBurst s1 := by unfold arpBurst; rw [hs2_eq]
    unfold linkBurst; omega
  have hpr_exec : discovery.Link.prune_owed Mem s s.now = ok s2 := by
    rw [LinkEffect.prune_owed_eq]
    rw [hs1_exec, Std.bind_ok, ← hnow1, hexp]
  rw [hpr_exec, ok.injEq] at hpr
  subst hpr
  have hdr21 : ∀ f, ownSum f s2 = ownSum f s1 := by
    intro f; unfold ownSum; rw [hs2_eq]
  have hrs2 : rsBurst s2 = rsBurst s1 := by unfold rsBurst; rw [hs2_eq]
  have harp2 : arpBurst s2 = arpBurst s1 := by unfold arpBurst; rw [hs2_eq]
  have hns2 : nsSum s2 = nsSum s1 := by unfold nsSum; rw [hs2_eq]
  have hrs1 := parts1.rs_le
  have harp1 := parts1.arp_eq
  have hns1 := parts1.ns_le
  have hol1 := parts1.owed_le
  have hcore1 := parts1.core_le
  exact { burst_le := by omega, core_le := by omega,
          own_le := fun f hf => by have := hdr1 f hf; rw [hdr21 f]; exact this,
          owed_le := by omega, rs_le := by omega, arp_eq := harp2.trans harp1, ns_le := by omega }

/-- `discovery.Link.prune_owed` never increases `linkBurst`. -/
theorem linkBurst_prune_owed_le {c : _root_.Link.Calls.Config} {s s' : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q)
    (hpr : discovery.Link.prune_owed Mem s s.now = ok s') :
    linkBurst s' ≤ linkBurst s ∧ ∀ f, TentOnly f → ownSum f s' ≤ ownSum f s :=
  have parts := prune_owed_parts inv hpr
  ⟨parts.burst_le, parts.own_le⟩

end LinkLayerWakeProgress
