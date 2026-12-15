import Library
import LinkLayer.Effect.Advance
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.ArpKeptNd
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Header
import LinkLayer.Effect.OldestOf
import LinkLayer.Effect.PlaceFor
import LinkLayer.Effect.PopOwed
import LinkLayer.Effect.Prepare
import LinkLayer.Effect.RequestHeader
import LinkLayer.Effect.Resolve4
import LinkLayer.Effect.Spaced
import LinkLayer.Effect.Wanted
import LinkLayer.Effect.WrapResolved
import LinkLayer.Effect.WriteRequest
import LinkLayer.Lemmas.BareIp.Def
import LinkLayer.Lemmas.Nd.Wire.NextDue
import LinkLayer.Lemmas.Nd.Wire.Octets
import LinkLayer.Lemmas.ResCap.Helpers
import LinkLayer.Lemmas.WakeProgress.Burst
import LinkLayer.Step.DisabledV6Eth.ModelProjection
import LinkLayer.Top.Deps.Macros

/-! Same-clock Link emission budget across preparation, resolution retries,
wrapping, and timers. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## List counting helpers -/

theorem countP_le_of_imp {α : Type} {p q : α → Bool} :
    ∀ (xs : List α), (∀ x ∈ xs, p x = true → q x = true) →
      xs.countP p ≤ xs.countP q
  | [], _ => Nat.le_refl _
  | x :: xs, h => by
    simp only [List.countP_cons]
    have htail := countP_le_of_imp xs (fun y hy => h y (List.mem_cons_of_mem x hy))
    cases hp : p x with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      cases q x <;> simp <;> omega
    | true =>
      have hq := h x List.mem_cons_self hp
      simp only [hq, ↓reduceIte]
      omega

theorem countP_set_le {α : Type} {p : α → Bool} :
    ∀ (xs : List α) (i : Nat) {x y : α},
      xs[i]? = some x → (p y = true → p x = true) →
      (xs.set i y).countP p ≤ xs.countP p
  | [], _, _, _, hget, _ => by simp at hget
  | a :: xs, 0, x, y, hget, hle => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero, List.countP_cons]
    cases hy : p y with
    | false =>
      cases p a <;> simp <;> omega
    | true =>
      have hx := hle hy
      simp only [hx, ↓reduceIte]
      omega
  | a :: xs, i + 1, x, y, hget, hle => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, List.countP_cons]
    have htail := countP_set_le xs i hget hle
    cases p a <;> simp <;> omega

theorem countP_set_lt {α : Type} {p : α → Bool} :
    ∀ (xs : List α) (i : Nat) {x y : α},
      xs[i]? = some x → p x = true → p y = false →
      (xs.set i y).countP p < xs.countP p
  | [], _, _, _, hget, _, _ => by simp at hget
  | a :: xs, 0, x, y, hget, hx, hy => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    simp only [List.set_cons_zero, List.countP_cons, hx, hy, Bool.false_eq_true, ↓reduceIte]
    omega
  | a :: xs, i + 1, x, y, hget, hx, hy => by
    simp only [List.getElem?_cons_succ] at hget
    simp only [List.set_cons_succ, List.countP_cons]
    have htail := countP_set_lt xs i hget hx hy
    cases p a <;> simp <;> omega

/-! ## Same-clock Link emission budget -/

/-- Effective Link clock after `Link.advance lastNow`: invariant across `LowerDrain`. -/
def lowerEffNow (lastNow linkNow : U64) : U64 :=
  LinkEffect.advancedNow linkNow lastNow

theorem lowerEffNow_idem (lastNow linkNow : U64) :
    lowerEffNow lastNow (lowerEffNow lastNow linkNow) = lowerEffNow lastNow linkNow := by
  apply UScalar.eq_of_val_eq
  unfold lowerEffNow
  rw [LinkEffect.advancedNow_val, LinkEffect.advancedNow_val]
  omega

/-- Same-clock spacing predicate matching `elapsed` / `when_elapsed`. -/
def whenSpaced (eff : U64) (dur : Nat) (w : When) : Bool :=
  match w with
  | .Never => true
  | .At t => decide (t.val + dur ≤ eff.val)

theorem whenSpaced_at_self {eff : U64} {dur : Nat} (pos : 0 < dur) :
    whenSpaced eff dur (.At eff) = false := by
  unfold whenSpaced
  simp only [decide_eq_false_iff_not]
  omega

theorem whenSpaced_latest {eff : U64} {dur : Nat} {a b w : When}
    (latest : when_latest a b = ok w) :
    (whenSpaced eff dur w = true → whenSpaced eff dur a = true) ∧
    (whenSpaced eff dur w = true → whenSpaced eff dur b = true) := by
  unfold when_latest at latest
  cases a with
  | Never =>
    have h := Library.ok_inj latest
    subst h
    exact ⟨fun _ => rfl, id⟩
  | At x =>
    cases b with
    | Never =>
      have h := Library.ok_inj latest
      subst h
      exact ⟨id, fun _ => rfl⟩
    | At y =>
      by_cases hge : x ≥ y
      · rw [ite_eq_left hge] at latest
        have h := Library.ok_inj latest
        subst h
        have hle : y.val ≤ x.val := hge
        refine ⟨id, fun hx => ?_⟩
        simp only [whenSpaced, decide_eq_true_eq] at hx ⊢
        omega
      · rw [ite_eq_right hge] at latest
        have h := Library.ok_inj latest
        subst h
        have hlt : x.val < y.val := by
          change ¬ (y.val ≤ x.val) at hge; omega
        refine ⟨fun hy => ?_, id⟩
        simp only [whenSpaced, decide_eq_true_eq] at hy ⊢
        omega

def dadSlotCanSend (eff retransMs : U64) (o : nd.Own) : Bool :=
  match o.state with
  | .Tentative => decide (o.dad.sent = 0#u32) || decide (o.last.val + retransMs.val ≤ eff.val)
  | _ => false

def dadAtCount (eff : U64) (l : ArrayLink) : Nat :=
  (l.nd.own.val.take l.nd.own_len.val).countP (dadSlotCanSend eff l.nd.retrans_ms)

def nsSlotCanSend (eff : U64) (l : ArrayLink) (n : nd.Neighbour6) : Bool :=
  if n.address = 0#u128 then whenSpaced eff l.nd.retrans_ms.val l.nd.ns_unheld
  else whenSpaced eff l.nd.retrans_ms.val n.ns_spaced_from

def nsAtCount (eff : U64) (l : ArrayLink) : Nat :=
  l.nd.cache.val.countP (nsSlotCanSend eff l)

def arpSlotCanAsk (eff : U64) (n : Neighbour) : Bool :=
  match n.kept with
  | .Empty => decide (n.until = 0#u64) || whenSpaced eff 1000 n.asked
  | _ => whenSpaced eff 1000 n.asked

def arpAtCount (eff : U64) (l : ArrayLink) : Nat :=
  l.neighbours.val.countP (arpSlotCanAsk eff)

/-- Same-clock Link emission budget: non-increasing across `prepare`, `timers`,
`prune_owed`, `header`, `want`/`want_retry`, and `wrap`, and strictly smaller
after every `emit` branch under `0 < l.nd.retrans_ms.val`. -/
def lowerLinkWork (eff : U64) (l : ArrayLink) : Nat :=
  l.owed_len.val + dadAtCount eff l + nsAtCount eff l + rsBurst l + arpAtCount eff l

/-- Witness that `Link.prepare` left a ready frame for `Link.emit` at `eff`. -/
def LinkReadyAt (eff : U64) (l : ArrayLink) : Prop :=
  l.owed_len ≠ 0#usize ∨
  (∃ len, discovery.Link.nd_ready_len Mem l eff = ok len ∧ len > 0#usize) ∨
  (∃ idx, Link.wanted Mem l eff = ok idx ∧ idx ≠ 8#usize)

/-- Compact bundle for Link operations that never increase `lowerLinkWork` and
keep `now` and `nd.retrans_ms`. -/
structure LinkWorkLe (eff : U64) (l l' : ArrayLink) : Prop where
  owed : l'.owed_len.val ≤ l.owed_len.val
  dad : dadAtCount eff l' ≤ dadAtCount eff l
  ns : nsAtCount eff l' ≤ nsAtCount eff l
  rs : rsBurst l' ≤ rsBurst l
  arp : arpAtCount eff l' ≤ arpAtCount eff l
  now : l'.now = l.now
  retrans : l'.nd.retrans_ms = l.nd.retrans_ms

theorem LinkWorkLe.work_le {eff : U64} {l l' : ArrayLink} (h : LinkWorkLe eff l l') :
    lowerLinkWork eff l' ≤ lowerLinkWork eff l := by
  unfold lowerLinkWork
  have := h.owed; have := h.dad; have := h.ns; have := h.rs; have := h.arp
  omega

theorem LinkWorkLe.refl (eff : U64) (l : ArrayLink) : LinkWorkLe eff l l :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩

theorem LinkWorkLe.trans {eff : U64} {a b c : ArrayLink}
    (h1 : LinkWorkLe eff a b) (h2 : LinkWorkLe eff b c) : LinkWorkLe eff a c :=
  ⟨Nat.le_trans h2.owed h1.owed, Nat.le_trans h2.dad h1.dad,
   Nat.le_trans h2.ns h1.ns, Nat.le_trans h2.rs h1.rs,
   Nat.le_trans h2.arp h1.arp, h2.now.trans h1.now, h2.retrans.trans h1.retrans⟩

theorem LinkWorkLe.of_same_parts {eff : U64} {l l' : ArrayLink}
    (hOwed : l'.owed_len = l.owed_len)
    (hOwn : l'.nd.own = l.nd.own) (hOwnLen : l'.nd.own_len = l.nd.own_len)
    (hCache : l'.nd.cache = l.nd.cache) (hUnheld : l'.nd.ns_unheld = l.nd.ns_unheld)
    (hSolAt : l'.nd.solicit_at = l.nd.solicit_at) (hSol : l'.nd.solicitations = l.nd.solicitations)
    (hNb : l'.neighbours = l.neighbours)
    (hNow : l'.now = l.now) (hRetrans : l'.nd.retrans_ms = l.nd.retrans_ms) :
    LinkWorkLe eff l l' := by
  refine ⟨by rw [hOwed], ?_, ?_, ?_, ?_, hNow, hRetrans⟩
  · unfold dadAtCount; rw [hOwn, hOwnLen, hRetrans]
  · unfold nsAtCount nsSlotCanSend; rw [hCache, hUnheld, hRetrans]
  · unfold rsBurst; rw [hSolAt, hSol]
  · unfold arpAtCount; rw [hNb]

/-! ## Positive `retrans_ms` from all three Link relations -/

theorem topRel_retrans_pos {c : _root_.Link.Calls.Config} {l : ArrayLink} {ev hist}
    (rel : LinkLayerTop.TopRel c l ev hist) : 0 < l.nd.retrans_ms.val :=
  rel.choose_spec.2.2.1.retrans_bounds.1

theorem disabledV6EthRel_retrans_pos {c : _root_.Link.Calls.Config} {l : ArrayLink} {ev hist}
    (rel : LinkLayerDisabledV6Eth.DisabledV6EthRel c l ev hist) : 0 < l.nd.retrans_ms.val :=
  rel.choose_spec.2.2.shadow.retrans_bounds.1

theorem bareIpRel_retrans_pos {c : _root_.Link.Calls.Config} {l : ArrayLink} {ev hist}
    (rel : LinkLayerBareIp.BareIpRel c l ev hist) : 0 < l.nd.retrans_ms.val :=
  rel.choose_spec.2.2.s_retrans_pos

/-! ## Core ND helpers for `LinkWorkLe` -/

theorem queue_up_work_le (eff : U64) {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) : LinkWorkLe eff s s' := by
  unfold Link.queue_up at h
  split_ifs at h
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    have heq := (Prod.mk.inj (Library.ok_inj h)).2
    subst heq
    exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  · have heq := (Prod.mk.inj (Library.ok_inj h)).2
    subst heq
    exact LinkWorkLe.refl eff s

theorem owe_up_work_le (eff : U64) {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : LinkWorkLe eff s s' := by
  unfold Link.owe_up at h
  exact queue_up_work_le eff h

theorem give_up_place_work_le (eff : U64) {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) : LinkWorkLe eff s s' := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | resolving _ _ _ queue => exact queue_up_work_le eff queue
  | idle => exact LinkWorkLe.refl eff s

theorem routers_changed_work_le (eff : U64) {s s' : ArrayLink} {reason : U8}
    (h : discovery.Link.routers_changed Mem s reason = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.routers_changed at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · obtain ⟨⟨_, s1⟩, hqu, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have h1 := queue_up_work_le eff hqu
    split at h
    · have heq := Library.ok_inj h
      subst heq
      exact h1.trans (LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)
    · have heq := Library.ok_inj h
      subst heq
      exact h1
  · have heq := Library.ok_inj h
    subst heq
    exact LinkWorkLe.refl eff s

theorem pass_router_work_le (eff : U64) {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.pass_router Mem s router = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · have heq := Library.ok_inj h
    subst heq
    exact LinkWorkLe.refl eff s
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    exact (LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans
      (routers_changed_work_le eff h)

theorem remove_router_work_le (eff : U64) {s s' : ArrayLink} {router : U128}
    (h : discovery.Link.remove_router Mem s router = ok s') : LinkWorkLe eff s s' := by
  have hloop : ∀ (st st' : ArrayLink) (r : Usize) (changed : Bool),
      discovery.Link.remove_router_loop Mem st router r changed = ok st' →
      LinkWorkLe eff st st' := by
    intro st st' r changed hl
    delta discovery.Link.remove_router_loop at hl
    unfold discovery.Link.remove_router_loop.mutual at hl
    revert st r changed st'
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Bool → Result ArrayLink) =>
        ∀ st r changed st', f st r changed = ok st' → LinkWorkLe eff st st')
      (Lean.Order.admissible_pi_apply _ fun _ =>
        Lean.Order.admissible_pi_apply _ fun _ =>
        Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerArp.result_admissible_ok _)
      ?_
    intro f ih st r changed st' hl
    dsimp only at hl
    obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
    split at hl
    · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨⟨st1, c1⟩, hst1, hl⟩ := Library.bind_ok_inv hl
      simp only [Std.uncurry_apply_pair] at hl
      have h1 : LinkWorkLe eff st st1 := by
        split at hst1
        · obtain ⟨⟨_, _⟩, -, hst1⟩ := Library.bind_ok_inv hst1
          simp only [Std.uncurry_apply_pair] at hst1
          obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
          have heq := (Prod.mk.inj (Library.ok_inj hst1)).1
          subst heq
          exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        · have heq := (Prod.mk.inj (Library.ok_inj hst1)).1
          subst heq
          exact LinkWorkLe.refl eff st
      obtain ⟨r1, -, hl⟩ := Library.bind_ok_inv hl
      exact h1.trans (ih st1 r1 c1 st' hl)
    · split at hl
      · obtain ⟨n1, hn1, hl⟩ := Library.bind_ok_inv hl
        have hdrop : n1.own = st.nd.own ∧ n1.own_len = st.nd.own_len ∧
            n1.cache = st.nd.cache ∧ n1.ns_unheld = st.nd.ns_unheld ∧
            n1.solicit_at = st.nd.solicit_at ∧ n1.solicitations = st.nd.solicitations ∧
            n1.retrans_ms = st.nd.retrans_ms := by
          unfold nd.Nd.drop_router at hn1
          split_ifs at hn1
          · cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact (LinkWorkLe.of_same_parts rfl hdrop.1 hdrop.2.1 hdrop.2.2.1 hdrop.2.2.2.1
          hdrop.2.2.2.2.1 hdrop.2.2.2.2.2.1 rfl rfl hdrop.2.2.2.2.2.2).trans
          (routers_changed_work_le eff hl)
      · cases Library.ok_inj hl
        exact LinkWorkLe.refl eff st
  unfold discovery.Link.remove_router at h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · exact hloop s s' 0#usize false h

theorem pop_owed_work_le (eff : U64) {s s' : ArrayLink} {offset : Usize} {item : Owed}
    (h : Link.pop_owed Mem s offset = ok (item, s')) :
    LinkWorkLe eff s s' ∧ s'.owed_len.val + 1 = s.owed_len.val := by
  have keep := LinkEffect.pop_owed_keeps_parts Mem h
  have fields := LinkLayerResCap.pop_owed_fields h
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩, fields.2.2.2.1⟩
  · unfold dadAtCount; rw [fields.2.1]
  · unfold nsAtCount nsSlotCanSend; rw [fields.2.1]
  · unfold rsBurst; rw [fields.2.1]
  · unfold arpAtCount; rw [fields.1]
  · exact keep.eq .now (by decide)
  · rw [fields.2.1]

theorem drop_owed_na_to_work_le (eff : U64) {s s' : ArrayLink} {target : U128}
    (h : discovery.Link.drop_owed_na_to Mem s target = ok s') : LinkWorkLe eff s s' := by
  have hloop : ∀ (size : Usize) (st st' : ArrayLink) (k : Usize),
      discovery.Link.drop_owed_na_to_loop Mem st target size k = ok st' →
      LinkWorkLe eff st st' := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result ArrayLink) =>
        ∀ st k st', f st k = ok st' → LinkWorkLe eff st st')
      (Lean.Order.admissible_pi_apply _ fun _ =>
        Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerArp.result_admissible_ok _)
      ?_
    intro f ih st k st' hl
    dsimp only at hl
    split at hl
    · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨b, -, hl⟩ := Library.bind_ok_inv hl
      cases b with
      | true =>
        rw [ite_eq_left rfl] at hl
        obtain ⟨⟨_, st1⟩, hpop, hl⟩ := Library.bind_ok_inv hl
        simp only [Std.uncurry_apply_pair] at hl
        exact (pop_owed_work_le eff hpop).1.trans (ih st1 k st' hl)
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hl
        obtain ⟨k1, -, hl⟩ := Library.bind_ok_inv hl
        exact ih st k1 st' hl
    · cases Library.ok_inj hl
      exact LinkWorkLe.refl eff st
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨size, -, h⟩ := Library.bind_ok_inv h
  exact hloop size s s' 0#usize h

theorem fail_resolution6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.fail_resolution6 Mem s now address = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.fail_resolution6 at h
  obtain ⟨at_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨b, s1⟩, hqu, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have h1 := queue_up_work_le eff hqu
  split at h
  · obtain ⟨s2, hdrop, h⟩ := Library.bind_ok_inv h
    have h2 := drop_owed_na_to_work_le eff hdrop
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨s3, hs3, h⟩ := Library.bind_ok_inv h
    have h3 : LinkWorkLe eff s2 s3 := by
      split at hs3
      · obtain ⟨_, -, hs3⟩ := Library.bind_ok_inv hs3
        simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hs3
        obtain ⟨⟨row, put⟩, hidx, hs3⟩ := Library.bind_ok_inv hs3
        simp only [Std.uncurry_apply_pair] at hs3
        obtain ⟨s_sch, hsch, hs3⟩ := Library.bind_ok_inv hs3
        have hlen := s2.nd.cache.property
        have hlt : at_.val < s2.nd.cache.val.length := by
          obtain ⟨hbound, _⟩ := LinkLayerResCap.slice_index_mut_ok_bounds s2.nd.cache at_ row put hidx
          exact hbound
        have hget : s2.nd.cache.val[at_.val]? = some row :=
          (LinkLayerResCap.slice_index_mut_ok_bounds s2.nd.cache at_ row put hidx).2.1
        have hset : (arrayMutBack s2.nd.cache (put { row with deadline := _, failed := true })).val =
            s2.nd.cache.val.set at_.val { row with deadline := _, failed := true } :=
          (LinkLayerResCap.slice_index_mut_ok_bounds s2.nd.cache at_ row put hidx).2.2 _
        rw [LinkLayerNdCore.schedule_spec, ok.injEq] at hsch
        cases Library.ok_inj hs3
        subst hsch
        refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
        unfold nsAtCount
        change (arrayMutBack s2.nd.cache (put { row with deadline := _, failed := true })).val.countP
          (nsSlotCanSend eff s2) ≤ s2.nd.cache.val.countP (nsSlotCanSend eff s2)
        rw [hset]
        exact countP_set_le s2.nd.cache.val at_.val hget (fun ht => by
          unfold nsSlotCanSend at ht ⊢; exact ht)
      · cases Library.ok_inj hs3
        exact LinkWorkLe.refl eff s2
    exact (h1.trans (h2.trans h3)).trans (pass_router_work_le eff h)
  · cases Library.ok_inj h
    exact h1

theorem resolve_owed_na_work_le (eff : U64) {s s' : ArrayLink} {now : U64}
    {dest : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dest en = ok s') : LinkWorkLe eff s s' := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st st' : ArrayLink) (k : Usize),
      discovery.Link.resolve_owed_na_loop Mem st now dest link size k = ok st' →
      LinkWorkLe eff st st' := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result ArrayLink) =>
        ∀ st k st', f st k = ok st' → LinkWorkLe eff st st')
      (Lean.Order.admissible_pi_apply _ fun _ =>
        Lean.Order.admissible_pi_apply _ fun _ =>
        LinkLayerArp.result_admissible_ok _)
      ?_
    intro f ih st k st' hl
    dsimp only at hl
    split at hl
    · obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
      obtain ⟨item, -, hl⟩ := Library.bind_ok_inv hl
      cases item with
      | Arp _ =>
        obtain ⟨k1, -, hl⟩ := Library.bind_ok_inv hl
        exact ih st k1 st' hl
      | Nd out =>
        dsimp only at hl
        split at hl
        · obtain ⟨expired, -, hl⟩ := Library.bind_ok_inv hl
          cases expired with
          | true =>
            rw [ite_eq_left rfl] at hl
            obtain ⟨⟨_, st1⟩, hpop, hl⟩ := Library.bind_ok_inv hl
            simp only [Std.uncurry_apply_pair] at hl
            exact (pop_owed_work_le eff hpop).1.trans (ih st1 k st' hl)
          | false =>
            rw [ite_eq_right Bool.false_ne_true] at hl
            obtain ⟨⟨_, _⟩, -, hl⟩ := Library.bind_ok_inv hl
            simp only [Std.uncurry_apply_pair] at hl
            obtain ⟨_, -, hl⟩ := Library.bind_ok_inv hl
            obtain ⟨k1, -, hl⟩ := Library.bind_ok_inv hl
            exact (LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).trans
              (ih _ k1 st' hl)
        · obtain ⟨k1, -, hl⟩ := Library.bind_ok_inv hl
          exact ih st k1 st' hl
    · cases Library.ok_inj hl
      exact LinkWorkLe.refl eff st
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨size, -, h⟩ := Library.bind_ok_inv h
    exact hloop en.link size s s' 0#usize h

/-- Core monotonicity lemma for replacing slot `at_` in `nd.cache` after raising `ns_unheld`. -/
theorem nsAtCount_evict_set_le (eff : U64) (l : ArrayLink)
    (w : When) (at_ : Nat) (before next : nd.Neighbour6)
    (hget : l.nd.cache.val[at_]? = some before)
    (hUnheld : whenSpaced eff l.nd.retrans_ms.val w = true →
      whenSpaced eff l.nd.retrans_ms.val l.nd.ns_unheld = true)
    (hSlot : (if next.address = 0#u128 then whenSpaced eff l.nd.retrans_ms.val w
        else whenSpaced eff l.nd.retrans_ms.val next.ns_spaced_from) = true →
      nsSlotCanSend eff l before = true) :
    (l.nd.cache.val.set at_ next).countP
      (fun n => if n.address = 0#u128 then whenSpaced eff l.nd.retrans_ms.val w
        else whenSpaced eff l.nd.retrans_ms.val n.ns_spaced_from) ≤
      nsAtCount eff l := by
  let pNew : nd.Neighbour6 → Bool :=
    fun n => if n.address = 0#u128 then whenSpaced eff l.nd.retrans_ms.val w
      else whenSpaced eff l.nd.retrans_ms.val n.ns_spaced_from
  have hstep : ∀ (xs : List nd.Neighbour6) (i : Nat),
      xs[i]? = some before →
      (xs.set i next).countP pNew ≤ xs.countP (nsSlotCanSend eff l) := by
    intro xs
    induction xs with
    | nil => intro i hi; simp at hi
    | cons a xs ih =>
      intro i hi
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        simp only [List.set_cons_zero, List.countP_cons]
        have htail : xs.countP pNew ≤ xs.countP (nsSlotCanSend eff l) := by
          refine countP_le_of_imp xs (fun n _ hn => ?_)
          dsimp only [pNew] at hn
          unfold nsSlotCanSend
          split_ifs at hn ⊢
          · exact hUnheld hn
          · exact hn
        cases hpn : pNew next with
        | false =>
          cases nsSlotCanSend eff l a <;> simp <;> omega
        | true =>
          have hbef := hSlot hpn
          simp only [hbef, ↓reduceIte]
          omega
      | succ j =>
        simp only [List.getElem?_cons_succ] at hi
        simp only [List.set_cons_succ, List.countP_cons]
        have htail := ih j hi
        have hhead : (if pNew a = true then 1 else 0) ≤
            (if nsSlotCanSend eff l a = true then 1 else 0) := by
          cases hpa : pNew a with
          | false => simp
          | true =>
            have ha : nsSlotCanSend eff l a = true := by
              dsimp only [pNew] at hpa
              unfold nsSlotCanSend
              split_ifs at hpa ⊢
              · exact hUnheld hpa
              · exact hpa
            simp [ha]
        omega
  exact hstep l.nd.cache.val at_ hget

theorem finish_apply6_set_work_le (eff : U64) {s s' : ArrayLink} {now : U64}
    {at_ : Usize} {p : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at_ p = ok s') :
    s'.owed_len.val ≤ s.owed_len.val ∧
    s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧
    s'.nd.ns_unheld = s.nd.ns_unheld ∧
    s'.nd.solicit_at = s.nd.solicit_at ∧ s'.nd.solicitations = s.nd.solicitations ∧
    s'.neighbours = s.neighbours ∧ s'.now = s.now ∧ s'.nd.retrans_ms = s.nd.retrans_ms ∧
    ∃ p', s'.nd.cache.val = s.nd.cache.val.set at_.val p' ∧
      p'.address = p.address ∧ p'.ns_spaced_from = p.ns_spaced_from := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨⟨n, e, i1, i2, i3, s1⟩, hbr, h⟩ := Library.bind_ok_inv h
  have hbr_eq : n = s.nd := by
    split_ifs at hbr
    · obtain ⟨_, -, hbr⟩ := Library.bind_ok_inv hbr
      obtain ⟨⟨_, b1⟩, -, hbr⟩ := Library.bind_ok_inv hbr
      obtain ⟨⟨n1, _⟩, hn1, hbr⟩ := Library.bind_ok_inv hbr
      have hn1_eq : n1 = s.nd := by
        cases b1 with
        | true =>
          simp only [↓reduceIte] at hn1
          obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
          obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
          exact (Prod.mk.inj (Library.ok_inj hn1)).1.symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hn1
          exact (Prod.mk.inj (Library.ok_inj hn1)).1.symm
      simp only [Std.uncurry_apply_pair] at hbr
      have h1 := (Prod.mk.inj (Library.ok_inj hbr)).1
      exact h1.symm.trans hn1_eq
    · exact (Prod.mk.inj (Library.ok_inj hbr)).1.symm
  subst hbr_eq
  simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at h
  obtain ⟨sl3, hsl3, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, hc_val⟩ := LinkLayerResCap.slice_update_ok_bounds s.nd.cache at_ _ sl3 hsl3
  obtain ⟨s_sch, hsch, h⟩ := Library.bind_ok_inv h
  rw [LinkLayerNdCore.schedule_spec, ok.injEq] at hsch
  obtain ⟨b1, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
  have hs2_eq : s2.owed_len = s_sch.owed_len ∧ s2.nd = s_sch.nd ∧
      s2.neighbours = s_sch.neighbours ∧ s2.now = s_sch.now := by
    cases b1 with
    | true =>
      simp only [↓reduceIte] at hs2
      cases Library.ok_inj hs2
      exact ⟨rfl, rfl, rfl, rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hs2
      obtain ⟨_, -, hs2⟩ := Library.bind_ok_inv hs2
      obtain ⟨_, -, hs2⟩ := Library.bind_ok_inv hs2
      rw [LinkLayerNdCore.schedule_spec, ok.injEq] at hs2
      subst hs2
      exact ⟨rfl, rfl, rfl, rfl⟩
  have hres := resolve_owed_na_work_le eff h
  have hresFields := LinkLayerResCap.resolve_owed_na_fields h
  refine ⟨by
      have h1 := hres.owed
      rw [hs2_eq.1, ← hsch] at h1
      exact h1,
    by rw [hresFields.2.1, hs2_eq.2.1, ← hsch],
    by rw [hresFields.2.1, hs2_eq.2.1, ← hsch],
    by rw [hresFields.2.1, hs2_eq.2.1, ← hsch],
    by rw [hresFields.2.1, hs2_eq.2.1, ← hsch],
    by rw [hresFields.2.1, hs2_eq.2.1, ← hsch],
    by rw [hresFields.1, hs2_eq.2.2.1, ← hsch],
    by rw [hres.now, hs2_eq.2.2.2, ← hsch],
    by rw [hres.retrans, hs2_eq.2.1, ← hsch],
    ⟨{ p with since := i1, deadline := i2, sent := i3, want_ns := s1 }, ?_, rfl, rfl⟩⟩
  rw [hresFields.2.1, hs2_eq.2.1, ← hsch]
  exact hc_val

end StackGlue.Poll
