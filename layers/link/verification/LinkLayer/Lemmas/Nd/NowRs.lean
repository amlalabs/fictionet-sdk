import FictionetLayerLink
import LinkLayer.Effect.Discovery.Apply6
import LinkLayer.Effect.Discovery.GiveUpPlace
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Core.Results

/-! # Calls that keep the link's clock and its Router Solicitation fields

`queue_up`, `owe_up`, `pop_owed`, `owe`, `schedule`, `note_ns_evicted`,
`remove_router`, `drop_owed_na_to` and `drop_owed_na` leave the link's
clock (`now`) and the five Router Solicitation scheduling fields
(`rsFields`) as they were; `drop_router` and `set_dest` keep the fields.
Shared by the top-level proofs (`Top/Deps/Now`) and the effect files that
read these calls. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkLayerTop

private theorem bind_ok_elim {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | vis _ _ => simp [hm] at h
  | div => simp [hm] at h
  | ret x => exact ⟨x, rfl, by simpa [hm] using h⟩

/-- The 5 Router Solicitation scheduling fields of `ArrayNd`. -/
def rsFields (n : ArrayNd) : U8 × U64 × U64 × U64 × When :=
  (n.solicitations, n.solicit_at, n.enabled_at, n.rs_delay, n.last_rs)

/-- Exact `solicit_at` invariant matching `discovery.rs`: whenever Router Solicitation is
scheduled (`solicit_at ≠ U64.MAX`), `solicit_at` equals `activeAt (enabled_at + rs_delay)`
before the first RS, or `activeAt (last_rs + 4000)` after the 1st/2nd RS. -/
def SolicitAtInv (s : ArrayLink) : Prop :=
  s.nd.solicit_at ≠ core.num.U64.MAX →
    (s.nd.solicitations = 0#u8 ∧
      s.nd.solicit_at.val = activeAt (s.nd.enabled_at.val + s.nd.rs_delay.val)) ∨
    (0 < s.nd.solicitations.val ∧ s.nd.solicitations.val < 3 ∧
      ∃ l : U64, s.nd.last_rs = .At l ∧
        s.nd.solicit_at.val = activeAt (l.val + 4000))

theorem solicitAtInv_of_rsFields {s s' : ArrayLink} (h : rsFields s'.nd = rsFields s.nd)
    (hsol : SolicitAtInv s) : SolicitAtInv s' := by
  unfold rsFields at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  intro hne
  rw [h1, h2, h3, h4, h5]
  exact hsol (h2 ▸ hne)

theorem solicitAtInv_tick {s : ArrayLink} (hsol : SolicitAtInv s) (now' : U64) :
    SolicitAtInv { s with now := now' } := hsol

theorem bind_pair_ok_elim {α₁ α₂ β : Type} {m : Result (α₁ × α₂)} {f : α₁ → α₂ → Result β} {y : β}
    (h : (do let (a, b) ← m; f a b) = ok y) : ∃ a b, m = ok (a, b) ∧ f a b = ok y := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_elim h
  exact ⟨a, b, hm, hf⟩

abbrev LinkTuple38 :=
  Medium × Usize × U32 × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array U32 4#usize × Usize × Usize × Std.Array Neighbour 8#usize × Usize × NeighbourHint × U64 × U64 × U64 × Std.Array nd.Own 4#usize × Usize ×
    Std.Array nd.Neighbour6 8#usize × Std.Array nd.Router6 2#usize × U64 × U64 × U64 ×
    U8 × U32 × U8 × U8 × U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 ×
    fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 × U64 × U128 × Usize × Std.Array nd.Dest6 8#usize ×
    nd.Enabled × U64 × U64 × When × When × Usize × Std.Array Owed 8#usize × Usize ×
    Usize × Std.Array OwedUp 32#usize × Usize × Usize × Usize × U64 × U64 × U64 × When × When × When

def tuple17NowRs (r : LinkLayerNdCore.LinkStateFields) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, n, _, _, _, _, _, _, _, now_v, _, _, _) := r
  (now_v, rsFields n)

def tuple38NowRs (r : LinkTuple38) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i9, i10, _, _, _, _, _, _, _, i13, i14, w, _, _, _, _, _, _, _, _, _, i20, _, _, _) := r
  (i20, (i9, i10, i13, i14, w))

private theorem result_le_ok {α : Type} {t : Result α} {y : α}
    (hle : @Lean.Order.PartialOrder.rel (Result α) _ t (ok y)) :
    t = .div ∨ t = ok y := by
  open Aeneas.Data.Coinductive in
  let headOf : (PF.P (ITreeF RustEffect α)).Obj (CoInd (ITreeF RustEffect α)) → (PF.P (ITreeF RustEffect α)).In
    | PFunctor.Obj.obj i _ => i
  cases ht : t with
  | div => exact Or.inl rfl
  | ret x =>
    rw [ht] at hle
    have hle' : CoInd.le (ITreeF RustEffect α) (ITree.ret x) (ITree.ret y) := hle
    rw [CoInd.le.eq_1] at hle'
    rcases hle' with h | hcoh
    · exfalso
      have h1 := congrArg (fun z => z.approx 1) h
      dsimp [ITree.ret, ITree.fold, CoInd.bot, cofix, CoInd.fold, CoInd.approx, PF.map, default] at h1
      cases h1
    · right
      cases hcoh; rename_i h1 h2
      have hxy := (congrArg headOf h1).trans (congrArg headOf h2).symm
      simp [headOf, ITree.ret, ITree.fold, CoInd.unfold, CoInd.fold, PF.unpack, PF.pack, PF.map] at hxy
      cases hxy; rfl
  | vis e k =>
    exfalso
    rw [ht] at hle
    have hle' : CoInd.le (ITreeF RustEffect α)
        (ITree.vis (E := RustEffect) e (fun o => by unfold Result at k; exact k o)) (ITree.ret y) := hle
    rw [CoInd.le.eq_1] at hle'
    rcases hle' with h | hcoh
    · have h1 := congrArg (fun z => z.approx 1) h
      dsimp [ITree.vis, ITree.fold, CoInd.bot, cofix, CoInd.fold, CoInd.approx, PF.map, default] at h1
      cases h1
    · cases hcoh; rename_i h1 h2
      have hxy := (congrArg headOf h1).trans (congrArg headOf h2).symm
      simp [headOf, ITree.ret, ITree.vis, ITree.fold, CoInd.unfold, CoInd.fold, PF.unpack, PF.pack, PF.map] at hxy

theorem result_admissible_ok {α : Type} (P : α → Prop) :
    Lean.Order.admissible (fun r : Result α => ∀ y, r = ok y → P y) := by
  open Aeneas.Data.Coinductive in
  let headOf : (PF.P (ITreeF RustEffect α)).Obj (CoInd (ITreeF RustEffect α)) → (PF.P (ITreeF RustEffect α)).In
    | PFunctor.Obj.obj i _ => i
  intro c hc hall y hy
  by_cases hne : ∃ t, c t ∧ t ≠ .div
  · obtain ⟨t, hct, htne⟩ := hne
    have hsup : @Lean.Order.PartialOrder.rel (Result α) _ t (Lean.Order.CCPO.csup hc) :=
      ((Lean.Order.CCPO.csup_spec hc (Lean.Order.CCPO.csup hc)).mp
        Lean.Order.PartialOrder.rel_refl) t hct
    rw [hy] at hsup
    rcases result_le_ok hsup with rfl | rfl
    · exact absurd rfl htne
    · exact hall (ok y) hct y rfl
  · exfalso
    have hbot : ∀ t, c t → @Lean.Order.PartialOrder.rel (Result α) _ t .div := by
      intro t hct
      have : t = .div := by by_contra h; exact hne ⟨t, hct, h⟩
      rw [this]
    have hle := (Lean.Order.CCPO.csup_spec hc .div).mpr hbot
    rw [hy] at hle
    have hle' : CoInd.le (ITreeF RustEffect α) (ITree.ret y) (ITree.div : ITree RustEffect α) := hle
    rw [CoInd.le.eq_1] at hle'
    rcases hle' with h | hcoh
    · have h1 := congrArg (fun z => z.approx 1) h
      dsimp [ITree.ret, ITree.fold, CoInd.bot, cofix, CoInd.fold, CoInd.approx, PF.map, default] at h1
      cases h1
    · cases hcoh; rename_i h1 h2
      have hxy := (congrArg headOf h1).trans (congrArg headOf h2).symm
      simp [headOf, ITree.ret, ITree.div, ITree.fold, CoInd.unfold, CoInd.fold, PF.unpack, PF.pack, PF.map] at hxy

theorem queue_up_now_rs {s s' : ArrayLink} {item : OwedUp} {limit : Usize} {b : Bool}
    (h : Link.queue_up Mem s item limit = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.queue_up at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

theorem owe_up_now_rs {s s' : ArrayLink} {item : OwedUp} {b : Bool}
    (h : Link.owe_up Mem s item = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.owe_up at h
  exact queue_up_now_rs h

theorem pop_owed_now_rs {s s' : ArrayLink} {off : Usize} {item : Owed}
    (h : Link.pop_owed Mem s off = ok (item, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.pop_owed at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

theorem owe_now_rs {s s' : ArrayLink} {item : Owed} {b : Bool}
    (h : Link.owe Mem s item = ok (b, s')) : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.owe at h
  obtain ⟨_, _, -, h⟩ := bind_pair_ok_elim h
  dsimp only at h
  split at h
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩
  · rw [ok.injEq, Prod.mk.injEq] at h; rw [← h.2]; exact ⟨rfl, rfl⟩

theorem schedule_now_rs {s s' : ArrayLink} {at' : U64}
    (h : Link.schedule Mem s at' = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold Link.schedule at h
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩)

theorem note_ns_evicted_now_rs {s s' : ArrayLink} {w : When}
    (h : discovery.Link.note_ns_evicted Mem s w = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.note_ns_evicted at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩

theorem drop_router_rs {n n' : ArrayNd} {r : U128}
    (h : nd.Nd.drop_router Mem n r = ok n') : rsFields n' = rsFields n := by
  unfold nd.Nd.drop_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; rfl

theorem set_dest_rs {n n' : ArrayNd} {dst hop : U128}
    (h : nd.Nd.set_dest Mem n dst hop = ok n') : rsFields n' = rsFields n := by
  unfold nd.Nd.set_dest at h
  simp only [array_as_ref_eq, Std.bind_ok] at h
  split_ifs at h
  · rw [ok.injEq] at h; rw [← h]
  · rw [ok.injEq] at h; rw [← h]
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]; rfl

theorem owe_parameters_now_rs {s s' : ArrayLink}
    (h : discovery.Link.owe_parameters Mem s = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.owe_parameters at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨_, _⟩, howe, h⟩ := bind_ok_elim h
  simp only [uncurry_apply_pair] at h
  have kept := owe_up_now_rs howe
  split at h <;> (rw [ok.injEq] at h; rw [← h]; exact kept)

theorem routers_changed_now_rs {s s' : ArrayLink} {count : U64}
    (h : discovery.Link.routers_changed Mem s count = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.routers_changed at h
  simp only [lift, Std.bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · have kept := owe_parameters_now_rs h
    exact kept
  · rw [ok.injEq] at h; rw [← h]
    exact ⟨rfl, rfl⟩

theorem remove_router_now_rs {s s' : ArrayLink} {r : U128}
    (h : discovery.Link.remove_router Mem s r = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨n1, hdrop, h⟩ := bind_ok_elim h
    obtain ⟨hnow, hrs⟩ := routers_changed_now_rs h
    have dropRs := drop_router_rs hdrop
    exact ⟨hnow, hrs.trans dropRs⟩

/-- `pass_router` keeps the Router Solicitation fields. -/
theorem pass_router_now_rs {s s' : ArrayLink} {r : U128}
    (h : discovery.Link.pass_router Mem s r = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.pass_router at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨_, -, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    have changed := routers_changed_now_rs h
    exact changed

/-- `router_lifetime` keeps the Router Solicitation fields. -/
theorem router_lifetime_rs {s2 s3 : ArrayLink} {t : U64} {r : U128} {lifetime : U16}
    (hrl : discovery.Link.router_lifetime Mem s2 t r lifetime = ok s3) :
    rsFields s3.nd = rsFields s2.nd := by
  unfold discovery.Link.router_lifetime at hrl
  obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
  split at hrl
  · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    split at hrl
    · obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨n1, hd1, hrl⟩ := bind_ok_elim hrl
      have routerRs := routers_changed_now_rs hrl
      have dropRs := drop_router_rs hd1
      exact routerRs.2.trans dropRs
    · rw [ok.injEq] at hrl; rw [← hrl]
  · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
    split at hrl
    · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
      split at hrl
      · rw [ok.injEq] at hrl; rw [← hrl]
      · obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨_, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨n1, hn1, hrl⟩ := bind_ok_elim hrl
        have h1 : rsFields n1 = rsFields s2.nd := by
          split at hn1
          · exact drop_router_rs hn1
          · rw [ok.injEq] at hn1; rw [← hn1]
        obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
        obtain ⟨next, hupdated, hrl⟩ := bind_ok_elim hrl
        have hnext : rsFields next.nd = rsFields n1 := (routers_changed_now_rs hupdated).2
        exact (schedule_now_rs hrl).2.trans (hnext.trans h1)
    · obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨⟨_, _⟩, -, hrl⟩ := bind_ok_elim hrl
      obtain ⟨next, hupdated, hrl⟩ := bind_ok_elim hrl
      have hnext : rsFields next.nd = rsFields s2.nd := by
        rw [ok.injEq] at hupdated; rw [← hupdated]
        rfl
      exact (schedule_now_rs hrl).2.trans hnext

theorem drop_owed_na_to_now_rs {s s' : ArrayLink} {dst : U128}
    (h : discovery.Link.drop_owed_na_to Mem s dst = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_to_loop Mem st dst size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.drop_owed_na_to_loop
    unfold discovery.Link.drop_owed_na_to_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        have hp := pop_owed_now_rs hpop
        exact (ih st1 k res hres).trans (Prod.ext hp.1 hp.2)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na_to at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n_v, _, _, _, _, _, _, _, now_v, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

theorem drop_owed_na_now_rs {s s' : ArrayLink} {addr : U128}
    (h : discovery.Link.drop_owed_na Mem s addr = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.drop_owed_na_loop Mem st addr size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro size
    delta discovery.Link.drop_owed_na_loop
    unfold discovery.Link.drop_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      split at hres
      · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
        have hp := pop_owed_now_rs hpop
        exact (ih st1 k res hres).trans (Prod.ext hp.1 hp.2)
      · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.drop_owed_na at h
  obtain ⟨sl, -, h⟩ := bind_ok_elim h
  obtain ⟨res, hlp, h⟩ := bind_ok_elim h
  have hn := hloop (Slice.len sl) s 0#usize res hlp
  rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n_v, _, _, _, _, _, _, _, now_v, _, _⟩
  rw [← ok.injEq.mp h]
  exact Prod.mk.inj hn

private theorem resolve_owed_na_now_rs {s s' : ArrayLink} {now : U64} {dst : U128} {en : nd.Entry}
    (h : discovery.Link.resolve_owed_na Mem s now dst en = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have hloop : ∀ (link : Std.Array U8 6#usize) (size : Usize) (st : ArrayLink) (k : Usize) (res : LinkLayerNdCore.LinkStateFields),
      discovery.Link.resolve_owed_na_loop Mem st now dst link size k = ok res →
      tuple17NowRs res = (st.now, rsFields st.nd) := by
    intro link size
    delta discovery.Link.resolve_owed_na_loop
    unfold discovery.Link.resolve_owed_na_loop.mutual
    refine Lean.Order.fix_induct _
      (motive := fun (f : ArrayLink → Usize → Result LinkLayerNdCore.LinkStateFields) =>
        ∀ st k res, f st k = ok res → tuple17NowRs res = (st.now, rsFields st.nd))
      (Lean.Order.admissible_pi_apply _ fun (st : ArrayLink) => Lean.Order.admissible_pi_apply _ fun _ =>
        result_admissible_ok (fun res : LinkLayerNdCore.LinkStateFields => tuple17NowRs res = (st.now, rsFields st.nd)))
      ?_
    intro f ih st k res hres
    dsimp only at hres
    split at hres
    · obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨_, -, hres⟩ := bind_ok_elim hres
      obtain ⟨item, -, hres⟩ := bind_ok_elim hres
      cases item with
      | Arp _ =>
        obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
        exact ih st k1 res hres
      | Nd _ =>
        dsimp only at hres
        split at hres
        · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
          split at hres
          · obtain ⟨_, st1, hpop, hres⟩ := bind_pair_ok_elim hres
            have hp := pop_owed_now_rs hpop
            exact (ih st1 k res hres).trans (Prod.ext hp.1 hp.2)
          · obtain ⟨_, _, -, hres⟩ := bind_pair_ok_elim hres
            obtain ⟨_, -, hres⟩ := bind_ok_elim hres
            obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
            have hr := ih _ k1 res hres
            exact hr
        · obtain ⟨k1, -, hres⟩ := bind_ok_elim hres
          exact ih st k1 res hres
    · rw [ok.injEq] at hres; rw [← hres]; rfl
  unfold discovery.Link.resolve_owed_na at h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨sl, -, h⟩ := bind_ok_elim h
    obtain ⟨res, hlp, h⟩ := bind_ok_elim h
    have hn := hloop en.link (Slice.len sl) s 0#usize res hlp
    rcases res with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, n_v, _, _, _, _, _, _, _, now_v, _, _⟩
    rw [← ok.injEq.mp h]
    exact Prod.mk.inj hn

private theorem finish_apply6_now_rs {s s' : ArrayLink} {now : U64} {at' : Usize} {pl : nd.Neighbour6}
    (h : discovery.Link.finish_apply6 Mem s now at' pl = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.finish_apply6 at h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨⟨n0, _, _, _, _, _⟩, hn0, h⟩ := bind_ok_elim h
  have hn0_rs : rsFields n0 = rsFields s.nd := by
    split at hn0
    · obtain ⟨_, -, hn0⟩ := bind_ok_elim hn0
      obtain ⟨⟨_, _⟩, -, hn0⟩ := bind_ok_elim hn0
      obtain ⟨n1, _, hn1, hn0⟩ := bind_pair_ok_elim hn0
      have hn1_eq : n1 = s.nd := by
        split at hn1
        · obtain ⟨_, -, hn1⟩ := bind_ok_elim hn1
          obtain ⟨_, -, hn1⟩ := bind_ok_elim hn1
          rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
        · rw [ok.injEq, Prod.mk.injEq] at hn1; exact hn1.1.symm
      rw [ok.injEq, Prod.mk.injEq] at hn0; rw [← hn0.1, hn1_eq]
    · rw [ok.injEq, Prod.mk.injEq] at hn0; rw [← hn0.1]
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s1, hsc1, h⟩ := bind_ok_elim h
  obtain ⟨_, -, h⟩ := bind_ok_elim h
  obtain ⟨s2, hs2, h⟩ := bind_ok_elim h
  have h1 : s1.now = s.now ∧ rsFields s1.nd = rsFields s.nd := by
    have := schedule_now_rs hsc1
    exact ⟨this.1, (by simpa [rsFields] using this.2 : rsFields s1.nd = rsFields n0).trans hn0_rs⟩
  have h2 : s2.now = s1.now ∧ rsFields s2.nd = rsFields s1.nd := by
    split at hs2
    · rw [ok.injEq] at hs2; rw [← hs2]; exact ⟨rfl, rfl⟩
    · obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      obtain ⟨_, -, hs2⟩ := bind_ok_elim hs2
      exact schedule_now_rs hs2
  have h3 := resolve_owed_na_now_rs h
  exact ⟨h3.1.trans (h2.1.trans h1.1), h3.2.trans (h2.2.trans h1.2)⟩

private theorem fail_resolution6_now_rs {s s' : ArrayLink} {now : U64} {addr : U128}
    (run : discovery.Link.fail_resolution6 Mem s now addr = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.fail_resolution6 at run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨ndState, _, read, run⟩ := bind_pair_ok_elim run
  have ndEq : ndState = s.nd := by
    split at read
    · obtain ⟨_, -, read⟩ := bind_ok_elim read
      obtain ⟨_, -, read⟩ := bind_ok_elim read
      exact (Prod.mk.inj (Library.ok_inj read)).1.symm
    · exact (Prod.mk.inj (Library.ok_inj read)).1.symm
  subst ndState
  obtain ⟨_, -, run⟩ := bind_ok_elim run
  obtain ⟨_, queued, append, run⟩ := bind_pair_ok_elim run
  have appended := queue_up_now_rs append
  split at run
  · obtain ⟨kept, drop, run⟩ := bind_ok_elim run
    have dropped := drop_owed_na_to_now_rs drop
    obtain ⟨_, -, run⟩ := bind_ok_elim run
    obtain ⟨marked, mark, run⟩ := bind_ok_elim run
    have passed := pass_router_now_rs run
    have markedRs : marked.now = kept.now ∧ rsFields marked.nd = rsFields kept.nd := by
      split at mark
      · obtain ⟨_, -, mark⟩ := bind_ok_elim mark
        obtain ⟨_, -, mark⟩ := bind_ok_elim mark
        obtain ⟨_, _, -, mark⟩ := bind_pair_ok_elim mark
        obtain ⟨_, _, -, mark⟩ := bind_pair_ok_elim mark
        have scheduled := schedule_now_rs mark
        exact scheduled
      · rw [← ok.injEq.mp mark]
        exact ⟨rfl, rfl⟩
    exact ⟨passed.1.trans (markedRs.1.trans (dropped.1.trans appended.1)),
      passed.2.trans (markedRs.2.trans (dropped.2.trans appended.2))⟩
  · rw [← ok.injEq.mp run]
    exact appended

private theorem give_up_place_now_rs {s s' : ArrayLink} {ev : nd.Neighbour6} {b : Bool}
    (h : discovery.Link.give_up_place Mem s ev = ok (b, s')) :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  cases (LinkEffect.give_up_place_effect Mem s ev b s').mp h with
  | resolving _ _ _ queue => exact queue_up_now_rs queue
  | idle => exact ⟨rfl, rfl⟩

theorem apply6_now_rs {s s' : ArrayLink} {now : U64} {addr : U128}
    {after1 : Option nd.Entry} {act : nd.Actions} {conf : discovery.Confirmed}
    (h : discovery.Link.apply6 Mem s now addr after1 act conf = ok s') :
    s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  have chain {firstState middle last : ArrayLink}
      (earlier : middle.now = firstState.now ∧ rsFields middle.nd = rsFields firstState.nd)
      (later : last.now = middle.now ∧ rsFields last.nd = rsFields middle.nd) :
      last.now = firstState.now ∧ rsFields last.nd = rsFields firstState.nd :=
    ⟨later.1.trans earlier.1, later.2.trans earlier.2⟩
  have routersKeepClock {s1 : ArrayLink}
      (routers : LinkEffect.Apply6Routers Mem s addr act.routers s1) :
      s1.now = s.now ∧ rsFields s1.nd = rsFields s.nd := by
    cases routers with
    | keep => exact ⟨rfl, rfl⟩
    | remove _ run => exact remove_router_now_rs run
  have evictionKeepsClock {before after : ArrayLink} {fresh : Bool} {row : nd.Neighbour6}
      (eviction : LinkEffect.Apply6Evict Mem before fresh row after) :
      after.now = before.now ∧ rsFields after.nd = rsFields before.nd := by
    cases eviction with
    | keep => exact ⟨rfl, rfl⟩
    | note _ _ giveUp note =>
      exact chain (give_up_place_now_rs giveUp) (note_ns_evicted_now_rs note)
  cases (LinkEffect.apply6_effect Mem s now addr after1 act conf s').mp h with
  | unreachable routers _ fail =>
    exact chain (routersKeepClock routers) (fail_resolution6_now_rs fail)
  | kept settle rest =>
    have routerStep := routersKeepClock settle.routers
    cases rest with
    | absent _ | full _ _ _ => exact routerStep
    | exhaustedFresh | exhaustedUpdate => exact routerStep
    | forget _ _ _ note _ _ =>
      simpa [rsFields] using chain routerStep (note_ns_evicted_now_rs note)
    | evictRefused _ _ _ _ _ _ _ _ _ giveUp => exact chain routerStep (give_up_place_now_rs giveUp)
    | fresh _ _ _ _ place | update _ place =>
      have finished := finish_apply6_now_rs place.finish
      have allocated := LinkEffect.resolution_for_state Mem place.allocation
      rw [allocated] at finished
      exact chain (chain routerStep (evictionKeepsClock place.evict)) finished

end LinkLayerTop
