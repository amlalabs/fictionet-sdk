import FictionetLayerLink
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.Nd.Core.DadTimerSpec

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

theorem bind_pair_ok_elim {α₁ α₂ β : Type} {m : Result (α₁ × α₂)} {f : α₁ → α₂ → Result β} {y : β}
    (h : (do let (a, b) ← m; f a b) = ok y) : ∃ a b, m = ok (a, b) ∧ f a b = ok y := by
  obtain ⟨⟨a, b⟩, hm, hf⟩ := bind_ok_elim h
  exact ⟨a, b, hm, hf⟩

abbrev LinkTuple38 :=
  Medium × Usize × U32 × Std.Array U8 6#usize × Std.Array U32 4#usize × Usize ×
    Std.Array U32 4#usize × Usize × Usize × Std.Array Neighbour 8#usize × Usize × NeighbourHint × U64 × U64 × Std.Array nd.Own 4#usize × Usize ×
    Std.Array nd.Neighbour6 8#usize × Std.Array nd.Router6 2#usize × U64 × U64 × U64 ×
    U8 × U32 × U8 × U8 × U64 × fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 ×
    fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20 × U64 × Std.Array nd.Dest6 8#usize ×
    nd.Enabled × U64 × U64 × When × When × Usize × Std.Array Owed 8#usize × Usize ×
    Usize × Std.Array OwedUp 32#usize × Usize × Usize × Usize × U64 × U64 × U64 × When × When × When

def tuple17NowRs (r : LinkLayerNdCore.LinkStateFields) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, n, _, _, _, _, _, _, _, now_v, _, _, _) := r
  (now_v, rsFields n)

def tuple38NowRs (r : LinkTuple38) : U64 × (U8 × U64 × U64 × U64 × When) :=
  let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, i9, i10, _, _, _, _, _, i13, i14, w, _, _, _, _, _, _, _, _, _, i20, _, _, _) := r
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

theorem remove_router_now_rs {s s' : ArrayLink} {r : U128}
    (h : discovery.Link.remove_router Mem s r = ok s') : s'.now = s.now ∧ rsFields s'.nd = rsFields s.nd := by
  unfold discovery.Link.remove_router at h
  split at h
  · rw [ok.injEq] at h; rw [← h]; exact ⟨rfl, rfl⟩
  · obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨⟨_, _⟩, -, h⟩ := bind_ok_elim h
    obtain ⟨n1, hdrop, h⟩ := bind_ok_elim h
    obtain ⟨_, -, h⟩ := bind_ok_elim h
    rw [ok.injEq] at h; rw [← h]
    exact ⟨rfl, by simpa [rsFields] using drop_router_rs hdrop⟩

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

end LinkLayerTop
