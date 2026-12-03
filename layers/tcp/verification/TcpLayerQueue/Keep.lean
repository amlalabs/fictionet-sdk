import TcpLayerArrive

/-! # Host steps that leave the reset queue alone

The reset queue is the owed arena and its ring (`owed`, `owed_start`,
`owed_len`). Only `owe_with_ts`, `owe_cookie` and `take_owed` write it; the
listener, cookie and flow-table steps the native batch added to `arrive`
and `listen` never do. `Kept s s'` says the step from `s` to `s'` left the
three fields as they were; `TcpLayerQueue` turns it into its `QueueOk`.

The listener and flow loops are `partial_fixpoint` definitions; their
lemmas go by `fixpoint_induct`, with `returns_admissible` for the
admissibility side goal. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerQueueKeep

open TcpLayerArrive (bind_ok_inv ok_inj)

section
unseal Result

theorem returns_admissible {α : Type} (value : α) (property : Prop) :
    Lean.Order.admissible (fun call : Result α => call = ok value → property) := by
  intro chain isChain proved returns
  exact proved _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem (c := chain) (value := value) isChain
    returns) rfl

end

/-- The admissibility side goal of `fixpoint_induct` for a property of what
a one-argument loop returns. -/
theorem ok_admissible1 {A R : Type} (Q : A → R → Prop) :
    Lean.Order.admissible (fun loop : A → Result R => ∀ a r, loop a = ok r → Q a r) := by
  repeat' (apply Lean.Order.admissible_pi; intro)
  rename_i a r
  apply Lean.Order.admissible_apply (x := a) (P := fun _ (c : Result R) => c = ok r → Q a r)
  apply returns_admissible

/-- The same for a two-argument loop. -/
theorem ok_admissible2 {A B R : Type} (Q : A → B → R → Prop) :
    Lean.Order.admissible (fun loop : A → B → Result R => ∀ a b r, loop a b = ok r → Q a b r) := by
  repeat' (apply Lean.Order.admissible_pi; intro)
  rename_i a b r
  apply Lean.Order.admissible_apply (x := a) (P := fun _ (g : B → Result R) => g b = ok r → Q a b r)
  apply Lean.Order.admissible_apply (x := b) (P := fun _ (c : Result R) => c = ok r → Q a b r)
  apply returns_admissible

section host
variable {M Bf Rn Rw Ow Ls : Type} {mem : memory.Memory M Bf Rn Rw Ow Ls}

/-- The step from `s` to `s'` left the reset queue's three fields as they were. -/
abbrev Kept (s s' : Tcp M Bf Rn Rw Ow Ls) : Prop :=
  s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len

theorem Kept.rfl' (s : Tcp M Bf Rn Rw Ow Ls) : Kept s s := ⟨rfl, rfl, rfl⟩

theorem Kept.trans {s s1 s2 : Tcp M Bf Rn Rw Ow Ls} (a : Kept s s1) (b : Kept s1 s2) :
    Kept s s2 := ⟨b.1.trans a.1, b.2.1.trans a.2.1, b.2.2.trans a.2.2⟩

theorem refile_all_kept (s s' : Tcp M Bf Rn Rw Ow Ls)
    (h : Tcp.refile_all mem s = ok s') : Kept s s' := by
  unfold Tcp.refile_all at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  have e := ok_inj h; subst e; exact Kept.rfl' s

theorem find_after_kept (s : Tcp M Bf Rn Rw Ow Ls) (first : Usize)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) o s'
    (h : Tcp.find_after mem s first net sp dp = ok (o, s')) : Kept s s' := by
  unfold Tcp.find_after at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
  · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    split at h
    · obtain ⟨s1, h1, h⟩ := bind_ok_inv h
      have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact refile_all_kept s s1 h1
    · split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s)

theorem find_for_kept (s : Tcp M Bf Rn Rw Ow Ls)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) o s'
    (h : Tcp.find_for mem s net sp dp = ok (o, s')) : Kept s s' := by
  unfold Tcp.find_for at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨o0, _, h⟩ := bind_ok_inv h
  cases o0 with
  | none => exact find_after_kept _ _ _ _ _ _ _ h
  | some row =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
    · exact find_after_kept _ _ _ _ _ _ _ h

theorem unlink_later_kept (s s' : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) (chain : U32)
    (h : Tcp.unlink_later mem s at' chain = ok s') : Kept s s' := by
  unfold Tcp.unlink_later at h
  iterate 5 obtain ⟨_, _, h⟩ := bind_ok_inv h
  have e := ok_inj h; subst e; exact Kept.rfl' s

theorem link_later_kept (s s' : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) (chain : U32)
    (h : Tcp.link_later mem s at' chain = ok s') : Kept s s' := by
  unfold Tcp.link_later at h
  iterate 4 obtain ⟨_, _, h⟩ := bind_ok_inv h
  obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
  simp only [uncurry] at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  split at h
  · obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    cases o <;> (have e := ok_inj h; subst e; exact Kept.rfl' s)
  · obtain ⟨⟨o, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    cases o1 with
    | none => have e := ok_inj h; subst e; exact Kept.rfl' s
    | some _ =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      have e := ok_inj h; subst e; exact Kept.rfl' s

theorem file_kept (s s' : Tcp M Bf Rn Rw Ow Ls) (at' : Usize)
    (h : Tcp.file mem s at' = ok s') : Kept s s' := by
  unfold Tcp.file at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => have e := ok_inj h; subst e; exact Kept.rfl' s
  | some row =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · have e := ok_inj h; subst e; exact Kept.rfl' s
      · obtain ⟨s1, h1, h⟩ := bind_ok_inv h
        have k1 : Kept s s1 := by
          split at h1
          · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
            obtain ⟨_, _, h1⟩ := bind_ok_inv h1
            obtain ⟨_, _, h1⟩ := bind_ok_inv h1
            split at h1
            · obtain ⟨_, _, h1⟩ := bind_ok_inv h1
              obtain ⟨_, _, h1⟩ := bind_ok_inv h1
              have e := ok_inj h1; subst e; exact Kept.rfl' s
            · exact unlink_later_kept _ _ _ _ h1
          · have e := ok_inj h1; subst e; exact Kept.rfl' s
        obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        have k2 : Kept s s2 := by
          split at h2
          · have e := (Prod.mk.inj (ok_inj h2)).1; subst e; exact k1
          · obtain ⟨_, _, h2⟩ := bind_ok_inv h2
            obtain ⟨_, _, h2⟩ := bind_ok_inv h2
            have e := (Prod.mk.inj (ok_inj h2)).1; subst e; exact k1
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            have e := ok_inj h; subst e; exact k2
          · have e := ok_inj h; subst e; exact k2
        · exact k2.trans (link_later_kept _ _ _ _ h)
    · have e := ok_inj h; subst e; exact Kept.rfl' s

theorem cookie_open_kept (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize)
    (net : fictionet_proto_tcp.segment.Network) (seg : arrive.Seg) (sp dp : U16) (now : U64) b s'
    (h : cookie.Tcp.cookie_open mem s at' net seg sp dp now = ok (b, s')) : Kept s s' := by
  unfold cookie.Tcp.cookie_open at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
  | some found =>
    cases hc : s.cookies <;> rw [hc] at h <;> dsimp only at h
    · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      cases o1 with
      | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
      | some row =>
        obtain ⟨⟨_, b0⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h
        · iterate 14 obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨s1, h1, h⟩ := bind_ok_inv h
          have e := (Prod.mk.inj (ok_inj h)).2; subst e
          have k := file_kept _ _ _ h1
          exact k
        · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s

theorem listener_of_peer_loop_kept (net : fictionet_proto_tcp.segment.Network) (dp : U16)
    (s : Tcp M Bf Rn Rw Ow Ls) (i : Usize) r
    (h : listener.Tcp.listener_of_peer_loop mem s net dp i = ok r) :
    r.2.2.1 = s.owed ∧ r.2.2.2.1 = s.owed_start ∧ r.2.2.2.2.1 = s.owed_len := by
  revert s i r h
  apply listener.Tcp.listener_of_peer_loop.fixpoint_induct mem net dp
    (motive := fun loop => ∀ s i r, loop s i = ok r →
      r.2.2.1 = s.owed ∧ r.2.2.2.1 = s.owed_start ∧ r.2.2.2.2.1 = s.owed_len)
  · exact ok_admissible2 _
  · intro loop ih s i r h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          split at h
          · obtain ⟨o, _, h⟩ := bind_ok_inv h
            cases o with
            | none =>
              obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              have k := ih _ _ _ h
              exact k
            | some _ => have e := ok_inj h; subst e; exact ⟨rfl, rfl, rfl⟩
          · obtain ⟨_, _, h⟩ := bind_ok_inv h
            have k := ih _ _ _ h
            exact k
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          have k := ih _ _ _ h
          exact k
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        have k := ih _ _ _ h
        exact k
    · have e := ok_inj h; subst e; exact ⟨rfl, rfl, rfl⟩

theorem listener_of_peer_kept (s : Tcp M Bf Rn Rw Ow Ls)
    (net : fictionet_proto_tcp.segment.Network) (dp : U16) o s'
    (h : listener.Tcp.listener_of_peer mem s net dp = ok (o, s')) : Kept s s' := by
  unfold listener.Tcp.listener_of_peer at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have k := listener_of_peer_loop_kept net dp s _ r hr
  obtain ⟨_, _, t1, i, i1, _⟩ := r
  simp only [uncurry] at h
  have e := (Prod.mk.inj (ok_inj h)).2; subst e
  exact k

theorem cookie_room_kept (s : Tcp M Bf Rn Rw Ow Ls)
    (net : fictionet_proto_tcp.segment.Network) (seg : arrive.Seg) (sp dp : U16) (now : U64) o s'
    (h : cookie.Tcp.cookie_room mem s net seg sp dp now = ok (o, s')) : Kept s s' := by
  unfold cookie.Tcp.cookie_room at h
  obtain ⟨_, _, h⟩ := bind_ok_inv h
  dsimp only at h
  split at h
  · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
  · obtain ⟨o1, _, h⟩ := bind_ok_inv h
    cases o1 with
    | none =>
      obtain ⟨⟨_, s1⟩, h1, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      have k := listener_of_peer_kept _ _ _ _ _ h1
      split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact k)
    | some _ =>
      obtain ⟨⟨o2, _⟩, _, h⟩ := bind_ok_inv h
      simp only [uncurry] at h
      cases o2 with
      | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
      | some _ =>
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h <;> (have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s)

theorem prune_listeners_loop_kept (s : Tcp M Bf Rn Rw Ow Ls) (i : Usize) r
    (h : listener.Tcp.prune_listeners_loop mem s i = ok r) :
    r.2.1 = s.owed ∧ r.2.2.1 = s.owed_start ∧ r.2.2.2.1 = s.owed_len := by
  revert s i r h
  apply listener.Tcp.prune_listeners_loop.fixpoint_induct mem
    (motive := fun loop => ∀ s i r, loop s i = ok r →
      r.2.1 = s.owed ∧ r.2.2.1 = s.owed_start ∧ r.2.2.2.1 = s.owed_len)
  · exact ok_admissible2 _
  · intro loop ih s i r h
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    dsimp only at h
    split at h
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · obtain ⟨_, _, h⟩ := bind_ok_inv h
          have k := ih _ _ _ h
          exact k
        · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          obtain ⟨_, _, h⟩ := bind_ok_inv h
          have k := ih _ _ _ h
          exact k
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        have k := ih _ _ _ h
        exact k
    · have e := ok_inj h; subst e; exact ⟨rfl, rfl, rfl⟩

theorem prune_listeners_kept (s s' : Tcp M Bf Rn Rw Ow Ls)
    (h : listener.Tcp.prune_listeners mem s = ok s') : Kept s s' := by
  unfold listener.Tcp.prune_listeners at h
  obtain ⟨r, hr, h⟩ := bind_ok_inv h
  have k := prune_listeners_loop_kept s _ r hr
  obtain ⟨_, t1, i, i1, _⟩ := r
  simp only [uncurry] at h
  have e := ok_inj h; subst e
  exact k

theorem admit_listen_loop1_kept (s : Tcp M Bf Rn Rw Ow Ls) (capacity free i : Usize) r
    (h : listener.Tcp.admit_listen_loop1 mem s capacity free i = ok r) : r.1 = s := by
  revert free i r h
  apply listener.Tcp.admit_listen_loop1.fixpoint_induct mem s capacity
    (motive := fun loop => ∀ free i r, loop free i = ok r → r.1 = s)
  · exact ok_admissible2 _
  · intro loop ih free i r h
    dsimp only at h
    split at h
    · split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨_, _, h⟩ := bind_ok_inv h
        have k := ih _ _ _ h
        exact k
      · have e := ok_inj h; subst e; rfl
    · have e := ok_inj h; subst e; rfl

theorem admit_listen_kept (s : Tcp M Bf Rn Rw Ow Ls) (at' : Usize) x s'
    (h : listener.Tcp.admit_listen mem s at' = ok (x, s')) : Kept s s' := by
  unfold listener.Tcp.admit_listen at h
  obtain ⟨o, _, h⟩ := bind_ok_inv h
  cases o with
  | none => have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
  | some row =>
    obtain ⟨_, _, h⟩ := bind_ok_inv h
    split at h
    · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
    · obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
        simp only [uncurry] at h
        split at h
        · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s
        · split at h
          · obtain ⟨s1, h1, h⟩ := bind_ok_inv h
            have k1 := prune_listeners_kept _ _ h1
            obtain ⟨⟨s2, _⟩, h2, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            have e2 : s2 = s1 := admit_listen_loop1_kept _ _ _ _ _ h2
            have k2 : Kept s s2 := by rw [e2]; exact k1
            split at h
            · have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact k2
            · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
              simp only [uncurry] at h
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact k2
          · obtain ⟨⟨_, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            obtain ⟨_, _, h⟩ := bind_ok_inv h
            have e := (Prod.mk.inj (ok_inj h)).2; subst e; exact Kept.rfl' s

theorem find_admitted_loop_kept (dp : U16) (net : fictionet_proto_tcp.segment.Network) (sp : U16)
    (s : Tcp M Bf Rn Rw Ow Ls) r
    (h : listener.Tcp.find_admitted_loop mem dp s net sp = ok r) : Kept s r.2 := by
  revert s r h
  apply listener.Tcp.find_admitted_loop.fixpoint_induct mem dp net sp
    (motive := fun loop => ∀ s r, loop s = ok r → Kept s r.2)
  · exact ok_admissible1 _
  · intro loop ih s r h
    obtain ⟨⟨o, s1⟩, h1, h⟩ := bind_ok_inv h
    simp only [uncurry] at h
    have k1 := find_for_kept _ _ _ _ _ _ h1
    cases o with
    | none => have e := ok_inj h; subst e; exact k1
    | some at' =>
      obtain ⟨_, _, h⟩ := bind_ok_inv h
      split at h
      · obtain ⟨_, _, h⟩ := bind_ok_inv h
        split at h
        · have e := ok_inj h; subst e; exact k1
        · obtain ⟨⟨_, s2⟩, h2, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          have k2 := k1.trans (admit_listen_kept _ _ _ _ h2)
          obtain ⟨⟨s3, _⟩, h3, h⟩ := bind_ok_inv h
          simp only [uncurry] at h
          have k3 : Kept s s3 := by
            split at h3
            · have e := (Prod.mk.inj (ok_inj h3)).1; subst e; exact k2
            · obtain ⟨_, _, h3⟩ := bind_ok_inv h3
              have e := (Prod.mk.inj (ok_inj h3)).1; subst e; exact k2
          split at h
          · obtain ⟨⟨o1, _⟩, _, h⟩ := bind_ok_inv h
            simp only [uncurry] at h
            cases o1 with
            | none => have e := ok_inj h; subst e; exact k3
            | some _ =>
              obtain ⟨_, _, h⟩ := bind_ok_inv h
              have k4 := ih _ _ h
              exact k3.trans k4
          · have e := ok_inj h; subst e; exact k3
      · have e := ok_inj h; subst e; exact k1

theorem find_admitted_kept (s : Tcp M Bf Rn Rw Ow Ls)
    (net : fictionet_proto_tcp.segment.Network) (sp dp : U16) o s'
    (h : listener.Tcp.find_admitted mem s net sp dp = ok (o, s')) : Kept s s' := by
  unfold listener.Tcp.find_admitted at h
  exact find_admitted_loop_kept _ _ _ _ _ h

end host

end TcpLayerQueueKeep
