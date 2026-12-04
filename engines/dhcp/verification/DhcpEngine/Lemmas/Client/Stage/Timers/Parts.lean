import DhcpEngine.Lemmas.Client.Settle

/-! # Pieces of the clock, drain and expiry stages

The queue's items read from its slots (`items_of_holds`), the run-level
functions on a trace extended by one step (`retry_context_snoc`,
`lastXid_snoc`), the exact client a restart and an expiry leave
(`restart_eq`, `expire_eq`), and what an expiry timer says about the lease
(`expire_due`, `candidate_expire_due`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpEngineClient (phaseOf leaseOf ofU32 ofU8 ofU16 ofBytes)

namespace DhcpClientTimers

open DhcpClientView

/-! ## The queue's items -/

theorem filterMap_range_getElem? {T : Type} (xs : List T) :
    (List.range xs.length).filterMap (fun k => xs[k]?) = xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.filterMap_append]
    have h1 : (List.range ys.length).filterMap (fun k => (ys ++ [a])[k]?) =
        (List.range ys.length).filterMap (fun k => ys[k]?) := by
      apply List.filterMap_congr
      intro k hk
      rw [List.mem_range] at hk
      rw [List.getElem?_append_left hk]
    rw [h1, ih]
    simp

/-- The items a queue holds are the ones `Holds` names. -/
theorem items_of_holds {T : Type} {N : Usize} (q : fictionet_core.queue.Queue T N) (xs : List T)
    (h : QueueProofs.Holds q xs) : itemsOf q = xs := by
  unfold itemsOf
  rw [h.1]
  conv_rhs => rw [← filterMap_range_getElem? xs]
  apply List.filterMap_congr
  intro k hk
  rw [List.mem_range] at hk
  rw [h.2.2.2 k hk]
  simp [hk]

/-! ## A trace extended by one step -/

theorem retry_context_snoc (tr : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (h : r.s'.retryWaiting = false) : Dhcp.clientRetryContext (tr ++ [r]) = none := by
  unfold Dhcp.clientRetryContext
  rw [List.zipIdx_append, List.foldl_append]
  simp [h]

theorem lastXid_snoc (tr : List Dhcp.ClientRunStep) (r : Dhcp.ClientRunStep)
    (hs : r.e.isStart = false) (ho : r.out = []) : Dhcp.lastXid (tr ++ [r]) = Dhcp.lastXid tr := by
  unfold Dhcp.lastXid
  rw [List.foldl_append]
  simp [hs, ho]

theorem getLast_map_snoc {X : Type} (T : List (Dhcp.ClientRunStep × X)) (x : Dhcp.ClientRunStep × X) :
    ((T ++ [x]).map (·.1)).getLast? = some x.1 := by
  simp

/-- The last step of a nonempty run, read by index. -/
theorem getLast_map_index {X : Type} (T : List (Dhcp.ClientRunStep × X)) (j : Nat)
    (hj : j < T.length) (hjl : j + 1 = T.length) :
    (T.map (·.1)).getLast? = some T[j].1 := by
  rw [List.getLast?_eq_getElem?]
  simp only [List.length_map]
  rw [show T.length - 1 = j by omega]
  simp [hj]

section Restart

variable {B M V D W S E : Type} {OFFERS OUT : Usize}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M V D W S) (EInst : Entropy E)

/-- The client a restart leaves. -/
theorem restart_eq (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (d : U64)
    (h : Client.restart asRef cl inst EInst c entropy d = ok c₁) :
    ∃ t ei a, c₁ = { c with
        next_at := some t, choose_at := none, phase := Phase.Init, entropy_index := ei,
        tries := 0#u64, known_tried := false, inform_address := none, offer_count := 0#usize,
        lease := none, candidate := none, chosen := none, remembered := none, offers := a } ∧
      c.now.val < t.val ∧ ei.val = c.entropy_index.val + 1 := by
  unfold Client.restart at h
  obtain ⟨j, -, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i, hi, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i1, hi1, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i2, hi2, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨i3, hi3, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  obtain ⟨a, rfl⟩ := clear_offers_post asRef cl inst _ c₂ hc₂
  simp only [Result.ok.injEq] at h
  subst h
  have h1 := add_ok hi
  have h2 := add_ok hi1
  have h3 := add_ok hi2
  have h4 := add_ok hi3
  have h1000 : (1000#u64).val = 1000 := rfl
  have h1' : (1#u64).val = 1 := rfl
  exact ⟨i2, i3, a, rfl, by omega, by omega⟩

/-- An expiry is the notice that the address stops, then a restart. -/
theorem expire_parts (c c₁ : Client B M V D W S OFFERS OUT) (entropy : E) (a : U32)
    (h : Client.expire asRef cl inst EInst c entropy a = ok c₁) :
    ∃ c₂, Client.notice asRef cl inst { c with previous_address := some a } (Notice.StopAddress a) =
        ok c₂ ∧ Client.restart asRef cl inst EInst c₂ entropy 0#u64 = ok c₁ := by
  unfold Client.expire at h
  obtain ⟨c₂, hc₂, h⟩ := bind_ok_inv _ _ _ h
  exact ⟨c₂, hc₂, h⟩

/-- A due expiry: the lease's expiry has come. -/
theorem expire_due (c : Client B M V D W S OFFERS OUT) (h : timerOf c = some .Expire) :
    ∃ L, c.lease = some L ∧ rch c.now L.expires = true := by
  have hna : ∀ cand t2 t1, afterOf c cand t2 t1 ≠ some .Expire := by
    intro cand t2 t1 ha
    rcases after_facts c cand t2 t1 .Expire ha with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, h1⟩
    · cases h1
    · cases h1
    · rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩
      · cases h2
      · rcases (retryOf_kind c _ h2).1 with h3 | h3 | h3 <;> cases h3
  unfold timerOf candOf at h
  cases hlc : c.lease with
  | none =>
    simp only [hlc] at h
    cases hcc : c.candidate with
    | none => simp only [hcc] at h; exact absurd h (hna _ _ _)
    | some l' =>
      simp only [hcc] at h
      split_ifs at h
      · cases h
      · exact absurd h (hna _ _ _)
  | some L =>
    simp only [hlc] at h
    split_ifs at h with hx
    · exact ⟨L, rfl, hx⟩
    · cases hcc : c.candidate with
      | none => simp only [hcc] at h; exact absurd h (hna _ _ _)
      | some l' =>
        simp only [hcc] at h
        split_ifs at h
        · cases h
        · exact absurd h (hna _ _ _)

/-- A due expiry of the lease under check: its expiry has come. -/
theorem candidate_expire_due (c : Client B M V D W S OFFERS OUT)
    (h : timerOf c = some .CandidateExpire) :
    ∃ L, c.candidate = some L ∧ rch c.now L.expires = true := by
  have hna : ∀ cand t2 t1, afterOf c cand t2 t1 ≠ some .CandidateExpire := by
    intro cand t2 t1 ha
    rcases after_facts c cand t2 t1 .CandidateExpire ha with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, h1⟩
    · cases h1
    · cases h1
    · rcases h1 with ⟨h2, -⟩ | ⟨h2, -⟩
      · cases h2
      · rcases (retryOf_kind c _ h2).1 with h3 | h3 | h3 <;> cases h3
  unfold timerOf candOf at h
  cases hlc : c.lease with
  | none =>
    simp only [hlc] at h
    cases hcc : c.candidate with
    | none => simp only [hcc] at h; exact absurd h (hna _ _ _)
    | some l' =>
      simp only [hcc] at h
      split_ifs at h with hx
      · exact ⟨l', rfl, hx⟩
      · exact absurd h (hna _ _ _)
  | some L =>
    simp only [hlc] at h
    split_ifs at h
    · cases h
    · cases hcc : c.candidate with
      | none => simp only [hcc] at h; exact absurd h (hna _ _ _)
      | some l' =>
        simp only [hcc] at h
        split_ifs at h with hx
        · exact ⟨l', rfl, hx⟩
        · exact absurd h (hna _ _ _)

end Restart

/-- A moment that has come is not ahead of the clock (`Dhcp.ltT`). -/
theorem ltT_of_rch (now : U64) (t : Option U64) (h : rch now t = true) :
    Dhcp.ltT (some now.val) (t.map (·.val)) = false := by
  obtain ⟨x, rfl, hx⟩ := (rch_iff now t).1 h
  simp [Dhcp.ltT]
  omega

end DhcpClientTimers
