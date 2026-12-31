import LinkLayer.Lemmas.KeptPlaces
import LinkLayer.Lemmas.Nd.Core.DropOwed
import LinkLayer.Lemmas.Nd.Core.InstallEnable
import LinkLayer.Lemmas.Nd.Core.InstallOwedNd
import LinkLayer.Effect.Constants
import LinkLayer.Effect.OweUp

/-! # `discovery.Link.install`

This file: `InstallSpecPost`, `install_spec`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

variable {lm : _root_.Link.Calls.LinkMemory}

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

/-- What `install_spec` gives about `s'`, `own'`, `reports`, `q'`. -/
structure InstallSpecPost (c : _root_.Link.Calls.Config) (s : lm.State) (q : _root_.Link.Calls.State) (address : U128) (anycast : Bool) (s' : lm.State) (own' : List _root_.Link.Nd.Host.OwnAddress) (reports : List StackBoundary.AddressReport) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.install lm.mem s s.now address anycast = ok s'
  step : _root_.Link.Calls.Step c q
      (.request s.now.val (.install (bytes16 address) anycast none none) own' reports) q'
  rs_fields : (RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)))
  inv : StateInv c s' q'
  capacity : (ResolutionCapacity s → ResolutionCapacity s')

/-- Spec for `discovery.Link.install` on a valid IPv6 address when either
already present or below the 4-slot table capacity. -/
theorem install_spec {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) (address : U128) (anycast : Bool)
    (hvalid : address ≠ 0#u128 ∧ address ≠ 1#u128 ∧ address.val / 2 ^ 120 ≠ 0xff ∧
      ((∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address) ∨
        s.nd.own_len.val < 4)) :
    ∃ s' own' reports q', InstallSpecPost c s q address anycast s' own' reports q' := by
  obtain ⟨haddr_nz, haddr_ne1, haddr_nm, hcap⟩ := hvalid
  obtain ⟨hmc_exec, hmc_eq⟩ := is_multicast_spec address
  obtain ⟨m, hm⟩ := _root_.Link.Calls.exists_missedAt c q.nd s.now.val
  have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
  -- Step 1a: compute `prev` and `keep_na`
  obtain ⟨prev, own_place_post⟩ := own_place_spec s.nd address inv.own_len_le
  have hprev := own_place_post.run
  have hprev_le := own_place_post.le
  have hprev_ne := own_place_post.before
  have hprev_lt := own_place_post.found
  have hkeep_step : ∃ keep_na : Bool,
      (∀ {α : Type} (K : Bool → Result α),
        (do
          let keep_na' ←
            if prev < s.nd.own_len then do
              let sl ← lm.mem.coreconvertAsRefSelf_OwnSliceOwnInst.as_ref s.nd.own
              let old ← Slice.index_usize sl prev
              let b1 ← match old.state with | .Tentative => ok false | .Assigned => ok true | .Duplicate => ok false
              ok ((b1 && old.anycast) && anycast)
            else ok false
          K keep_na') = K keep_na) ∧
      (keep_na = true ↔ anycast = true ∧
        ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address ∧ o.state = .Assigned ∧ o.anycast = true) := by
    by_cases hlt : prev < s.nd.own_len
    · have hlt_nat : prev.val < s.nd.own_len.val := hlt
      have hprev4 : prev.val < 4 := by have := inv.own_len_le; omega
      obtain ⟨old, hold, holdv⟩ := LinkStationSend.ok_of_spec
        (Slice.index_usize_spec s.nd.own.to_slice prev (by simp [Slice.length, Array.val_to_slice, hown_len4]; exact hprev4))
      obtain ⟨old0, hold0_get, hold0_addr⟩ := hprev_lt hlt_nat
      have hold_eq : old = old0 := by
        have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
        rw [hold0_get] at h; simp only [Array.val_to_slice] at holdv; rw [holdv]; exact Option.some.inj h.symm
      rw [hold_eq] at hold
      have hold0_mem : old0 ∈ s.nd.own.val.take s.nd.own_len.val :=
        List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hlt_nat]; exact hold0_get)
      have hold0_uniq : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address → o = old0 := by
        intro o ho hoa
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
        have hj_eq : j = prev.val := by
          by_contra hne
          have hnd := inv.own_nodup
          have hmap : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[j]'(by simp [List.length_take, hown_len4]; have := inv.own_len_le; omega) =
              ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address)[prev.val]'(by simp [List.length_take, hown_len4]; have := inv.own_len_le; omega) := by
            simp only [List.getElem_map, List.getElem_take]
            have hp : s.nd.own.val[prev.val]'(by rw [hown_len4]; exact hprev4) = old0 := by
              have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
              rw [hold0_get] at h; exact Option.some.inj h.symm
            rw [hp, hold0_addr]; simpa [List.getElem_take] using hoa
          exact hne ((List.Nodup.getElem_inj_iff hnd).mp hmap)
        subst hj_eq
        have h := List.getElem?_eq_getElem (by rw [hown_len4]; exact hprev4 : prev.val < s.nd.own.val.length)
        rw [hold0_get] at h; simp only [List.getElem_take]; exact Option.some.inj h.symm
      let b1 : Bool := match old0.state with | .Assigned => true | _ => false
      refine ⟨(b1 && old0.anycast) && anycast, fun K => ?_, ?_⟩
      · rw [ite_eq_left hlt, mem_own_ref, Std.bind_ok, hold, Std.bind_ok]
        cases hst : old0.state <;> simp [b1, hst, Std.bind_ok]
      · constructor
        · intro hk
          simp only [Bool.and_eq_true] at hk
          have hst : old0.state = .Assigned := by cases h : old0.state <;> simp [b1, h] at hk; rfl
          exact ⟨hk.2, old0, hold0_mem, hold0_addr, hst, hk.1.2⟩
        · rintro ⟨hany, o, ho, hoa, hst, ho_any⟩
          rw [hold0_uniq o ho hoa] at hst ho_any
          simp [b1, hst, ho_any, hany]
    · have hnot : ¬ ∃ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address = address := by
        rintro ⟨o, ho, hoa⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
        have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
        have hp_eq : prev.val = s.nd.own_len.val := by have : ¬ (prev.val < s.nd.own_len.val) := hlt; omega
        have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
          rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
        exact hprev_ne j (by omega) (by rw [hget, Option.map_some, hoa])
      refine ⟨false, fun K => by rw [ite_eq_right hlt, Std.bind_ok],
        ⟨(fun h => by cases h), (fun ⟨_, o, ho, hoa, _⟩ => False.elim (hnot ⟨o, ho, hoa⟩))⟩⟩
  obtain ⟨keep_na, hkeep_exec, hkeep_iff⟩ := hkeep_step
  -- Equivalence between `keep_na` and `q.nd.own` having an assigned entry for `ip6Of address` with `anycast = true`
  have hkeep_q_iff : keep_na = true ↔ anycast = true ∧
      (q.nd.own.any fun o => o.address == ip6Of address && o.anycast == anycast &&
        match o.status with | .assigned _ => true | .tentative _ => false) = true := by
    rw [hkeep_iff]
    constructor
    · rintro ⟨hany, o, ho, hoa, hst, ho_any⟩
      refine ⟨hany, List.any_eq_true.mpr ⟨⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩, ?_, by simp [hoa, ho_any, hany]⟩⟩
      rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho, by simp [hst]⟩
    · rintro ⟨hany, hq_any⟩
      obtain ⟨oq, hoq, hoqp⟩ := List.any_eq_true.mp hq_any
      rw [inv.own_eq] at hoq
      obtain ⟨o, ho, hfm⟩ := List.mem_filterMap.mp hoq
      simp only [Bool.and_eq_true, beq_iff_eq] at hoqp
      cases hst : o.state <;> simp [hst] at hfm
      · subst hfm; simp at hoqp
      · subst hfm; dsimp only at hoqp
        exact ⟨hany, o, ho, ip6Of_inj hoqp.1.1, hst, hoqp.1.2.trans hany⟩
  -- Step 1b: conditional `drop_owed_na` -> `s1_a`, then `withdraw_own` -> `s1`
  have hdrop_step : ∃ s1_a : lm.State,
      (if keep_na = true then ok s else discovery.Link.drop_owed_na lm.mem s address) = ok s1_a ∧
      s1_a = { s with owed := s1_a.owed, owed_start := s1_a.owed_start, owed_len := s1_a.owed_len } ∧
      s1_a.owed_start.val < 8 ∧ s1_a.owed_len.val ≤ 8 ∧
      owedArps (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
        owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) ∧
      owedNds (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
        (if keep_na = true then owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)
         else (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address)) := by
    cases hk : keep_na with
    | true =>
      exact ⟨s, by simp, rfl, inv.owed_start_lt, inv.owed_len_le, rfl, by simp⟩
    | false =>
      obtain ⟨s1_a, hs1a_exec, hs1a_eq, hs1a_ost, hs1a_olen_le, hs1a_ring⟩ :=
        drop_owed_na_spec s address inv.owed_start_lt inv.owed_len_le
      let keep_na_nd : ndwire.NdOut → Bool := fun out => match out.header with
        | .NeighborAdvertisement _ _ _ target => target != address
        | _ => true
      have hs1a_nds : owedNds (ringElems s1_a.owed.val s1_a.owed_start.val s1_a.owed_len.val 8) =
          (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)).filter (fun out => out.source != address) := by
        rw [hs1a_ring]; erw [owedNds_filter_nd_only _ keep_na_nd]
        obtain ⟨_, lv, _, _, hl⟩ := inv.owed_nd_rel
        have hcongr : ∀ (xs : List ndwire.NdOut) (ys : List _root_.Link.Calls.Solicited),
            List.Forall₂ (NdNaRel c q s.address) xs ys →
            xs.filter keep_na_nd = xs.filter (fun out => out.source != address) := by
          intro xs ys hxy
          induction hxy with
          | nil => rfl
          | @cons out sol _ _ hrel _ ih =>
            obtain ⟨_, ⟨tgt, _, hhdr, hsrc⟩, _⟩ := hrel
            simp only [List.filter_cons, keep_na_nd, hhdr, hsrc, ih]
        exact hcongr _ _ hl
      refine ⟨s1_a, by simp [hs1a_exec], hs1a_eq, hs1a_ost, by have := inv.owed_len_le; omega,
        by rw [hs1a_ring]; exact owedArps_filter_nd_only _ keep_na_nd, by simp [hs1a_nds]⟩
  obtain ⟨s1_a, hs1a_exec, hs1a_eq, hs1a_ost, hs1a_olen, hs1a_arps, hs1a_nds⟩ := hdrop_step
  have hs1a_nd : s1_a.nd = s.nd := by rw [hs1a_eq]
  obtain ⟨s1, withdraw_own_pure_post⟩ :=
    withdraw_own_pure s1_a address (by rw [hs1a_nd]; exact inv.own_len_le) (by rw [hs1a_nd]; exact inv.own_nodup)
  have hs1_wo := withdraw_own_pure_post.run
  have hs1_wo_eq := withdraw_own_pure_post.frame
  have hs1_len := withdraw_own_pure_post.own_len
  have hs1_take := withdraw_own_pure_post.take_eq
  have hs1_due := withdraw_own_pure_post.due_bound
  rw [hs1a_nd] at hs1_len hs1_take
  have hs1_eq : s1 = { s with
      nd := { s.nd with own := s1.nd.own, own_len := s1.nd.own_len, generation := s1.nd.generation }
      owed := s1_a.owed, owed_start := s1_a.owed_start, owed_len := s1_a.owed_len, due := s1.due } := by
    rw [hs1_wo_eq, hs1a_eq]
  have hs1_nd_eq : s1.nd = { s.nd with own := s1.nd.own, own_len := s1.nd.own_len, generation := s1.nd.generation } := by
    rw [hs1_wo_eq, hs1a_nd]
  have hs1_due_b : dueBound s1 := hs1_due (by
    have hd := inv.due_bound; unfold dueBound at hd ⊢; rw [hs1a_nd]
    have hsd : s1_a.due = s.due := by rw [hs1a_eq]
    rw [hsd]; exact hd)
  have hs1_now : s1.now = s.now := by rw [hs1_eq]
  have hs1_med : s1.medium = .Ethernet := by rw [hs1_eq]; exact inv.medium
  have hs1_len_lt4 : s1.nd.own_len.val < 4 := by
    rw [hs1_len]
    split_ifs with hex
    · have := inv.own_len_le; omega
    · exact hcap.resolve_left hex
  have hs1_cap : nd.Nd.own_capacity lm.mem s1.nd = ok 4#usize := by
    unfold nd.Nd.own_capacity; rw [mem_own_ref, Std.bind_ok]
    have h4 : s1.nd.own.val.length = 4 := s1.nd.own.property
    exact congrArg ok (UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, h4]))
  have hs1_len_ne4 : s1.nd.own_len ≠ 4#usize := fun e => by
    have : s1.nd.own_len.val = 4 := by rw [e]; rfl
    omega
  have hmem_s1 : ∀ j < s1.nd.own_len.val, ∀ o, s1.nd.own.val[j]? = some o →
      ∃ j' < s.nd.own_len.val, s.nd.own.val[j']? = some o := by
    intro j hj o hget
    have hmem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
      List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj]; exact hget)
    rw [hs1_take] at hmem
    have hmem_s := (List.mem_filter.mp hmem).1
    obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hmem_s
    have hj'_lt : j' < s.nd.own_len.val := by rw [List.length_take] at hj'; omega
    exact ⟨j', hj'_lt, by rw [← List.getElem?_take_of_lt hj'_lt, List.getElem?_eq_getElem hj']⟩
  have hs1_rand : LinkEffect.Nd.StreamOk s1.nd.random := by rw [hs1_nd_eq]; exact inv.random
  -- Step 2: optional IPv6 enablement (`enabled = .No` -> `.Yes`, with `1 ≤ rs_delay ≤ 1000`)
  obtain ⟨s2, hs2_exec, hs2_eq, hs2_en, hs2_due_le, hs2_due_sol, hs2_sol_act, hs2_rand⟩ :=
    install_enable s s1 hs1_due_b hs1_med hs1_rand
  have hs2_now : s2.now = s.now := by rw [hs2_eq]; exact hs1_now
  have hs2_med : s2.medium = .Ethernet := by rw [hs2_eq]; exact hs1_med
  have hs2_nd_keep : s2.nd.own = s1.nd.own ∧ s2.nd.own_len = s1.nd.own_len ∧ s2.nd.dad_transmits = s.nd.dad_transmits ∧
      s2.nd.cache = s.nd.cache ∧ s2.nd.routers = s.nd.routers ∧ s2.nd.dests = s.nd.dests ∧
      s2.nd.retrans_ms = s.nd.retrans_ms ∧ s2.nd.reachable_ms = s.nd.reachable_ms ∧ s2.nd.ns_unheld = s.nd.ns_unheld := by
    rw [hs2_eq]; dsimp only
    exact ⟨rfl, rfl, by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq], by rw [hs1_eq]⟩
  -- Step 3: `new_own`
  have hs2_nonces : LinkEffect.Nd.StreamOk s2.nd.nonces := by
    rw [hs2_eq]; dsimp only; rw [hs1_eq]; exact inv.nonces
  obtain ⟨own_new, s3, hnew_exec, hnew_spec⟩ := new_own_spec s2 hs2_med hs2_nonces address anycast
  rw [hs2_now] at hnew_exec hnew_spec
  have hnd_eq : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast =
      _root_.Link.Nd.Host.NeedsDad c.transmits anycast := by
    rw [hs2_nd_keep.2.2.1, inv.transmits_eq]
  have hs3_eq_due : s3 = { s2 with nd := { s2.nd with nonces := s3.nd.nonces }, due := s3.due } ∧
      s3.due.val ≤ s2.due.val ∧
      (own_new.state = .Tentative → s3.due.val ≤ own_new.deadline.val) ∧
      LinkEffect.Nd.StreamOk s3.nd.nonces ∧
      own_new.nonce.val < 2 ^ 48 := by
    by_cases hnd : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at hnew_spec
      obtain ⟨dl, nonce, nonces', _, hrun, hown_eq, hs3_eq⟩ := hnew_spec
      have hdue_le : s3.due.val ≤ s2.due.val ∧ s3.due.val ≤ dl.val := by
        rw [hs3_eq]; dsimp only
        by_cases h : dl < s2.due
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h)]; have : dl.val < s2.due.val := h; omega
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h)]; have : s2.due.val ≤ dl.val := Nat.not_lt.mp h; omega
      exact ⟨(by rw [hs3_eq, hs2_now]), hdue_le.1, (fun _ => by rw [hown_eq]; exact hdue_le.2),
        (by rw [hs3_eq]; exact hrun.ok), (by rw [hown_eq]; exact hrun.lt_pow)⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hnew_spec
      obtain ⟨hown_eq, hs3_eq⟩ := hnew_spec
      exact ⟨(by subst hs3_eq; rfl), (by rw [hs3_eq]), (fun hst => by rw [hown_eq] at hst; cases hst),
        (by rw [hs3_eq]; exact hs2_nonces), (by rw [hown_eq]; simp [LinkEffect.no_own_eq])⟩
  have hs3_own_len : s3.nd.own_len = s1.nd.own_len := by rw [hs3_eq_due.1]; exact hs2_nd_keep.2.1
  have hs3_own : s3.nd.own = s1.nd.own := by rw [hs3_eq_due.1]; exact hs2_nd_keep.1
  have hs3_own_len4 : s3.nd.own.val.length = 4 := s3.nd.own.property
  obtain ⟨⟨o_old, ho_back⟩, ho_mut, _, ho_back_val⟩ := LinkStationSend.ok_of_spec
    (Slice.index_mut_usize_spec s3.nd.own.to_slice s3.nd.own_len
      (by simp [Slice.length, Array.val_to_slice, hs3_own_len4, hs3_own_len]; exact hs1_len_lt4))
  obtain ⟨len2, hlen2, hlen2v⟩ := LinkStationSend.ok_of_spec
    (Usize.add_spec (x := s3.nd.own_len) (y := 1#usize)
      (usize_add1_bound (by rw [hs3_own_len]; omega)))
  have hlen2v' : len2.val = s1.nd.own_len.val + 1 := by
    have : len2.val = s3.nd.own_len.val + 1 := by simpa using hlen2v
    rw [this, hs3_own_len]
  let gen2 := core.num.U64.wrapping_add s3.nd.generation 1#u64
  let sl_own : Slice nd.Own := ho_back own_new
  let t_own : Std.Array nd.Own 4#usize := arrayMutBack s3.nd.own sl_own
  have ht_own_val : t_own.val = s1.nd.own.val.set s1.nd.own_len.val own_new := by
    have hb : sl_own.val = s1.nd.own.val.set s1.nd.own_len.val own_new := by
      rw [show sl_own = s3.nd.own.to_slice.set s3.nd.own_len own_new from congrFun ho_back_val own_new,
          slice_set_val, Array.val_to_slice, hs3_own, hs3_own_len]
    exact (arrayMutBack_val s3.nd.own sl_own (by rw [hb, List.length_set, s1.nd.own.property])).trans hb
  have ht_own_take : t_own.val.take len2.val = s1.nd.own.val.take s1.nd.own_len.val ++ [own_new] := by
    rw [ht_own_val, hlen2v']
    have h4 : s1.nd.own.val.length = 4 := s1.nd.own.property
    have hlt : s1.nd.own_len.val < s1.nd.own.val.length := by omega
    rw [List.take_succ_eq_append_getElem (by rw [List.length_set]; exact hlt),
        List.take_set_of_le (le_refl _), List.getElem_set_self]
  let s4_pre : lm.State := { s3 with
    nd := { s3.nd with own := t_own, own_len := len2, generation := gen2 }
    due := match own_new.state with | .Assigned => 0#u64 | _ => s3.due }
  -- Step 4: optional `owe_up` if `assigned_now`
  have hown_props : InstalledOwn c.transmits s.now.val address anycast own_new := by
    by_cases hnd : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hnd)] at hnew_spec
      obtain ⟨dl, nonce, nonces', hdlv, _, hown_eq, _⟩ := hnew_spec
      rw [hown_eq]; constructor <;> simp [LinkEffect.no_own_eq, hnd_eq ▸ hnd, hdlv]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hnd)] at hnew_spec
      obtain ⟨hown_eq, _⟩ := hnew_spec
      have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := by
        rw [← hnd_eq]
        cases h : _root_.Link.Nd.Host.NeedsDad s2.nd.dad_transmits.val anycast
        · rfl
        · exact absurd h hnd
      rw [hown_eq]; constructor <;> simp [LinkEffect.no_own_eq, hnd_f]
  let entry_q : _root_.Link.Nd.Host.OwnStatus → _root_.Link.Nd.Host.OwnAddress := fun st =>
    ⟨ip6Of address, anycast, st, none, none⟩
  let own' : List _root_.Link.Nd.Host.OwnAddress :=
    if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then
      _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.tentative ⟨0, 0⟩)]
    else
      _root_.Link.Nd.Host.without q.nd.own (ip6Of address) ++ [entry_q (.assigned false)]
  let reports : List StackBoundary.AddressReport :=
    if _root_.Link.Nd.Host.NeedsDad c.transmits anycast then [] else [.assigned (bytes16 address)]
  have howe_step : ∃ s' : lm.State,
      (do
        let (os, assigned_now) ← match own_new.state with
          | .Tentative => ok (nd.OwnState.Tentative, false)
          | .Assigned => ok (nd.OwnState.Assigned, true)
          | .Duplicate => ok (nd.OwnState.Duplicate, false)
        let (s_, as_mut_back) ← lm.mem.coreconvertAsMutSelf_OwnSliceOwnInst.as_mut s3.nd.own
        let (_, index_mut_back) ← Slice.index_mut_usize s_ s3.nd.own_len
        let i1 ← s3.nd.own_len + 1#usize
        let i2 ← lift (core.num.U64.wrapping_add s3.nd.generation 1#u64)
        if assigned_now then do
          let i3 ← if true = true then ok 0#u64 else ok s3.due
          let s1_ := index_mut_back { own_new with state := os }
          let t := as_mut_back s1_
          let (_, self4) ← Link.owe_up lm.mem
            { s3 with nd := { s3.nd with own := t, own_len := i1, generation := i2 }, due := i3 }
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
          ok self4
        else
          let s1_ := index_mut_back { own_new with state := os }
          let t := as_mut_back s1_
          ok { s3 with nd := { s3.nd with own := t, own_len := i1, generation := i2 } }) = ok s' ∧
      s' = { s4_pre with owed_up := s'.owed_up, owed_up_len := s'.owed_up_len } ∧
      s'.owed_up_start.val < s'.owed_up.val.length ∧ s'.owed_up_len.val ≤ s'.owed_up.val.length ∧
      (ringElems s'.owed_up.val s'.owed_up_start.val s'.owed_up_len.val s'.owed_up.val.length).map readOwedUp =
        (if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
        else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report) ∧
      s'.owed_up.val.length = s.owed_up.val.length := by
    have hs4_ust : s4_pre.owed_up_start = s.owed_up_start := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_ulen : s4_pre.owed_up_len = s.owed_up_len := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_up : s4_pre.owed_up = s.owed_up := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hs4_unot : s4_pre.upward_notices = s.upward_notices := by
      dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
    have hqup_len : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq, List.length_map]; simp [ringElems]
    rcases hown_props.tentative_or_assigned with hst | hst
    · have hnd_t : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = true := hown_props.tentative_iff.mp hst
      have hrec : { own_new with state := nd.OwnState.Tentative } = own_new := by
        cases own_new; simp at hst; subst hst; rfl
      refine ⟨s4_pre, ?_, rfl, by rw [hs4_ust, hs4_up]; exact inv.owed_up_start_lt,
        by rw [hs4_ulen, hs4_up]; exact inv.owed_up_len_le, ?_, by rw [hs4_up]⟩
      · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, link_places, ho_mut, hlen2, lift,
          Bool.false_eq_true, ↓reduceIte, hrec]
        simp only [s4_pre, hst]
        rfl
      · simp only [reports, hnd_t, ↓reduceIte, List.map_nil, List.append_nil, ite_self]
        rw [hs4_up, hs4_ust, hs4_ulen]; exact inv.owed_up_eq.symm
    · have hnd_f : _root_.Link.Nd.Host.NeedsDad c.transmits anycast = false := hown_props.assigned_iff.mp hst
      have hrec : { own_new with state := nd.OwnState.Assigned } = own_new := by
        cases own_new; simp at hst; subst hst; rfl
      have hs4 : s4_pre = { s3 with
          nd := { s3.nd with own := t_own, own_len := len2, generation := gen2 }, due := 0#u64 } := by
        simp only [s4_pre, hst]
      have told {b : Bool} {after : lm.State} (owe : Link.owe_up lm.mem s4_pre
          (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address)) = ok (b, after)) :
          (do
            let (_, self4) ← Link.owe_up lm.mem
              { s3 with nd := { s3.nd with own := t_own, own_len := len2, generation := gen2 }, due := 0#u64 }
              (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
            ok self4) = ok after := by
        rw [← hs4, owe, Std.bind_ok]; simp only [uncurry_apply_pair]
      by_cases hulen_lt16 : s4_pre.owed_up_len.val < s4_pre.upward_notices.val
      · obtain ⟨s', owe_up_post⟩ := owe_up_spec s4_pre
          (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address))
          (by rw [hs4_ust, hs4_up]; exact inv.owed_up_start_lt)
          (by rw [hs4_unot, hs4_up]; exact inv.notice_places.room.notices)
          hulen_lt16
        have howe_exec := owe_up_post.run
        have placesKept : s'.owed_up.val.length = s.owed_up.val.length := by
          rw [(tablePlaces_eq.mp (owe_up_places howe_exec)).2.2, hs4_up]
        have hs'_ust' := owe_up_post.start_eq
        have hs'_len := owe_up_post.len_eq
        have hs'_eq := owe_up_post.frame
        have hs'_ring := owe_up_post.ring
        have hcap_up : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
          rw [inv.maxOwedUp_eq, hqup_len]; rw [hs4_ulen, hs4_unot] at hulen_lt16; simp; omega
        refine ⟨s', ?_, hs'_eq, by rw [hs'_ust', hs4_ust, placesKept]; exact inv.owed_up_start_lt,
          by have := inv.notice_places.room.notices; rw [hs4_unot] at hulen_lt16; rw [placesKept]; omega, ?_, placesKept⟩
        · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, link_places, ho_mut, hlen2, lift,
            ↓reduceIte, hrec]
          exact told howe_exec
        · simp only [hcap_up, Bool.false_eq_true, ↓reduceIte, reports, hnd_f, List.map_cons, List.map_nil]
          rw [hs'_ring, List.map_append, List.map_singleton, hs4_up, hs4_ust, hs4_ulen, ← inv.owed_up_eq]
          rfl
      · have hnot_lt : ¬ (s4_pre.owed_up_len < s4_pre.upward_notices) := by
          intro h
          have hlt : s4_pre.owed_up_len.val < s4_pre.upward_notices.val := h
          omega
        have howe_noop : Link.owe_up lm.mem s4_pre
            (OwedUp.Address (fictionet_interface_packets.AddressReport.Assigned address)) = ok (false, s4_pre) :=
          (LinkEffect.owe_up_effect lm.mem _ _ _ _).mpr (.full (Nat.le_of_not_lt hnot_lt))
        have hcap_up : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
          rw [inv.maxOwedUp_eq, hqup_len]; rw [hs4_ulen, hs4_unot] at hulen_lt16; simp; omega
        refine ⟨s4_pre, ?_, rfl, by rw [hs4_ust, hs4_up]; exact inv.owed_up_start_lt,
        by rw [hs4_ulen, hs4_up]; exact inv.owed_up_len_le, ?_, by rw [hs4_up]⟩
        · rw [hst]; simp only [Std.bind_ok, uncurry_apply_pair, link_places, ho_mut, hlen2, lift,
            ↓reduceIte, hrec]
          exact told howe_noop
        · simp only [hcap_up, ↓reduceIte]
          rw [hs4_up, hs4_ust, hs4_ulen]; exact inv.owed_up_eq.symm
  obtain ⟨s', hs'_step4, hs'_eq4, hs'_ust, hs'_ulen, hs'_upeq, upPlaces⟩ := howe_step
  -- Full execution of `install`
  have hcond_f : ¬ (((decide (address = 0#u128) || decide (address = 1#u128)) || decide (address.val / 2 ^ 120 = 0xff)) = true) := by
    rw [decide_eq_false haddr_nz, decide_eq_false haddr_ne1, decide_eq_false haddr_nm]; decide
  have hinst_exec : discovery.Link.install lm.mem s s.now address anycast = ok s' := by
    have hdis_f : Link.ipv6_disabled lm.mem s = ok false :=
      LinkEffect.ipv6_disabled_false lm.mem s (Nat.le_trans inv.mtu_bounds.1 inv.mtu_bounds.2)
    unfold discovery.Link.install
    rw [hdis_f, Std.bind_ok, hmc_exec, Std.bind_ok]
    simp only [Bool.false_or]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond_f), hprev, Std.bind_ok]
    refine (hkeep_exec _).trans ?_
    rw [hs1a_exec, Std.bind_ok, hs1_wo, Std.bind_ok, hs1_cap, Std.bind_ok,
        ite_eq_right_of_eq_false _ _ (eq_false hs1_len_ne4)]
    refine (hs2_exec _).trans ?_
    rw [hnew_exec, Std.bind_ok]; simp only [uncurry_apply_pair]; exact hs'_step4
  -- Construct RFC post-state `q'` for `Step.request`
  let p_inner : _root_.Link.Calls.Solicited → Bool := fun sol =>
    if sol.target.toList == bytes16 address then
      q.nd.own.any fun o => o.address == sol.target && o.anycast == anycast &&
        match o.status with | .assigned _ => true | .tentative _ => false
    else true
  let nonce_opt : Option Nat := if own_new.nonce = 0#u64 then none else some own_new.nonce.val
  let q' : _root_.Link.Calls.State :=
    { q with
      dups := q.dups.filter (fun d => d.1.toList != bytes16 address)
      nd := { q.nd with
        own := own'
        owedNa := _root_.Link.Calls.filterAssignedNa own' (q.nd.owedNa.filter p_inner)
        owedUp := if c.maxOwedUp.any (· ≤ q.nd.owedUp.length) then q.nd.owedUp
          else q.nd.owedUp ++ reports.map _root_.Link.Calls.Up.report
        started := fun x => if x.toList = bytes16 address then s.now.val else q.nd.started x
        dadTimes := fun x => if x.toList = bytes16 address then [] else q.nd.dadTimes x
        dadRefused := fun x => if x.toList = bytes16 address then none else q.nd.dadRefused x
        dadNonce := fun x => if x.toList = bytes16 address then nonce_opt else q.nd.dadNonce x
        enabled := match q.nd.enabled with | none => some s.now.val | some e => some e
        missedDeadline := m } }
  have hstep : _root_.Link.Calls.Step c q
      (.request s.now.val (.install (bytes16 address) anycast none none) own' reports) q' := by
    have hu_f : _root_.Link.Nd.isUnspecified (ip6Of address) = false := by
      cases h : _root_.Link.Nd.isUnspecified (ip6Of address)
      · rfl
      · exact absurd ((isUnspecified_ip6Of_iff address).mp h) haddr_nz
    have hlb_f : _root_.Link.Nd.isLoopback (ip6Of address) = false := by
      cases h : _root_.Link.Nd.isLoopback (ip6Of address)
      · rfl
      · exact absurd ((isLoopback_ip6Of_iff address).mp h) haddr_ne1
    have hmc_f : _root_.Link.Nd.isMulticast (ip6Of address) = false := isMulticast_ip6Of_false address haddr_nm
    have hall : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
        (.install (bytes16 address) anycast none none) own' reports := by
      left
      refine ⟨ip6Of address, ip6Of_toList address, hu_f, hlb_f, hmc_f, ?_⟩
      dsimp only [own', reports, entry_q]
      cases _root_.Link.Nd.Host.NeedsDad c.transmits anycast <;>
        simp [_root_.Link.Nd.Host.lifetimeOf, _root_.Link.Nd.expiration]
    have hguard : (c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
        (q.nd.own.any fun o => o.address.toList == bytes16 address) = true ∨
        (q.dups.any fun d => d.1.toList == bytes16 address) = true) := by
      rcases hcap with ⟨i, hi, hget⟩ | hlt4
      · right
        cases hgi : s.nd.own.val[i]? with
        | none => rw [hgi] at hget; cases hget
        | some o =>
          rw [hgi] at hget; simp only [Option.map_some, Option.some.injEq] at hget
          have ho_mem : o ∈ s.nd.own.val.take s.nd.own_len.val :=
            List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact hgi)
          cases hst : o.state with
          | Duplicate =>
            right
            obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of o.address)).mpr ⟨o, ho_mem, hst, rfl⟩
            exact List.any_eq_true.mpr ⟨(ip6Of o.address, d), hd, by rw [hget, ip6Of_toList]; simp⟩
          | Tentative =>
            left
            have hm_q : ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩ ∈ q.nd.own := by
              rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho_mem, by simp [hst]⟩
            exact List.any_eq_true.mpr ⟨_, hm_q, by rw [hget, ip6Of_toList]; simp⟩
          | Assigned =>
            left
            have hm_q : ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ ∈ q.nd.own := by
              rw [inv.own_eq]; exact List.mem_filterMap.mpr ⟨o, ho_mem, by simp [hst]⟩
            exact List.any_eq_true.mpr ⟨_, hm_q, by rw [hget, ip6Of_toList]; simp⟩
      · left
        rw [own_dups_count_eq inv, inv.maxAddrs6_eq]; simp; omega
    refine ⟨by rw [inv.clock_eq], m, hm, Or.inr ⟨hall,
      ⟨inv.ipv6_enabled, ⟨ip6Of address, ip6Of_toList address, hu_f, hlb_f, hmc_f⟩, Or.inr ⟨rfl, rfl⟩, hguard⟩,
      nonce_opt, ?_, ?_, ?_⟩⟩
    · intro v hv
      dsimp only [nonce_opt] at hv
      split at hv
      · cases hv
      · rename_i hnz
        cases hv
        have hpos : 0 < own_new.nonce.val := by
          have : own_new.nonce.val ≠ 0 := fun h0 => hnz (UScalar.eq_of_val_eq h0)
          omega
        exact ⟨hpos, hs3_eq_due.2.2.2.2⟩
    · intro hf; rw [inv.enhancedDad_c] at hf; cases hf
    · dsimp only [q', p_inner]
      rw [state_at_self q s.now.val inv.clock_eq, inv.bareIp_false]
      cases q.nd.enabled <;> rfl
  -- Prove `StateInv c s' q'` from `inv`!
  have hs'_nd : s'.nd = { s.nd with
      own := t_own, own_len := len2, generation := gen2,
      enabled := .Yes, enabled_at := s2.nd.enabled_at, random := s2.nd.random, nonces := s3.nd.nonces,
      solicitations := s2.nd.solicitations, solicit_at := s2.nd.solicit_at,
      rs_delay := s2.nd.rs_delay, last_rs := s2.nd.last_rs } := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
  have hs'_keep : LinkRecord.Keeps ([.ipv4Broadcasts, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .due] ++ LinkRecord.ndParts) s s' := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; frame_same
  have hrt : s'.nd.router_told = s.nd.router_told := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
  have hrn : s'.nd.router_next = s.nd.router_next := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]
  have hs'_keep_a : LinkRecord.Keeps ([.owedUp, .owedUpLen, .due] ++ LinkRecord.ndParts) s1_a s' := by
    rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; frame_same [hs1a_eq]
  have hs'_keep3 : LinkRecord.Keeps [.owedUp, .owedUpLen, .due, .ndOwn, .ndOwnLen, .ndGeneration] s3 s' := by
    rw [hs'_eq4]; dsimp only [s4_pre]; frame_same
  have hnot_in_s1 : ∀ o ∈ s1.nd.own.val.take s1.nd.own_len.val, o.address ≠ address := by
    intro o ho; rw [hs1_take] at ho
    have := (List.mem_filter.mp ho).2; simpa using this
  have hown_filter_eq : _root_.Link.Nd.Host.without q.nd.own (ip6Of address) =
      (s1.nd.own.val.take s1.nd.own_len.val).filterMap (fun o =>
        match o.state with
        | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
        | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
        | .Duplicate => none) := by
    rw [hs1_take]; dsimp only [_root_.Link.Nd.Host.without]; rw [inv.own_eq]
    induction (s.nd.own.val.take s.nd.own_len.val) with
    | nil => rfl
    | cons o os ih =>
      simp only [List.filterMap_cons, List.filter_cons]
      by_cases ha : o.address = address
      · have hba : (o.address != address) = false := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = false := by simp [ha]
        rw [hba]; cases o.state <;> simp [hbip, ih]
      · have hba : (o.address != address) = true := by simp [ha]
        have hbip : (ip6Of o.address != ip6Of address) = true := by
          have : ip6Of o.address ≠ ip6Of address := fun e => ha (ip6Of_inj e)
          simp [this]
        rw [hba]; simp only [↓reduceIte, List.filterMap_cons]
        cases o.state <;> simp only [List.filter_cons, hbip, ↓reduceIte, ih]
  have hown_eq' : q'.nd.own = (s'.nd.own.val.take s'.nd.own_len.val).filterMap (fun o =>
      match o.state with
      | .Tentative => some ⟨ip6Of o.address, o.anycast, .tentative ⟨o.dad.sent.val, 0⟩, none, none⟩
      | .Assigned => some ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩
      | .Duplicate => none) := by
    rw [hs'_nd]; dsimp only [q']; rw [ht_own_take, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
    dsimp only [own', entry_q]
    rcases hown_props.tentative_or_assigned with hst | hst
    · have hnd_t := hown_props.tentative_iff.mp hst
      obtain ⟨hdad, -, -⟩ := hown_props.fresh hst
      simp only [hnd_t, ↓reduceIte, hst, hown_props.address_eq, hown_props.anycast_eq, hdad]
      rw [← hown_filter_eq]; rfl
    · have hnd_f := hown_props.assigned_iff.mp hst
      simp only [hnd_f, Bool.false_eq_true, ↓reduceIte, hst, hown_props.address_eq, hown_props.anycast_eq]
      rw [← hown_filter_eq]
  have hbytes_eq_iff : ∀ a : _root_.Link.Nd.Ip6, a.toList = bytes16 address ↔ a = ip6Of address := by
    intro a; constructor
    · intro he
      apply Vector.ext; intro j hj
      have h1 := congrArg (·[j]?) (he.trans (ip6Of_toList address).symm)
      have h2 : a.toList[j]? = some a[j] := by rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
      have h3 : (ip6Of address).toList[j]? = some (ip6Of address)[j] := by rw [List.getElem?_eq_getElem (by simp; exact hj), Vector.getElem_toList]
      rw [h2, h3] at h1; exact Option.some.inj h1
    · intro h; rw [h]; exact ip6Of_toList address
  -- `owed_nd_rel`: exact match between `keep_na` and `Step.request`'s two-stage NA filter!
  have howed_nd' : ∃ dropped live, q'.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, (q'.nd.assigned x.target = true ∧
          (q'.nd.own.any fun o => o.address == x.target && o.anycast) = true) ∧
        (q'.nd.missedDeadline = true ∨
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val ∧
          ∀ t, s'.now.val ≤ t + 1 → q'.nd.deferrals t = none)) ∧
      List.Forall₂ (NdNaRel c q' s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live := by
    exact install_owed_nd c s q inv address anycast m hm keep_na hkeep_q_iff s1_a hs1a_nds own_new s' hs'_keep
        hs'_keep_a hbytes_eq_iff
  have hinv_m := inv.with_missedDeadline m (fun h => hm.mpr (Or.inl h))
  have hrs_post : RsFieldsUnchangedOrCleared s s' ∨
      (s'.nd.solicitations = 0#u8 ∧
        s'.nd.solicit_at.val = activeAt (s'.nd.enabled_at.val + s'.nd.rs_delay.val)) := by
    cases he : s1.nd.enabled with
    | No =>
      rw [he] at hs2_en
      right; rw [hs'_nd]
      exact ⟨hs2_en.2.1, hs2_sol_act he⟩
    | Yes =>
      rw [he] at hs2_en
      left
      exact {
        solicitations := by rw [hs'_nd]; exact hs2_en.2.1.trans (by rw [hs1_nd_eq])
        enabled_at := by rw [hs'_nd]; exact hs2_en.1.trans (by rw [hs1_nd_eq])
        rs_delay := by rw [hs'_nd]; exact hs2_en.2.2.2.1.trans (by rw [hs1_nd_eq])
        last_rs := by rw [hs'_nd]; exact hs2_en.2.2.2.2.trans (by rw [hs1_nd_eq])
        solicit_at := by rw [hs'_nd]; exact Or.inl (hs2_en.2.2.1.trans (by rw [hs1_nd_eq])) }
  have placesKept : tablePlaces s' = tablePlaces s :=
    tablePlaces_eq.mpr ⟨by rw [hs'_keep.neighbours], by rw [hs'_nd], upPlaces⟩
  have keepsCapacity (cap : ResolutionCapacity s) : ResolutionCapacity s' := by
    have oldLength : q.nd.owedUp.length = s.owed_up_len.val := by
      rw [inv.owed_up_eq]
      simp [ringElems]
    have length := congrArg List.length hs'_upeq
    by_cases ordinary : s.owed_up_len.val < s.upward_notices.val
    · have upCap := inv.notice_places.room.notices
      have room : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = false := by
        simp [inv.maxOwedUp_eq, oldLength, Nat.not_le.mpr ordinary]
      have single : reports.length ≤ 1 := by
        dsimp only [reports]
        split <;> simp
      rw [room] at length
      simp [ringElems, oldLength] at length
      exact resolution_capacity_of_ordinary_length s'
        (inv.notice_places.room.same placesKept hs'_keep.upward_notices) (by rw [hs'_keep.upward_notices]; omega)
    · have full : c.maxOwedUp.any (· ≤ q.nd.owedUp.length) = true := by
        simp [inv.maxOwedUp_eq, oldLength, Nat.le_of_not_gt ordinary]
      rw [full] at length
      simp [ringElems, oldLength] at length
      exact cap.frame hs'_keep.neighbours (by rw [hs'_nd]) (by omega) upPlaces
  refine ⟨s', own', reports, q', hinst_exec, hstep, hrs_post, ?_, keepsCapacity⟩
  exact
    (LinkStateFrame.inv_frame hinv_m [.addresses, .addressesLen, .ipv4Broadcasts, .neighbours, .owed, .owedStart, .owedLen, .owedUp, .owedUpStart, .owedUpLen, .now, .due, .arpDue, .ndOwn, .ndOwnLen, .ndCache, .ndRouters, .ndBaseReachableMs, .ndReachableMs, .ndRetransMs, .ndCurHopLimit, .ndLinkMtu, .ndDadTransmits, .ndNonces, .ndSolicitations, .ndSolicitAt, .ndRandom, .ndGeneration, .ndDests, .ndEnabled, .ndEnabledAt, .ndRsDelay, .ndLastRs, .ndNsUnheld, .ndDestNext, .ndRouterTold, .ndRouterNext] [.dups, .ndCache, .ndOwn, .ndStarted, .ndDadTimes, .ndRouters, .ndOwedNa, .ndEnabled, .ndOwedUp, .ndDadRefused, .ndDadNonce]
      (by frame_same using hs'_keep)
      (by frame_same [hqen])
      (by
        state_frame_rest
        case noticePlaces => exact inv.notice_places.same placesKept hs'_keep.upward_notices
        case routerTold => rw [hrt]; exact hinv_m.router_told
        case routerNext => rw [hrn]; exact hinv_m.router_next
        case routerPlaces => rw [hs'_nd]; exact hinv_m.router_places
        case stationBroadcasts =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.station_broadcasts
        case transmitsEq =>
          rw [hs'_nd]; exact inv.transmits_eq
        case random =>
          rw [hs'_nd]; exact hs2_rand
        case nonces =>
          rw [hs'_nd]; exact hs3_eq_due.2.2.2.1
        case dadOne =>
          rw [hs'_nd]; exact inv.dad_one
        case clockEq =>
          rw [hs'_keep.now]; exact inv.clock_eq
        case deferredLe =>
          rw [hs'_keep.deferred, hs'_keep.now]; exact inv.deferred_le
        case lastDeferralLe =>
          rw [hs'_keep.last_deferral, hs'_keep.now]; exact inv.last_deferral_le
        case deferralsRel =>
          rw [hs'_keep.last_deferral, hs'_keep.prior_deferral, hs'_keep.now]; exact inv.deferrals_rel
        case deferredNowFresh =>
          exact deferredNowFresh_of_sublist inv.deferred_now_fresh hs'_keep.now hs'_keep.last_deferral
            hs'_keep.prior_deferral (fun o ho => by
              rw [hs'_keep_a.owed, hs'_keep_a.owed_start, hs'_keep_a.owed_len, hs1a_nds] at ho
              split at ho
              · exact ho
              · exact List.mem_of_mem_filter ho)
        case addrs4Len =>
          rw [hs'_keep.addresses_len]; exact inv.addrs4_len
        case addrs4Nodup =>
          rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_nodup
        case addrs4Perm =>
          rw [hs'_keep.addresses, hs'_keep.addresses_len]; exact inv.addrs4_perm
        case nbNodup =>
          rw [hs'_keep.neighbours]; exact inv.nb_nodup
        case nbUnfailed =>
          rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_unfailed
        case nbResolvedInTable =>
          rw [hs'_keep.neighbours, hs'_keep.keep_ms, hs'_keep.now]; exact inv.nb_resolved_in_table
        case tablePro =>
          rw [hs'_keep.now]; exact inv.table_pro
        case askedBound =>
          rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.asked_bound
        case nbAskedLe =>
          rw [hs'_keep.neighbours, hs'_keep.now]; exact inv.nb_asked_le
        case nbEmptyCleared =>
          rw [hs'_keep.neighbours]; exact inv.nb_empty_cleared
        case arpDueBound =>
          rw [hs'_keep.addresses_len, hs'_keep.neighbours, hs'_keep.arp_due]; exact inv.arp_due_bound
        case nbWantUnicast =>
          rw [hs'_keep.neighbours]; exact inv.nb_want_unicast
        case nbArpUnresolvedWanted =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_unresolved_wanted
        case nbTold =>
          rw [hs'_keep.neighbours]
          exact inv.nb_told.of_failures4 (failures4_push _ _ (failures4_reports reports))
        case nbArpAttempts =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_attempts
        case nbArpCounted =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_counted
        case nbHoldEnds =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_hold_ends
        case nbArpWaiting =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_waiting
        case nbArpCooldown =>
          rw [hs'_eq4]; dsimp only [s4_pre]; rw [hs3_eq_due.1, hs2_eq, hs1_eq]; exact inv.nb_arp_cooldown
        case nbUsedBound =>
          rw [hs'_keep.neighbours, hs'_keep.neighbours_used]; exact inv.nb_used_bound
        case nbHintValid =>
          rw [hs'_keep.neighbours, hs'_keep.neighbours_used, hs'_keep.neighbour_hint]; exact inv.nb_hint_valid
        case owedStartLt =>
          rw [hs'_keep_a.owed_start]; exact hs1a_ost
        case owedLenLe =>
          rw [hs'_keep_a.owed_len]; exact hs1a_olen
        case owedArpRel =>
          rw [hs'_keep.address, hs'_keep_a.owed, hs'_keep_a.owed_start, hs'_keep_a.owed_len, hs1a_arps]
          exact inv.owed_arp_rel
        case owedNdRel =>
          exact howed_nd'
        case owedUpStartLt =>
          exact hs'_ust
        case owedUpLenLe =>
          exact hs'_ulen
        case owedUpEq =>
          exact hs'_upeq.symm
        case ownLenLe =>
          rw [hs'_nd]; dsimp only; omega
        case ownNonzero =>
          intro j hj o hget; rw [hs'_nd] at hj hget; dsimp only at hj hget
          rw [ht_own_val] at hget
          by_cases hje : j = s1.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
            cases hget; rw [hown_props.address_eq]; exact ⟨haddr_nz, haddr_ne1, haddr_nm⟩
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
            obtain ⟨j', hj', hget'⟩ := hmem_s1 j (by omega) o hget
            exact inv.own_nonzero j' hj' o hget'
        case ownNodup =>
          rw [hs'_nd]; dsimp only; rw [ht_own_take, List.map_append, List.map_singleton, List.nodup_append]
          have hs1_nodup : ((s1.nd.own.val.take s1.nd.own_len.val).map nd.Own.address).Nodup := by
            rw [hs1_take]; exact inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
          refine ⟨hs1_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
          simp only [List.mem_singleton] at hb; subst hb
          obtain ⟨o, ho, rfl⟩ := List.mem_map.mp ha
          rw [hown_props.address_eq]; exact hnot_in_s1 o ho
        case ownEq =>
          exact hown_eq'
        case dupsMem =>
          intro a; rw [hs'_nd]; dsimp only [q']; rw [ht_own_take, hs1_take]
          constructor
          · rintro ⟨d, hd⟩
            obtain ⟨hd_in, hd_ne⟩ := List.mem_filter.mp hd
            obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a).mp ⟨d, hd_in⟩
            refine ⟨o, List.mem_append_left _ (List.mem_filter.mpr ⟨ho, ?_⟩), hst, hip⟩
            have hne_list : a.toList ≠ bytes16 address := by simpa using hd_ne
            have hne_u : o.address ≠ address := fun e => hne_list (by rw [← hip, e]; exact ip6Of_toList address)
            simp [hne_u]
          · rintro ⟨o, ho, hst, hip⟩
            rcases List.mem_append.mp ho with ho1 | hos
            · obtain ⟨ho_in, ho_ne⟩ := List.mem_filter.mp ho1
              obtain ⟨d, hd⟩ := (inv.dups_mem a).mpr ⟨o, ho_in, hst, hip⟩
              refine ⟨d, List.mem_filter.mpr ⟨hd, ?_⟩⟩
              have hne_u : o.address ≠ address := by simpa using ho_ne
              have hne_list : a.toList ≠ bytes16 address := fun e => hne_u (ip6Of_inj (hip.trans ((hbytes_eq_iff a).mp e)))
              simp [hne_list]
            · simp only [List.mem_singleton] at hos; subst hos
              rcases hown_props.tentative_or_assigned with h | h <;> rw [h] at hst <;> cases hst
        case dupsFalse =>
          exact fun p hp => inv.dups_false p (List.mem_filter.mp hp).1
        case ownDadInv =>
          intro j hj o hget hst; rw [hs'_nd] at hj hget ⊢; dsimp only at hj hget ⊢
          rw [ht_own_val] at hget; rw [hs'_keep.now]
          by_cases hje : j = s1.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
            cases hget
            obtain ⟨hdad, hdlv, hnv⟩ := hown_props.fresh hst
            have hip_list : (ip6Of own_new.address).toList = bytes16 address := by rw [hown_props.address_eq]; exact ip6Of_toList address
            have huni : own_new.anycast = false := by
              have hnd := hown_props.tentative_iff.mp hst
              rw [hown_props.anycast_eq]
              simp [_root_.Link.Nd.Host.NeedsDad] at hnd
              exact hnd.2
            refine { unicast := huni
                     sent_le := by rw [hdad]; decide
                     started_le := by dsimp only [q']; simp [hip_list]
                     unsent := fun _ => ⟨by dsimp only [q']; simp [hip_list], by dsimp only [q']; simp [hip_list, hdlv, ownRetryAt, hnv]⟩
                     sent_once := fun h1 => by rw [hdad] at h1; cases h1 }
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
            have hj_lt1 : j < s1.nd.own_len.val := by omega
            have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
              List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
            have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
            have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
              hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
            obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
            simpa [q', hne_list] using inv.own_dad_inv j' hj' o hget' hst
        case ownRefusedInv =>
          intro j hj o hget hst; rw [hs'_nd] at hj hget; dsimp only at hj hget ⊢
          rw [ht_own_val] at hget; rw [hs'_keep.now]
          by_cases hje : j = s1.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
            cases hget
            obtain ⟨-, -, hnv⟩ := hown_props.fresh hst
            have hip_list : (ip6Of own_new.address).toList = bytes16 address := by
              rw [hown_props.address_eq]; exact ip6Of_toList address
            refine ⟨by dsimp only [q']; simp [hip_list, hnv], fun t ht => by rw [hnv] at ht; cases ht⟩
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
            have hj_lt1 : j < s1.nd.own_len.val := by omega
            have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
              List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
            have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
            have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
              hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
            obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
            simpa [q', hne_list] using LinkStateFrame.OwnFld.ofInv inv .ownRefusedInv j' hj' o hget' hst
        case ownNonceInv =>
          intro j hj o hget hst; rw [hs'_nd] at hj hget; dsimp only at hj hget
          rw [ht_own_val] at hget
          by_cases hje : j = s1.nd.own_len.val
          · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
            cases hget
            have hip_list : (ip6Of own_new.address).toList = bytes16 address := by
              rw [hown_props.address_eq]; exact ip6Of_toList address
            refine ⟨hs3_eq_due.2.2.2.2, ?_⟩
            dsimp only [q', nonce_opt]; simp [hip_list]
          · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
            have hj_lt1 : j < s1.nd.own_len.val := by omega
            have ho_mem : o ∈ s1.nd.own.val.take s1.nd.own_len.val :=
              List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hj_lt1]; exact hget)
            have hne_addr : o.address ≠ address := hnot_in_s1 o ho_mem
            have hne_list : (ip6Of o.address).toList ≠ bytes16 address := fun e =>
              hne_addr (ip6Of_inj ((hbytes_eq_iff (ip6Of o.address)).mp e))
            obtain ⟨j', hj', hget'⟩ := hmem_s1 j hj_lt1 o hget
            simpa [q', hne_list] using inv.own_nonce_inv j' hj' o hget' hst
        case cacheNodup =>
          rw [hs'_nd]; exact inv.cache_nodup
        case cacheNonmcast =>
          rw [hs'_nd]; exact inv.cache_nonmcast
        case cacheEq =>
          rw [hs'_nd]; exact inv.cache_eq
        case cacheFields =>
          intro n hn hnz; rw [hs'_nd] at hn
          have hdl : cacheDeadline s'.nd n = cacheDeadline s.nd n := by unfold cacheDeadline; rw [hs'_nd]
          rw [hdl, hs'_keep.now]; exact inv.cache_fields n hn hnz
        case cacheFailed =>
          rw [hs'_nd]; exact inv.cache_failed
        case cacheUnsendable =>
          rw [hs'_nd]; exact inv.cache_unsendable
        case ndCooldown =>
          rw [hs'_nd, hs'_keep.now]; exact inv.nd_cooldown
        case owedNsPerm =>
          rw [hs'_nd]; exact inv.owedNs_perm
        case nsTimesBound =>
          rw [hs'_nd]; exact inv.nsTimes_bound
        case nsSourced =>
          rw [hs'_nd]; exact inv.ns_sourced
        case nsUnheldLe =>
          rw [hs'_nd, hs'_keep.now]; exact inv.ns_unheld_le
        case cacheSpacedLeSince =>
          rw [hs'_nd]; exact inv.cache_spaced_le_since
        case retransChangedAtLe =>
          rw [hs'_keep.now]; exact inv.retransChangedAt_le
        case routersNodup =>
          rw [hs'_nd]; exact inv.routers_nodup
        case routersEq =>
          rw [hs'_nd]; exact inv.routers_eq
        case routersFields =>
          rw [hs'_nd, hs'_keep.now]; exact inv.routers_fields
        case destsNodup =>
          rw [hs'_nd]; exact inv.dests_nodup
        case destsNonmcast =>
          rw [hs'_nd]; exact inv.dests_nonmcast
        case destNextLt =>
          rw [hs'_nd]; exact inv.dest_next_lt
        case destsEq =>
          rw [hs'_nd]; exact inv.dests_eq
        case varsEq =>
          rw [hs'_nd]; exact inv.vars_eq
        case mtuBounds =>
          rw [hs'_nd, hs'_keep.device_mtu]; exact inv.mtu_bounds
        case retransBounds =>
          rw [hs'_nd]; exact inv.retrans_bounds
        case reachableBounds =>
          rw [hs'_nd]; exact inv.reachable_bounds
        case enabledEq =>
          rw [hs'_nd]; dsimp only [q']
          have hen_s1 : s1.nd.enabled = s.nd.enabled ∧ s1.nd.enabled_at = s.nd.enabled_at := by
            rw [hs1_nd_eq]; exact ⟨rfl, rfl⟩
          have hqen := inv.enabled_eq
          cases he : s.nd.enabled with
          | No =>
            rw [he] at hqen; rw [hqen]
            have h1 : s1.nd.enabled = .No := hen_s1.1.trans he
            rw [h1] at hs2_en; rw [hs2_en.1]
          | Yes =>
            rw [he] at hqen; rw [hqen]
            have h1 : s1.nd.enabled = .Yes := hen_s1.1.trans he
            rw [h1] at hs2_en; rw [hs2_en.1, hen_s1.2]
        case enabledInv =>
          rw [hs'_nd, hs'_keep.now]; dsimp only
          refine ⟨fun h => (nomatch h), fun _ => ?_⟩
          have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
          cases he : s1.nd.enabled with
          | No => rw [he] at hs2_en; exact ⟨by rw [hs2_en.1], hs2_en.2.2.1, hs2_en.2.2.2.1⟩
          | Yes =>
            rw [he] at hs2_en
            have h1 := inv.enabled_inv.2 (hen_s1.symm.trans he)
            have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
            have hrd : s1.nd.rs_delay = s.nd.rs_delay := by rw [hs1_nd_eq]
            exact ⟨by rw [hs2_en.1, hea]; exact h1.1, by rw [hs2_en.2.2.2.1, hrd]; exact h1.2.1, by rw [hs2_en.2.2.2.1, hrd]; exact h1.2.2⟩
        case rsLen =>
          rw [hs'_nd, hs'_keep.now]; dsimp only [q']
          have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
          cases he : s1.nd.enabled with
          | No =>
            rw [he] at hs2_en
            have h0 : s.nd.solicitations = 0#u8 := inv.enabled_inv.1 (hen_s1.symm.trans he)
            rw [hs2_en.2.1, ← h0]; exact inv.rs_len
          | Yes =>
            rw [he] at hs2_en
            have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
            rw [hs2_en.2.1, hsol]; exact inv.rs_len
        case rsLast =>
          rw [hs'_nd, hs'_keep.now]; dsimp only [q']
          cases he : s1.nd.enabled with
          | No =>
            rw [he] at hs2_en
            refine ⟨fun _ a ha late => ?_, fun h => absurd hs2_en.2.1 h⟩
            rw [hs2_en.1] at late
            have hle := inv.rs_len.2.2 a ha
            have h1 := hs2_en.2.2.1
            omega
          | Yes =>
            rw [he] at hs2_en
            have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
            have hlrs : s1.nd.last_rs = s.nd.last_rs := by rw [hs1_nd_eq]
            have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
            have hrd : s1.nd.rs_delay = s.nd.rs_delay := by rw [hs1_nd_eq]
            rw [hs2_en.2.1, hsol, hs2_en.2.2.2.2, hlrs, hs2_en.1, hea, hs2_en.2.2.2.1, hrd]
            exact inv.rs_last
        case rsSolicitAt =>
          rw [hs'_nd]; dsimp only [q']; intro hne
          have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
          cases he : s1.nd.enabled with
          | No =>
            rw [he] at hs2_en
            have h0 : s.nd.solicitations = 0#u8 := inv.enabled_inv.1 (hen_s1.symm.trans he)
            have hrs_nil : q.nd.rs = [] := List.eq_nil_of_length_eq_zero (by have := inv.rs_len.1; rw [h0] at this; exact this)
            rw [hrs_nil, hs2_en.1]
            exact ⟨rfl, ⟨by simp, by simp, .nil, by simp⟩, by simp⟩
          | Yes =>
            rw [he] at hs2_en
            have hea : s1.nd.enabled_at = s.nd.enabled_at := by rw [hs1_nd_eq]
            have hsa : s1.nd.solicit_at = s.nd.solicit_at := by rw [hs1_nd_eq]
            rw [hs2_en.1, hea]
            exact ⟨rfl, (inv.rs_solicit_at (by rw [← hsa, ← hs2_en.2.2.1]; exact hne)).2⟩
        case rsAsked =>
          rw [hs'_nd]; dsimp only [q']; intro _ h0 hmax
          have hen_s1 : s1.nd.enabled = s.nd.enabled := by rw [hs1_nd_eq]
          cases he : s1.nd.enabled with
          | No =>
            rw [he] at hs2_en
            have h1 := hs2_sol_act he
            have := u64_max_nat
            rw [hmax, u64_max_val] at h1
            unfold activeAt at h1; omega
          | Yes =>
            rw [he] at hs2_en
            have hsa : s1.nd.solicit_at = s.nd.solicit_at := by rw [hs1_nd_eq]
            have hsol : s1.nd.solicitations = s.nd.solicitations := by rw [hs1_nd_eq]
            exact inv.rs_asked (hen_s1.symm.trans he) (by rw [← hsol, ← hs2_en.2.1]; exact h0)
              (by rw [← hsa, ← hs2_en.2.2.1]; exact hmax)
        case dueBoundFld =>
          rcases hown_props.tentative_or_assigned with tested | assigned
          swap
          · have now : s'.due.val = 0 := by rw [hs'_eq4]; simp [s4_pre, assigned]
            refine ⟨?_, fun _ _ _ _ _ => ?_, fun _ _ _ => ⟨?_, fun _ => ?_⟩, fun _ _ _ => ?_⟩ <;> omega
          have kept : s'.due = s3.due := by rw [hs'_eq4]; simp only [s4_pre, tested]
          unfold dueBound; rw [hs'_nd, kept]; dsimp only
          have hdb1 := hs1_due_b
          refine ⟨by omega, ?_, ?_, ?_⟩
          · intro j hj o hget hst
            rw [ht_own_val] at hget
            by_cases hje : j = s1.nd.own_len.val
            · subst hje; rw [List.getElem?_set_self (by rw [s1.nd.own.property]; exact hs1_len_lt4)] at hget
              cases hget; exact hs3_eq_due.2.2.1 hst
            · rw [List.getElem?_set_ne (Ne.symm hje)] at hget
              have := hdb1.2.1 j (by omega) o hget hst; omega
          · intro n hn hnz
            have h1 := hdb1.2.2.1 n (by rw [hs1_nd_eq]; exact hn) hnz
            exact ⟨by omega, fun hwn => Nat.le_trans (by have := h1.2 hwn; omega)
              (nsDueAt_le_of_test_begins tested ht_own_take (by rw [hs1_nd_eq]) n)⟩
          · intro r hr hnz
            have := hdb1.2.2.2 r (by rw [hs1_nd_eq]; exact hr) hnz; omega))

end LinkLayerNdCore
