import LinkLayer.Inv.State.Invariant
import LinkLayer.Inv.State.DeferredNowFresh
import LinkLayer.Inv.State.Memory
import LinkLayer.Inv.State.Ring
import LinkLayer.Lemmas.Arp.Ring
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Router
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.StationSend
import LinkLayer.Record.Clause.Calls
import LinkLayer.Effect.Constants
import LinkLayer.Effect.QueueUp

/-! # Neighbor Discovery core proofs for `Link<Arrays>`

This file: `parameters_spec`, `resolve_owed_na_loop_repair`, `resolve_owed_na_repair_spec`, `countP_set`, and more. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_link
open LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerNdCore

attribute [local instance] LinkLayerNdCore.instDecidableEqOwnState_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqReach_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqSolicit_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqIsRouter_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqRouters_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqQueued_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqEnabled_linkLayer
attribute [local instance] LinkLayerNdCore.instDecidableEqConfirmed_linkLayer

theorem resolve_owed_na_loop_repair {c : _root_.Link.Calls.Config}
    (dst : U128) (en : nd.Entry)
    (hknown : c.answerOnlyKnownNs = true)
    (hdst_ne : dst ≠ nd.ALL_NODES)
    (hreach : en.reach ≠ .Incomplete)
    (hnm_dst : dst.val / 2 ^ 120 ≠ 0xff) :
    ∀ (m : Nat) (s : ArrayLink) (q : _root_.Link.Calls.State) (k : Usize),
      q.arp.clock = s.now.val →
      q.nd.ipv6Disabled = false →
      q.nd.cache (ip6Of dst) = some (readEntry en) →
      s.owed_start.val < 8 →
      s.owed_len.val ≤ 8 →
      List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
        (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed →
      (∃ dropped live1 live2,
        q.nd.owedNa.Perm (dropped ++ (live1 ++ live2)) ∧
        (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
          ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
            (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
              (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
            x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none)) ∧
        List.Forall₂ (NdNaRel c q s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val)) live1 ∧
        List.Forall₂ (NdNaRelPending q (ip6Of dst) s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val)) live2) →
      k.val ≤ s.owed_len.val →
      s.owed_len.val - k.val = m →
      DeferredNowFresh s →
      (∀ t : Nat, s.now.val ≤ t + 1 →
        ((q.nd.deferrals t).isSome =
          (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t))) →
      (∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val) →
      (∀ u : U64, s.prior_deferral = .At u → ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val) →
      ∃ (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State),
        discovery.Link.resolve_owed_na_loop Mem s s.now dst en.link 8#usize k =
          ok (s'.medium, s'.receive_limit, s'.device_mtu, s'.address, s'.addresses, s'.addresses_len, s'.ipv4_broadcasts, s'.broadcasts_capacity, s'.broadcasts_len,
            s'.neighbours, s'.neighbours_used, s'.neighbour_hint, s'.keep_ms, s'.unreachable_ms, s'.resolution_serial, s'.nd, s'.owed, s'.owed_start,
            s'.owed_len, s'.owed_up, s'.owed_up_start, s'.owed_up_len,
            s'.upward_notices,
            s'.now, s'.due, s'.arp_due, s'.deferred, s'.last_deferral, s'.prior_deferral) ∧
        Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q' ∧
        (∀ e ∈ es, SilentAt c s.now.val e ∧ ∃ sol mac, e = .retargetNa sol mac) ∧
        s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len } ∧
        q' = { q with nd := { q.nd with owedNa := q'.nd.owedNa, missedDeadline := q'.nd.missedDeadline } } ∧
        (q.nd.missedDeadline = true → q'.nd.missedDeadline = true) ∧
        s'.owed_start.val < 8 ∧
        (s'.owed_len.val ≤ 8 ∧ s'.owed_len.val ≤ s.owed_len.val) ∧
        List.Forall₂ (ArpOwedRel (s'.address.val.map _root_.Link.ofWire))
          (owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) q'.arp.owed ∧
        (∃ dropped live,
          q'.nd.owedNa.Perm (dropped ++ live) ∧
          (∀ x ∈ dropped, q'.nd.missedDeadline = true ∨
            ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
              (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
              x.received + 1000 < s'.now.val ∧
          ∀ t, s'.now.val ≤ t + 1 → q'.nd.deferrals t = none)) ∧
          List.Forall₂ (NdNaRel c q' s'.address)
            (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live) ∧
        DeferredNowFresh s' := by
  intro m
  induction m with
  | zero =>
    intro s q k hclk hdis hcache hs hlen harp hnd hk hm hdnf hdrel hlast hprior
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hnot : ¬ (k < s.owed_len) := by scalar_tac
    rw [ite_eq_right_of_eq_false _ _ (eq_false hnot)]
    obtain ⟨dropped, live1, live2, hperm, hdrop, hl1, hl2⟩ := hnd
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
      simp [ringElems]
    have hdrop_nil : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val = [] :=
      List.drop_eq_nil_of_le (by omega)
    have htake_all : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val =
        ringElems s.owed.val s.owed_start.val s.owed_len.val 8 :=
      List.take_of_length_le (by omega)
    rw [hdrop_nil] at hl2
    simp only [owedNds, List.filterMap_nil] at hl2
    cases hl2
    rw [htake_all] at hl1
    simp only [List.append_nil] at hperm
    exact ⟨s, [], q, rfl, .nil rfl, by simp, rfl, rfl, id, hs, ⟨hlen, le_refl _⟩, harp,
      ⟨dropped, live1, hperm, hdrop, hl1⟩, hdnf⟩
  | succ m ih =>
    intro s q k hclk hdis hcache hs hlen harp hnd hk hm hdnf hdrel hlast hprior
    rw [discovery.Link.resolve_owed_na_loop.eq_1]
    have hlt : k < s.owed_len := by scalar_tac
    rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
    have h8v : (8#usize).val = 8 := rfl
    have h1v : (1#usize).val = 1 := rfl
    obtain ⟨idx, hidx, hidxv⟩ := ring_at_spec s.owed_start k 8#usize hs (by omega) (by decide)
    rw [h8v] at hidxv
    rw [hidx, Std.bind_ok, mem_owed_ref, Std.bind_ok]
    have hidx8 : idx.val < 8 := by rw [hidxv]; exact Nat.mod_lt _ (by decide)
    obtain ⟨item, hitem, hitemv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.owed.to_slice idx (by simp [Slice.length, Array.val_to_slice]; exact hidx8))
    rw [hitem, Std.bind_ok]
    have hrl : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).length = s.owed_len.val := by
      simp [ringElems]
    have hitem_eq : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]'(by omega) = item := by
      simp only [ringElems, List.getElem_map, List.getElem_range]
      rw [← hidxv]; simp only [Array.val_to_slice] at hitemv
      rw [hitemv, LinkStationSend.getD_eq _ _ _ (by rw [owed_len_8]; exact hidx8)]
    have hdrop_cons : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k.val =
        item :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
      rw [← hitem_eq]; exact List.drop_eq_getElem_cons (by omega)
    have htake_succ : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take (k.val + 1) =
        (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [item] := by
      rw [← hitem_eq, List.take_succ_eq_append_getElem (by omega)]
    obtain ⟨dropped, live1, live2, hperm, hdrop, hl1, hl2⟩ := hnd
    cases item with
    | Arp a =>
      obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
        (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
      have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
      have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
      have hl1' : List.Forall₂ (NdNaRel c q s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k1.val)) live1 := by
        rw [hk1e, htake_succ, owedNds_append]; simp only [owedNds, List.filterMap_cons, List.filterMap_nil, List.append_nil]; exact hl1
      have hl2' : List.Forall₂ (NdNaRelPending q (ip6Of dst) s.address)
          (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop k1.val)) live2 := by
        rw [hdrop_cons] at hl2; simp [owedNds] at hl2; rw [hk1e]; exact hl2
      obtain ⟨s', es, q', hs', hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩ :=
        ih s q k1 hclk hdis hcache hs hlen harp ⟨dropped, live1, live2, hperm, hdrop, hl1', hl2'⟩ hk1le hk1rem
          hdnf hdrel hlast hprior
      exact ⟨s', es, q', by simp only [hk1, Std.bind_ok, hs'], hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩
    | Nd out =>
      rw [hdrop_cons] at hl2
      simp only [owedNds, List.filterMap_cons] at hl2
      cases hl2 with
      | cons hrel_out hl2_tail =>
        rename_i sol live2'
        have hsplit_r : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 =
            (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
              Owed.Nd out :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
          rw [← hdrop_cons, List.take_append_drop]
        by_cases hdeq : out.destination = dst
        · simp only [hdeq, ↓reduceIte]
          have hexp : ∃ (w : When) (expired : Bool),
              (match out.anycast_at with
               | When.Never => ok (When.Never, false)
               | When.At t => do
                   let i ← nd.MAX_RTR_SOLICITATION_DELAY_MS + 1#u64
                   let b ← elapsed s.now t i
                   let b1 ←
                     if b
                     then
                       do
                       let b2 ← Link.deferred_before Mem s s.now
                       ok (¬ b2)
                     else ok false
                   ok (out.anycast_at, b1)) = ok (w, expired) ∧
              w = out.anycast_at ∧
              (expired = true ↔ ∃ t : U64, out.anycast_at = .At t ∧ t.val + 1001 ≤ s.now.val ∧
                LinkEffect.deferredBefore s s.now = false) := by
            cases hat : out.anycast_at with
            | Never => exact ⟨When.Never, false, rfl, rfl, by simp⟩
            | At t =>
              obtain ⟨c1, hc1, hc1v⟩ := LinkStationSend.ok_of_spec
                (U64.add_spec (x := nd.MAX_RTR_SOLICITATION_DELAY_MS) (y := 1#u64) (by
                  simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]; have := u64_max_nat; scalar_tac))
              have hc1_val : c1.val = 1001 := by
                have h1000 : nd.MAX_RTR_SOLICITATION_DELAY_MS.val = 1000 := by simp [LinkEffect.max_rtr_solicitation_delay_ms_eq]
                have h1 : (1#u64).val = 1 := rfl
                omega
              have hb := elapsed_spec s.now t c1
              have hd := LinkEffect.deferred_before_eq Mem s s.now
              refine ⟨When.At t, decide (t.val + c1.val ≤ s.now.val) && !LinkEffect.deferredBefore s s.now,
                ?_, rfl, ?_⟩
              · simp only [hc1, hb, Std.bind_ok]
                by_cases hle : t.val + c1.val ≤ s.now.val
                · simp only [hle, decide_true, ↓reduceIte, hd, Std.bind_ok, Bool.true_and]
                  cases LinkEffect.deferredBefore s s.now <;> rfl
                · simp [hle]
              · simp [hc1_val]
          obtain ⟨w, expired, hexp_eq, hw_eq, hexp_iff⟩ := hexp
          have hre_ne : (readEntry en).reach ≠ .incomplete := by
            cases hrc : en.reach <;> simp [readEntry, readReach, hrc] at hreach ⊢
          have hre_link : (readEntry en).linkAddr = some (macOf en.link) := by
            cases hrc : en.reach <;> simp [readEntry, hrc] at hreach ⊢
          have ⟨hspec, hsrc_eq⟩ := ndNaRel_non_allNodes_src hrel_out (hdeq ▸ hdst_ne)
          cases hexp_b : expired with
          | true =>
            obtain ⟨t, ht_eq, ht_le, hnot_before⟩ := hexp_iff.mp hexp_b
            obtain ⟨item', s1, pop_owed_post⟩ :=
              pop_owed_spec s k hs hlen (by omega)
            have hpop := pop_owed_post.run
            have hs1_st := pop_owed_post.owed_start_lt
            have hs1_len := pop_owed_post.owed_len_dec
            have hs1_eq := pop_owed_post.frame
            have hs1_ring := pop_owed_post.ring
            have hanyc : (q.nd.own.any fun o => o.address == sol.target && o.anycast) = true ∧ t.val = sol.received := by
              have ha := hrel_out.anycast_at_ok
              split_ifs at ha with h
              · obtain ⟨t', ht', ht'v⟩ := ha; rw [ht_eq] at ht'; cases ht'; exact ⟨h, ht'v⟩
              · rw [ht_eq] at ha; cases ha
            have hperm1 : q.nd.owedNa.Perm ((sol :: dropped) ++ (live1 ++ live2')) := by
              have hmove : (dropped ++ (live1 ++ sol :: live2')).Perm ((sol :: dropped) ++ (live1 ++ live2')) := by
                have h1 : dropped ++ (live1 ++ sol :: live2') = (dropped ++ live1) ++ sol :: live2' := by simp [List.append_assoc]
                have h2 : (sol :: dropped) ++ (live1 ++ live2') = sol :: ((dropped ++ live1) ++ live2') := by simp [List.append_assoc]
                rw [h1, h2]; exact List.perm_middle
              exact hperm.trans hmove
            have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [owedArps_append, owedArps_append]; simp [owedArps]
            have htk_len : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
              rw [List.length_take, hrl]; omega
            have htk1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val := by
              rw [hs1_ring, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
            have hdr1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).drop k.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
              rw [hs1_ring, List.drop_append_of_le_length (by omega)]; simp [htk_len]
            have hs1_now : s1.now = s.now := by rw [hs1_eq]
            have hs1_l : s1.last_deferral = s.last_deferral := by rw [hs1_eq]
            have hs1_p : s1.prior_deferral = s.prior_deferral := by rw [hs1_eq]
            have hs1_addr : s1.address = s.address := by rw [hs1_eq]
            have ⟨hkle1, hrem1⟩ := nat_sub_sub_one hs1_len hk hm
            obtain ⟨s', es, q', hs', hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩ :=
              ih s1 q k (by rw [hs1_now]; exact hclk) hdis hcache hs1_st (by omega)
                (by rw [hs1_addr, harps1]; exact harp)
                ⟨sol :: dropped, live1, live2', hperm1, fun x hx => by
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · refine Or.inr ⟨hanyc.1, Or.inr ?_, by rw [hs1_now]; omega, ?_⟩
                    · rw [← hsrc_eq, hdeq, hcache]; simp [hre_ne]
                    · rw [hs1_now]
                      have hmem : out ∈ owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
                        rw [hsplit_r, owedNds_append]; simp [owedNds]
                      exact no_deferral_from hdrel hlast hprior (by simpa using hnot_before)
                        (not_deferred_now hdnf hmem ht_eq ht_le (by simpa using hnot_before))
                  · simpa [hs1_now] using hdrop x hx',
                  by rw [hs1_addr, htk1]; exact hl1,
                  by rw [hs1_addr, hdr1]; exact hl2_tail⟩
                hkle1 hrem1
                (deferredNowFresh_remove hdnf hs1_now hs1_l hs1_p _ _ (Owed.Nd out) hsplit_r hs1_ring)
                (by rw [hs1_now, hs1_l, hs1_p]; exact hdrel)
                (by rw [hs1_now, hs1_l]; exact hlast)
                (by rw [hs1_l, hs1_p]; exact hprior)
            refine ⟨s', es, q', ?_, hruns, by simpa [hs1_now] using hsil, by rw [hs'_eq, hs1_eq],
              hq'_eq, hmd', hst', ⟨hlen'.1, by omega⟩, harp', hnd', hdnf'⟩
            refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
            rw [bind_tc_ok]
            change (if expired = true then do let (_, self1) ← Link.pop_owed Mem s k; discovery.Link.resolve_owed_na_loop Mem self1 s.now dst en.link 8#usize k else _) = _
            rw [hexp_b, ite_eq_left_of_eq_true _ _ (eq_true rfl), hpop, bind_tc_ok]
            change discovery.Link.resolve_owed_na_loop Mem s1 s.now dst en.link 8#usize k = _
            rw [← hs1_now]; exact hs'
          | false =>
            let out' : ndwire.NdOut := { out with «to» := en.link, anycast_at := w }
            obtain ⟨s2, hs2, hs2v⟩ := LinkStationSend.ok_of_spec
              (Slice.update_spec s.owed.to_slice idx (Owed.Nd out') (by simp [Slice.length, Array.val_to_slice]; omega))
            obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
            have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
            let s1 : ArrayLink := { s with owed := arrayMutBack s.owed s2 }
            have hs1_len_eq : s1.owed_len = s.owed_len := rfl
            have hs1_val : s1.owed.val = s.owed.val.set ((s.owed_start.val + k.val) % 8) (Owed.Nd out') := by
              have hpl : s2.val = s.owed.val.set idx.val (Owed.Nd out') := by
                rw [hs2v, slice_set_val, Array.val_to_slice]
              change (arrayMutBack s.owed s2).val = _
              rw [arrayMutBack_val s.owed s2 (by rw [hpl, List.length_set, owed_len_8]; rfl), hpl, hidxv]
            have htk_len : ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length = k.val := by
              rw [List.length_take, hrl]; omega
            have hs1_ring : ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8 =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                  Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
              change ringElems s1.owed.val s.owed_start.val s.owed_len.val 8 = _
              rw [hs1_val, ringElems_set_at _ _ _ _ _ _ (owed_len_8 s) hs hlen (by omega)]
              conv_lhs => rw [hsplit_r]
              rw [List.set_append, ite_eq_right (by omega : ¬ k.val < ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val).length),
                  htk_len, Nat.sub_self, List.set_cons_zero]
            have harps1 : owedArps (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8) =
                owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8) := by
              rw [hs1_ring]; conv_rhs => rw [hsplit_r]
              rw [owedArps_append, owedArps_append]; simp [owedArps]
            have hres_q : ∃ en_q, q.nd.cache sol.ip.src = some en_q ∧ en_q.reach ≠ .incomplete ∧
                en_q.linkAddr = some (macOf en.link) :=
              ⟨readEntry en, by rw [← hsrc_eq, hdeq, hcache], hre_ne, hre_link⟩
            obtain ⟨q1, hstep1, hsil1, hq1_eq, hperm1_mid⟩ :=
              retarget_na_step (now := s.now.val) hknown hdis hperm hspec hres_q
            have hmd1 : q.nd.missedDeadline = true → q1.nd.missedDeadline = true := by
              intro h; rw [hq1_eq]; exact h
            have hq1_clk : q1.arp.clock = q.arp.clock := by rw [hq1_eq]
            have hq1_own : q1.nd.own = q.nd.own := by rw [hq1_eq]
            have hq1_cache : q1.nd.cache = q.nd.cache := by rw [hq1_eq]
            have hq1_dis : q1.nd.ipv6Disabled = false := by rw [hq1_eq]; exact hdis
            have hq1_arp : q1.arp = q.arp := by rw [hq1_eq]
            have hnmc_rep : _root_.Link.Nd.isMulticast (ndNaReplyOf q.nd.own s.address sol).destination = false := by
              rw [← hrel_out.destination_eq, hdeq]
              exact isMulticast_ip6Of_false dst hnm_dst
            have hrel' : NdNaRel c q1 s.address out' { sol with replyMac := some (macOf en.link) } :=
              ndNaRel_retargeted (q := q) (q' := q1) hrel_out hw_eq hnmc_rep hq1_clk hq1_own
                (fun _ _ found _ same => by
                  rw [hdeq, hq1_cache, hcache] at found
                  cases found
                  exact Option.some.inj (hre_link.symm.trans same))
            have hl1_q1 : List.Forall₂ (NdNaRel c q1 s.address)
                (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val)) live1 :=
              hl1.imp fun _ _ h => h.with_frame hq1_clk hq1_own hq1_cache
            have hl2_q1 : List.Forall₂ (NdNaRelPending q1 (ip6Of dst) s.address)
                (owedNds ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1))) live2' :=
              hl2_tail.imp fun _ _ h => h.with_frame hq1_clk hq1_own (by rw [hq1_cache])
            have htk1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).take k1.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [Owed.Nd out'] := by
              rw [hs1_ring, hk1e]
              have h1 : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                  Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) =
                  ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [Owed.Nd out']) ++
                    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by simp
              rw [h1, List.take_append_of_le_length (by simp [htk_len]), List.take_of_length_le (by simp [htk_len])]
            have hdr1 : (ringElems s1.owed.val s1.owed_start.val s1.owed_len.val 8).drop k1.val =
                (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by
              rw [hs1_ring, hk1e]
              have h1 : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++
                  Owed.Nd out' :: (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) =
                  ((ringElems s.owed.val s.owed_start.val s.owed_len.val 8).take k.val ++ [Owed.Nd out']) ++
                    (ringElems s.owed.val s.owed_start.val s.owed_len.val 8).drop (k.val + 1) := by simp
              rw [h1, List.drop_append_of_le_length (by simp [htk_len])]
              simp [htk_len]
            have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
            rw [← hs1_len_eq] at hk1le hk1rem
            have hperm1 : q1.nd.owedNa.Perm (dropped ++ ((live1 ++ [{ sol with replyMac := some (macOf en.link) }]) ++ live2')) := by
              simpa [List.append_assoc] using hperm1_mid
            have hdrop1 : ∀ x ∈ dropped, q1.nd.missedDeadline = true ∨
                ((q1.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
                  (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
                    (q1.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
                  x.received + 1000 < s1.now.val ∧
          ∀ t, s1.now.val ≤ t + 1 → q1.nd.deferrals t = none) := by
              intro x hx
              rcases hdrop x hx with hm0 | h2
              · exact Or.inl (hmd1 hm0)
              · have hq1_def : q1.nd.deferrals = q.nd.deferrals := by rw [hq1_eq]
                exact Or.inr (by rw [hq1_own, hq1_cache, hq1_def]; exact h2)
            obtain ⟨s', es, q', hs', hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩ :=
              ih s1 q1 k1 (by rw [hq1_clk]; exact hclk) hq1_dis (by rw [hq1_cache]; exact hcache)
                hs hlen (by rw [hq1_arp, harps1]; exact harp)
                ⟨dropped, live1 ++ [{ sol with replyMac := some (macOf en.link) }], live2', hperm1, hdrop1,
                  by rw [htk1, owedNds_append]; exact list_forall2_append hl1_q1 (List.Forall₂.cons hrel' List.Forall₂.nil),
                  by rw [hdr1]; exact hl2_q1⟩
                hk1le hk1rem
                (deferredNowFresh_replace hdnf rfl rfl rfl _ _ out out' hsplit_r hs1_ring hw_eq)
                (by rw [show q1.nd.deferrals = q.nd.deferrals by rw [hq1_eq]]; exact hdrel) hlast hprior
            have hq'_q : q' = { q with nd := { q.nd with owedNa := q'.nd.owedNa, missedDeadline := q'.nd.missedDeadline } } := by
              rw [hq'_eq, hq1_eq]
            refine ⟨s', .retargetNa sol (macOf en.link) :: es, q', ?_,
              runs_append (runs_single_step hstep1) hruns, ?_, by rw [hs'_eq], hq'_q,
              fun h => hmd' (hmd1 h), hst', ⟨hlen'.1, by rw [← hs1_len_eq]; exact hlen'.2⟩, harp', hnd', hdnf'⟩
            · refine Eq.trans (congrArg (· >>= _) hexp_eq) ?_
              rw [bind_tc_ok]
              have hout_eq : { out with destination := dst, «to» := en.link, anycast_at := w } = out' := by
                simp [out', hdeq]
              change (if expired = true then _ else do
                let (s1_, as_mut_back) ← Array.Insts.CoreConvertAsMutSlice.as_mut s.owed
                let s2_ ← Slice.update s1_ idx (Owed.Nd { out with destination := dst, «to» := en.link, anycast_at := w })
                let k1_ ← k + 1#usize
                discovery.Link.resolve_owed_na_loop Mem { s with owed := as_mut_back s2_ } s.now dst en.link 8#usize k1_) = _
              rw [hexp_b, ite_eq_right_of_eq_false _ _ (eq_false (by decide)), array_as_mut_eq, bind_tc_ok, hout_eq]
              change (do
                let s2_ ← Slice.update s.owed.to_slice idx (Owed.Nd out')
                let k1_ ← k + 1#usize
                discovery.Link.resolve_owed_na_loop Mem { s with owed := arrayMutBack s.owed s2_ } s.now dst en.link 8#usize k1_) = _
              rw [hs2, bind_tc_ok, hk1, bind_tc_ok]; exact hs'
            · intro e he
              rcases List.mem_cons.mp he with rfl | he'
              · exact ⟨hsil1, sol, macOf en.link, rfl⟩
              · exact hsil e he'
        · simp only [hdeq, ↓reduceIte]
          obtain ⟨k1, hk1, hk1v⟩ := LinkStationSend.ok_of_spec
            (Usize.add_spec (x := k) (y := 1#usize) (usize_add1_bound (by omega)))
          have hk1e : k1.val = k.val + 1 := by rw [hk1v, h1v]
          have ⟨hk1le, hk1rem⟩ := nat_sub_succ hk1e hk hm
          have hperm1 : q.nd.owedNa.Perm (dropped ++ ((live1 ++ [sol]) ++ live2')) := by
            simpa [List.append_assoc] using hperm
          obtain ⟨s', es, q', hs', hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩ :=
            ih s q k1 hclk hdis hcache hs hlen harp
              ⟨dropped, live1 ++ [sol], live2', hperm1, hdrop,
                by rw [hk1e, htake_succ, owedNds_append]; exact list_forall2_append hl1 (List.Forall₂.cons
                    (hrel_out.repaired fun same => (hdeq (ip6Of_inj same)).elim) List.Forall₂.nil),
                by rw [hk1e]; exact hl2_tail⟩
              hk1le hk1rem hdnf hdrel hlast hprior
          exact ⟨s', es, q', by simp only [hk1, Std.bind_ok, hs'], hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩

/-- What `resolve_owed_na_repair_spec` gives about `s'`, `es`, `q'`. -/
structure ResolveOwedNaRepairSpecPost (c : _root_.Link.Calls.Config) (s : ArrayLink) (q : _root_.Link.Calls.State)
    (dst : U128) (en : nd.Entry) (s' : ArrayLink) (es : List _root_.Link.Calls.Ev) (q' : _root_.Link.Calls.State) : Prop where
  run : discovery.Link.resolve_owed_na Mem s s.now dst en = ok s'
  runs : Machines.Rfc.Runs (fun x => x = q) (_root_.Link.Calls.Step c) es q'
  silent : ∀ e ∈ es, SilentAt c s.now.val e ∧ ∃ sol mac, e = .retargetNa sol mac
  incomplete_nil : en.reach = .Incomplete → es = []
  frame : s' = { s with owed := s'.owed, owed_start := s'.owed_start, owed_len := s'.owed_len }
  model_frame : q' = { q with nd := { q.nd with owedNa := q'.nd.owedNa, missedDeadline := q'.nd.missedDeadline } }
  missed_mono : q.nd.missedDeadline = true → q'.nd.missedDeadline = true
  owed_start_lt : s'.owed_start.val < 8
  owed_len_le : (s'.owed_len.val ≤ 8 ∧ s'.owed_len.val ≤ s.owed_len.val)
  arp_rel : List.Forall₂ (ArpOwedRel (s'.address.val.map _root_.Link.ofWire))
      (owedArps (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) q'.arp.owed
  nd_rel : (∃ dropped live,
      q'.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q'.nd.missedDeadline = true ∨
        ((q'.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q'.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s'.now.val ∧
          ∀ t, s'.now.val ≤ t + 1 → q'.nd.deferrals t = none)) ∧
      List.Forall₂ (NdNaRel c q' s'.address)
        (owedNds (ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8)) live)
  dnf : DeferredNowFresh s'

theorem resolve_owed_na_repair_spec {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (dst : U128) (en : nd.Entry)
    (hknown : c.answerOnlyKnownNs = true)
    (hdis : q.nd.ipv6Disabled = false)
    (hclk : q.arp.clock = s.now.val)
    (hs : s.owed_start.val < 8)
    (hlen : s.owed_len.val ≤ 8)
    (harp : List.Forall₂ (ArpOwedRel (s.address.val.map _root_.Link.ofWire))
      (owedArps (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) q.arp.owed)
    (hnd : ∃ dropped live,
      q.nd.owedNa.Perm (dropped ++ live) ∧
      (∀ x ∈ dropped, q.nd.missedDeadline = true ∨
        ((q.nd.own.any fun o => o.address == x.target && o.anycast) = true ∧
          (_root_.Link.Nd.isUnspecified x.ip.src = true ∨
            (q.nd.cache x.ip.src).any (·.reach != .incomplete) = true) ∧
          x.received + 1000 < s.now.val ∧
          ∀ t, s.now.val ≤ t + 1 → q.nd.deferrals t = none)) ∧
      List.Forall₂ (NdNaRelPending q (ip6Of dst) s.address)
        (owedNds (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)) live)
    (hcache : q.nd.cache (ip6Of dst) = some (readEntry en))
    (hnm_dst : dst.val / 2 ^ 120 ≠ 0xff)
    (hdnf : DeferredNowFresh s)
    (hdrel : ∀ t : Nat, s.now.val ≤ t + 1 →
      ((q.nd.deferrals t).isSome =
        (LinkEffect.whenAt s.last_deferral t || LinkEffect.whenAt s.prior_deferral t)))
    (hlast : ∀ u : U64, s.last_deferral = .At u → u.val ≤ s.now.val)
    (hprior : ∀ u : U64, s.prior_deferral = .At u → ∃ v : U64, s.last_deferral = .At v ∧ u.val < v.val) :
    ∃ s' es q', ResolveOwedNaRepairSpecPost c s q dst en s' es q' := by
  by_cases hinc : en.reach = .Incomplete
  · refine ⟨s, [], q, { run := ?_, runs := .nil rfl, silent := by simp, incomplete_nil := fun _ => rfl,
                        frame := rfl, model_frame := rfl, missed_mono := id,
                        owed_start_lt := hs, owed_len_le := ⟨hlen, le_refl _⟩,
                        arp_rel := harp, nd_rel := ?_, dnf := hdnf }⟩
    · unfold discovery.Link.resolve_owed_na
      simp [hinc]
    · obtain ⟨dropped, live, perm, expired, rows⟩ := hnd
      refine ⟨dropped, live, perm, expired, rows.imp fun _ _ rel => rel.repaired ?_⟩
      intro _ _ _ _ found resolved _
      rw [hcache] at found
      cases found
      exact (resolved (by simp [readEntry, readReach, hinc])).elim
  · have hmatch : (match en.reach with
        | nd.Reach.Incomplete => ok true | nd.Reach.Reachable => ok false | nd.Reach.Stale => ok false
        | nd.Reach.Delay => ok false | nd.Reach.Probe => ok false) = ok false := by
      cases h : en.reach <;> simp [h] at hinc ⊢
    by_cases hskip : s.owed_len = 0#usize ∨ dst = nd.ALL_NODES
    · refine ⟨s, [], q, { run := ?_, runs := .nil rfl, silent := by simp,
                          incomplete_nil := fun h => absurd h hinc,
                          frame := rfl, model_frame := rfl, missed_mono := id,
                          owed_start_lt := hs, owed_len_le := ⟨hlen, le_refl _⟩,
                          arp_rel := harp, nd_rel := ?_, dnf := hdnf }⟩
      · unfold discovery.Link.resolve_owed_na
        refine Eq.trans (congrArg (· >>= _) hmatch) ?_
        rcases hskip with h0 | hall
        · simp [h0]
        · simp [hall]
      · obtain ⟨dropped, live, perm, expired, rows⟩ := hnd
        refine ⟨dropped, live, perm, expired, ?_⟩
        rcases hskip with h0 | allNodes
        · have empty : ringElems s.owed.val s.owed_start.val s.owed_len.val 8 = [] := by
            simp [ringElems, h0]
          rw [empty] at rows ⊢
          cases rows
          exact .nil
        · exfalso
          rw [allNodes] at hnm_dst
          apply hnm_dst
          apply (isMulticast_ip6Of_iff nd.ALL_NODES).mp
          rw [ip6Of_allNodes]
          decide
    · have hne1 : s.owed_len ≠ 0#usize := fun h => hskip (Or.inl h)
      have hne2 : dst ≠ nd.ALL_NODES := fun h => hskip (Or.inr h)
      obtain ⟨dropped, live, hperm, hdrop, hl⟩ := hnd
      obtain ⟨s', es, q', hs', hruns, hsil, hs'_eq, hq'_eq, hmd', hst', hlen', harp', hnd', hdnf'⟩ :=
        resolve_owed_na_loop_repair dst en hknown hne2 hinc hnm_dst
          s.owed_len.val s q 0#usize hclk hdis hcache hs hlen harp
          ⟨dropped, [], live, hperm, hdrop, by simp [owedNds], by simpa using hl⟩
          (Nat.zero_le _) (by simp) hdnf hdrel hlast hprior
      refine ⟨s', es, q', { run := ?_, runs := hruns, silent := hsil,
                            incomplete_nil := fun h => absurd h hinc,
                            frame := hs'_eq, model_frame := hq'_eq, missed_mono := hmd',
                            owed_start_lt := hst', owed_len_le := hlen',
                            arp_rel := harp', nd_rel := hnd', dnf := hdnf' }⟩
      unfold discovery.Link.resolve_owed_na
      refine Eq.trans (congrArg (· >>= _) hmatch) ?_
      have hlen8 : s.owed.to_slice.len = 8#usize := by
        apply UScalar.eq_of_val_eq; simp [Slice.len, Array.val_to_slice]
      simp [hne1, hne2, array_as_ref_eq, hlen8, hs']

/-! ### `apply6`, `confirm6`, `sending6`, `wrapping6` -/

theorem countP_set {α : Type} (p : α → Bool) (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).countP p + (if p l[i] then 1 else 0) = l.countP p + (if p x then 1 else 0) := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  have hset : l.set i x = l.take i ++ x :: l.drop (i + 1) := by
    have htl : (l.take i).length = i := by rw [List.length_take]; omega
    conv_lhs => rw [hsplit, List.set_append, ite_eq_right (by omega : ¬ i < (l.take i).length), htl, Nat.sub_self, List.set_cons_zero]
  conv_lhs => rw [hset]
  conv_rhs => rw [hsplit]
  simp only [List.countP_append, List.countP_cons]
  omega

theorem filterMap_set_perm {α β : Type} (f : α → Option β) (l : List α) (i : Nat) (x : α) (hi : i < l.length) :
    (l.set i x).filterMap f = (l.take i).filterMap f ++ (f x).toList ++ (l.drop (i + 1)).filterMap f ∧
    l.filterMap f = (l.take i).filterMap f ++ (f l[i]).toList ++ (l.drop (i + 1)).filterMap f := by
  have hsplit : l = l.take i ++ l[i] :: l.drop (i + 1) := by
    conv_lhs => rw [← List.take_append_drop i l, List.drop_eq_getElem_cons hi]
  have hset : l.set i x = l.take i ++ x :: l.drop (i + 1) := by
    have htl : (l.take i).length = i := by rw [List.length_take]; omega
    conv_lhs => rw [hsplit, List.set_append, ite_eq_right (by omega : ¬ i < (l.take i).length), htl, Nat.sub_self, List.set_cons_zero]
  constructor
  · rw [hset, List.filterMap_append, List.filterMap_cons]; cases f x <;> simp [List.append_assoc]
  · conv_lhs => rw [hsplit]
    rw [List.filterMap_append, List.filterMap_cons]; cases f l[i] <;> simp [List.append_assoc]

theorem list_forall2_filter {α β : Type} {R : α → β → Prop} {p : α → Bool} {q : β → Bool}
    {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) (hpq : ∀ a b, R a b → p a = q b) :
    List.Forall₂ R (xs.filter p) (ys.filter q) := by
  induction h with
  | nil => exact .nil
  | cons hab htl ih =>
    simp only [List.filter_cons]
    rw [hpq _ _ hab]
    cases q _ with
    | true => exact .cons hab ih
    | false => exact ih

theorem whenMax_ge_left (a b : When) :
    ∀ u1 : U64, a = .At u1 → ∃ u2 : U64, whenMax a b = .At u2 ∧ u1.val ≤ u2.val := by
  intro u1 ha; subst ha
  cases b with
  | Never => exact ⟨u1, rfl, le_refl _⟩
  | At ub =>
    dsimp only [whenMax]
    split_ifs with h
    · exact ⟨u1, rfl, le_refl _⟩
    · exact ⟨ub, rfl, by omega⟩

theorem whenMax_ge_right (a b : When) :
    ∀ u1 : U64, b = .At u1 → ∃ u2 : U64, whenMax a b = .At u2 ∧ u1.val ≤ u2.val := by
  intro u1 hb; subst hb
  cases a with
  | Never => exact ⟨u1, rfl, le_refl _⟩
  | At ua =>
    dsimp only [whenMax]
    split_ifs with h
    · exact ⟨ua, rfl, by omega⟩
    · exact ⟨u1, rfl, le_refl _⟩

theorem whenMax_le_bound (a b : When) (B : Nat)
    (ha : ∀ u : U64, a = .At u → u.val ≤ B) (hb : ∀ u : U64, b = .At u → u.val ≤ B) :
    ∀ u : U64, whenMax a b = .At u → u.val ≤ B := by
  intro u h
  cases a with
  | Never => exact hb u h
  | At ua =>
    cases b with
    | Never => exact ha u h
    | At ub =>
      dsimp only [whenMax] at h
      split_ifs at h with hge
      · cases h; exact ha u rfl
      · cases h; exact hb u rfl

theorem cache_find?_set_other (l : List nd.Neighbour6) (i : Nat) (x : nd.Neighbour6) (hi : i < l.length)
    (hnodup : ∀ j k, j < l.length → k < l.length → j ≠ k →
      ∀ n1 n2, l[j]? = some n1 → l[k]? = some n2 → n1.address ≠ 0#u128 → n2.address ≠ 0#u128 → n1.address ≠ n2.address)
    (hfresh : x.address ≠ 0#u128 → ∀ j < l.length, j ≠ i → ∀ n, l[j]? = some n → n.address ≠ x.address)
    (a : _root_.Link.Nd.Ip6) :
    ((l.set i x).find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) =
      if x.address ≠ 0#u128 ∧ a = ip6Of x.address then (if x.failed then none else some (readEntry x.entry))
      else if l[i].address ≠ 0#u128 ∧ a = ip6Of l[i].address then none
      else (l.find? (fun n => n.address != 0#u128 && decide (ip6Of n.address = a))).bind
        (fun n => if n.failed then none else some (readEntry n.entry)) := by
  rw [find?_set_key nd.Neighbour6.address l i x hi hnodup hfresh a]
  by_cases h1 : x.address ≠ 0#u128 ∧ a = ip6Of x.address
  · have h1' : x.address ≠ 0#u128 ∧ ip6Of x.address = a := ⟨h1.1, h1.2.symm⟩
    rw [ite_eq_left h1', ite_eq_left h1]; rfl
  · have h1' : ¬(x.address ≠ 0#u128 ∧ ip6Of x.address = a) := fun h => h1 ⟨h.1, h.2.symm⟩
    by_cases h2 : l[i].address ≠ 0#u128 ∧ a = ip6Of l[i].address
    · have h2' : l[i].address ≠ 0#u128 ∧ ip6Of l[i].address = a := ⟨h2.1, h2.2.symm⟩
      rw [ite_eq_right h1', ite_eq_right h1, ite_eq_left h2', ite_eq_left h2]; rfl
    · have h2' : ¬(l[i].address ≠ 0#u128 ∧ ip6Of l[i].address = a) := fun h => h2 ⟨h.1, h.2.symm⟩
      rw [ite_eq_right h1', ite_eq_right h1, ite_eq_right h2', ite_eq_right h2]

theorem readActions_contains_remove (a : nd.Actions) :
    (readActions a).contains .removeRouter = decide (a.routers = .Remove) := by
  rcases a with ⟨r, s, q⟩; cases r <;> cases s <;> cases q <;> decide

theorem readActions_contains_unreach (a : nd.Actions) :
    (readActions a).contains .addressUnreachable = decide (a.queued = .Unreachable) := by
  rcases a with ⟨r, s, q⟩; cases r <;> cases s <;> cases q <;> decide

theorem readActions_filter_solicit (a : nd.Actions) :
    ((readActions a).filter fun x => x == .multicastNs || x == .unicastNs) =
      (readSolicit a.solicit).toList := by
  rcases a with ⟨r, s, q⟩; cases r <;> cases s <;> cases q <;> rfl

theorem state_at_self (q : _root_.Link.Calls.State) (t : Nat) (h : q.arp.clock = t) : q.at t = q := by
  rcases q with ⟨⟨clk, tbl, owe, ask⟩, a4, du, nd⟩
  dsimp only [_root_.Link.Calls.State.at] at h ⊢; subst h; rfl

structure Apply6BaseStateFields (before after : _root_.Link.Calls.State) (missed : Bool) : Prop where
  arp : after.arp = before.arp
  addrs4 : after.addrs4 = before.addrs4
  dups : after.dups = before.dups
  own : after.nd.own = before.nd.own
  started : after.nd.started = before.nd.started
  dad_times : after.nd.dadTimes = before.nd.dadTimes
  vars : after.nd.vars = before.nd.vars
  ns_times : after.nd.nsTimes = before.nd.nsTimes
  rs : after.nd.rs = before.nd.rs
  ras : after.nd.ras = before.nd.ras
  enabled : after.nd.enabled = before.nd.enabled
  ipv6_enabled : after.nd.ipv6Disabled = false
  retrans_changed_at : after.nd.retransChangedAt = before.nd.retransChangedAt
  dad_finished : after.nd.dadFinished = before.nd.dadFinished
  missed_deadline : after.nd.missedDeadline = missed
  router_told : after.nd.routerTold = before.nd.routerTold

/-- Auxiliary structural postconditions of `discovery.Link.apply6`. -/
theorem routers_mem_of_find?_eq {c : _root_.Link.Calls.Config} {s : ArrayLink} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) {rs : List nd.Router6} (hr_len : rs.length = 2)
    (hr_nodup : ∀ i j, i < 2 → j < 2 → i ≠ j → ∀ r1 r2, rs[i]? = some r1 → rs[j]? = some r2 →
      r1.address ≠ 0#u128 → r2.address ≠ 0#u128 → r1.address ≠ r2.address)
    (address : U128) (actions : nd.Actions)
    (hr_eq : ∀ a, (if (readActions actions).contains .removeRouter then
        fun x => if x = ip6Of address then none else q.nd.routers x else q.nd.routers) a =
      (rs.find? (fun r => r.address != 0#u128 && decide (ip6Of r.address = a))).map
        (fun r => r.since.val + r.lifetime_ms.val))
    (r : nd.Router6) (hr : r ∈ rs) (hrz : r.address ≠ 0#u128) :
    ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val := by
  have hfd1 : rs.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of r.address)) = some r := by
    cases rs with
    | nil => simp at hr_len
    | cons a tl =>
      cases tl with
      | nil => simp at hr_len
      | cons b tl2 =>
        cases tl2 with
        | cons _ _ => simp at hr_len
        | nil =>
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
          rcases hr with rfl | rfl
          · simp [hrz]
          · by_cases ha0 : a.address = 0#u128
            · simp [ha0, hrz]
            · have hne := hr_nodup 0 1 (by decide) (by decide) (by decide) a r rfl rfl ha0 hrz
              have hne_ip : ip6Of a.address ≠ ip6Of r.address := fun e => hne (ip6Of_inj e)
              simp [hne_ip, hrz]
  have hq1 := hr_eq (ip6Of r.address)
  rw [hfd1, Option.map_some] at hq1
  have hq_s : q.nd.routers (ip6Of r.address) = some (r.since.val + r.lifetime_ms.val) := by
    by_cases hc1 : (readActions actions).contains .removeRouter = true
    · simp only [hc1, ↓reduceIte] at hq1
      by_cases hc2 : ip6Of r.address = ip6Of address
      · simp [hc2] at hq1
      · simpa [hc2] using hq1
    · have hc1' : (readActions actions).contains .removeRouter = false := Bool.eq_false_iff.mpr hc1
      simp only [hc1', Bool.false_eq_true, ↓reduceIte] at hq1; exact hq1
  rw [inv.routers_eq] at hq_s
  cases hfd0 : s.nd.routers.val.find? (fun x => x.address != 0#u128 && decide (ip6Of x.address = ip6Of r.address)) with
  | none => rw [hfd0] at hq_s; cases hq_s
  | some r0 =>
    rw [hfd0, Option.map_some, Option.some.injEq] at hq_s
    have hp0 := List.find?_some hfd0
    simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at hp0
    exact ⟨r0, List.mem_of_find?_eq_some hfd0, hp0.1, hq_s⟩

/-- What `apply6` keeps when it neither removes a router nor marks the
address unreachable. -/
structure Apply6RoutersKept (s s' : ArrayLink) : Prop where
  routers : s'.nd.routers = s.nd.routers
  dests : s'.nd.dests = s.nd.dests
  generation : s'.nd.generation = s.nd.generation
  owed_up_le : s.owed_up_len.val ≤ s'.owed_up_len.val
  owed_up_step :
    (s'.owed_up = s.owed_up ∧ s'.owed_up_len = s.owed_up_len) ∨
    (s'.owed_up_len.val = s.owed_up_len.val + 1 ∧
      ∃ nb ∈ s.nd.cache.val, isPendingNd nb = true ∧
        ∀ nb' ∈ s'.nd.cache.val, nb'.address ≠ nb.address)

/-- The eviction claim `apply6` computes for `address` and `solicit`. -/
def apply6ClaimVal (s : ArrayLink) (address : U128) (solicit : nd.Solicit) : nd.Claim :=
  if decide (address ≠ 0#u128 ∧ ∃ r ∈ s.nd.routers.val, r.address = address) then .Router
  else match solicit with
    | .Nothing => .Peer
    | .Multicast | .Unicast => .Send

/-- Mapping from native `nd.Claim` to model `Link.Calls.EvictClaim`. -/
def readEvictClaim (requester : _root_.Link.Nd.Ip6) : nd.Claim → _root_.Link.Calls.EvictClaim
  | .Peer => .peer requester
  | .Send => .send requester
  | .Router => .router requester

structure Apply6Post (s : ArrayLink) (address : U128) (after1 : Option nd.Entry) (actions : nd.Actions)
    (s' : ArrayLink) : Prop where
  due_le : s'.due.val ≤ s.due.val
  owed_unchanged : actions.queued ≠ .Unreachable →
    (∀ en, after1 = some en → en.reach = .Incomplete) →
    s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len
  other_cache_mem : ∀ nb' ∈ s'.nd.cache.val, nb'.address ≠ 0#u128 → nb'.address ≠ address → nb' ∈ s.nd.cache.val
  target_cache_entry : ∀ nb' ∈ s'.nd.cache.val, nb'.address = address →
    ∃ en, after1 = some en ∧ nb'.entry = en ∧
      ((∃ nb ∈ s.nd.cache.val, nb.address = address ∧ nb.entry.reach = en.reach ∧
          nb'.since = nb.since ∧ nb'.sent = nb.sent ∧ nb'.want_ns = nb.want_ns) ∨
        nb'.since = s.now) ∧
      ((∃ i < s.nd.own_len.val, ∃ o, s.nd.own.val[i]? = some o ∧ o.state = .Assigned) →
        actions.solicit ≠ .Nothing → nb'.want_ns = actions.solicit)
  routers_preserved : ∀ r ∈ s'.nd.routers.val, r.address ≠ 0#u128 →
    ∃ r0 ∈ s.nd.routers.val, r0.address ≠ 0#u128 ∧ r0.since.val + r0.lifetime_ms.val = r.since.val + r.lifetime_ms.val
  target_cache_exists : ∀ en, after1 = some en →
    ((∃ nb ∈ s.nd.cache.val, nb.address = address) ∨
      ((∃ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v ∧ v.val < 8) ∧
        s.owed_up_len.val < 32)) →
    ∃ nb' ∈ s'.nd.cache.val, nb'.address = address
  owed_len_le : s'.owed_len.val ≤ s.owed_len.val
  routers_kept : actions.routers = .Keep → actions.queued ≠ .Unreachable → Apply6RoutersKept s s'
  target_cache_set : ∀ en, after1 = some en →
    ((∃ nb ∈ s.nd.cache.val, nb.address = address) ∨
      ((∃ v, nd.Nd.victim Mem s.nd (apply6ClaimVal s address actions.solicit) = ok v ∧ v.val < 8) ∧
        s.owed_up_len.val < 32)) →
    ∃ k, k < 8 ∧ ∃ nb', s'.nd.cache.val = s.nd.cache.val.set k nb' ∧
      nb'.address = address ∧ nb'.entry = en ∧
      ∀ j < 8, j ≠ k → ∀ nb, s.nd.cache.val[j]? = some nb → nb.address ≠ address
  target_cache_live : ∀ nb' ∈ s'.nd.cache.val, nb'.address = address → nb'.failed = false

structure Apply6ProtocolFields (before base after : _root_.Link.Calls.State)
    (deadline_missed : Prop) : Prop where
  arp : after.arp = before.arp
  addrs4 : after.addrs4 = before.addrs4
  dups : after.dups = before.dups
  own : after.nd.own = before.nd.own
  started : after.nd.started = before.nd.started
  dad_times : after.nd.dadTimes = before.nd.dadTimes
  routers : after.nd.routers = base.nd.routers
  dest : after.nd.dest = base.nd.dest
  vars : after.nd.vars = before.nd.vars
  owed_na : after.nd.owedNa = base.nd.owedNa
  ns_times : after.nd.nsTimes = before.nd.nsTimes
  rs : after.nd.rs = before.nd.rs
  ras : after.nd.ras = before.nd.ras
  enabled : after.nd.enabled = before.nd.enabled
  ipv6_enabled : after.nd.ipv6Disabled = false
  retrans_changed_at : after.nd.retransChangedAt = before.nd.retransChangedAt
  dad_finished : after.nd.dadFinished = before.nd.dadFinished
  missed_deadline : deadline_missed → after.nd.missedDeadline = true
  router_told : after.nd.routerTold = before.nd.routerTold
  router_places : after.nd.routerPlaces = base.nd.routerPlaces
  router_next : after.nd.routerNext = before.nd.routerNext

theorem runs_preserve_field {c : _root_.Link.Calls.Config} {q0 q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev} {α : Type} (read : _root_.Link.Calls.State → α)
    (hrun : Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q')
    (hpres : ∀ e ∈ es, ∀ q q'', _root_.Link.Calls.Step c q e q'' → read q'' = read q) :
    read q' = read q0 := by
  revert hpres
  induction hrun with
  | nil h => intro _; rw [h]
  | snoc r s ih =>
    rename_i log q1 q2 e
    intro hpres
    rw [hpres e (List.mem_append_right _ (List.mem_singleton_self _)) q1 q2 s]
    exact ih (fun e' he' => hpres e' (List.mem_append_left _ he'))

/-- A run whose every step keeps the refused Duplicate Address Detection
solicitations ends with them as it started. -/
theorem runs_preserve_dadRefused {c : _root_.Link.Calls.Config} {q0 q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q')
    (hpres : ∀ e ∈ es, ∀ q q'', _root_.Link.Calls.Step c q e q'' → q''.nd.dadRefused = q.nd.dadRefused) :
    q'.nd.dadRefused = q0.nd.dadRefused :=
  runs_preserve_field (fun q => q.nd.dadRefused) hrun hpres

theorem step_collect_dadRefused {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} (h : _root_.Link.Calls.Step c q (.collect t a) q'') :
    q''.nd.dadRefused = q.nd.dadRefused := by
  replace h := LinkStep.collect_iff.mp h; obtain ⟨en, m, h⟩ := h; obtain rfl := h.next; rfl

theorem step_nsUnsendable_dadRefused {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action}
    (h : _root_.Link.Calls.Step c q (.nsUnsendable t a act) q'') :
    q''.nd.dadRefused = q.nd.dadRefused := by
  replace h := LinkStep.nsUnsendable_iff.mp h; obtain ⟨m, h⟩ := h; obtain rfl := h.next; rfl

theorem step_evict_dadRefused {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {claim : _root_.Link.Calls.EvictClaim} {a : _root_.Link.Nd.Ip6}
    (h : _root_.Link.Calls.Step c q (.evict t claim a) q'') :
    q''.nd.dadRefused = q.nd.dadRefused := by
  replace h := LinkStep.evict_iff.mp h; obtain ⟨m, h⟩ := h; have hb := h.body
  cases claim with
  | peer => obtain ⟨_, _, _, _, _, rfl⟩ := hb; rfl
  | send => rcases hb with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ <;> rfl
  | router => rcases hb with ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

theorem step_retargetNa_dadRefused {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {sol : _root_.Link.Calls.Solicited} {mac : _root_.Link.Eth.Mac}
    (h : _root_.Link.Calls.Step c q (.retargetNa sol mac) q'') :
    q''.nd.dadRefused = q.nd.dadRefused := by
  replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨_, _, h⟩ := h; obtain rfl := h.next; rfl

/-- A run whose every step keeps the IPv4 cooldowns ends with them as it started. -/
theorem runs_preserve_failed4 {c : _root_.Link.Calls.Config} {q0 q' : _root_.Link.Calls.State}
    {es : List _root_.Link.Calls.Ev}
    (hrun : Machines.Rfc.Runs (fun x => x = q0) (_root_.Link.Calls.Step c) es q')
    (hpres : ∀ e ∈ es, ∀ q q'', _root_.Link.Calls.Step c q e q'' → q''.failed4 = q.failed4) :
    q'.failed4 = q0.failed4 :=
  runs_preserve_field (fun q => q.failed4) hrun hpres

theorem step_collect_failed4 {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} (h : _root_.Link.Calls.Step c q (.collect t a) q'') :
    q''.failed4 = q.failed4 := by
  replace h := LinkStep.collect_iff.mp h; obtain ⟨en, m, h⟩ := h; obtain rfl := h.next; rfl

theorem step_nsUnsendable_failed4 {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {a : _root_.Link.Nd.Ip6} {act : _root_.Link.Nd.Host.Action}
    (h : _root_.Link.Calls.Step c q (.nsUnsendable t a act) q'') :
    q''.failed4 = q.failed4 := by
  replace h := LinkStep.nsUnsendable_iff.mp h; obtain ⟨m, h⟩ := h; obtain rfl := h.next; rfl

theorem step_evict_failed4 {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {t : Nat} {claim : _root_.Link.Calls.EvictClaim} {a : _root_.Link.Nd.Ip6}
    (h : _root_.Link.Calls.Step c q (.evict t claim a) q'') :
    q''.failed4 = q.failed4 := by
  obtain ⟨_, read⟩ := LinkStep.evict_iff.mp h
  exact read.frame.2.1

theorem step_retargetNa_failed4 {c : _root_.Link.Calls.Config} {q q'' : _root_.Link.Calls.State}
    {sol : _root_.Link.Calls.Solicited} {mac : _root_.Link.Eth.Mac}
    (h : _root_.Link.Calls.Step c q (.retargetNa sol mac) q'') :
    q''.failed4 = q.failed4 := by
  replace h := LinkStep.retargetNa_iff.mp h; obtain ⟨_, _, h⟩ := h; obtain rfl := h.next; rfl

structure Apply6PlacementFields (before routed queued placed : ArrayLink) : Prop where
  nd_own : placed.nd.own = before.nd.own
  nd_own_len : placed.nd.own_len = before.nd.own_len
  nd_cache : placed.nd.cache = before.nd.cache
  nd_retrans_ms : placed.nd.retrans_ms = before.nd.retrans_ms
  nd_reachable_ms : placed.nd.reachable_ms = before.nd.reachable_ms
  nd_routers : placed.nd.routers = routed.nd.routers
  nd_dests : placed.nd.dests = routed.nd.dests
  now : placed.now = before.now
  due : placed.due = before.due
  address : placed.address = before.address
  owed : placed.owed = queued.owed
  owed_start : placed.owed_start = queued.owed_start
  owed_len : placed.owed_len = queued.owed_len
  owed_up : placed.owed_up = queued.owed_up
  owed_up_start : placed.owed_up_start = queued.owed_up_start
  owed_up_len : placed.owed_up_len = queued.owed_up_len

/-- A queued advertisement keeps its relation when the model's ARP side and own
addresses stay. -/
theorem ndNaRel_congr {c : _root_.Link.Calls.Config} {q q' : _root_.Link.Calls.State}
    {mac : Std.Array U8 6#usize} {out : ndwire.NdOut} {sol : _root_.Link.Calls.Solicited}
    (h : NdNaRel c q mac out sol) (harp : q'.arp = q.arp) (hown : q'.nd.own = q.nd.own)
    (hcache : ∀ a, q'.nd.cache a = none ∨ q'.nd.cache a = q.nd.cache a) :
    NdNaRel c q' mac out sol := by
  refine (h.with_cache ?_).with_frame (congrArg (·.clock) harp) hown rfl
  intro en link found reach macEq
  rcases hcache (ip6Of out.destination) with missing | same
  · rw [missing] at found
    cases found
  · exact ⟨en, same ▸ found, reach, macEq⟩

/-- `fail_resolution6` with the upward queue full changes nothing: the
notice cannot be queued, so the row stays as it was and its timer runs out
again on the next sweep. -/
theorem fail_resolution6_full (s : ArrayLink) (now : U64) (address : U128)
    (hfull : ¬ s.owed_up_len.val < 32) :
    discovery.Link.fail_resolution6 Mem s now address = ok s := by
  obtain ⟨idx, placed⟩ := place_spec s.nd address
  unfold discovery.Link.fail_resolution6
  rw [placed.run, Std.bind_ok, cache_len_eq, Std.bind_ok]
  have blocked : ¬ s.owed_up_len < 32#usize := hfull
  have unchanged (resolution : U64) :
      Link.queue_up Mem s (OwedUp.Unreachable address resolution) 32#usize = ok (false, s) :=
    (LinkEffect.queue_up_effect Mem _ _ _ _ _).mpr (.full (Nat.le_of_not_lt blocked))
  by_cases found : idx < 8#usize
  · rw [ite_eq_left found]
    have fits : idx.val < s.nd.cache.to_slice.val.length := by
      rw [Array.val_to_slice, cache_len_8]
      exact found
    obtain ⟨entry, read, _⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec s.nd.cache.to_slice idx fits)
    simp only [array_as_ref_eq, Std.bind_ok, read, uncurry_apply_pair]
    rw [up_capacity_spec, Std.bind_ok, unchanged, Std.bind_ok, uncurry_apply_pair]
    rfl
  · rw [ite_eq_right found]
    simp only [Std.bind_ok, uncurry_apply_pair]
    rw [up_capacity_spec, Std.bind_ok, unchanged, Std.bind_ok, uncurry_apply_pair]
    rfl

theorem cacheRow_failure_due {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : StateInv c s q) {index : Nat} {chosen : nd.Neighbour6}
    (selected : s.nd.cache.val[index]? = some chosen) (valid : chosen.address ≠ 0#u128)
    (due : chosen.failed = true → chosen.deadline.val ≤ s.now.val) :
    ∀ row ∈ s.nd.cache.val, row.address = chosen.address → row.failed = true → row.deadline.val ≤ s.now.val := by
  intro row member same failed
  obtain ⟨i, hi, hread⟩ := List.getElem_of_mem member
  have sameSlot : i = index := by
    by_contra different
    have hi8 : i < 8 := by simpa [cache_len_8] using hi
    obtain ⟨hindex, _⟩ := List.getElem?_eq_some_iff.mp selected
    have hindex8 : index < 8 := by simpa [cache_len_8] using hindex
    exact inv.cache_nodup i index hi8 hindex8 different row chosen
      (List.getElem?_eq_some_iff.mpr ⟨hi, hread⟩) selected (same ▸ valid) valid same
  subst i
  obtain ⟨_, chosenRead⟩ := List.getElem?_eq_some_iff.mp selected
  rw [chosenRead] at hread
  subst row
  exact due failed

end LinkLayerNdCore
