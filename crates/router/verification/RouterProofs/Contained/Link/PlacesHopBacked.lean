import RouterProofs.Contained.Link.PlacesHopBackedBase

/-! # `HopBacked` preservation across `fail_due_arp`, `timers`, and `want`

Continues `PlacesHopBackedBase` for `Link::fail_due_arp`, `Link::timers`,
and `Link::want`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink placesMem)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 4. Preservation across `fail_due_arp`, `timers`, and `want` -/

theorem places_hopBacked_fail_due_arp {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (h' : PlacesLinkStateRel p set v s')
    (hrun : Link.fail_due_arp placesMem s now = ok s')
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  have hloop : ∀ (k : Nat) (st : PLink) (at_ : Usize),
      8 - at_.val = k → at_.val ≤ 8 →
      PlacesLinkInv st → Link.fail_due_arp_loop placesMem st now at_ = ok s' →
      s'.medium = st.medium ∧ s'.nd.cache = st.nd.cache ∧
      (∀ hp, Link.owes_failure placesMem st hp = ok true → Link.owes_failure placesMem s' hp = ok true) ∧
      (∀ j < 8, ∀ n, st.neighbours.val[j]? = some n → (n.kept = .Wanted ∨ n.kept = .Unresolved) → n.want = .Yes →
        s'.neighbours.val[j]? = some n ∨
        Link.owes_failure placesMem s' (.V4 (core.num.U32.to_be_bytes n.address)) = ok true) := by
    intro k; induction k with
    | zero =>
      intro st at_ _ _ _ hr
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_right (by scalar_tac)] at hr
      obtain rfl := Library.ok_inj hr
      exact ⟨rfl, rfl, fun _ x => x, fun _ _ _ hg _ _ => Or.inl hg⟩
    | succ k ih =>
      intro st at_ hk hle hst hr
      have hatlt : at_.val < 8 := by omega
      rw [Link.fail_due_arp_loop.eq_1, Effect.Interface.places_neighbours_len_eq, Std.bind_ok,
        ite_eq_left (by scalar_tac)] at hr
      obtain ⟨sl, hsl, hr⟩ := Library.bind_ok_inv hr
      change Array.Insts.CoreConvertAsRefSlice.as_ref st.neighbours = ok sl at hsl
      rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
      obtain ⟨n, hn, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨_, hgn⟩ := places_slice_get_eq st.neighbours hn
      obtain ⟨bp, hbp, hr⟩ := Library.bind_ok_inv hr
      rw [LinkEffect.pending_eq] at hbp; obtain rfl := Library.ok_inj hbp
      obtain ⟨s1, hs1, hr⟩ := Library.bind_ok_inv hr
      obtain ⟨at1, hat1, hr⟩ := Library.bind_ok_inv hr
      have hat1v : at1.val = at_.val + 1 := by rw [Library.add_val hat1]; rfl
      have hstep : PlacesLinkInv s1 ∧ s1.medium = st.medium ∧ s1.nd.cache = st.nd.cache ∧
          (∀ hp, Link.owes_failure placesMem st hp = ok true → Link.owes_failure placesMem s1 hp = ok true) ∧
          (∀ j < 8, ∀ m, st.neighbours.val[j]? = some m → (m.kept = .Wanted ∨ m.kept = .Unresolved) → m.want = .Yes →
            s1.neighbours.val[j]? = some m ∨
            Link.owes_failure placesMem s1 (.V4 (core.num.U32.to_be_bytes m.address)) = ok true) := by
        split at hs1
        · split at hs1
          · obtain ⟨bsp, _, hs1⟩ := Library.bind_ok_inv hs1
            split at hs1
            · split at hs1
              · obtain ⟨cap, hcap, hs1⟩ := Library.bind_ok_inv hs1
                rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
                obtain ⟨⟨bq, sq⟩, hqu, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
                have hiq := Effect.Interface.places_queue_up_inv hst (by decide) hqu
                obtain ⟨howe_m, howe_new⟩ := places_owes_failure_of_queue_up hst hiq rfl hqu
                have hfrq : sq.medium = st.medium ∧ sq.neighbours = st.neighbours ∧ sq.nd.cache = st.nd.cache := by
                  cases (LinkEffect.queue_up_effect placesMem st _ 32#usize bq sq).mp hqu with
                  | full => exact ⟨rfl, rfl, rfl⟩
                  | queued _ _ _ _ _ _ => exact ⟨rfl, rfl, rfl⟩
                cases bq with
                | false =>
                  simp only [Bool.false_eq_true, ↓reduceIte] at hs1; obtain rfl := Library.ok_inj hs1
                  exact ⟨hiq, hfrq.1, hfrq.2.2, howe_m, fun j _ m hgm _ _ => Or.inl (hfrq.2.1.symm ▸ hgm)⟩
                | true =>
                  simp only [↓reduceIte] at hs1
                  obtain ⟨⟨_, back⟩, hmut, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
                  change Array.Insts.CoreConvertAsMutSlice.as_mut sq.neighbours = ok (_, back) at hmut
                  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
                  obtain ⟨⟨r0, put⟩, himut, hs1⟩ := Library.bind_ok_inv hs1; simp only [Std.uncurry_apply_pair] at hs1
                  simp only [lift, Std.bind_ok] at hs1
                  obtain ⟨emp, _, hs1⟩ := Library.bind_ok_inv hs1; obtain rfl := Library.ok_inj hs1
                  obtain ⟨_, hgr0, hback⟩ := places_slice_index_mut_set sq.neighbours himut emp
                  have hi1 : PlacesLinkInv { sq with neighbours := LinkLayerState.arrayMutBack sq.neighbours (put emp) } := { hiq with }
                  refine ⟨hi1, hfrq.1, hfrq.2.2, howe_m, fun j hj m hgm _ _ => ?_⟩
                  by_cases hja : j = at_.val
                  · subst hja; rw [hgn] at hgm; obtain rfl := Option.some.inj hgm
                    right
                    exact howe_new rfl (.V4 (core.num.U32.to_be_bytes n.address)) (by simp [OwedUpMatches])
                  · left; dsimp only; rw [hback, List.getElem?_set_ne (Ne.symm hja), hfrq.2.1]; exact hgm
              · obtain rfl := Library.ok_inj hs1; exact ⟨hst, rfl, rfl, fun _ x => x, fun _ _ _ hg _ _ => Or.inl hg⟩
            · obtain rfl := Library.ok_inj hs1; exact ⟨hst, rfl, rfl, fun _ x => x, fun _ _ _ hg _ _ => Or.inl hg⟩
          · obtain rfl := Library.ok_inj hs1; exact ⟨hst, rfl, rfl, fun _ x => x, fun _ _ _ hg _ _ => Or.inl hg⟩
        · obtain rfl := Library.ok_inj hs1; exact ⟨hst, rfl, rfl, fun _ x => x, fun _ _ _ hg _ _ => Or.inl hg⟩
      obtain ⟨hmed2, hc2, howe2, hnb2⟩ := ih s1 at1 (by omega) (by omega) hstep.1 hr
      refine ⟨hmed2.trans hstep.2.1, hc2.trans hstep.2.2.1, fun hp h0 => howe2 hp (hstep.2.2.2.1 hp h0),
        fun j hj m hgm hmp hmw => ?_⟩
      rcases hstep.2.2.2.2 j hj m hgm hmp hmw with hstay | howe1
      · exact hnb2 j hj m hstay hmp hmw
      · exact Or.inr (howe2 _ howe1)
  unfold Link.fail_due_arp at hrun
  obtain ⟨hmed', hc', howe', hnb'⟩ := hloop 8 s 0#usize rfl (Nat.zero_le _) h.inv hrun
  rcases hb with hres | howe
  · cases hop with
    | V4 a =>
      obtain ⟨n, hn, hna, hp, hw⟩ := places_resolving_v4_true h heth hres
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      have hj8 : j < 8 := by rw [s.neighbours.property] at hj; exact hj
      rcases hnb' j hj8 _ (List.getElem?_eq_getElem hj) hp hw with hstay | howe1
      · exact Or.inl (places_resolving_v4_of_row h' (hmed'.trans heth) hj8 hstay hna hp hw)
      · rw [hna, AddressOctets.u32_to_from] at howe1; exact Or.inr howe1
    | V6 a =>
      obtain ⟨at_, row, hpl, hat, hget, hra, hrf, hrinc⟩ := places_resolving_v6_true hres
      have hne0 : row.address ≠ 0#u128 := by
        have := (Top.places_nd_place_spec hpl).2.1 hat; rw [← hra] at this; exact this.1
      exact Or.inl (places_resolving_v6_of_row h'.extra hat (hc'.symm ▸ hget) hra hne0 hrf hrinc)
  · exact Or.inr (howe' hop howe)

private theorem places_forget6_cache_and_owed {s s' : PLink} {pl : Usize}
    (hplt8 : pl.val < 8)
    (hforg : discovery.Link.forget6 placesMem s pl = ok s') :
    s'.medium = s.medium ∧ s'.neighbours = s.neighbours ∧
    s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
    s'.nd.cache.val = s.nd.cache.val.set pl.val nd.NO_NEIGHBOUR6 := by
  unfold discovery.Link.forget6 at hforg
  obtain ⟨_, _, hforg⟩ := Library.bind_ok_inv hforg
  obtain ⟨n, _, hforg⟩ := Library.bind_ok_inv hforg
  obtain ⟨s1, hnote, hforg⟩ := Library.bind_ok_inv hforg
  have hfn : s1.medium = s.medium ∧ s1.neighbours = s.neighbours ∧ s1.nd.cache = s.nd.cache ∧
      s1.owed_up = s.owed_up ∧ s1.owed_up_start = s.owed_up_start ∧ s1.owed_up_len = s.owed_up_len := by
    unfold discovery.Link.note_ns_evicted at hnote
    obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨rows, back⟩, hmut, hforg⟩ := Library.bind_ok_inv hforg; simp only [Std.uncurry_apply_pair] at hforg
  change Array.Insts.CoreConvertAsMutSlice.as_mut s1.nd.cache = ok (rows, back) at hmut
  rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
  obtain ⟨written, hupd, hforg⟩ := Library.bind_ok_inv hforg
  obtain rfl := Library.ok_inj hforg
  have hcache' := places_array_update_val s1.nd.cache hplt8 (LinkLayerState.array_as_mut_eq s1.nd.cache) hupd
  exact ⟨hfn.1, hfn.2.1, hfn.2.2.2.1, hfn.2.2.2.2.1, hfn.2.2.2.2.2, by dsimp only; rw [hcache', hfn.2.2.1]⟩

private theorem places_apply6_hopBacked_v6 {s s' : PLink} {now : U64} {addr : U128}
    {after : Option nd.Entry} {actions : nd.Actions} {confirmed : discovery.Confirmed}
    (hinv : PlacesLinkInv s) (hinv' : PlacesLinkInv s')
    (hrun : discovery.Link.apply6 placesMem s now addr after actions confirmed = ok s')
    (hno_drop_inc : ∀ m ∈ s.nd.cache.val, m.address = addr → m.address ≠ 0#u128 →
      m.failed = false → m.entry.reach = .Incomplete →
      actions.queued = .Unreachable ∨ ∃ en, after = some en ∧ en.reach = .Incomplete) :
    s'.medium = s.medium ∧ s'.neighbours = s.neighbours ∧
    (∀ hop, Link.owes_failure placesMem s hop = ok true → Link.owes_failure placesMem s' hop = ok true) ∧
    (∀ j < 8, ∀ m, s.nd.cache.val[j]? = some m → m.address ≠ 0#u128 → m.failed = false →
      m.entry.reach = .Incomplete →
      (∃ j' < 8, ∃ m', s'.nd.cache.val[j']? = some m' ∧ m'.address = m.address ∧ m'.failed = false ∧ m'.entry.reach = .Incomplete) ∨
      Link.owes_failure placesMem s' (.V6 (core.num.U128.to_be_bytes m.address)) = ok true) := by
  have howe_rc : ∀ {s0 s1 : PLink} {by_ : U64}, PlacesLinkInv s0 → PlacesLinkInv s1 →
      discovery.Link.routers_changed placesMem s0 by_ = ok s1 →
      ∀ hp, Link.owes_failure placesMem s0 hp = ok true → Link.owes_failure placesMem s1 hp = ok true := by
    intro s0 s1 by_ hi0 hi1 hrc hp h0
    unfold discovery.Link.routers_changed at hrc
    simp only [lift, Std.bind_ok] at hrc
    obtain ⟨_, _, hrc⟩ := Library.bind_ok_inv hrc
    split at hrc
    · unfold discovery.Link.owe_parameters at hrc
      obtain ⟨_, _, hrc⟩ := Library.bind_ok_inv hrc
      obtain ⟨⟨_, sq⟩, howe, hrc⟩ := Library.bind_ok_inv hrc; simp only [Std.uncurry_apply_pair] at hrc
      have hi0' : PlacesLinkInv { s0 with nd := { s0.nd with generation := core.num.U64.wrapping_add s0.nd.generation by_ } } :=
        { hi0 with }
      have hiq := Effect.Interface.places_owe_up_inv hi0' howe
      have hsq := places_owes_failure_of_owe_up hi0' hiq howe hp h0
      split at hrc <;>
        (obtain rfl := Library.ok_inj hrc; exact places_owes_failure_mono hiq hi1 rfl (le_refl _) (fun _ _ => rfl) hsq)
    · obtain rfl := Library.ok_inj hrc; exact h0
  have hrouters_keep : ∀ {s1 : PLink} {rs : nd.Routers}, LinkEffect.Apply6Routers placesMem s addr rs s1 →
      PlacesLinkInv s1 ∧ s1.medium = s.medium ∧ s1.neighbours = s.neighbours ∧ s1.nd.cache = s.nd.cache ∧
      ∀ hp, Link.owes_failure placesMem s hp = ok true → Link.owes_failure placesMem s1 hp = ok true := by
    intro s1 rs hr
    cases hr with
    | keep => exact ⟨hinv, rfl, rfl, rfl, fun _ x => x⟩
    | remove _ hrem =>
      have hi1 := (Top.places_remove_router_inv hinv hrem).1
      have hk_rem := LinkEffect.remove_router_keeps_parts placesMem hrem
      unfold discovery.Link.remove_router at hrem
      split at hrem
      · obtain rfl := Library.ok_inj hrem; exact ⟨hinv, rfl, rfl, rfl, fun _ x => x⟩
      · rename_i hne0
        obtain ⟨⟨routers, back⟩, hasMut, hrem⟩ := Library.bind_ok_inv hrem; simp only [Std.uncurry_apply_pair] at hrem
        change Array.Insts.CoreConvertAsMutSlice.as_mut s.nd.routers = ok (routers, back) at hasMut
        rw [LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
        obtain ⟨⟨routers1, removed⟩, hloop_r, hrem⟩ := Library.bind_ok_inv hrem; simp only [Std.uncurry_apply_pair] at hrem
        obtain ⟨nd1, hdrop, hrem⟩ := Library.bind_ok_inv hrem
        have hr1_eq : routers1 = s.nd.routers.to_slice := by
          have hlr : ∀ (k : Nat) (i : Usize) (rem : U64), 2 - i.val = k → i.val ≤ 2 →
              discovery.Link.remove_router_loop addr s.nd.routers.to_slice rem i = ok (routers1, removed) →
              routers1 = s.nd.routers.to_slice := by
            intro k; induction k with
            | zero =>
              intro i rem _ _ hd
              have hle2 : ¬ (i < Slice.len s.nd.routers.to_slice) := by
                have : (Slice.len s.nd.routers.to_slice).val = 2 := by
                  rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.routers.property]; rfl
                scalar_tac
              rw [discovery.Link.remove_router_loop.eq_1, ite_eq_right hle2] at hd
              exact (Library.ok_pair_inj hd).1.symm
            | succ k ih =>
              intro i rem _ _ hd
              have hlt : i < Slice.len s.nd.routers.to_slice := by
                have : (Slice.len s.nd.routers.to_slice).val = 2 := by
                  rw [Slice.len_val, Slice.length, Array.val_to_slice, s.nd.routers.property]; rfl
                scalar_tac
              rw [discovery.Link.remove_router_loop.eq_1, ite_eq_left hlt] at hd
              obtain ⟨rt, hrt, hd⟩ := Library.bind_ok_inv hd
              have hrt0 : rt.address = 0#u128 := by
                have hget := hinv.routers_empty i.val (by omega)
                rw [(places_slice_get_eq s.nd.routers hrt).2] at hget; exact Option.some.inj hget
              rw [ite_eq_right (by rw [hrt0]; exact Ne.symm hne0)] at hd
              obtain ⟨i1, hi1, hd⟩ := Library.bind_ok_inv hd
              have hi1v : i1.val = i.val + 1 := by rw [Library.add_val hi1]; rfl
              exact ih i1 rem (by omega) (by omega) hd
          exact hlr 2 0#usize 0#u64 rfl (Nat.zero_le _) hloop_r
        have hback_eq : LinkLayerState.arrayMutBack s.nd.routers routers1 = s.nd.routers := by
          rw [hr1_eq]; exact Std.Array.ext _ _
            ((LinkLayerState.arrayMutBack_val s.nd.routers s.nd.routers.to_slice
              (by simp only [Array.val_to_slice]; exact s.nd.routers.property)).trans (Array.val_to_slice s.nd.routers))
        have hnd1_f : nd1.own_len = s.nd.own_len ∧ nd1.dest_next = s.nd.dest_next ∧
            nd1.router_next = s.nd.router_next ∧ nd1.routers = s.nd.routers ∧
            nd1.router_told = s.nd.router_told ∧ nd1.retrans_ms = s.nd.retrans_ms ∧
            nd1.random = s.nd.random ∧ nd1.nonces = s.nd.nonces := by
          unfold nd.Nd.drop_router at hdrop
          rw [ite_eq_right hne0] at hdrop
          obtain ⟨⟨_, _⟩, _, hdrop⟩ := Library.bind_ok_inv hdrop; simp only [Std.uncurry_apply_pair] at hdrop
          obtain ⟨_, _, hdrop⟩ := Library.bind_ok_inv hdrop; obtain rfl := Library.ok_inj hdrop
          exact ⟨rfl, rfl, rfl, hback_eq, rfl, rfl, rfl, rfl⟩
        have hi_pre : PlacesLinkInv { s with nd := nd1 } :=
          { hinv with
            own_len_le := by rw [hnd1_f.1]; exact hinv.own_len_le
            dest_next_lt := by rw [hnd1_f.2.1]; exact hinv.dest_next_lt
            router_next_lt := by rw [hnd1_f.2.2.1]; exact hinv.router_next_lt
            routers_empty := by rw [hnd1_f.2.2.2.1]; exact hinv.routers_empty
            router_told_zero := by rw [hnd1_f.2.2.2.2.1]; exact hinv.router_told_zero
            retrans_pos := by rw [hnd1_f.2.2.2.2.2.1]; exact hinv.retrans_pos
            random_ok := by dsimp only; rw [hnd1_f.2.2.2.2.2.2.1]; exact hinv.random_ok
            nonces_ok := by dsimp only; rw [hnd1_f.2.2.2.2.2.2.2]; exact hinv.nonces_ok }
        exact ⟨hi1, hk_rem.medium, hk_rem.neighbours, hk_rem.nd_cache, fun hp h0 => howe_rc hi_pre hi1 hrem hp h0⟩
  cases (LinkEffect.apply6_effect placesMem s now addr after actions confirmed s').mp hrun with
  | @unreachable s1 hrouters _ hfail =>
    obtain ⟨hi1, hmed1, hnb1, hc1, howe1⟩ := hrouters_keep hrouters
    unfold discovery.Link.fail_resolution6 at hfail
    obtain ⟨at_, hpl, hfail⟩ := Library.bind_ok_inv hfail
    obtain ⟨cap, hcap, hfail⟩ := Library.bind_ok_inv hfail
    rw [Effect.Interface.places_up_capacity_eq] at hcap; obtain rfl := Library.ok_inj hcap
    obtain ⟨⟨bq, sq⟩, hqu, hfail⟩ := Library.bind_ok_inv hfail; simp only [Std.uncurry_apply_pair] at hfail
    have hiq := Effect.Interface.places_queue_up_inv hi1 (by decide) hqu
    obtain ⟨howe_m, howe_new⟩ := places_owes_failure_of_queue_up hi1 hiq rfl hqu
    have hsq_f : sq.medium = s1.medium ∧ sq.neighbours = s1.neighbours ∧ sq.nd.cache = s1.nd.cache := by
      cases (LinkEffect.queue_up_effect placesMem s1 _ 32#usize bq sq).mp hqu <;> exact ⟨rfl, rfl, rfl⟩
    cases bq with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfail; obtain rfl := Library.ok_inj hfail
      exact ⟨hsq_f.1.trans hmed1, hsq_f.2.1.trans hnb1, fun hp h0 => howe_m hp (howe1 hp h0),
        fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, by rw [hsq_f.2.2, hc1]; exact hgm, rfl, hf, hinc⟩⟩
    | true =>
      simp only [↓reduceIte] at hfail
      obtain ⟨s2, hdrop, hfail⟩ := Library.bind_ok_inv hfail
      have hkdrop := LinkEffect.drop_owed_na_to_keeps_parts placesMem hdrop
      have hi2 := (Top.places_drop_owed_na_to_inv hiq hdrop).1
      rw [Effect.Interface.places_cache_len_eq, Std.bind_ok] at hfail
      obtain ⟨s3, hs3, hpass⟩ := Library.bind_ok_inv hfail
      have hkpass := LinkEffect.pass_router_keeps_parts placesMem hpass
      have hs3_ow : PlacesLinkInv s3 ∧ s3.medium = s2.medium ∧ s3.neighbours = s2.neighbours ∧
          s3.owed_up = s2.owed_up ∧ s3.owed_up_start = s2.owed_up_start ∧ s3.owed_up_len = s2.owed_up_len := by
        by_cases hlt8 : at_ < 8#usize
        · rw [ite_eq_left hlt8] at hs3
          simp only [lift, Std.bind_ok] at hs3
          obtain ⟨_, _, hs3⟩ := Library.bind_ok_inv hs3
          obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          obtain ⟨⟨_, _⟩, _, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          unfold Link.schedule at hs3
          split at hs3 <;> (obtain rfl := Library.ok_inj hs3; exact ⟨{ hi2 with }, rfl, rfl, rfl, rfl, rfl⟩)
        · rw [ite_eq_right hlt8] at hs3; obtain rfl := Library.ok_inj hs3; exact ⟨hi2, rfl, rfl, rfl, rfl, rfl⟩
      have howe_pass : ∀ hp, Link.owes_failure placesMem s3 hp = ok true → Link.owes_failure placesMem s' hp = ok true := by
        intro hp h0
        unfold discovery.Link.pass_router at hpass
        rw [Effect.Interface.places_routers_len_eq, Std.bind_ok] at hpass
        obtain ⟨pl_r, _, hpass⟩ := Library.bind_ok_inv hpass
        split at hpass
        · obtain rfl := Library.ok_inj hpass; exact h0
        · rename_i hnc
          have hpl_lt : pl_r.val < 2 := by
            have hge : ¬ (pl_r ≥ 2#usize) := fun h => hnc (by simp [h])
            scalar_tac
          obtain ⟨i0, hi0, hpass⟩ := Library.bind_ok_inv hpass
          have hi0v : i0.val = pl_r.val + 1 := by rw [Library.add_val hi0]; rfl
          obtain ⟨i1, hi1_eq, hpass⟩ := Library.bind_ok_inv hpass
          have hi1_lt : i1.val < 2 := by
            split at hi1_eq
            · obtain rfl := Library.ok_inj hi1_eq; decide
            · rename_i hne; obtain rfl := Library.ok_inj hi1_eq
              have : i0.val ≠ 2 := fun h2 => hne (UScalar.eq_of_val_eq h2); omega
          have hi3' : PlacesLinkInv { s3 with nd := { s3.nd with router_next := i1 } } :=
            { hs3_ow.1 with router_next_lt := hi1_lt }
          exact howe_rc hi3' hinv' hpass hp h0
      have howe_s3 : ∀ hp, Link.owes_failure placesMem sq hp = ok true → Link.owes_failure placesMem s' hp = ok true :=
        fun hp h0 => howe_pass hp (places_owes_failure_mono hiq hs3_ow.1
          (hs3_ow.2.2.2.2.1.trans hkdrop.owed_up_start)
          (by rw [hs3_ow.2.2.2.2.2, hkdrop.owed_up_len])
          (fun _ _ => by rw [hs3_ow.2.2.2.1, hkdrop.owed_up, hs3_ow.2.2.2.2.1, hkdrop.owed_up_start]) h0)
      have howe' : ∀ hp, Link.owes_failure placesMem s hp = ok true → Link.owes_failure placesMem s' hp = ok true :=
        fun hp h0 => howe_s3 hp (howe_m hp (howe1 hp h0))
      have howe_addr : Link.owes_failure placesMem s' (.V6 (core.num.U128.to_be_bytes addr)) = ok true :=
        howe_s3 _ (howe_new rfl (.V6 (core.num.U128.to_be_bytes addr)) (by simp [OwedUpMatches, AddressOctets.u128_from_to]))
      refine ⟨hkpass.medium.trans (hs3_ow.2.1.trans (hkdrop.medium.trans (hsq_f.1.trans hmed1))),
        hkpass.neighbours.trans (hs3_ow.2.2.1.trans (hkdrop.neighbours.trans (hsq_f.2.1.trans hnb1))),
        howe', fun j hj m hgm hne0 hf hinc => ?_⟩
      by_cases hma : m.address = addr
      · right; rw [hma]; exact howe_addr
      · left
        by_cases hlt8 : at_ < 8#usize
        · rw [ite_eq_left hlt8] at hs3
          have hne_idx : j ≠ at_.val := by
            intro heq; subst heq
            obtain ⟨_, hfound, _⟩ := Top.places_nd_place_spec hpl
            obtain ⟨_, hmap⟩ := hfound hlt8; rw [hc1, hgm, Option.map_some] at hmap
            exact hma (Option.some.inj hmap)
          simp only [lift, Std.bind_ok] at hs3
          obtain ⟨dl, _, hs3⟩ := Library.bind_ok_inv hs3
          obtain ⟨⟨_, back⟩, hmut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          change Array.Insts.CoreConvertAsMutSlice.as_mut s2.nd.cache = ok (_, back) at hmut
          rw [LinkLayerState.array_as_mut_eq] at hmut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hmut
          obtain ⟨⟨_, put⟩, himut, hs3⟩ := Library.bind_ok_inv hs3; simp only [Std.uncurry_apply_pair] at hs3
          obtain ⟨_, _, hback⟩ := places_slice_index_mut_set s2.nd.cache himut _
          unfold Link.schedule at hs3
          split at hs3 <;>
            (obtain rfl := Library.ok_inj hs3;
             exact ⟨j, hj, m, by rw [hkpass.nd_cache]; dsimp only; rw [hback, List.getElem?_set_ne (Ne.symm hne_idx), hkdrop.nd_cache, hsq_f.2.2, hc1]; exact hgm, rfl, hf, hinc⟩)
        · rw [ite_eq_right hlt8] at hs3; obtain rfl := Library.ok_inj hs3
          exact ⟨j, hj, m, by rw [hkpass.nd_cache, hkdrop.nd_cache, hsq_f.2.2, hc1]; exact hgm, rfl, hf, hinc⟩
  | @kept s1 pl len hsettle hrest =>
    have hlen8 : len = 8#usize := Library.ok_inj (hsettle.size.symm.trans (Effect.Interface.places_cache_len_eq s1.nd))
    subst hlen8
    obtain ⟨hi1, hmed1, hnb1, hc1, howe1⟩ := hrouters_keep hsettle.routers
    cases hrest with
    | absent _ | full _ _ _ =>
      exact ⟨hmed1, hnb1, howe1, fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, hc1.symm ▸ hgm, rfl, hf, hinc⟩⟩
    | forget hfound hforg =>
      have hplt8 : pl.val < 8 := hfound.1
      obtain ⟨hmed_f, hnb_f, howu, hows, howl, hcache'⟩ := places_forget6_cache_and_owed hplt8 hforg
      refine ⟨hmed_f.trans hmed1, hnb_f.trans hnb1,
        fun hp h0 => places_owes_failure_mono hi1 hinv' hows (by rw [howl]) (fun _ _ => by rw [howu, hows]) (howe1 hp h0),
        fun j hj m hgm hne0 hf0 hinc0 => ?_⟩
      have hne_idx : j ≠ pl.val := by
        intro heq; subst heq
        obtain ⟨_, hfound', _⟩ := Top.places_nd_place_spec hsettle.place
        obtain ⟨_, hmap⟩ := hfound' hplt8; rw [hc1, hgm, Option.map_some] at hmap
        rcases hno_drop_inc m (List.mem_of_getElem? hgm) (Option.some.inj hmap) hne0 hf0 hinc0 with hq | ⟨_, hne, _⟩
        · exact absurd hq hsettle.kept
        · cases hne
      exact Or.inl ⟨j, hj, m, by rw [hcache', List.getElem?_set_ne (Ne.symm hne_idx), hc1]; exact hgm, rfl, hf0, hinc0⟩
    | evictRefused _ _ _ _ _ _ _ _ hgive =>
      cases (LinkEffect.give_up_place_effect placesMem s1 _ false s').mp hgive with
      | resolving _ _ _ hqu =>
        cases (LinkEffect.queue_up_effect placesMem s1 _ _ false s').mp hqu with
        | full => exact ⟨hmed1, hnb1, howe1, fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, hc1.symm ▸ hgm, rfl, hf, hinc⟩⟩
    | @update en _ _ s2 _ _ _ _ _ _ hfound hpl =>
      obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      have hplt8 : pl.val < 8 := by
        obtain ⟨hle, _, _⟩ := Top.places_nd_place_spec hsettle.place
        have : pl.val ≠ 8 := fun h8 => hfound (UScalar.eq_of_val_eq h8)
        omega
      have hback_val := places_array_update_val s2.nd.cache hplt8 hmut hupd
      have hcache' := (congrArg (fun a : Std.Array nd.Neighbour6 8#usize => a.val) hkfin.nd_cache).trans hback_val
      have hs2_eq : s2 = s1 := by cases hpl.evict with | keep => rfl | note hfr => cases hfr
      subst hs2_eq
      refine ⟨hkfin.medium.trans hmed1, hkfin.neighbours.trans hnb1,
        fun hp h0 => places_owes_failure_mono hi1 hinv' hkfin.owed_up_start (by rw [hkfin.owed_up_len])
          (fun _ _ => by rw [hkfin.owed_up, hkfin.owed_up_start]) (howe1 hp h0),
        fun j hj m hgm hne0 hf0 hinc0 => Or.inl ?_⟩
      by_cases hjp : j = pl.val
      · subst hjp
        obtain ⟨_, hfound', _⟩ := Top.places_nd_place_spec hsettle.place
        obtain ⟨_, hmap⟩ := hfound' hplt8; rw [hc1, hgm, Option.map_some] at hmap
        have hma : m.address = addr := Option.some.inj hmap
        rcases hno_drop_inc m (List.mem_of_getElem? hgm) hma hne0 hf0 hinc0 with hq | ⟨en0, hen0, hinc_en⟩
        · exact absurd hq hsettle.kept
        · obtain rfl := Option.some.inj hen0
          exact ⟨pl.val, hplt8, _, by rw [hcache', List.getElem?_set_self (by rw [s2.nd.cache.property]; exact hplt8)], hma.symm, rfl, hinc_en⟩
      · exact ⟨j, hj, m, by rw [hcache', List.getElem?_set_ne (Ne.symm hjp), hc1]; exact hgm, rfl, hf0, hinc0⟩
    | @fresh en _ pSlot sl bef s2 _ _ _ _ _ _ _ _ _ _ hpl =>
      obtain ⟨rows, back, written, hmut, hupd, hkfin, _⟩ := LinkEffect.finish_apply6_writes placesMem hpl.finish
      have hplt8 : pSlot.val < 8 := by
        have hidx := hpl.row; have hsl := hpl.slice
        change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        obtain ⟨hlt, _⟩ := places_slice_get_eq s1.nd.cache hidx; rw [s1.nd.cache.property] at hlt; exact hlt
      have hbef_get : s1.nd.cache.val[pSlot.val]? = some bef := by
        have hidx := hpl.row; have hsl := hpl.slice
        change Array.Insts.CoreConvertAsRefSlice.as_ref s1.nd.cache = ok sl at hsl
        rw [LinkLayerState.array_as_ref_eq] at hsl; obtain rfl := Library.ok_inj hsl
        exact (places_slice_get_eq s1.nd.cache hidx).2
      have hback_val := places_array_update_val s2.nd.cache hplt8 hmut hupd
      have hcache' := (congrArg (fun a : Std.Array nd.Neighbour6 8#usize => a.val) hkfin.nd_cache).trans hback_val
      have hs2_keep : PlacesLinkInv s2 ∧ s2.medium = s1.medium ∧ s2.neighbours = s1.neighbours ∧ s2.nd.cache = s1.nd.cache ∧
          (∀ hp, Link.owes_failure placesMem s1 hp = ok true → Link.owes_failure placesMem s2 hp = ok true) ∧
          (bef.address ≠ 0#u128 → bef.failed = false → bef.entry.reach = .Incomplete →
            Link.owes_failure placesMem s2 (.V6 (core.num.U128.to_be_bytes bef.address)) = ok true) := by
        cases hpl.evict with
        | keep h0 =>
          have h0' : bef.address = 0#u128 := UScalar.eq_of_val_eq (by simp at h0; exact h0)
          exact ⟨hi1, rfl, rfl, rfl, fun _ x => x, fun hne => (hne h0').elim⟩
        | note hfr hne hgive hnote =>
          rename_i sm
          have hfn : s2.medium = sm.medium ∧ s2.neighbours = sm.neighbours ∧ s2.nd.cache = sm.nd.cache ∧
              s2.owed_up = sm.owed_up ∧ s2.owed_up_start = sm.owed_up_start ∧ s2.owed_up_len = sm.owed_up_len := by
            unfold discovery.Link.note_ns_evicted at hnote
            obtain ⟨_, _, hnote⟩ := Library.bind_ok_inv hnote; obtain rfl := Library.ok_inj hnote
            exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          cases (LinkEffect.give_up_place_effect placesMem s1 bef true sm).mp hgive with
          | idle hni =>
            have hi2 := (Top.places_note_ns_evicted_inv hi1 hnote).1
            exact ⟨hi2, hfn.1, hfn.2.1, hfn.2.2.1,
              fun hp h0 => places_owes_failure_mono hi1 hi2 hfn.2.2.2.2.1 (by rw [hfn.2.2.2.2.2]) (fun _ _ => by rw [hfn.2.2.2.1, hfn.2.2.2.2.1]) h0,
              fun _ hf hinc => by simp [hinc, hf] at hni⟩
          | resolving _ _ hcap_r hqu =>
            have hcap32 : _ = 32#usize := Library.ok_inj (hcap_r.symm.trans (Effect.Interface.places_up_capacity_eq s1))
            subst hcap32
            have him := Effect.Interface.places_queue_up_inv hi1 (by decide) hqu
            have hi2 := (Top.places_note_ns_evicted_inv him hnote).1
            obtain ⟨howe_m, howe_new⟩ := places_owes_failure_of_queue_up hi1 him rfl hqu
            have hmf : sm.medium = s1.medium ∧ sm.neighbours = s1.neighbours ∧ sm.nd.cache = s1.nd.cache := by
              cases (LinkEffect.queue_up_effect placesMem s1 _ _ true sm).mp hqu; exact ⟨rfl, rfl, rfl⟩
            exact ⟨hi2, hfn.1.trans hmf.1, hfn.2.1.trans hmf.2.1, hfn.2.2.1.trans hmf.2.2,
              fun hp h0 => places_owes_failure_mono him hi2 hfn.2.2.2.2.1 (by rw [hfn.2.2.2.2.2]) (fun _ _ => by rw [hfn.2.2.2.1, hfn.2.2.2.2.1]) (howe_m hp h0),
              fun _ _ _ => places_owes_failure_mono him hi2 hfn.2.2.2.2.1 (by rw [hfn.2.2.2.2.2]) (fun _ _ => by rw [hfn.2.2.2.1, hfn.2.2.2.2.1])
                (howe_new rfl (.V6 (core.num.U128.to_be_bytes bef.address)) (by simp [OwedUpMatches, AddressOctets.u128_from_to]))⟩
      have howe_all : ∀ hp, Link.owes_failure placesMem s hp = ok true → Link.owes_failure placesMem s' hp = ok true :=
        fun hp h0 => places_owes_failure_mono hs2_keep.1 hinv' hkfin.owed_up_start (by rw [hkfin.owed_up_len])
          (fun _ _ => by rw [hkfin.owed_up, hkfin.owed_up_start]) (hs2_keep.2.2.2.2.1 hp (howe1 hp h0))
      refine ⟨hkfin.medium.trans (hs2_keep.2.1.trans hmed1), hkfin.neighbours.trans (hs2_keep.2.2.1.trans hnb1),
        howe_all, fun j hj m hgm hne0 hf0 hinc0 => ?_⟩
      by_cases hjp : j = pSlot.val
      · subst hjp
        rw [hc1, hgm] at hbef_get; obtain rfl := Option.some.inj hbef_get
        right
        exact places_owes_failure_mono hs2_keep.1 hinv' hkfin.owed_up_start (by rw [hkfin.owed_up_len])
          (fun _ _ => by rw [hkfin.owed_up, hkfin.owed_up_start]) (hs2_keep.2.2.2.2.2 hne0 hf0 hinc0)
      · left
        exact ⟨j, hj, m, by rw [hcache', List.getElem?_set_ne (Ne.symm hjp), hs2_keep.2.2.2.1, hc1]; exact hgm, rfl, hf0, hinc0⟩

theorem places_hopBacked_timers {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {now : U64}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet)
    (h' : PlacesLinkStateRel p set v s')
    (hrun : discovery.Link.timers placesMem s now = ok s')
    (hnow_le : now.val ≤ v.ms)
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  obtain ⟨own, cache, routers, due, hloop0, hloop1, hloop2, _, hs'⟩ := LinkEffect.timers_steps placesMem hrun
  obtain ⟨hs0_rel, hm0, hnb0, hc0, howe0⟩ :=
    places_timers_loop0_keeps
      (P := fun _ st => PlacesLinkStateRel p set v st ∧ st.medium = .Ethernet ∧
        st.neighbours = s.neighbours ∧ st.nd.cache = s.nd.cache ∧
        ∀ hp, Link.owes_failure placesMem s hp = ok true → Link.owes_failure placesMem st hp = ok true)
      ⟨h, heth, rfl, rfl, fun _ x => x⟩
      (fun st at_ _ hlt hoget ⟨hst, hme, hnb, hc, howe⟩ =>
        ⟨fun _ => ⟨hst, hme, hnb, hc, howe⟩, fun s1 host _ hs1 => by
          obtain ⟨hs1_rel, hs1_eth, _⟩ := places_dad_timer_eth_preserves hst hme hlt
            (fun o' hg => by rw [hoget] at hg; obtain rfl := Option.some.inj hg; exact host) hs1 hnow_le
          have hlen1 := (Top.places_dad_timer_inv hst.inv hs1).2.2
          obtain ⟨_, _, _, ⟨rfl, _⟩ | ⟨_, mid, _, hmid, _, howe_q⟩⟩ := places_dad_timer_run hs1
          · exact ⟨hlen1, hst, hme, hnb, hc, howe⟩
          · have hkq := LinkEffect.queue_up_keeps_parts placesMem ((LinkEffect.owe_up_run placesMem).mp howe_q)
            have hi_mid : PlacesLinkInv mid := Top.placesLinkInv_copy (s' := mid) hst.inv
              (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
              (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
              (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid]) (by rw [hmid])
            exact ⟨hlen1, hs1_rel, hs1_eth, hkq.neighbours.trans ((show mid.neighbours = st.neighbours by rw [hmid]).trans hnb),
              hkq.nd_cache.trans ((show mid.nd.cache = st.nd.cache by rw [hmid]).trans hc),
              fun hp h0 => places_owes_failure_of_owe_up hi_mid hs1_rel.inv howe_q hp
                (places_owes_failure_mono hst.inv hi_mid (by rw [hmid]) (by rw [hmid])
                  (fun _ _ => by rw [show mid.owed_up = st.owed_up by rw [hmid], show mid.owed_up_start = st.owed_up_start by rw [hmid]])
                  (howe hp h0))⟩⟩) hloop0
  let s0 : PLink := LinkEffect.linkOfRow49 own
  obtain ⟨hi1, _, hm1, hnb1, howe1, hinc1⟩ :=
    places_timers_loop1_keeps
      (P := fun _ st => PlacesLinkInv st ∧ Top.ExtraSettleInv st ∧ st.medium = .Ethernet ∧ st.neighbours = s0.neighbours ∧
        (∀ hp, Link.owes_failure placesMem s0 hp = ok true → Link.owes_failure placesMem st hp = ok true) ∧
        (∀ j < 8, ∀ m, s0.nd.cache.val[j]? = some m → m.address ≠ 0#u128 → m.failed = false → m.entry.reach = .Incomplete →
          (∃ j' < 8, ∃ m', st.nd.cache.val[j']? = some m' ∧ m'.address = m.address ∧ m'.failed = false ∧ m'.entry.reach = .Incomplete) ∨
          Link.owes_failure placesMem st (.V6 (core.num.U128.to_be_bytes m.address)) = ok true))
      ⟨hs0_rel.inv, hs0_rel.extra, hm0, rfl, fun _ x => x, fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, hgm, rfl, hf, hinc⟩⟩
      (fun st at_ n hatlt hgn ⟨hst, hxst, hme, hnb_st, howe_st, hinc_st⟩ =>
        ⟨fun _ => ⟨hst, hxst, hme, hnb_st, howe_st, hinc_st⟩, fun sMid s1 hnz hstep huns => by
          have hmid_k : PlacesLinkInv sMid ∧ Top.ExtraSettleInv sMid ∧ sMid.medium = .Ethernet ∧ sMid.neighbours = st.neighbours ∧
              (∀ hp, Link.owes_failure placesMem st hp = ok true → Link.owes_failure placesMem sMid hp = ok true) ∧
              (∀ j < 8, ∀ m, st.nd.cache.val[j]? = some m → m.address ≠ 0#u128 → m.failed = false →
                m.entry.reach = .Incomplete →
                (∃ j' < 8, ∃ m', sMid.nd.cache.val[j']? = some m' ∧ m'.address = m.address ∧ m'.failed = false ∧ m'.entry.reach = .Incomplete) ∨
                Link.owes_failure placesMem sMid (.V6 (core.num.U128.to_be_bytes m.address)) = ok true) := by
            rcases hstep with ⟨hwn, _, hmid⟩ | ⟨_, rfl⟩
            · have hiM := (Top.places_neighbour_timer_inv hst hmid).1
              have hxM := (Top.places_neighbour_timer_extra_inv hxst (by rw [hme]; simp) (fun at0 m hp hgm => by
                rw [Top.places_nd_place_eq_of_nodup hxst hatlt hgn hnz hp, hgn] at hgm
                obtain rfl := Option.some.inj hgm; exact ⟨hwn, rfl⟩) hmid).1
              have hnodup_n : ∀ m ∈ st.nd.cache.val, m.address = n.address → m = n := fun m hm hma => by
                obtain ⟨j, hj, hgj⟩ := List.getElem_of_mem hm
                have hj8 : j < 8 := by rw [st.nd.cache.property] at hj; exact hj
                by_cases hja : j = at_.val
                · subst hja; rw [← hgj]; exact Option.some.inj (by rw [← List.getElem?_eq_getElem hj, hgn])
                · exact absurd hma.symm (hxst.cache_nodup at_.val j hatlt hj8 (Ne.symm hja) n m hgn (by rw [List.getElem?_eq_getElem hj, hgj]) hnz)
              cases places_neighbour_timer_run hxst hatlt hgn hnz hmid with
              | noop _ => exact ⟨hst, hxst, hme, rfl, fun _ x => x, fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, hgm, rfl, hf, hinc⟩⟩
              | forget hnf hfg =>
                obtain ⟨hmed_f, hnb_f, howu, hows, howl, hcache'⟩ := places_forget6_cache_and_owed hatlt hfg
                refine ⟨hiM, hxM, hmed_f.trans hme, hnb_f,
                  fun hp h0 => places_owes_failure_mono hst hiM hows (by rw [howl]) (fun _ _ => by rw [howu, hows]) h0,
                  fun j hj m hgm _ hf hinc => Or.inl ?_⟩
                have hja : j ≠ at_.val := fun heq => by subst heq; rw [hgn] at hgm; obtain rfl := Option.some.inj hgm; rw [hnf] at hf; cases hf
                exact ⟨j, hj, m, by rw [hcache', List.getElem?_set_ne (Ne.symm hja)]; exact hgm, rfl, hf, hinc⟩
              | reachable _ hrc _ happ | delay _ hrc _ happ | probeResend _ hrc _ _ happ | probeDrop _ hrc _ _ happ =>
                obtain ⟨hmed_a, hnb_a, howe_a, hinc_a⟩ := places_apply6_hopBacked_v6 hst hiM happ
                  (fun m hm hma _ _ hinc => by rw [hnodup_n m hm hma, hrc] at hinc; cases hinc)
                exact ⟨hiM, hxM, hmed_a.trans hme, hnb_a, howe_a, hinc_a⟩
              | incompleteResend _ hrc _ _ happ =>
                obtain ⟨hmed_a, hnb_a, howe_a, hinc_a⟩ := places_apply6_hopBacked_v6 hst hiM happ
                  (fun _ _ _ _ _ _ => Or.inr ⟨n.entry, rfl, hrc⟩)
                exact ⟨hiM, hxM, hmed_a.trans hme, hnb_a, howe_a, hinc_a⟩
              | incompleteFail _ _ _ _ happ =>
                obtain ⟨hmed_a, hnb_a, howe_a, hinc_a⟩ := places_apply6_hopBacked_v6 hst hiM happ
                  (fun _ _ _ _ _ _ => Or.inl rfl)
                exact ⟨hiM, hxM, hmed_a.trans hme, hnb_a, howe_a, hinc_a⟩
            · exact ⟨hst, hxst, hme, rfl, fun _ x => x, fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, hgm, rfl, hf, hinc⟩⟩
          have hi1 := (Top.places_unsendable6_inv hmid_k.1 huns).1
          have hx1 := (Top.places_unsendable6_extra_inv hmid_k.2.1 huns).1
          obtain ⟨row2, hget2, hrun_u⟩ := Top.places_unsendable6_run huns
          have huns_k : s1.medium = .Ethernet ∧ s1.neighbours = sMid.neighbours ∧
              (∀ hp, Link.owes_failure placesMem sMid hp = ok true → Link.owes_failure placesMem s1 hp = ok true) ∧
              (∀ j < 8, ∀ m, sMid.nd.cache.val[j]? = some m → m.address ≠ 0#u128 → m.failed = false →
                m.entry.reach = .Incomplete →
                (∃ j' < 8, ∃ m', s1.nd.cache.val[j']? = some m' ∧ m'.address = m.address ∧ m'.failed = false ∧ m'.entry.reach = .Incomplete) ∨
                Link.owes_failure placesMem s1 (.V6 (core.num.U128.to_be_bytes m.address)) = ok true) := by
            cases hrun_u with
            | stays _ | full _ _ => exact ⟨hmid_k.2.2.1, rfl, fun _ x => x, fun j hj m hgm _ hf hinc => Or.inl ⟨j, hj, m, hgm, rfl, hf, hinc⟩⟩
            | @ends sns _ _ hgive hforget =>
              obtain ⟨hmed_f, hnb_f, howu, hows, howl, hcache'⟩ := places_forget6_cache_and_owed hatlt hforget
              cases (LinkEffect.no_source_place_effect placesMem sMid row2 true sns).mp hgive with
              | idle hnot_res =>
                refine ⟨hmed_f.trans hmid_k.2.2.1, hnb_f,
                  fun hp h0 => places_owes_failure_mono hmid_k.1 hi1 hows (by rw [howl]) (fun _ _ => by rw [howu, hows]) h0,
                  fun j hj m hgm _ hf hinc => Or.inl ?_⟩
                have hja : j ≠ at_.val := fun heq => by
                  subst heq; rw [hget2] at hgm; obtain rfl := Option.some.inj hgm
                  exact hnot_res ⟨hinc, hf⟩
                exact ⟨j, hj, m, by rw [hcache', List.getElem?_set_ne (Ne.symm hja)]; exact hgm, rfl, hf, hinc⟩
              | resolving _ _ hcap hqu =>
                have hcap32 : _ = 32#usize := Library.ok_inj (hcap.symm.trans (Effect.Interface.places_up_capacity_eq sMid))
                rw [hcap32] at hqu
                have hins := Effect.Interface.places_queue_up_inv hmid_k.1 (by decide) hqu
                obtain ⟨howe_m, howe_new⟩ := places_owes_failure_of_queue_up hmid_k.1 hins rfl hqu
                have hkq := LinkEffect.queue_up_keeps_parts placesMem hqu
                refine ⟨hmed_f.trans (hkq.medium.trans hmid_k.2.2.1), hnb_f.trans hkq.neighbours,
                  fun hp h0 => places_owes_failure_mono hins hi1 hows (by rw [howl]) (fun _ _ => by rw [howu, hows]) (howe_m hp h0),
                  fun j hj m hgm _ hf hinc => ?_⟩
                by_cases hja : j = at_.val
                · subst hja; rw [hget2] at hgm; obtain rfl := Option.some.inj hgm
                  exact Or.inr (places_owes_failure_mono hins hi1 hows (by rw [howl]) (fun _ _ => by rw [howu, hows])
                    (howe_new rfl (.V6 (core.num.U128.to_be_bytes row2.address)) (by simp [OwedUpMatches, AddressOctets.u128_from_to])))
                · exact Or.inl ⟨j, hj, m, by rw [hcache', List.getElem?_set_ne (Ne.symm hja), hkq.nd_cache]; exact hgm, rfl, hf, hinc⟩
          refine ⟨hi1, hx1, huns_k.1, huns_k.2.1.trans (hmid_k.2.2.2.1.trans hnb_st),
            fun hp h0 => huns_k.2.2.1 hp (hmid_k.2.2.2.2.1 hp (howe_st hp h0)), fun j hj m hgm hne0 hf hinc => ?_⟩
          rcases hinc_st j hj m hgm hne0 hf hinc with ⟨j1, hj1, m1, hgm1, ha1, hf1, hinc1⟩ | howe_prev
          · rcases hmid_k.2.2.2.2.2 j1 hj1 m1 hgm1 (ha1.symm ▸ hne0) hf1 hinc1 with ⟨j2, hj2, m2, hgm2, ha2, hf2, hinc2⟩ | howe1
            · rcases huns_k.2.2.2 j2 hj2 m2 hgm2 (ha2.symm ▸ ha1.symm ▸ hne0) hf2 hinc2 with ⟨j3, hj3, m3, hgm3, ha3, hf3, hinc3⟩ | howe2
              · exact Or.inl ⟨j3, hj3, m3, hgm3, ha3.trans (ha2.trans ha1), hf3, hinc3⟩
              · exact Or.inr ((ha2.trans ha1) ▸ howe2)
            · exact Or.inr (ha1 ▸ huns_k.2.2.1 _ howe1)
          · exact Or.inr (huns_k.2.2.1 _ (hmid_k.2.2.2.2.1 _ howe_prev))⟩) hloop1
  have hr_eq := places_timers_loop2_eq_self hi1 hloop2
  have hs'_fields : s'.medium = .Ethernet ∧ s'.neighbours = s.neighbours ∧ s'.nd.cache = (LinkEffect.linkOfRow cache).nd.cache ∧
      s'.owed_up = (LinkEffect.linkOfRow cache).owed_up ∧ s'.owed_up_start = (LinkEffect.linkOfRow cache).owed_up_start ∧
      s'.owed_up_len = (LinkEffect.linkOfRow cache).owed_up_len := by
    rw [hs', hr_eq]; exact ⟨hm1, hnb1.trans hnb0, rfl, rfl, rfl, rfl⟩
  have howe_all : ∀ hp, Link.owes_failure placesMem s hp = ok true → Link.owes_failure placesMem s' hp = ok true :=
    fun hp h0 => places_owes_failure_mono hi1 h'.inv hs'_fields.2.2.2.2.1 (by rw [hs'_fields.2.2.2.2.2])
      (fun _ _ => by rw [hs'_fields.2.2.2.1, hs'_fields.2.2.2.2.1]) (howe1 hp (howe0 hp h0))
  rcases hb with hres | howe
  · cases hop with
    | V4 a =>
      obtain ⟨n, hn, hna, hp, hw⟩ := places_resolving_v4_true h heth hres
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hn
      exact Or.inl (places_resolving_v4_of_row h' hs'_fields.1 (by rw [s.neighbours.property] at hj; exact hj)
        (by rw [hs'_fields.2.1, List.getElem?_eq_getElem hj]) hna hp hw)
    | V6 a =>
      obtain ⟨at_, row, hpl, hat, hget, hra, hrf, hrinc⟩ := places_resolving_v6_true hres
      have hne0 : row.address ≠ 0#u128 := by
        have := (Top.places_nd_place_spec hpl).2.1 hat; rw [← hra] at this; exact this.1
      rcases hinc1 at_.val hat row (hc0.symm ▸ hget) hne0 hrf hrinc with ⟨j', hj', m', hgm', ha', hf', hinc'⟩ | howe1'
      · exact Or.inl (places_resolving_v6_of_row h'.extra hj' (hs'_fields.2.2.1.symm ▸ hgm') (ha'.trans hra) (ha'.symm ▸ hne0) hf' hinc')
      · rw [hra, AddressOctets.u128_to_from] at howe1'
        exact Or.inr (places_owes_failure_mono hi1 h'.inv hs'_fields.2.2.2.2.1 (by rw [hs'_fields.2.2.2.2.2])
          (fun _ _ => by rw [hs'_fields.2.2.2.1, hs'_fields.2.2.2.2.1]) howe1')
  · exact Or.inr (howe_all hop howe)

theorem places_hopBacked_want {R : Type} {p : Nat} {set : PortSet} {v v' : View R}
    {s s' : PLink} {now : U64} {req : fictionet_interface_packets.Frame U32}
    (h : PlacesLinkStateRel p set v s) (h' : PlacesLinkStateRel p set v' s')
    (hms : now.val = v.ms)
    (hrun : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want placesMem s now req = ok s')
    {hop : fictionet_core.addresses.Address}
    (hb : HopBacked placesMem s hop) : HopBacked placesMem s' hop := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at hrun
  cases hm : s.medium with
  | Ip =>
    rw [hm] at hrun; simp only [Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte] at hrun
    have heq : { s with medium := .Ip } = s := by cases s; simp only at hm; subst hm; rfl
    rw [heq] at hrun; obtain rfl := Library.ok_inj hrun
    exact places_hopBacked_of_fields h h' rfl rfl rfl rfl rfl rfl hb
  | Ethernet =>
    rw [hm] at hrun; simp only [Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at hrun
    have heq : { s with medium := .Ethernet } = s := by cases s; simp only at hm; subst hm; rfl
    rw [heq] at hrun
    obtain ⟨s1, hadv, hrun⟩ := Library.bind_ok_inv hrun
    rw [LinkEffect.advance_eq] at hadv; obtain rfl := Library.ok_inj hadv
    have hs1_now : (LinkEffect.advancedLink s now).now.val = v.ms :=
      advancedNow_eq_of_le_ms (h.asked_inv hm).now_le_ms hms
    have hs1_rel : PlacesLinkStateRel p set v (LinkEffect.advancedLink s now) :=
      places_clock_deferral_preserves h
        (Effect.Interface.places_advance_inv h.inv (LinkEffect.advance_eq placesMem s now))
        (Top.places_advance_extra_inv h.extra (LinkEffect.advance_eq placesMem s now))
        rfl (by change s.now.val ≤ (LinkEffect.advancedNow s.now now).val; rw [LinkEffect.advancedNow_val]; exact Nat.le_max_right _ _)
        (fun _ => by omega)
    have hb1 : HopBacked placesMem (LinkEffect.advancedLink s now) hop :=
      places_hopBacked_advance h hs1_rel (LinkEffect.advance_eq placesMem s now) hb
    cases hnh : req.next_hop with
    | V4 a =>
      rw [hnh] at hrun; simp only [lift, Std.bind_ok] at hrun
      cases (LinkEffect.resolve4_effect placesMem (LinkEffect.advancedLink s now) (LinkEffect.advancedLink s now).now
          (core.num.U32.from_be_bytes a) s').mp hrun with
      | group _ => exact places_hopBacked_of_fields hs1_rel h' rfl rfl rfl rfl rfl rfl hb1
      | failed _ _ hdue | unaddressed _ _ _ hdue | held _ _ _ _ _ _ _ hdue =>
        cases hdue with
        | skip _ => exact places_hopBacked_of_fields hs1_rel h' rfl rfl rfl rfl rfl rfl hb1
        | fail _ hfail =>
          obtain ⟨hs2_rel, _, _⟩ := places_fail_due_arp_eth_preserves hs1_rel hm rfl hfail
          exact places_hopBacked_of_fields hs2_rel h' rfl rfl rfl rfl rfl rfl
            (places_hopBacked_fail_due_arp hs1_rel hm hs2_rel hfail hb1)
      | @full s2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ hask hdue =>
        have hk := LinkEffect.ask_at_keeps_parts placesMem hask
        have h2 : PlacesLinkStateRel p set v s2 ∧ HopBacked placesMem s2 hop := by
          cases hdue with
          | skip _ => exact ⟨hs1_rel, hb1⟩
          | fail _ hfail =>
            obtain ⟨hs2_rel, _, _⟩ := places_fail_due_arp_eth_preserves hs1_rel hm rfl hfail
            exact ⟨hs2_rel, places_hopBacked_fail_due_arp hs1_rel hm hs2_rel hfail hb1⟩
        exact places_hopBacked_of_fields h2.1 h' hk.medium hk.neighbours hk.nd_cache hk.owed_up hk.owed_up_start hk.owed_up_len h2.2
      | @taken s2 _ _ at_ pSlot _ _ _ hlen hpl hspot htail hdue =>
        have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ HopBacked placesMem s2 hop := by
          cases hdue with
          | skip _ => exact ⟨hs1_rel, hm, hb1⟩
          | fail _ hfail =>
            obtain ⟨hs2_rel, hs2_eth, _⟩ := places_fail_due_arp_eth_preserves hs1_rel hm rfl hfail
            exact ⟨hs2_rel, hs2_eth, places_hopBacked_fail_due_arp hs1_rel hm hs2_rel hfail hb1⟩
        rw [Effect.Interface.places_neighbours_len_eq] at hlen; obtain rfl := Library.ok_inj hlen
        cases htail with
        | noCredit _ _ _ _ => exact places_hopBacked_of_fields h2.1 h' rfl rfl rfl rfl rfl rfl h2.2.2
        | write hasRef hread hcred hnextUsed hforg hasMut hwrite hready hask =>
          rename_i rows rowsMut before n back put used1 ready sMid
          have hk := LinkEffect.ask_at_keeps_parts placesMem hask
          rw [LinkEffect.forget_neighbour_hint_eq] at hforg
          have hsMid_eq : sMid = LinkEffect.forgottenHintLink
              { s2 with neighbours_used := LinkEffect.grownUsed s2.neighbours_used used1 } pSlot :=
            (Library.ok_inj hforg).symm
          have hmid_f : sMid.medium = s2.medium ∧ sMid.neighbours = s2.neighbours ∧ sMid.nd.cache = s2.nd.cache ∧
              sMid.owed_up = s2.owed_up ∧ sMid.owed_up_start = s2.owed_up_start ∧ sMid.owed_up_len = s2.owed_up_len := by
            rw [hsMid_eq]; unfold LinkEffect.forgottenHintLink; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          rcases h2.2.2 with hres2 | howe2
          · left
            cases hop with
            | V6 b =>
              obtain ⟨at0, row0, hpl0, hat0, hget0, hra0, hrf0, hrinc0⟩ := places_resolving_v6_true hres2
              have hne0 : row0.address ≠ 0#u128 := by
                have := (Top.places_nd_place_spec hpl0).2.1 hat0; rw [← hra0] at this; exact this.1
              exact places_resolving_v6_of_row h'.extra hat0 (by rw [hk.nd_cache, hmid_f.2.2.1]; exact hget0) hra0 hne0 hrf0 hrinc0
            | V4 b =>
              obtain ⟨m, hm_mem, hma, hmp, hmw⟩ := places_resolving_v4_true h2.1 h2.2.1 hres2
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
              have hj8 : j < 8 := by rw [s2.neighbours.property] at hj; exact hj
              have hgj : s2.neighbours.val[j]? = some (s2.neighbours.val[j]'hj) := List.getElem?_eq_getElem hj
              change Array.Insts.CoreConvertAsRefSlice.as_ref s2.neighbours = ok rows at hasRef
              rw [LinkLayerState.array_as_ref_eq] at hasRef; obtain rfl := Library.ok_inj hasRef
              obtain ⟨hslot_lt, hbef_get⟩ := places_slice_get_eq s2.neighbours hread
              have hslot8 : pSlot.val < 8 := by rw [s2.neighbours.property] at hslot_lt; exact hslot_lt
              change Array.Insts.CoreConvertAsMutSlice.as_mut _ = ok (rowsMut, back) at hasMut
              rw [hmid_f.2.1, LinkLayerState.array_as_mut_eq] at hasMut; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hasMut
              let newRow := LinkEffect.lookupRow at_ 8#usize (LinkEffect.pendingAt at_ 8#usize before) (core.num.U32.from_be_bytes a) n
              obtain ⟨_, hgn, hback⟩ := places_slice_index_mut_set s2.neighbours hwrite newRow
              rw [hbef_get] at hgn; obtain rfl := Option.some.inj hgn
              have hnb' : s'.neighbours.val = s2.neighbours.val.set pSlot.val newRow := by rw [hk.neighbours]; exact hback
              by_cases hjp : j = pSlot.val
              · subst hjp
                have hbef_eq : before = s2.neighbours.val[pSlot.val]'hj := Option.some.inj (hbef_get.symm.trans hgj)
                rw [← hbef_eq] at hmp hma
                cases hspot with
                | fresh _ hpf hroom =>
                  rcases places_place_for_evict_spec hpf hroom hbef_get with hemp | ⟨hres0, _⟩
                  · rcases hmp with h0 | h0 <;> rw [hemp] at h0 <;> cases h0
                  · rcases hmp with h0 | h0 <;> rw [hres0] at h0 <;> cases h0
                | own hhas _ =>
                  have hpa : LinkEffect.pendingAt at_ 8#usize before = true := by
                    unfold LinkEffect.pendingAt; rw [ite_eq_right hhas]
                    rcases hmp with h0 | h0 <;> rw [h0] <;> rfl
                  have hnew_p : newRow.kept = .Wanted ∨ newRow.kept = .Unresolved := by
                    have hp0 := LinkEffect.lookupRow_pending at_ 8#usize (core.num.U32.from_be_bytes a) before
                    cases hk0 : newRow.kept <;> rw [hk0] at hp0 <;> simp [LinkEffect.isPending] at hp0 ⊢
                  have hnew_a : newRow.address = before.address := by
                    dsimp only [newRow]; rw [LinkEffect.lookupRow, LinkEffect.roundRow_address]
                    unfold LinkEffect.startRow; rw [ite_eq_right hhas]
                  have hnew_w : newRow.want = .Yes := by
                    dsimp only [newRow]; rw [hpa]; unfold LinkEffect.lookupRow LinkEffect.roundRow; simp
                  exact places_resolving_v4_of_row h' (hk.medium.trans (hmid_f.1.trans h2.2.1)) hslot8
                    (by rw [hnb', List.getElem?_set_self (by rw [s2.neighbours.property]; exact hslot8)])
                    (hnew_a.trans hma) hnew_p hnew_w
              · exact places_resolving_v4_of_row h' (hk.medium.trans (hmid_f.1.trans h2.2.1)) hj8
                  (by rw [hnb', List.getElem?_set_ne (Ne.symm hjp)]; exact hgj) hma hmp hmw
          · right
            exact places_owes_failure_mono h2.1.inv h'.inv (hk.owed_up_start.trans hmid_f.2.2.2.2.1)
              (by rw [hk.owed_up_len, hmid_f.2.2.2.2.2])
              (fun _ _ => by rw [hk.owed_up, hmid_f.2.2.2.1, hk.owed_up_start, hmid_f.2.2.2.2.1]) howe2
    | V6 a =>
      rw [hnh] at hrun; simp only [lift, Std.bind_ok] at hrun
      unfold discovery.Link.resolve6 at hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      split at hrun
      · obtain rfl := Library.ok_inj hrun; exact places_hopBacked_of_fields hs1_rel h' rfl rfl rfl rfl rfl rfl hb1
      · obtain ⟨s2, hs2, hrun⟩ := Library.bind_ok_inv hrun
        have h2 : PlacesLinkStateRel p set v s2 ∧ s2.medium = .Ethernet ∧ HopBacked placesMem s2 hop := by
          split at hs2
          · obtain ⟨hs2_rel, hs2_eth, _⟩ := places_timers_eth_preserves hs1_rel hm hs2 (hs1_rel.asked_inv hm).now_le_ms
            exact ⟨hs2_rel, hs2_eth, places_hopBacked_timers hs1_rel hm hs2_rel hs2 (hs1_rel.asked_inv hm).now_le_ms hb1⟩
          · obtain rfl := Library.ok_inj hs2; exact ⟨hs1_rel, hm, hb1⟩
        cases (LinkEffect.resolve6_now_effect placesMem s2 (LinkEffect.advancedLink s now).now
            (core.num.U128.from_be_bytes a) s').mp hrun with
        | stays _ => exact places_hopBacked_of_fields h2.1 h' rfl rfl rfl rfl rfl rfl h2.2.2
        | asks _ _ _ _ _ happ =>
          obtain ⟨hmed_a, hnb_a, howe_a, hinc_a⟩ := places_apply6_hopBacked_v6 h2.1.inv h'.inv happ
            (fun _ _ _ _ _ _ => Or.inr ⟨_, rfl, rfl⟩)
          rcases h2.2.2 with hres2 | howe2
          · cases hop with
            | V4 b =>
              obtain ⟨m, hm_mem, hma, hmp, hmw⟩ := places_resolving_v4_true h2.1 h2.2.1 hres2
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm_mem
              exact Or.inl (places_resolving_v4_of_row h' (hmed_a.trans h2.2.1) (by rw [s2.neighbours.property] at hj; exact hj)
                (by rw [hnb_a, List.getElem?_eq_getElem hj]) hma hmp hmw)
            | V6 b =>
              obtain ⟨at0, row0, hpl0, hat0, hget0, hra0, hrf0, hrinc0⟩ := places_resolving_v6_true hres2
              have hne0 : row0.address ≠ 0#u128 := by
                have := (Top.places_nd_place_spec hpl0).2.1 hat0; rw [← hra0] at this; exact this.1
              rcases hinc_a at0.val hat0 row0 hget0 hne0 hrf0 hrinc0 with ⟨j', hj', m', hgm', ha', hf', hinc'⟩ | howe1'
              · exact Or.inl (places_resolving_v6_of_row h'.extra hj' hgm' (ha'.trans hra0) (ha'.symm ▸ hne0) hf' hinc')
              · rw [hra0, AddressOctets.u128_to_from] at howe1'; exact Or.inr howe1'
          · exact Or.inr (howe_a hop howe2)

end RouterProofs.Contained.Link
