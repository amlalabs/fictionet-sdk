import LinkLayer.Effect.DestinationForSend
import StackProofs.Top.Glue.PollRankLowerTimers

/-! Same-clock Link emission budget across ARP/ND resolution retries,
header queries, wrapping, preparation, and emission. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerWakeProgress

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## ARP failure scan and `request_header` -/

theorem link_neighbours_len_eq (s : ArrayLink) : Link.neighbours_len Mem s = ok 8#usize := by
  unfold Link.neighbours_len
  simp only [array_as_ref_eq, Std.bind_ok, ok.injEq]
  apply UScalar.eq_of_val_eq
  simp [Slice.len, Array.val_to_slice, s.neighbours.property]

theorem fail_due_arp_work_le (eff : U64) {s s' : ArrayLink}
    (h : Link.fail_due_arp Mem s eff = ok s') : LinkWorkLe eff s s' := by
  have hloop : ∀ (fuel : Nat) (st st' : ArrayLink) (at_ : Usize),
      8 - at_.val ≤ fuel →
      Link.fail_due_arp_loop Mem st eff at_ = ok st' → LinkWorkLe eff st st' := by
    intro fuel
    induction fuel with
    | zero =>
      intro st st' at_ hfuel hl
      rw [Link.fail_due_arp_loop] at hl
      rw [link_neighbours_len_eq, Std.bind_ok] at hl
      have hge : ¬ (at_ < 8#usize) := by scalar_tac
      rw [ite_eq_right hge, ok.injEq] at hl
      subst hl
      exact LinkWorkLe.refl eff st
    | succ k ih =>
      intro st st' at_ hfuel hl
      rw [Link.fail_due_arp_loop] at hl
      rw [link_neighbours_len_eq, Std.bind_ok] at hl
      by_cases hlt : at_ < 8#usize
      · rw [ite_eq_left hlt, LinkLayerState.mem_nb_ref, Std.bind_ok] at hl
        obtain ⟨n, hread, hl⟩ := Library.bind_ok_inv hl
        have hget : st.neighbours.val[at_.val]? = some n :=
          (LinkLayerResCap.slice_index_ok_bounds st.neighbours at_ n hread).2
        obtain ⟨b, hb, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨st1, hst1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨at1, hat1, hl⟩ := Library.bind_ok_inv hl
        obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
          (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
        rw [hv, ok.injEq] at hat1; subst hat1
        have h1v : (1#usize : Usize).val = 1 := rfl
        have h1 : LinkWorkLe eff st st1 := by
          cases hb_val : b with
          | false =>
            rw [hb_val, ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
            subst hst1; exact LinkWorkLe.refl eff st
          | true =>
            have hunres : n.kept = .Unresolved := by
              cases hk : n.kept <;> rw [hk, ok.injEq] at hb <;> simp [hb_val] at hb ⊢
            rw [hb_val, ite_eq_left rfl] at hst1
            by_cases hsent : n.sent = ARP_ATTEMPTS
            · rw [ite_eq_left hsent] at hst1
              obtain ⟨b1, hsp, hst1⟩ := Library.bind_ok_inv hst1
              cases b1 with
              | false =>
                rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                subst hst1; exact LinkWorkLe.refl eff st
              | true =>
                rw [ite_eq_left rfl] at hst1
                have hSpaced : whenSpaced eff 1000 n.asked = true := by
                  rw [LinkEffect.spaced_eq, ok.injEq] at hsp
                  have hiff := (LinkEffect.spacedNow_iff n.asked eff).mp hsp
                  cases hw : n.asked with
                  | Never => rfl
                  | At t =>
                    rw [hw] at hiff
                    simp only [whenSpaced, decide_eq_true_eq]
                    have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
                    omega
                obtain ⟨_, -, hst1⟩ := Library.bind_ok_inv hst1
                obtain ⟨⟨b2, st2⟩, hqu, hst1⟩ := Library.bind_ok_inv hst1
                simp only [Std.uncurry_apply_pair] at hst1
                have hqLe := queue_up_work_le eff hqu
                have hqKeep := LinkEffect.queue_up_keeps_parts Mem hqu
                cases b2 with
                | false =>
                  rw [ite_eq_right Bool.false_ne_true, ok.injEq] at hst1
                  subst hst1; exact hqLe
                | true =>
                  rw [ite_eq_left rfl] at hst1
                  simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at hst1
                  obtain ⟨⟨n2, put⟩, hidx, hst1⟩ := Library.bind_ok_inv hst1
                  simp only [Std.uncurry_apply_pair, lift, Std.bind_ok] at hst1
                  cases Library.ok_inj hst1
                  have hnbEq : st2.neighbours = st.neighbours := by
                    have hsame := hqKeep .neighbours (by decide)
                    simpa [LinkRecord.Part.Same] using hsame
                  have hb2 := LinkLayerResCap.slice_index_mut_ok_bounds st2.neighbours at_ n2 put hidx
                  have hn2 : n2 = n := by
                    have hg2 := hb2.2.1
                    rw [hnbEq, hget, Option.some.injEq] at hg2
                    exact hg2.symm
                  have harp : arpAtCount eff { st2 with
                      neighbours := arrayMutBack st2.neighbours
                        (put { n2 with «until» := core.num.U64.saturating_add eff st2.unreachable_ms,
                                       kept := .Empty, want := .No }) } ≤ arpAtCount eff st2 := by
                    unfold arpAtCount
                    change (arrayMutBack st2.neighbours (put _)).val.countP (arpSlotCanAsk eff) ≤
                      st2.neighbours.val.countP (arpSlotCanAsk eff)
                    rw [hb2.2.2]
                    refine countP_set_le st2.neighbours.val at_.val hb2.2.1 (fun _ => ?_)
                    rw [hn2]
                    unfold arpSlotCanAsk
                    rw [hunres]
                    exact hSpaced
                  exact hqLe.trans ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, harp, rfl, rfl⟩
            · rw [ite_eq_right hsent, ok.injEq] at hst1
              subst hst1; exact LinkWorkLe.refl eff st
        exact h1.trans (ih st1 st' v (by omega) hl)
      · rw [ite_eq_right hlt, ok.injEq] at hl
        subst hl; exact LinkWorkLe.refl eff st
  unfold Link.fail_due_arp at h
  exact hloop 8 s s' 0#usize (by decide) h

theorem request_header_work_le (eff : U64) {s s' : ArrayLink}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (hNow : s.now = eff)
    (h : Link.request_header Mem s = ok (o, s')) :
    LinkWorkLe eff s s' ∧
    (∀ hd, o = some hd → ∃ idx, Link.wanted Mem s' eff = ok idx ∧ idx ≠ 8#usize) := by
  cases (LinkEffect.request_header_effect Mem s o s').mp h with
  | early _ => exact ⟨LinkWorkLe.refl eff s, fun _ hc => by cases hc⟩
  | @scanned s1 _ _ _ fail scan =>
    rw [hNow] at fail
    have hfail := fail_due_arp_work_le eff fail
    have hframe := scan.frame
    have hscanLe : LinkWorkLe eff s1 s' := by
      rw [hframe]
      exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    refine ⟨hfail.trans hscanLe, ?_⟩
    intro hd ho
    subst ho
    obtain ⟨hs', _, idx, count, hwanted, hlen, hne⟩ := scan.ready_of_some
    rw [link_neighbours_len_eq, ok.injEq] at hlen
    subst hlen
    rw [hNow] at hwanted
    rw [hs']
    exact ⟨idx, hwanted, hne⟩

/-! ## `resolve4`, `resolve6`, `want`, `want_retry` -/

private theorem oldest_of_gives_way {s : ArrayLink} {now : U64} {origin : Origin} {p : Usize}
    (h : Link.oldest_of Mem s now origin = ok p) (hlt : p.val < 8) :
    ∃ row, s.neighbours.val[p.val]? = some row ∧ whenSpaced now 1000 row.asked = true := by
  cases (LinkEffect.oldest_of_effect Mem s now origin p).mp h with
  | @scan rows last hasRef hfold =>
    simp only [array_as_ref_eq, ok.injEq] at hasRef
    subst hasRef
    have hlen : Slice.len s.neighbours.to_slice = 8#usize := by
      apply UScalar.eq_of_val_eq
      simp [Slice.len, Array.val_to_slice, s.neighbours.property]
    -- Induct on `LoopFold`: either best stays `8` or is replaced by a row with `givesWay` (hence `spacedNow = true`)
    have hinv : ∀ {i : Usize} {acc acc' : Usize × U64},
        Loop.LoopFold (Slice.len s.neighbours.to_slice)
          (LinkEffect.OldestStep s.neighbours.to_slice now origin (Slice.len s.neighbours.to_slice))
          i acc acc' →
        (acc.1.val < 8 → ∃ row, s.neighbours.val[acc.1.val]? = some row ∧ whenSpaced now 1000 row.asked = true) →
        (acc'.1.val < 8 → ∃ row, s.neighbours.val[acc'.1.val]? = some row ∧ whenSpaced now 1000 row.asked = true) := by
      intro i acc acc' fold
      induction fold with
      | done => exact id
      | step _ hstep _ _ ih =>
        intro hpre
        apply ih
        cases hstep with
        | keep _ _ => exact hpre
        | @take _ _ n hread hrep =>
          intro _
          have hget : s.neighbours.val[_]? = some n :=
            (LinkLayerResCap.slice_index_ok_bounds s.neighbours _ n hread).2
          have hgw : LinkEffect.givesWay n origin now = true := by
            unfold LinkEffect.replacesBest at hrep
            simp only [Bool.and_eq_true] at hrep
            exact hrep.1
          have hsp := (LinkEffect.givesWay_true hgw).spaced
          have hiff := (LinkEffect.spacedNow_iff n.asked now).mp hsp
          refine ⟨n, hget, ?_⟩
          cases hw : n.asked with
          | Never => rfl
          | At t =>
            rw [hw] at hiff
            simp only [whenSpaced, decide_eq_true_eq]
            have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
            omega
    exact hinv hfold (fun hbad => by dsimp only at hbad; rw [hlen] at hbad; exact absurd hbad (by decide)) hlt

private theorem oldest_of_le_eight {s : ArrayLink} {now : U64} {origin : Origin} {p : Usize}
    (h : Link.oldest_of Mem s now origin = ok p) : p.val ≤ 8 := by
  cases (LinkEffect.oldest_of_effect Mem s now origin p).mp h with
  | @scan rows last hasRef hfold =>
    simp only [array_as_ref_eq, ok.injEq] at hasRef
    subst hasRef
    have hlen : (Slice.len s.neighbours.to_slice).val = 8 := by
      simp [Slice.len, Array.val_to_slice, s.neighbours.property]
    have hinv : ∀ {i : Usize} {acc acc' : Usize × U64},
        Loop.LoopFold (Slice.len s.neighbours.to_slice)
          (LinkEffect.OldestStep s.neighbours.to_slice now origin (Slice.len s.neighbours.to_slice))
          i acc acc' →
        acc.1.val ≤ 8 → acc'.1.val ≤ 8 := by
      intro i acc acc' fold
      induction fold with
      | done => exact id
      | step _ hstep _ _ ih =>
        intro hle
        apply ih
        cases hstep with
        | keep _ _ => exact hle
        | take hread _ =>
          have hb := (LinkLayerResCap.slice_index_ok_bounds s.neighbours _ _ hread).1
          have h8 : s.neighbours.val.length = 8 := s.neighbours.property
          omega
    exact hinv hfold (by dsimp only; omega)

private theorem place_for_can_ask {s : ArrayLink} {now : U64} {origin : Origin} {p : Usize}
    (h : Link.place_for Mem s now origin = ok p) (hne : p ≠ 8#usize) :
    ∃ row, s.neighbours.val[p.val]? = some row ∧ arpSlotCanAsk now row = true := by
  cases (LinkEffect.place_for_effect Mem s now origin p).mp h with
  | free hlen hfree hins =>
    rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
    obtain ⟨idx, hpost⟩ := LinkLayerState.free_arp_place_read s now
    have heq : idx = p := Library.ok_inj (hpost.run.symm.trans hfree)
    subst heq
    obtain ⟨row, hget, hcase⟩ := hpost.found hins
    refine ⟨row, hget, ?_⟩
    rcases hcase with ⟨hEmpty, hZero⟩ | hReuse
    · unfold arpSlotCanAsk; rw [hEmpty, hZero]; simp
    · unfold LinkLayerState.ArpSlotReusable at hReuse
      have hsp : whenSpaced now 1000 row.asked = true := by
        cases hw : row.asked with
        | Never => rfl
        | At t =>
          rw [hw] at hReuse
          simp only [whenSpaced, decide_eq_true_eq]
          have h1000 : RETRY_MS.val = 1000 := by simp [RETRY_MS]
          cases hk : row.kept <;> rw [hk] at hReuse
          · have hle := hReuse.2.2; dsimp only at hle; omega
          · exact False.elim (hReuse.1 rfl)
          · have hle := hReuse.2.2; dsimp only at hle; omega
      unfold arpSlotCanAsk
      cases row.kept <;> simp [hsp]
  | peer hlen _ _ holdest _ =>
    rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
    have hle := oldest_of_le_eight holdest
    have hneVal : p.val ≠ 8 := fun heq => hne (UScalar.eq_of_val_eq heq)
    obtain ⟨row, hget, hsp⟩ := oldest_of_gives_way holdest (by omega)
    exact ⟨row, hget, by unfold arpSlotCanAsk; cases row.kept <;> simp [hsp]⟩
  | ours hlen _ _ _ _ _ howned =>
    rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
    have hle := oldest_of_le_eight howned
    have hneVal : p.val ≠ 8 := fun heq => hne (UScalar.eq_of_val_eq heq)
    obtain ⟨row, hget, hsp⟩ := oldest_of_gives_way howned (by omega)
    exact ⟨row, hget, by unfold arpSlotCanAsk; cases row.kept <;> simp [hsp]⟩

theorem resolve4_work_le (eff : U64) {s s' : ArrayLink} {address : U32}
    (h : Link.resolve4 Mem s eff address = ok s') : LinkWorkLe eff s s' := by
  cases (LinkEffect.resolve4_effect Mem s eff address s').mp h with
  | group _ | failed _ _ | unaddressed _ _ _ | held _ _ _ _ _ _ _ =>
    exact LinkWorkLe.refl eff s
  | full _ _ _ _ _ _ _ _ _ hask =>
    have hf := LinkLayerResCap.ask_at_fields hask
    have hnow : s'.now = s.now := by
      unfold Link.ask_at at hask
      split_ifs at hask
      · obtain ⟨_, -, hask⟩ := Library.bind_ok_inv hask
        split_ifs at hask <;> (cases Library.ok_inj hask; rfl)
      · rw [Std.bind_ok] at hask
        split_ifs at hask <;> (cases Library.ok_inj hask; rfl)
    exact LinkWorkLe.of_same_parts
      (by
        unfold Link.ask_at at hask
        split_ifs at hask
        · obtain ⟨_, -, hask⟩ := Library.bind_ok_inv hask
          split_ifs at hask <;> (cases Library.ok_inj hask; rfl)
        · rw [Std.bind_ok] at hask
          split_ifs at hask <;> (cases Library.ok_inj hask; rfl))
      (by rw [hf.2.1]) (by rw [hf.2.1]) (by rw [hf.2.1]) (by rw [hf.2.1])
      (by rw [hf.2.1]) (by rw [hf.2.1]) hf.1 hnow (by rw [hf.2.1])
  | @taken _ at_ _ _ _ _ _ hlen _ hspot htail =>
    rw [link_neighbours_len_eq, ok.injEq] at hlen; subst hlen
    cases htail with
    | noCredit _ _ _ _ => exact LinkWorkLe.refl eff s
    | @write rows rowsMut before n back put used1 ready s1 _
        hasRef hread _ _ hforget hasMut hwrite _ hask =>
      simp only [array_as_ref_eq, ok.injEq] at hasRef; subst hasRef
      have hforgetEq : s1 = { s with
          neighbours_used := LinkEffect.grownUsed s.neighbours_used used1,
          neighbour_hint := s1.neighbour_hint } := by
        unfold Link.forget_neighbour_hint at hforget
        split_ifs at hforget <;> (cases Library.ok_inj hforget; rfl)
      have hnb1 : s1.neighbours = s.neighbours := by rw [hforgetEq]
      rw [hnb1] at hasMut
      simp only [array_as_mut_eq, ok.injEq, Prod.mk.injEq] at hasMut
      obtain ⟨rfl, rfl⟩ := hasMut
      have hb := LinkLayerResCap.slice_index_mut_ok_bounds s.neighbours _ n put hwrite
      have hget : s.neighbours.val[_]? = some before :=
        (LinkLayerResCap.slice_index_ok_bounds s.neighbours _ before hread).2
      have hnbEq : n = before := by
        have hg := hb.2.1
        rw [hget, Option.some.injEq] at hg
        exact hg.symm
      have haskKeep : s' = { s1 with
          neighbours := arrayMutBack s.neighbours
            (put (LinkEffect.lookupRow at_ 8#usize (LinkEffect.pendingAt at_ 8#usize before) address n)),
          arp_due := s'.arp_due } := by
        unfold Link.ask_at at hask
        split_ifs at hask
        · obtain ⟨_, -, hask⟩ := Library.bind_ok_inv hask
          split_ifs at hask <;> (cases Library.ok_inj hask; rfl)
        · rw [Std.bind_ok] at hask
          split_ifs at hask <;> (cases Library.ok_inj hask; rfl)
      have harp : arpAtCount eff s' ≤ arpAtCount eff s := by
        rw [haskKeep]
        unfold arpAtCount
        change (arrayMutBack s.neighbours (put _)).val.countP (arpSlotCanAsk eff) ≤
          s.neighbours.val.countP (arpSlotCanAsk eff)
        rw [hb.2.2]
        refine countP_set_le s.neighbours.val _ hb.2.1 (fun hnew => ?_)
        cases hspot with
        | fresh hlacks hplace hroom =>
          obtain ⟨row, hrowGet, hcan⟩ := place_for_can_ask hplace hroom
          rw [hb.2.1, Option.some.injEq] at hrowGet
          rw [hrowGet]
          exact hcan
        | own hhas _ =>
          unfold LinkEffect.lookupRow LinkEffect.startRow at hnew
          rw [ite_eq_right hhas] at hnew
          have hasked : (if LinkEffect.pendingAt at_ 8#usize before = true then n else { n with sent := 0#u8 }).asked = n.asked := by
            split <;> rfl
          unfold arpSlotCanAsk at hnew ⊢
          dsimp only at hnew
          rw [hasked] at hnew
          cases n.kept <;> simp [hnew]
      exact ⟨by rw [haskKeep, hforgetEq]; exact Nat.le_refl _,
        by rw [haskKeep, hforgetEq]; exact Nat.le_refl _,
        by rw [haskKeep, hforgetEq]; exact Nat.le_refl _,
        by rw [haskKeep, hforgetEq]; exact Nat.le_refl _,
        harp,
        by rw [haskKeep, hforgetEq],
        by rw [haskKeep, hforgetEq]⟩

theorem resolve6_now_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6_now Mem s now address = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.resolve6_now at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨pl, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · simp only [array_as_ref_eq, Std.bind_ok] at h
      obtain ⟨entry, hread, h⟩ := Library.bind_ok_inv h
      have hget : s.nd.cache.val[pl.val]? = some entry :=
        (LinkLayerResCap.slice_index_ok_bounds s.nd.cache pl entry hread).2
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨s1, hnote, h⟩ := Library.bind_ok_inv h
          unfold discovery.Link.note_ns_evicted at hnote
          obtain ⟨w, hw, hnote⟩ := Library.bind_ok_inv hnote
          cases Library.ok_inj hnote
          simp only [array_as_mut_eq, Std.bind_ok, Std.uncurry_apply_pair] at h
          obtain ⟨sl3, hupd, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, hc_val⟩ := LinkLayerResCap.slice_update_ok_bounds s.nd.cache pl nd.NO_NEIGHBOUR6 sl3 hupd
          have hwl := whenSpaced_latest (eff := eff) (dur := s.nd.retrans_ms.val) hw
          let sMid : ArrayLink := { s with nd := { s.nd with ns_unheld := w, cache := arrayMutBack s.nd.cache sl3 } }
          have hMid : LinkWorkLe eff s sMid := by
            refine ⟨Nat.le_refl _, Nat.le_refl _, ?_, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
            unfold nsAtCount
            change (arrayMutBack s.nd.cache sl3).val.countP
              (fun n => if n.address = 0#u128 then whenSpaced eff s.nd.retrans_ms.val w
                else whenSpaced eff s.nd.retrans_ms.val n.ns_spaced_from) ≤ nsAtCount eff s
            rw [hc_val]
            refine nsAtCount_evict_set_le eff s w pl.val entry nd.NO_NEIGHBOUR6 hget hwl.1 (fun hn => ?_)
            have hzero : nd.NO_NEIGHBOUR6.address = 0#u128 := by simp [nd.NO_NEIGHBOUR6]
            rw [ite_eq_left hzero] at hn
            unfold nsSlotCanSend
            split_ifs
            · exact hwl.1 hn
            · exact hwl.2 hn
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          split at h
          · cases Library.ok_inj h; exact hMid
          · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            split at h
            · cases Library.ok_inj h; exact hMid
            · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at h
              exact hMid.trans (apply6_work_le eff h)
        · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      split at h
      · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
      · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
        split at h
        · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
          split at h
          · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
          · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
            split at h
            · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
            · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
              obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
              simp only [Std.uncurry_apply_pair] at h
              exact apply6_work_le eff h
        · cases Library.ok_inj h; exact LinkWorkLe.refl eff s

theorem resolve6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address : U128}
    (h : discovery.Link.resolve6 Mem s now address = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.resolve6 at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : LinkWorkLe eff s s1 := by
      split at hs1
      · exact timers_work_le eff hs1
      · cases Library.ok_inj hs1; exact LinkWorkLe.refl eff s
    exact h1.trans (resolve6_now_work_le eff h)

theorem link_want_work_le {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Mem s now req = ok s') :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    (s.medium = .Ethernet → s'.now = eff) ∧
    (s.medium = .Ip → s' = s) ∧
    s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ok.injEq] at h
    have hsEq : s' = s := by rw [← h]; cases s; cases hm; rfl
    subst hsEq
    exact ⟨Nat.le_refl _, (fun hc => by cases hc), fun _ => rfl, rfl⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    rw [LinkEffect.advance_eq, Std.bind_ok] at h
    let s1 := LinkEffect.advancedLink { s with medium := .Ethernet } now
    have hs1Work : lowerLinkWork (lowerEffNow now s.now) s1 = lowerLinkWork (lowerEffNow now s.now) s := by
      rfl
    cases hhop : req.next_hop with
    | V4 a =>
      simp only [hhop, lift, Std.bind_ok] at h
      have hle := resolve4_work_le (lowerEffNow now s.now) h
      refine ⟨hle.work_le.trans (le_of_eq hs1Work), fun _ => hle.now, (fun hc => by cases hc), hle.retrans⟩
    | V6 a =>
      simp only [hhop, lift, Std.bind_ok] at h
      have hle := resolve6_work_le (lowerEffNow now s.now) h
      refine ⟨hle.work_le.trans (le_of_eq hs1Work), fun _ => hle.now, (fun hc => by cases hc), hle.retrans⟩

theorem link_want_retry_work_le {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32}
    {retry : Option fictionet_core.layer.Retry}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry Mem s now req =
      ok (retry, s')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    lowerEffNow now s'.now = eff ∧
    s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want_retry at h
  obtain ⟨s1, hwant, h⟩ := Library.bind_ok_inv h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  have hs1Eq : s' = s1 := by
    split_ifs at h <;> exact (Prod.mk.inj (Library.ok_inj h)).2.symm
  subst hs1Eq
  obtain ⟨hW, hEth, hIp, hRet⟩ := link_want_work_le hwant
  refine ⟨hW, ?_, hRet⟩
  cases hm : s.medium with
  | Ethernet => rw [hEth hm]; exact lowerEffNow_idem now s.now
  | Ip => rw [hIp hm]

/-! ## `header`, `sending6`, `wrap`, and `prepare` -/

theorem link_header_work_eq (eff : U64) {s s' : ArrayLink}
    {req : fictionet_interface_packets.Frame U32} {ans}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Mem s req = ok (ans, s')) :
    LinkWorkLe eff s s' := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header at h
  obtain ⟨⟨ans1, s1⟩, hprep, h⟩ := Library.bind_ok_inv h
  simp only [Std.uncurry_apply_pair] at h
  have hs1Eq : s' = s1 := by
    cases ans1 <;> exact (Prod.mk.inj (Library.ok_inj h)).2.symm
  subst hs1Eq
  rcases LinkEffect.prepare_header_frame Mem s s' req ans1 hprep with hEq | ⟨_, hrem⟩
  · cases hEq; exact LinkWorkLe.refl eff _
  · rw [hrem.frame]
    exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl

theorem sending6_work_le (eff : U64) {s s' : ArrayLink} {now : U64} {address dest : U128}
    (h : discovery.Link.sending6 Mem s now address dest = ok s') : LinkWorkLe eff s s' := by
  unfold discovery.Link.sending6 at h
  obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
  split at h
  · cases Library.ok_inj h; exact LinkWorkLe.refl eff s
  · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨s1, hs1, h⟩ := Library.bind_ok_inv h
    have h1 : LinkWorkLe eff s s1 := by
      split at hs1
      · obtain ⟨n1, hn1, hs1⟩ := Library.bind_ok_inv hs1
        cases Library.ok_inj hs1
        have hdest : n1.own = s.nd.own ∧ n1.own_len = s.nd.own_len ∧
            n1.cache = s.nd.cache ∧ n1.ns_unheld = s.nd.ns_unheld ∧
            n1.solicit_at = s.nd.solicit_at ∧ n1.solicitations = s.nd.solicitations ∧
            n1.retrans_ms = s.nd.retrans_ms := by
          unfold nd.Nd.set_dest at hn1
          simp only [array_as_ref_eq, Std.bind_ok] at hn1
          split_ifs at hn1
          · cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            obtain ⟨⟨_, _⟩, -, hn1⟩ := Library.bind_ok_inv hn1
            simp only [Std.uncurry_apply_pair] at hn1
            obtain ⟨⟨_, _⟩, -, hn1⟩ := Library.bind_ok_inv hn1
            simp only [Std.uncurry_apply_pair] at hn1
            obtain ⟨_, -, hn1⟩ := Library.bind_ok_inv hn1
            cases Library.ok_inj hn1; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        exact LinkWorkLe.of_same_parts rfl hdest.1 hdest.2.1 hdest.2.2.1 hdest.2.2.2.1
          hdest.2.2.2.2.1 hdest.2.2.2.2.2.1 rfl rfl hdest.2.2.2.2.2.2
      · cases Library.ok_inj hs1; exact LinkWorkLe.refl eff s
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
    split at h
    · cases Library.ok_inj h; exact h1
    · obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      obtain ⟨s2, hs2, h⟩ := Library.bind_ok_inv h
      have h2 : LinkWorkLe eff s1 s2 := by
        split at hs2
        · exact neighbour_timer_work_le eff hs2
        · cases Library.ok_inj hs2; exact LinkWorkLe.refl eff s1
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨_, -, h⟩ := Library.bind_ok_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
      simp only [Std.uncurry_apply_pair] at h
      split at h
      · obtain ⟨⟨_, _⟩, -, h⟩ := Library.bind_ok_inv h
        simp only [Std.uncurry_apply_pair] at h
        exact (h1.trans h2).trans (apply6_work_le eff h)
      · cases Library.ok_inj h; exact h1.trans h2

theorem link_wrap_work_le {s s' : ArrayLink} {now : U64}
    {req : fictionet_interface_packets.Frame U32} {out out' : Slice U8}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Mem s now req out =
      ok (s', out')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    lowerEffNow now s'.now = eff ∧
    s'.nd.retrans_ms = s.nd.retrans_ms := by
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap at h
  cases hm : s.medium with
  | Ip =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    have hsEq : s' = s := by rw [← h.1]; cases s; cases hm; rfl
    subst hsEq
    exact ⟨Nat.le_refl _, rfl, rfl⟩
  | Ethernet =>
    simp only [hm, Std.bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨⟨o, s1⟩, hdst, h⟩ := Library.bind_ok_inv h
    simp only [Std.uncurry_apply_pair] at h
    have hs1Le : LinkWorkLe (lowerEffNow now s.now) s s1 := by
      cases LinkEffect.destination_for_send_to_run Mem hdst with
      | kept _ _ => exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      | remembered _ _ hrem =>
        have hfr := ((LinkEffect.remember_neighbour_effect Mem _ _ _).mp hrem).frame
        rw [hfr]
        exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases o with
    | none =>
      cases (Prod.mk.inj (Library.ok_inj h)).1
      exact ⟨hs1Le.work_le, by rw [hs1Le.now], hs1Le.retrans⟩
    | some dst =>
      cases LinkEffect.wrap_resolved_to_run Mem h with
      | bare _ => exact ⟨hs1Le.work_le, by rw [hs1Le.now], hs1Le.retrans⟩
      | v4 _ _ _ _ => exact ⟨hs1Le.work_le, by rw [hs1Le.now], hs1Le.retrans⟩
      | v6 _ _ hwrap6 _ _ =>
        unfold Link.wrapping6 at hwrap6
        rw [LinkEffect.advance_eq, Std.bind_ok] at hwrap6
        obtain ⟨_, -, hwrap6⟩ := Library.bind_ok_inv hwrap6
        have hsend := sending6_work_le (lowerEffNow now s.now) hwrap6
        have hEffEq : lowerEffNow now (LinkEffect.advancedLink s1 (Machines.callNow now)).now =
            lowerEffNow now s.now := by
          apply UScalar.eq_of_val_eq
          unfold lowerEffNow LinkEffect.advancedLink
          rw [LinkEffect.advancedNow_val, LinkEffect.advancedNow_val, LinkEffect.advancedNow_val,
            Machines.callNow_val, hs1Le.now]
          omega
        have hWork : lowerLinkWork (lowerEffNow now s.now) s' ≤ lowerLinkWork (lowerEffNow now s.now) s := by
          exact hsend.work_le.trans hs1Le.work_le
        refine ⟨hWork, ?_, hsend.retrans.trans hs1Le.retrans⟩
        rw [hsend.now]
        exact hEffEq

theorem link_prepare_work_le {s s' : ArrayLink} {now : U64}
    {o : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (h : Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Mem s now =
      ok (o, s')) :
    let eff := lowerEffNow now s.now
    lowerLinkWork eff s' ≤ lowerLinkWork eff s ∧
    s'.now = eff ∧
    s'.nd.retrans_ms = s.nd.retrans_ms ∧
    (∀ hd, o = some hd → LinkReadyAt eff s') := by
  have hsettle : ∀ {s1 s2 s3 : ArrayLink},
      LinkEffect.PrepareSettle Mem s now s1 s2 s3 →
      LinkWorkLe (lowerEffNow now s.now) (LinkEffect.advancedLink s now) s3 := by
    intro s1 s2 s3 settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    have htimers : LinkWorkLe (lowerEffNow now s.now) (LinkEffect.advancedLink s now) s2 := by
      cases settle.timers with
      | due _ ht => exact timers_work_le (lowerEffNow now s.now) ht
      | early _ => exact LinkWorkLe.refl _ _
    have hprune : LinkWorkLe (lowerEffNow now s.now) s2 s3 := by
      cases settle.prune with
      | owed _ hp => exact prune_owed_work_le (lowerEffNow now s.now) hp
      | empty _ => exact LinkWorkLe.refl _ _
    exact htimers.trans hprune
  cases LinkEffect.prepare_to_run Mem s now o s' h with
  | owed settle _ howed _ _ _ =>
    have hs3 := hsettle settle
    exact ⟨hs3.work_le, hs3.now, hs3.retrans, fun _ _ => Or.inl howed⟩
  | nd settle _ _ _ hnd hpos =>
    have hs3 := hsettle settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    exact ⟨hs3.work_le, hs3.now, hs3.retrans, fun _ _ => Or.inr (Or.inl ⟨_, hnd, hpos⟩)⟩
  | @due _ _ s3 _ _ due _ settle _ _ _ _ _ _ harp =>
    have hs3 := hsettle settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    have hdue : LinkWorkLe (lowerEffNow now s.now) s3 { s3 with due := due } :=
      LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    cases harp with
    | quiet _ =>
      have htot := hs3.trans hdue
      exact ⟨htot.work_le, htot.now, htot.retrans, fun _ hc => by cases hc⟩
    | request _ hreq =>
      have htot := hs3.trans hdue
      obtain ⟨hreqLe, hreqReady⟩ := request_header_work_le (lowerEffNow now s.now) htot.now hreq
      have hall := htot.trans hreqLe
      exact ⟨hall.work_le, hall.now, hall.retrans, fun hd ho => Or.inr (Or.inr (hreqReady hd ho))⟩
  | idle settle _ _ _ harp =>
    have hs3 := hsettle settle
    have hadv := settle.advance
    rw [LinkEffect.advance_eq, ok.injEq] at hadv
    subst hadv
    cases harp with
    | quiet _ => exact ⟨hs3.work_le, hs3.now, hs3.retrans, fun _ hc => by cases hc⟩
    | request _ hreq =>
      obtain ⟨hreqLe, hreqReady⟩ := request_header_work_le (lowerEffNow now s.now) hs3.now hreq
      have hall := hs3.trans hreqLe
      exact ⟨hall.work_le, hall.now, hall.retrans, fun hd ho => Or.inr (Or.inr (hreqReady hd ho))⟩
  | @held _ _ s3 _ settle _ hheld =>
    have hs3 := hsettle settle
    have hheldLe : LinkWorkLe (lowerEffNow now s.now) s3 s' := by
      cases hheld <;> exact LinkWorkLe.of_same_parts rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    have hall := hs3.trans hheldLe
    exact ⟨hall.work_le, hall.now, hall.retrans, fun _ hc => by cases hc⟩

end StackGlue.Poll
