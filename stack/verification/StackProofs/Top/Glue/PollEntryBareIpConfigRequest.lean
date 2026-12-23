import StackProofs.Top.Glue.PollEntryLinkConfigNative
import LinkLayer.Top.Form.Station
import LinkLayer.Top.Deps.Macros
import LinkLayer.Top.Form.Broadcasts
import LinkLayer.Top.Form.Rule
import LinkLayer.Top.Form.Normal
import LinkLayer.Top.Form.Runs
import StackProofs.Top.Glue.PollEntryLinkClockNative
import StackProofs.Top.Glue.PollEntryLinkBroadcastNative
import LinkLayer.Lemmas.BareIp.FrameTactic
import LinkLayer.Lemmas.BareIp.Inv
import LinkLayer.Lemmas.BareIp.Obligations
import StackProofs.Top.Glue.PollBareIpBroadcastRows
import LinkLayer.Lemmas.Nd.Core.Lengths
import LinkLayer.Lemmas.Nd.Core.Query
import LinkLayer.Lemmas.Nd.Core.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest
import LinkLayer.Lemmas.Nd.Wire.Write
import LinkLayer.Lemmas.StationSend

/-! # Bare-IP direct configuration steps and broadcast independence

Provides the `BareIpInv`-level building blocks for `BareIpConfigRel`:
1. Broadcast independence of `_root_.Link.Calls.Step`, `_root_.Link.Calls.Done`,
   and `BareIpInv` when `c.bareIp = true` (since `ipv4Broadcasts` is consulted
   only by Ethernet ARP/station sends).
2. Unconditional `BareIpInv`-level specifications for `Link.address4`,
   `Link.set_ipv4_broadcasts` (with any taught ARP rows and zero
   `CallsOnly` premise), and `discovery.Link.request` for arbitrary `now : U64`
   (using `request6_bareIp_ignores_now`), each preserving `s.neighbours_used`
   and `s.now`. -/

open Aeneas Aeneas.Std Result
open fictionet_core fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerNdCore LinkLayerNdWire LinkLayerProgress LinkLayerBareIp LinkDriven
open LinkLayerForm

set_option autoImplicit false

namespace StackGlue.Poll

/-! ## Section 1: Broadcast independence on `c.bareIp = true` -/

theorem bareIp_step_withBroadcasts_iff {c : _root_.Link.Calls.Config}
    (hb : c.bareIp = true) (bs : List _root_.Link.Bytes)
    {q q' : _root_.Link.Calls.State} {e : _root_.Link.Calls.Ev} :
    _root_.Link.Calls.Step (withBroadcasts c bs) q e q' ↔ _root_.Link.Calls.Step c q e q' := by
  cases e with
  | station se =>
    constructor <;> intro h
    · obtain ⟨arp', m, hst, hm, hq', hip, hmed⟩ := h
      rcases hmed with rfl | hfalse
      · exact ⟨arp', m, hst, hm, hq', hip, Or.inl rfl⟩
      · simp [withBroadcasts, hb] at hfalse
    · obtain ⟨arp', m, hst, hm, hq', hip, hmed⟩ := h
      rcases hmed with rfl | hfalse
      · exact ⟨arp', m, hst, hm, hq', hip, Or.inl rfl⟩
      · rw [hb] at hfalse; cases hfalse
  | deviceRefusedOwn f dropped =>
    cases dropped with
    | keep => exact Iff.rfl
    | reply _ _ | request _ _ _ _ _ =>
      constructor <;> intro h
      · obtain ⟨_, _, _, _, _, hfalse⟩ := h; simp [withBroadcasts, hb] at hfalse
      · obtain ⟨_, _, _, _, _, hfalse⟩ := h; rw [hb] at hfalse; cases hfalse
    | na _ _ _ _ _ _ _ _ | ns _ _ _ _ _ _ _ _ | dadNs _ _ | rs _ _ _ _ _ _ =>
      constructor <;> intro h
      · obtain ⟨_, hfalse, _⟩ := h; simp [withBroadcasts, hb] at hfalse
      · obtain ⟨_, hfalse, _⟩ := h; rw [hb] at hfalse; cases hfalse
  | _ => exact Iff.rfl

theorem bareIp_done_withBroadcasts_iff {c : _root_.Link.Calls.Config}
    (bs : List _root_.Link.Bytes) {q : _root_.Link.Calls.State} :
    _root_.Link.Calls.Done (withBroadcasts c bs) q ↔ _root_.Link.Calls.Done c q :=
  Iff.rfl

theorem bareIpInv_withBroadcasts {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (bs : List _root_.Link.Bytes) (inv : BareIpInv c s q) :
    BareIpInv (withBroadcasts c bs) s q :=
  { inv with }

theorem bareIpInv_of_withBroadcasts {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    {bs : List _root_.Link.Bytes} (inv : BareIpInv (withBroadcasts c bs) s q) :
    BareIpInv c s q :=
  { inv with }

theorem bareIpInv_filterBroadcastArp {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (bs : List _root_.Link.Bytes) (inv : BareIpInv c s q) :
    BareIpInv (withBroadcasts c bs) s (filterBroadcastArp (withBroadcasts c bs) q) :=
  { inv with
    arp_asked_nil := by simp [filterBroadcastArp, inv.arp_asked_nil] }

/-! ## Section 2: `Link.address4` and `Link.set_ipv4_broadcasts` on `BareIpInv` -/

/-- Direct `Link.address4` on `BareIpInv`, preserving `neighbours_used` and `now`. -/
theorem bareIp_address4_spec_unused {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (rq : fictionet_interface_packets.Address4Request) :
    ∃ s' q',
      Link.address4 StackEffect.Tx.linkMem s rq = ok s' ∧
      _root_.Link.Calls.Step c q (.address4 (readAddress4Request rq)) q' ∧
      BareIpInv c s' q' ∧
      s'.neighbours_used = s.neighbours_used ∧
      s'.now = s.now := by
  obtain ⟨s', q', post⟩ := bare_address4_spec inv rq
  have hframe := link_address4_native_frame post.run
  exact ⟨s', q', post.run, post.step, post.inv, hframe.1 .neighboursUsed (by decide), hframe.2.1⟩

/-- `Link.set_ipv4_broadcasts` on `BareIpInv` with zero `CallsOnly` premise, whatever the user
taught the ARP table. It keeps `now` and adds no row. -/
theorem bareIp_set_ipv4_broadcasts_spec {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (used : s.neighbours_used.val ≤ 8) (bs : Slice U32) :
    let newBs := (bs.val.take (min s.broadcasts_capacity.val 4)).map bytes4
    ∃ s',
      Link.set_ipv4_broadcasts StackEffect.Tx.linkMem s bs = ok s' ∧
      BareIpInv (withBroadcasts c newBs) s' (filterBroadcastArp (withBroadcasts c newBs) q) ∧
      s'.neighbours_used.val ≤ 8 ∧
      s'.now = s.now := by
  intro newBs
  obtain ⟨s', hrun⟩ := LinkLayerTop.set_ipv4_broadcasts_returns s bs used
  obtain ⟨w, run⟩ := (LinkEffect.set_ipv4_broadcasts_effect StackEffect.Tx.linkMem _ _ _).mp hrun
  obtain ⟨idle, same⟩ := broadcasts_rows_idle inv.nb_idle run
  have inv' : BareIpInv c s' q := by
    unfold SameButNeighbours at same
    unfold RowsIdle at idle
    generalize s'.neighbours = rows at same idle
    rw [same]
    exact { inv with nb_idle := idle, arp_due_max := rfl }
  have fewer : s'.neighbours_used.val ≤ s.neighbours_used.val :=
    (LinkLayerTop.set_ipv4_broadcasts_used hrun).1
  exact ⟨s', hrun, bareIpInv_filterBroadcastArp newBs inv', fewer.trans used,
    (link_set_ipv4_broadcasts_keeps_parts hrun).2.1⟩

/-! ## Section 3: `discovery.Link.request` on `BareIpInv` for arbitrary `now : U64` -/

private theorem bare_withdraw_own_loop_spec (own_len : Usize) (hlen : own_len.val ≤ 4) :
    ∀ (k : Nat) (arr : Std.Array nd.Own 4#usize) (at' : Usize),
      at'.val < own_len.val → own_len.val - 1 - at'.val = k →
      ∃ arr', discovery.Link.withdraw_own_loop Mem arr own_len at' = ok arr' ∧
        arr'.val.take (own_len.val - 1) =
          arr.val.take at'.val ++ (arr.val.drop (at'.val + 1)).take (own_len.val - 1 - at'.val) := by
  intro k; induction k with
  | zero =>
    intro arr at' hat hm
    obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
    have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
    have h1 : at'.val = own_len.val - 1 := by omega
    refine ⟨arr, ?_, by rw [h1, Nat.sub_self]; simp⟩
    rw [discovery.Link.withdraw_own_loop, ha1, Std.bind_ok,
      ite_eq_right (fun h => by have : a1.val < own_len.val := h; omega)]
  | succ k ih =>
    intro arr at' hat hm
    obtain ⟨a1, ha1, ha1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (bare_usize_add1_bound (by omega)))
    have ha1e : a1.val = at'.val + 1 := by simpa using ha1v
    have hlt1 : a1 < own_len := show a1.val < own_len.val by omega
    have hat4 : at'.val < 4 := by omega
    have ha14 : a1.val < 4 := by omega
    have harr4 : arr.val.length = 4 := arr.property
    obtain ⟨v, hv, hvv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec arr.to_slice a1 (by simp [Slice.length, Array.val_to_slice, harr4]; exact ha14))
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec arr.to_slice at' v (by simp [Slice.length, Array.val_to_slice, harr4]; exact hat4))
    let arr1 : Std.Array nd.Own 4#usize := arrayMutBack arr sl1
    have harr1_val : arr1.val = arr.val.set at'.val (arr.val[at'.val + 1]'(by omega)) := by
      have hb : sl1.val = arr.val.set at'.val v := by rw [hsl1v, slice_set_val, Array.val_to_slice]
      have hve : v = arr.val[at'.val + 1]'(by omega) := by
        simp only [Array.val_to_slice] at hvv; rw [hvv]; congr 1
      rw [hve] at hb
      exact (arrayMutBack_val arr sl1 (by rw [hb, List.length_set, harr4]; rfl)).trans hb
    obtain ⟨arr', harr', harr'_take⟩ := ih arr1 a1 (by omega) (by omega)
    refine ⟨arr', ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop, ha1, Std.bind_ok, ite_eq_left hlt1,
        bare_own_ref, Std.bind_ok, hv, Std.bind_ok, bare_own_mut, Std.bind_ok]
      simp only [uncurry_apply_pair]
      rw [hsl1, Std.bind_ok]
      exact harr'
    · rw [harr'_take, harr1_val, ha1e]
      apply List.ext_getElem
      · simp [List.length_take, List.length_drop, harr4]; omega
      · intro j hj1 hj2
        have hlen_l : ((arr.val.set at'.val (arr.val[at'.val + 1]'(by omega))).take (at'.val + 1)).length = at'.val + 1 := by
          rw [List.length_take, List.length_set, harr4]; omega
        by_cases hjlt : j < at'.val
        · rw [List.getElem_append_left (by omega), List.getElem_append_left (by simp [List.length_take, harr4]; omega)]
          simp [List.getElem_take, List.getElem_set_ne (Ne.symm (Nat.ne_of_lt hjlt))]
        · by_cases hjeq : j = at'.val
          · subst hjeq
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by simp [List.length_take, harr4])]
            simp [List.getElem_take, List.getElem_set_self, List.length_take, harr4, Nat.min_eq_left (Nat.le_of_lt hat4)]
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by simp [List.length_take, harr4]; omega)]
            simp [List.getElem_take, List.getElem_drop, List.length_take, List.length_set, harr4,
              Nat.min_eq_left (Nat.le_of_lt hat4), Nat.min_eq_left (show at'.val + 1 ≤ 4 by omega)]
            rw [List.getElem_set_ne (by omega)]
            congr 1; omega

private theorem bare_own_filter_map (xs : List nd.Own) (addr : U128) :
    (xs.map fun o => (⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ : _root_.Link.Nd.Host.OwnAddress)).filter
      (fun o => o.address != ip6Of addr) =
    (xs.filter (fun o => o.address != addr)).map
      fun o => ⟨ip6Of o.address, o.anycast, .assigned false, none, none⟩ := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.filter_cons]
    by_cases hx : x.address = addr
    · subst hx; simp [ih]
    · have hne : ip6Of x.address ≠ ip6Of addr := fun h => hx (ip6Of_inj h)
      simp [bne_iff_ne, hx, hne, ih]

private theorem bare_withdraw_own_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q) (addr : U128) :
    ∃ s', discovery.Link.withdraw_own Mem s addr = ok s' ∧
      s' = { s with nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }, due := core.num.U64.MAX } ∧
      s'.nd.own_len.val ≤ s.nd.own_len.val ∧
      s'.nd.own.val.take s'.nd.own_len.val =
        (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) ∧
      BareIpInv c s' { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } } := by
  obtain ⟨pl, own_place_post⟩ := LinkLayerNdCore.own_place_spec s.nd addr inv.own_len_le
  have hpl := own_place_post.run
  have hple := own_place_post.le
  have hprev_ne := own_place_post.before
  have hplt := own_place_post.found
  unfold discovery.Link.withdraw_own
  rw [hpl, Std.bind_ok]
  by_cases heq : pl = s.nd.own_len
  · rw [ite_eq_left heq]
    have hnmem : ∀ o ∈ s.nd.own.val.take s.nd.own_len.val, o.address ≠ addr := by
      intro o ho; obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ho
      have hj_lt : j < s.nd.own_len.val := by rw [List.length_take, s.nd.own.property] at hj; omega
      have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
      intro ha; exact hprev_ne j (by rw [heq]; exact hj_lt) (by simp [h1, ha])
    have hflt_s : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) =
        s.nd.own.val.take s.nd.own_len.val := by
      rw [List.filter_eq_self]; intro o ho; simp [bne_iff_ne, hnmem o ho]
    have hflt_q : q.nd.own.filter (fun o => o.address != ip6Of addr) = q.nd.own := by
      rw [List.filter_eq_self]; intro o ho; rw [inv.own_eq, List.mem_map] at ho
      obtain ⟨x, hx, rfl⟩ := ho; simp [bne_iff_ne]; intro heq'; exact hnmem x hx (ip6Of_inj heq')
    have hs_due : { s with nd := { s.nd with own := s.nd.own, own_len := s.nd.own_len, generation := s.nd.generation }, due := core.num.U64.MAX } = s := by
      have hd := inv.due_max; cases s with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ _ _ => cases nd0; simp only at hd; subst hd; rfl
    exact ⟨s, rfl, hs_due.symm, le_refl _, hflt_s.symm, by
      have hqe : { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } } = q := by
        rw [hflt_q]
      rw [hqe]; exact inv⟩
  · rw [ite_eq_right heq]
    have hplt_v : pl.val < s.nd.own_len.val := by have : pl.val ≠ s.nd.own_len.val := fun e => heq (UScalar.eq_of_val_eq e); omega
    obtain ⟨op, hop_get, hop_addr⟩ := hplt hplt_v
    obtain ⟨arr', harr', harr'_take⟩ :=
      bare_withdraw_own_loop_spec s.nd.own_len inv.own_len_le (s.nd.own_len.val - 1 - pl.val) s.nd.own pl hplt_v rfl
    obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec (Usize.sub_spec (x := s.nd.own_len) (y := 1#usize) (by scalar_tac))
    have hl1e : l1.val = s.nd.own_len.val - 1 := by have : (1#usize).val = 1 := rfl; omega
    have harr'4 : arr'.val.length = 4 := arr'.property
    obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec arr'.to_slice l1 nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, harr'4]; have := inv.own_len_le; omega))
    let arr2 : Std.Array nd.Own 4#usize := arrayMutBack arr' sl2
    have harr2_val : arr2.val = arr'.val.set l1.val nd.NO_OWN := by
      have hb : sl2.val = arr'.val.set l1.val nd.NO_OWN := by rw [hsl2v, slice_set_val, Array.val_to_slice]
      exact (arrayMutBack_val arr' sl2 (by rw [hb, List.length_set, harr'4]; rfl)).trans hb
    have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
    have htake2 : arr2.val.take l1.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) := by
      have htake_a : arr2.val.take l1.val = arr'.val.take (s.nd.own_len.val - 1) := by
        rw [harr2_val, hl1e]
        apply List.ext_getElem (by simp [List.length_take, harr'4])
        intro j hj1 hj2
        have hj_lt : j < s.nd.own_len.val - 1 := by simp [List.length_take, harr'4] at hj1; omega
        simp [List.getElem_take, List.getElem_set_ne (Nat.ne_of_gt hj_lt)]
      rw [htake_a, harr'_take]
      have hsplit : s.nd.own.val.take s.nd.own_len.val =
          s.nd.own.val.take pl.val ++ op :: (s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val) := by
        apply List.ext_getElem
        · simp [List.length_take, List.length_drop, hsown4]; have := inv.own_len_le; omega
        · intro j hj1 hj2
          have hp_len : (s.nd.own.val.take pl.val).length = pl.val := by
            rw [List.length_take, hsown4]; have := inv.own_len_le; omega
          by_cases hjlt : j < pl.val
          · rw [List.getElem_append_left (by omega)]; simp [List.getElem_take]
          · by_cases hjeq : j = pl.val
            · subst hjeq; rw [List.getElem_append_right (by omega)]; simp [hp_len, List.getElem_take]
              have h1 := List.getElem?_eq_getElem (show pl.val < s.nd.own.val.length by rw [hsown4]; have := inv.own_len_le; omega)
              rw [hop_get] at h1; exact (Option.some.inj h1).symm
            · rw [List.getElem_append_right (by omega)]
              have hdiff_pos : 0 < j - (s.nd.own.val.take pl.val).length := by omega
              obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hdiff_pos)
              simp only [hm, List.getElem_cons_succ, List.getElem_take, List.getElem_drop]
              congr 1; omega
      have hnd := inv.own_nodup
      rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hnd
      rw [hsplit, List.filter_append, List.filter_cons, hop_addr, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hf1 : (s.nd.own.val.take pl.val).filter (fun o => o.address != addr) = s.nd.own.val.take pl.val := by
        rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
        intro heq'; have heq'' : x.address = addr := UScalar.eq_of_val_eq heq'
        exact hnd.2.2 _ (List.mem_map_of_mem hx) _ (List.mem_cons_self ..) (heq''.trans hop_addr.symm)
      have hf2 : ((s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val)).filter (fun o => o.address != addr) =
          (s.nd.own.val.drop (pl.val + 1)).take (s.nd.own_len.val - 1 - pl.val) := by
        rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]
        intro heq'; have heq'' : x.address = addr := UScalar.eq_of_val_eq heq'
        exact hnd.2.1.1 (by rw [hop_addr, ← heq'']; exact List.mem_map_of_mem hx)
      rw [hf1, hf2]
    let s_mid : ArrayLink :=
      { s with nd := { s.nd with own := arr2, own_len := l1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 }, due := core.num.U64.MAX }
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with own := q.nd.own.filter (fun o => o.address != ip6Of addr) } }
    have hmap_flt : (arr2.val.take l1.val).map (·.address) =
        ((s.nd.own.val.take s.nd.own_len.val).map (·.address)).filter (· != addr) := by
      rw [htake2, List.filter_map]; rfl
    have inv_mid : BareIpInv c s_mid q' :=
      (LinkBareIpFrame.inv_frame inv [.due, .ndOwn, .ndOwnLen, .ndGeneration] [.ndOwn]
        (by frame_same [hsown4])
        (by frame_same)
        (by
          bare_frame_rest
          case ownLenLe => change l1.val ≤ 4; have := inv.own_len_le; omega
          case ownNodup =>
            change ((arr2.val.take l1.val).map (·.address)).Nodup
            rw [hmap_flt]; exact inv.own_nodup.filter _
          case ownAssigned =>
            intro i hi o ho
            have hmem : o ∈ arr2.val.take l1.val := by
              have h1 : (arr2.val.take l1.val)[i]? = some o := by rw [List.getElem?_take_of_lt hi]; exact ho
              exact List.mem_of_getElem? h1
            rw [htake2] at hmem
            have hmem0 := (List.mem_filter.mp hmem).1
            obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem0
            have hj_lt : j < s.nd.own_len.val := by rw [List.length_take, hsown4] at hj; omega
            have h1 := List.getElem?_eq_getElem hj; rw [List.getElem?_take_of_lt hj_lt, hget] at h1
            exact inv.own_assigned j hj_lt o h1
          case ownEq =>
            change q.nd.own.filter (fun o => o.address != ip6Of addr) = (arr2.val.take l1.val).map _
            rw [htake2, inv.own_eq]
            exact bare_own_filter_map _ addr))
    have hnd_max := bare_next_due_max inv_mid
    refine ⟨s_mid, ?_, rfl, by change l1.val ≤ s.nd.own_len.val; omega, htake2, inv_mid⟩
    rw [harr', Std.bind_ok, hl1, Std.bind_ok, bare_own_mut, Std.bind_ok]
    simp only [uncurry_apply_pair]
    rw [hsl2, Std.bind_ok, lift, Std.bind_ok]
    have hs_mid_eq : ({ s with nd := { s.nd with own := arr2, own_len := l1, generation := core.num.U64.wrapping_add s.nd.generation 1#u64 } } : ArrayLink) = s_mid := by
      have hd := inv.due_max; dsimp only [s_mid]; cases s; simp only at hd; subst hd; rfl
    rw [hs_mid_eq, hnd_max, Std.bind_ok]

/-- `BareIpInv`-level specification of `discovery.Link.request` at `s.now`,
preserving `neighbours_used` and `now`. -/
theorem bareIp_request_at_self_spec {c : _root_.Link.Calls.Config} {s : ArrayLink}
    {q : _root_.Link.Calls.State} (inv : BareIpInv c s q)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reps q',
      discovery.Link.request Mem s s.now rq = ok s' ∧
      _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest rq) own' reps) q' ∧
      BareIpInv c s' q' ∧
      s'.neighbours_used = s.neighbours_used ∧
      s'.now = s.now := by
  have hmiss : _root_.Link.Calls.missedAt c q.nd s.now.val false := by
    simp [_root_.Link.Calls.missedAt, inv.nd_not_missed, bare_not_overdue inv s.now.val]
  have hqat : q.at s.now.val = q := LinkLayerNdWire.state_at_self inv.clock_eq
  cases rq with
  | Withdraw addr =>
    unfold discovery.Link.request discovery.Link.withdraw; dsimp only
    rw [bare_drop_owed_na_noop inv addr, Std.bind_ok]
    obtain ⟨s', hw, hs'_eq, -, -, inv'⟩ := bare_withdraw_own_spec inv addr
    rw [hw]
    let own' := q.nd.own.filter (fun o => o.address != ip6Of addr)
    let q' : _root_.Link.Calls.State := { q with nd := { q.nd with own := own' } }
    have hallow : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
        (readAddressRequest (.Withdraw addr)) own' [] := by
      left; refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, rfl, rfl⟩
    have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Withdraw addr)) own' []) q' := by
      refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inr ⟨hallow, trivial, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩⟩
      simp [q', hqat, readAddressRequest, inv.dups_nil, inv.nd_owedNa_nil, inv.nd_not_missed, _root_.Link.Calls.filterAssignedNa]
    exact ⟨s', own', [], q', rfl, hst, inv', by rw [hs'_eq], by rw [hs'_eq]⟩
  | Install addr anyc pref val =>
    unfold discovery.Link.request; dsimp only
    by_cases hlife : pref.isSome ∨ val.isSome
    · have hcond : (core.option.Option.is_some pref || core.option.Option.is_some val) = true := by
        rcases hlife with h | h <;> cases pref <;> cases val <;> simp at h ⊢
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
      have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc pref val)) q.nd.own []) q := by
        refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inr (Or.inl ⟨inv.supportsLifetimes_eq, ?_⟩)), rfl, rfl, ?_⟩⟩
        · rcases hlife with h | h <;> [exact Or.inl (by cases pref <;> simp at h ⊢); exact Or.inr (by cases val <;> simp at h ⊢)]
        · rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
      exact ⟨s, q.nd.own, [], q, rfl, hst, inv, rfl, rfl⟩
    · have hnp : pref = none := by cases pref with | none => rfl | some _ => exfalso; exact hlife (Or.inl rfl)
      have hnv : val = none := by cases val with | none => rfl | some _ => exfalso; exact hlife (Or.inr rfl)
      subst hnp hnv
      simp only [core.option.Option.is_some, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      unfold discovery.Link.install Link.ipv6_disabled
      rw [Std.bind_ok]
      obtain ⟨hmcast_eq, -⟩ := LinkLayerNdCore.is_multicast_spec addr
      rw [hmcast_eq, Std.bind_ok]
      by_cases hdis : s.device_mtu.val < 1280
      · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = true :=
          decide_eq_true (by change s.device_mtu.val < nd.MIN_LINK_MTU.val; simp [nd.MIN_LINK_MTU]; exact hdis)
        simp only [hdis_b, Bool.true_or, ↓reduceIte]
        have hqdis : q.nd.ipv6Disabled = true := by rw [inv.nd_ipv6_disabled]; exact decide_eq_true hdis
        have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
          refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inl hqdis, rfl, rfl, ?_⟩⟩
          rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
        exact ⟨s, q.nd.own, [], q, rfl, hst, inv, rfl, rfl⟩
      · have hdis_b : decide (s.device_mtu < nd.MIN_LINK_MTU) = false :=
          decide_eq_false (fun hlt => hdis (by have : s.device_mtu.val < nd.MIN_LINK_MTU.val := hlt; simp [nd.MIN_LINK_MTU] at this; exact this))
        simp only [hdis_b, Bool.false_or]
        have hqdis : q.nd.ipv6Disabled = false := by rw [inv.nd_ipv6_disabled]; exact decide_eq_false hdis
        by_cases hbad : addr = 0#u128 ∨ addr = 1#u128 ∨ addr.val / 2 ^ 120 = 0xff
        · have hb_t : ((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff)) = true := by
            rcases hbad with rfl | rfl | hm'
            · simp
            · simp
            · simp only [hm', decide_true, Bool.or_true]
          rw [ite_eq_left_of_eq_true _ _ (eq_true hb_t)]
          have hnvalid : ¬ ∃ a : _root_.Link.Nd.Ip6, a.toList = bytes16 addr ∧
              _root_.Link.Nd.isUnspecified a = false ∧ _root_.Link.Nd.isLoopback a = false ∧ _root_.Link.Nd.isMulticast a = false := by
            rintro ⟨a, ha, hu, hl, hm⟩
            have ha_eq : a = ip6Of addr := Vector.ext fun i hi => by
              have := congrArg (fun l => l[i]?) (ha.trans (LinkLayerState.ip6Of_toList addr).symm)
              simpa [Vector.getElem?_toList, hi] using this
            subst ha_eq
            rcases hbad with rfl | rfl | hm'
            · rw [(LinkLayerNdCore.isUnspecified_ip6Of_iff 0#u128).mpr rfl] at hu; cases hu
            · rw [(LinkLayerNdCore.isLoopback_ip6Of_iff 1#u128).mpr rfl] at hl; cases hl
            · have := (LinkLayerNdCore.isMulticast_ip6Of_iff addr).mpr hm'; rw [this] at hm; cases hm
          have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
            refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inl hnvalid), rfl, rfl, ?_⟩⟩
            rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
          exact ⟨s, q.nd.own, [], q, rfl, hst, inv, rfl, rfl⟩
        · have hnz : addr ≠ 0#u128 := fun h => hbad (Or.inl h)
          have hne1 : addr ≠ 1#u128 := fun h => hbad (Or.inr (Or.inl h))
          have hnm : addr.val / 2 ^ 120 ≠ 0xff := fun h => hbad (Or.inr (Or.inr h))
          have hb_f : ¬ (((decide (addr = 0#u128) || decide (addr = 1#u128)) || decide (addr.val / 2 ^ 120 = 0xff)) = true) := by
            rw [decide_eq_false hnz, decide_eq_false hne1, decide_eq_false hnm]; decide
          rw [ite_eq_right_of_eq_false _ _ (eq_false hb_f)]
          obtain ⟨prev, own_place_post⟩ := LinkLayerNdCore.own_place_spec s.nd addr inv.own_len_le
          rw [own_place_post.run, Std.bind_ok]
          have hdrop_any : ∀ b : Bool, (if b = true then ok s else discovery.Link.drop_owed_na Mem s addr) = ok s := by
            intro b; cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact bare_drop_owed_na_noop inv addr
            · rfl
          simp only [hdrop_any, Std.bind_ok]
          have hbind_const : ∀ {α β : Type} (r : Result α) (y : Result β), (∃ a, r = ok a) → (do let _ ← r; y) = y := by
            rintro _ _ r y ⟨a, rfl⟩; rw [Std.bind_ok]
          rw [hbind_const _ _ (by
            by_cases hlt : prev < s.nd.own_len
            · rw [ite_eq_left hlt, array_as_ref_eq, Std.bind_ok]
              obtain ⟨old, hold, -⟩ := LinkStationSend.ok_of_spec
                (Slice.index_usize_spec s.nd.own.to_slice prev (by
                  have hlt_v : prev.val < s.nd.own_len.val := hlt
                  have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
                  simp [Slice.length, Array.val_to_slice, hsown4]; have := inv.own_len_le; omega))
              rw [hold, Std.bind_ok]; cases old.state <;> simp only [Std.bind_ok] <;> exact ⟨_, rfl⟩
            · rw [ite_eq_right hlt]; exact ⟨false, rfl⟩)]
          obtain ⟨s1, hw1, hs1_eq, hs1_len_le, hs1_take, inv1⟩ := bare_withdraw_own_spec inv addr
          rw [hw1, Std.bind_ok]
          have hcap4 : nd.Nd.own_capacity Mem s1.nd = ok 4#usize := by
            unfold nd.Nd.own_capacity; rw [bare_own_ref, Std.bind_ok]
            congr 1; exact UScalar.eq_of_val_eq (by simp [Slice.len, Array.val_to_slice, s1.nd.own.property])
          rw [hcap4, Std.bind_ok]
          have hsown4 : s.nd.own.val.length = 4 := s.nd.own.property
          have hs1own4 : s1.nd.own.val.length = 4 := s1.nd.own.property
          by_cases hfull : s1.nd.own_len = 4#usize
          · rw [ite_eq_left hfull]
            have hs_len4 : s.nd.own_len.val = 4 := by
              have := inv.own_len_le
              have h1 : s1.nd.own_len.val = 4 := by rw [hfull]; rfl
              omega
            have hnot_in : ¬ (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true := by
              intro hany; rw [inv.own_eq, List.any_map, List.any_eq_true] at hany
              obtain ⟨x, hx, hxp⟩ := hany
              have hxp' : (ip6Of x.address).toList = bytes16 addr := by simpa [Function.comp_def] using hxp
              rw [LinkLayerState.ip6Of_toList] at hxp'
              have hxa : x.address = addr := bytes16_inj hxp'
              have hlt_len : (s1.nd.own.val.take s1.nd.own_len.val).length < (s.nd.own.val.take s.nd.own_len.val).length := by
                rw [hs1_take]; exact List.length_filter_lt_length_iff_exists.mpr ⟨x, hx, by simp [hxa]⟩
              simp [List.length_take, hs1own4, hsown4, hfull, hs_len4] at hlt_len
            have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) q.nd.own []) q := by
              refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inl ⟨Or.inr (Or.inr (Or.inr ⟨?_, ?_, ?_⟩)), rfl, rfl, ?_⟩⟩
              · simp [inv.maxAddrs6_eq, inv.dups_nil, inv.own_eq, List.length_take, hsown4, hs_len4]
              · cases h : (q.nd.own.any fun o => o.address.toList == bytes16 addr) <;> [rfl; exact absurd h hnot_in]
              · simp [inv.dups_nil]
              · rw [hqat]; have hm := inv.nd_not_missed; cases q with | mk a a4 d n => cases n; dsimp only at hm; subst hm; rfl
            have hs1_inv : BareIpInv c s1 q := by
              have hfq : q.nd.own.filter (fun o => o.address != ip6Of addr) = q.nd.own := by
                rw [List.filter_eq_self]; intro o ho; simp [bne_iff_ne]; intro heq
                apply hnot_in; rw [List.any_eq_true]; exact ⟨o, ho, by simp [heq, LinkLayerState.ip6Of_toList]⟩
              simpa [hfq] using inv1
            exact ⟨s1, q.nd.own, [], q, rfl, hst, hs1_inv, by rw [hs1_eq], by rw [hs1_eq]⟩
          · rw [ite_eq_right hfull]
            have hs1_lt4 : s1.nd.own_len.val < 4 := by have := inv1.own_len_le; have : s1.nd.own_len.val ≠ 4 := fun e => hfull (UScalar.eq_of_val_eq e); omega
            have hm1 : s1.medium = .Ip := inv1.medium
            have hen1 : s1.nd.enabled = .No := inv1.enabled_no
            have hs1_re : ({
                medium := .Ip, receive_limit := s1.receive_limit, device_mtu := s1.device_mtu, address := s1.address, addresses := s1.addresses, addresses_len := s1.addresses_len,
                ipv4_broadcasts := s1.ipv4_broadcasts, broadcasts_capacity := s1.broadcasts_capacity, broadcasts_len := s1.broadcasts_len, neighbours := s1.neighbours, neighbours_used := s1.neighbours_used, neighbour_hint := s1.neighbour_hint, keep_ms := s1.keep_ms, unreachable_ms := s1.unreachable_ms,
                resolution_serial := s1.resolution_serial
                nd := {
                  own := s1.nd.own, own_len := s1.nd.own_len, cache := s1.nd.cache, routers := s1.nd.routers,
                  base_reachable_ms := s1.nd.base_reachable_ms, reachable_ms := s1.nd.reachable_ms,
                  retrans_ms := s1.nd.retrans_ms, cur_hop_limit := s1.nd.cur_hop_limit,
                  link_mtu := s1.nd.link_mtu, dad_transmits := s1.nd.dad_transmits,
                  solicitations := s1.nd.solicitations,
                  solicit_at := s1.nd.solicit_at, random := s1.nd.random, nonces := s1.nd.nonces, generation := s1.nd.generation,
                  router_told := s1.nd.router_told, router_next := s1.nd.router_next,
                  dests := s1.nd.dests, enabled := .No, enabled_at := s1.nd.enabled_at,
                  rs_delay := s1.nd.rs_delay, last_rs := s1.nd.last_rs, ns_unheld := s1.nd.ns_unheld,
                  dest_next := s1.nd.dest_next },
                owed := s1.owed, owed_start := s1.owed_start, owed_len := s1.owed_len,
                owed_up := s1.owed_up, owed_up_start := s1.owed_up_start, owed_up_len := s1.owed_up_len,
                upward_notices := s1.upward_notices,
                now := s1.now, due := s1.due, arp_due := s1.arp_due, deferred := s1.deferred, last_deferral := s1.last_deferral, prior_deferral := s1.prior_deferral } : ArrayLink) = s1 := by
              cases s1 with | mk m _ _ _ _ _ _ _ _ _ _ _ _ _ _ nd0 _ _ _ _ _ _ _ _ _ _ _ _ _ =>
                cases nd0; simp only at hm1 hen1; subst hm1 hen1; rfl
            simp only [hm1, hen1, Std.bind_ok, uncurry_apply_pair, Bool.false_and, Bool.false_eq_true, ↓reduceIte, hs1_re]
            have hnew_own : discovery.Link.new_own Mem s1 s.now addr anyc =
                ok ({ nd.NO_OWN with address := addr, anycast := anyc, state := .Assigned }, s1) := by
              unfold discovery.Link.new_own
              obtain ⟨b_nd, hb_nd⟩ : ∃ b, nd.needs_dad s1.nd.dad_transmits anyc = ok b := by
                unfold nd.needs_dad; exact ⟨_, rfl⟩
              have hs1_m : { s1 with medium := .Ip } = s1 := by cases s1; simp only at hm1; subst hm1; rfl
              simp [hm1, hb_nd, hs1_m]
            rw [hnew_own, Std.bind_ok]
            simp only [uncurry_apply_pair, Std.bind_ok]
            let newOwn : nd.Own := { nd.NO_OWN with address := addr, anycast := anyc, state := .Assigned }
            obtain ⟨⟨_, ho_back⟩, ho_mut, -, ho_back_val⟩ := LinkStationSend.ok_of_spec
              (Slice.index_mut_usize_spec s1.nd.own.to_slice s1.nd.own_len
                (by simp [Slice.length, Array.val_to_slice, hs1own4]; exact hs1_lt4))
            obtain ⟨l1, hl1, hl1v⟩ := LinkStationSend.ok_of_spec
              (Usize.add_spec (x := s1.nd.own_len) (y := 1#usize) (bare_usize_add1_bound (by omega)))
            have hl1e : l1.val = s1.nd.own_len.val + 1 := by simpa using hl1v
            let sl1 : Slice nd.Own := ho_back newOwn
            let arr1 : Std.Array nd.Own 4#usize := arrayMutBack s1.nd.own sl1
            have harr1_val : arr1.val = s1.nd.own.val.set s1.nd.own_len.val newOwn := by
              have hb : sl1.val = s1.nd.own.val.set s1.nd.own_len.val newOwn := by
                rw [show sl1 = s1.nd.own.to_slice.set s1.nd.own_len newOwn from congrFun ho_back_val newOwn,
                  slice_set_val, Array.val_to_slice]
              exact (arrayMutBack_val s1.nd.own sl1 (by rw [hb, List.length_set, hs1own4]; rfl)).trans hb
            have htake1 : arr1.val.take l1.val = s1.nd.own.val.take s1.nd.own_len.val ++ [newOwn] := by
              rw [hl1e, harr1_val]
              apply List.ext_getElem
              · simp [List.length_take, hs1own4]; omega
              · intro j hj1 hj2
                have hj_le : j ≤ s1.nd.own_len.val := by simp [List.length_take, hs1own4] at hj1; omega
                by_cases hjeq : j = s1.nd.own_len.val
                · subst hjeq; simp [List.getElem_take, List.getElem_set_self, List.getElem_append_right, List.length_take, hs1own4, Nat.min_eq_left (Nat.le_of_lt hs1_lt4)]
                · have hjlt : j < s1.nd.own_len.val := by omega
                  simp [List.getElem_take, List.getElem_set_ne (Ne.symm hjeq), List.getElem_append_left, List.length_take, hs1own4, Nat.min_eq_left (Nat.le_of_lt hs1_lt4), hjlt]
            let s2 : ArrayLink := { s1 with nd := { s1.nd with own := arr1, own_len := l1, generation := core.num.U64.wrapping_add s1.nd.generation 1#u64 } }
            obtain ⟨_, s3, owe_up_any_post⟩ :=
              LinkLayerNdCore.owe_up_any_spec s2 (.Address (.Assigned addr)) inv1.owed_up_start_lt
                (Nat.le_trans inv1.owed_up_len_le (Nat.le_trans inv1.upward_notices_le (by decide)))
                (Nat.le_trans inv1.upward_notices_le (by decide))
            have howe := owe_up_any_post.run
            have hs3_st := owe_up_any_post.start_eq
            have hs3_eq := owe_up_any_post.frame
            have hs3_ring := owe_up_any_post.ring
            have hs3_le : s3.owed_up_len.val ≤ s3.upward_notices.val := by
              have s2Up : s2.upward_notices = s.upward_notices := by dsimp only [s2]; rw [hs1_eq]
              have inputBound : s2.owed_up_len.val ≤ s.upward_notices.val := by rw [← s2Up]; exact inv1.owed_up_len_le
              have upEq : s3.upward_notices = s.upward_notices := by rw [hs3_eq, s2Up]
              have length := congrArg List.length hs3_ring
              rw [s2Up] at length; rw [upEq]
              by_cases room : s2.owed_up_len.val < s.upward_notices.val
              · simp [ringElems, _root_.Link.Calls.pushOwedUp, Nat.not_le.mpr room] at length; omega
              · simp [ringElems, _root_.Link.Calls.pushOwedUp, Nat.le_of_not_gt room] at length; omega
            have hvalid : _root_.Link.Nd.isUnspecified (ip6Of addr) = false ∧
                _root_.Link.Nd.isLoopback (ip6Of addr) = false ∧
                _root_.Link.Nd.isMulticast (ip6Of addr) = false :=
              ⟨by cases h : _root_.Link.Nd.isUnspecified (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isUnspecified_ip6Of_iff addr).mp h) hnz,
               by cases h : _root_.Link.Nd.isLoopback (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isLoopback_ip6Of_iff addr).mp h) hne1,
               by cases h : _root_.Link.Nd.isMulticast (ip6Of addr); rfl; exact absurd ((LinkLayerNdCore.isMulticast_ip6Of_iff addr).mp h) hnm⟩
            let own' : List _root_.Link.Nd.Host.OwnAddress :=
              q.nd.own.filter (fun o => o.address != ip6Of addr) ++ [⟨ip6Of addr, anyc, .assigned false, none, none⟩]
            let rep : _root_.StackBoundary.AddressReport := .assigned (bytes16 addr)
            let q' : _root_.Link.Calls.State :=
              { q with nd := { q.nd with
                  own := own'
                  owedUp := _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report rep]
                  started := fun x => if x.toList = bytes16 addr then s.now.val else q.nd.started x
                  dadTimes := fun x => if x.toList = bytes16 addr then [] else q.nd.dadTimes x
                  dadRefused := fun x => if x.toList = bytes16 addr then none else q.nd.dadRefused x
                  dadNonce := fun x => if x.toList = bytes16 addr then none else q.nd.dadNonce x } }
            have hallow : _root_.Link.Nd.Host.AddressRequestAllowed c.transmits s.now.val q.nd.own
                (readAddressRequest (.Install addr anyc none none)) own' [rep] := by
              left; refine ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, hvalid.1, hvalid.2.1, hvalid.2.2, ?_⟩
              simp [inv.transmits_zero, _root_.Link.Nd.Host.NeedsDad, _root_.Link.Nd.Host.without,
                _root_.Link.Nd.expiration, _root_.Link.Nd.Host.lifetimeOf, own', rep]
            have hcap_ok : c.maxAddrs6.any (· ≤ q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length) = false ∨
                (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true ∨
                (q.dups.any fun d => d.1.toList == bytes16 addr) = true := by
              by_cases hin : (q.nd.own.any fun o => o.address.toList == bytes16 addr) = true
              · exact Or.inr (Or.inl hin)
              · left; simp only [inv.maxAddrs6_eq, inv.dups_nil, List.map_nil, List.eraseDups_nil, List.length_nil, Nat.add_zero, Option.any_some, decide_eq_false_iff_not]
                have hflt_eq : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != addr) = s.nd.own.val.take s.nd.own_len.val := by
                  rw [List.filter_eq_self]; intro x hx; simp [bne_iff_ne]; intro heq
                  have heq' : x.address = addr := UScalar.eq_of_val_eq heq
                  apply hin; rw [inv.own_eq, List.any_map, List.any_eq_true]; exact ⟨x, hx, by simp [heq', LinkLayerState.ip6Of_toList]⟩
                have hlen_eq : s1.nd.own_len.val = s.nd.own_len.val := by
                  have := congrArg List.length hs1_take
                  rw [hflt_eq, List.length_take, List.length_take, hs1own4, hsown4] at this
                  have := inv1.own_len_le; have := inv.own_len_le; omega
                rw [inv.own_eq, List.length_map, List.length_take, hsown4]; omega
            have hst : _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest (.Install addr anyc none none)) own' [rep]) q' := by
              refine ⟨by rw [inv.clock_eq], false, hmiss, Or.inr ⟨hallow, ⟨hqdis, ⟨ip6Of addr, LinkLayerState.ip6Of_toList addr, hvalid⟩, Or.inr ⟨rfl, rfl⟩, hcap_ok⟩, none, (fun _ h => by cases h), (fun _ => rfl), ?_⟩⟩
              simp [q', hqat, readAddressRequest, inv.dups_nil, inv.nd_owedNa_nil, inv.nd_enabled_none, inv.bareIp_true,
                inv.nd_not_missed, _root_.Link.Calls.filterAssignedNa, _root_.Link.Calls.pushOwedUp]
            have inv3 : BareIpInv c s3 q' := by
              rw [hs3_eq]
              exact
                (LinkBareIpFrame.inv_frame inv1 [.owedUp, .owedUpLen, .ndOwn, .ndOwnLen, .ndGeneration] [.ndOwn, .ndStarted, .ndDadTimes, .ndOwedUp, .ndDadRefused, .ndDadNonce]
                  (by frame_same [hs1_take, hs1own4, hs3_ring])
                  (by frame_same)
                  (by
                    bare_frame_rest
                    case ownLenLe => change l1.val ≤ 4; omega
                    case ownNodup =>
                      change ((arr1.val.take l1.val).map (·.address)).Nodup
                      rw [htake1, List.map_append, List.map_singleton, List.nodup_append]
                      refine ⟨inv1.own_nodup, List.nodup_singleton _, fun x hx y hy => ?_⟩
                      simp at hy; subst hy; rw [hs1_take, List.mem_map] at hx
                      obtain ⟨o, ho, rfl⟩ := hx
                      have hne := (List.mem_filter.mp ho).2
                      intro heq; rw [heq] at hne; simp at hne
                    case ownAssigned =>
                      intro i hi o ho
                      have hmem : o ∈ arr1.val.take l1.val := List.mem_of_getElem? (by rw [List.getElem?_take_of_lt hi]; exact ho)
                      rw [htake1, List.mem_append, List.mem_singleton] at hmem
                      rcases hmem with h1 | rfl
                      · obtain ⟨j, hj, hget⟩ := List.getElem_of_mem h1
                        have hj_lt : j < s1.nd.own_len.val := by rw [List.length_take, hs1own4] at hj; omega
                        exact inv1.own_assigned j hj_lt o (by have h := List.getElem?_eq_getElem hj; rwa [List.getElem?_take_of_lt hj_lt, hget] at h)
                      · exact { nonzero := hnz, not_loopback := hne1, not_multicast := hnm, assigned := rfl,
                                 deadline_max := by simp [newOwn, nd.NO_OWN] }
                    case ownEq =>
                      change own' = (arr1.val.take l1.val).map _
                      rw [htake1, List.map_append, List.map_singleton, ← inv1.own_eq]
                    case owedUpLenLe => rw [← hs3_eq]; exact hs3_le
                    case owedUpEq =>
                      change _root_.Link.Calls.pushOwedUp c.maxOwedUp q.nd.owedUp [.report rep] =
                        (ringElems s3.owed_up.val s2.owed_up_start.val s3.owed_up_len.val 32).map readOwedUp
                      rw [← hs3_st, hs3_ring, inv.maxOwedUp_eq]; dsimp only [s2]; rw [hs1_eq]
                      rw [← inv.owed_up_eq]; rfl))
            have hs3_nb : s3.neighbours_used = s.neighbours_used := by
              rw [hs3_eq]; dsimp only [s2]; rw [hs1_eq]
            have hs3_now : s3.now = s.now := by
              rw [hs3_eq]; dsimp only [s2]; rw [hs1_eq]
            refine ⟨s3, own', [rep], q', ?_, hst, inv3, hs3_nb, hs3_now⟩
            rw [array_as_mut_eq, Std.bind_ok]; simp only [uncurry_apply_pair]
            rw [ho_mut, Std.bind_ok]; simp only [uncurry_apply_pair]
            rw [hl1, Std.bind_ok, lift, Std.bind_ok]
            simp only [↓reduceIte]
            change (do let (_, self5) ← Link.owe_up Mem s2 (.Address (.Assigned addr)); ok self5) = ok s3
            rw [howe, Std.bind_ok]; simp only [uncurry_apply_pair]

/-- Unconditional `BareIpInv`-level specification of `discovery.Link.request` for
arbitrary `now : U64`, using `request6_bareIp_ignores_now` to rewrite `now` to
`s.now` with zero clock alignment hypothesis. -/
theorem bareIp_request_spec_unused {c : _root_.Link.Calls.Config}
    {s : StackDriven.LinkState} {q : _root_.Link.Calls.State}
    (inv : BareIpInv c s q) (now : U64)
    (rq : fictionet_interface_packets.AddressRequest) :
    ∃ s' own' reps q',
      discovery.Link.request StackEffect.Tx.linkMem s now rq = ok s' ∧
      _root_.Link.Calls.Step c q (.request s.now.val (readAddressRequest rq) own' reps) q' ∧
      BareIpInv c s' q' ∧
      s'.neighbours_used = s.neighbours_used ∧
      s'.now = s.now := by
  have hIgn : discovery.Link.request StackEffect.Tx.linkMem s now rq =
      discovery.Link.request StackEffect.Tx.linkMem s s.now rq :=
    request6_bareIp_ignores_now s now s.now rq inv.medium inv.owed_start_lt
      (by rw [inv.owed_len_zero]; decide)
  rw [hIgn]
  exact bareIp_request_at_self_spec inv rq

#print axioms bareIp_step_withBroadcasts_iff
#print axioms bareIp_done_withBroadcasts_iff
#print axioms bareIpInv_withBroadcasts
#print axioms bareIpInv_of_withBroadcasts
#print axioms bareIpInv_filterBroadcastArp
#print axioms bareIp_address4_spec_unused
#print axioms bareIp_set_ipv4_broadcasts_spec
#print axioms bareIp_request_at_self_spec
#print axioms bareIp_request_spec_unused

end StackGlue.Poll
