import LinkLayer.Effect.MergeSame
import LinkLayer.Effect.FreePlace
import LinkLayer.Effect.FailDueArp
import LinkLayer.Effect.Address4
import LinkLayer.Lemmas.Arp.AnycastOver
import LinkLayer.Lemmas.Arp.SweepOwed
import LinkLayer.Step.DisabledV6Eth.Tick
import LinkLayer.Effect.QueueUp
import LinkLayer.Effect.Lengths
import LinkLayer.Effect.PopOwed


/-! # Disabled Ethernet proof: Mtu -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState LinkLayerArp LinkLayerTop
open _root_.Link.Eth _root_.Link.Nd _root_.Link.Nd.Host

set_option autoImplicit false

namespace LinkLayerDisabledV6Eth

variable {lm : _root_.Link.Calls.LinkMemory}

/-! ## Section 4: Commutation between `s` and `shadowLink s` under `NdEmpty` -/

theorem wake_eq_shadow (s : lm.State) :
    lm.layer.wake s = lm.layer.wake (shadowLink s) := rfl

theorem nd_ready_idle_raw {s : lm.State} {now : U64}
    (hown0 : s.nd.own_len = 0#usize)
    (hce : ∀ nb ∈ s.nd.cache.val, nb.address = 0#u128)
    (hsol : s.nd.solicit_at = core.num.U64.MAX) :
    discovery.Link.ready_dad lm.mem s now = ok 0#usize ∧
    discovery.Link.ready_ns lm.mem s now = ok s.nd.cache.to_slice.len ∧
    discovery.Link.ready_rs lm.mem s now = ok false ∧
    discovery.Link.nd_ready_len lm.mem s now = ok 0#usize := by
  have hlen4 : s.nd.own_len.val ≤ 4 := by rw [hown0]; decide
  obtain ⟨dad, p_dad⟩ := LinkLayerNdWire.ready_dad_spec s now hlen4
  have hdad0 : dad = 0#usize := by
    have hle := p_dad.le; rw [hown0] at hle
    exact UScalar.eq_of_val_eq (by have h0 : (0#usize).val = 0 := rfl; omega)
  obtain ⟨ns, src, p_ns⟩ := LinkLayerNdWire.ready_ns_spec s now hlen4
  have hns8 : ns = s.nd.cache.to_slice.len := by
    apply UScalar.eq_of_val_eq
    by_contra hne8
    have hlt8 : ns.val < s.nd.cache.val.length := by have hle := p_ns.idx_le; have h8 : (s.nd.cache.to_slice.len).val = s.nd.cache.val.length := cache_slice_len _; omega
    obtain ⟨-, n, hget, hpred⟩ := p_ns.found hlt8
    exact hpred.1 (hce n (List.mem_of_getElem? hget))
  obtain ⟨rs, hrs_run, hrs_iff⟩ := LinkLayerNdWire.ready_rs_spec s now
  have hrsf : rs = false := by
    cases rs with
    | false => rfl
    | true => exact absurd hsol (hrs_iff.mp rfl).1
  have hdad_run : discovery.Link.ready_dad lm.mem s now = ok 0#usize := by
    have h := p_dad.run; rw [hdad0] at h; exact h
  have hns_run : discovery.Link.ready_ns lm.mem s now = ok s.nd.cache.to_slice.len := by
    have h := p_ns.run; rw [hns8] at h; exact h
  have hrs_run' : discovery.Link.ready_rs lm.mem s now = ok false := by
    rw [hrsf] at hrs_run; exact hrs_run
  obtain ⟨len, dad', ns', _, rs', post⟩ := LinkLayerNdWire.nd_ready_len_spec s now hlen4
  have hd_eq : dad' = 0#usize := ok.injEq.mp (post.dad_run.symm.trans hdad_run)
  have hn_eq : ns' = s.nd.cache.to_slice.len := ok.injEq.mp (post.ns_run.symm.trans hns_run)
  have hr_eq : rs' = false := ok.injEq.mp (post.rs_run.symm.trans hrs_run')
  have hlen0 : len = 0#usize := UScalar.eq_of_val_eq <|
    post.len_idle (by rw [hd_eq, hown0]) (by rw [hn_eq, cache_slice_len]) hr_eq
  have hlen_run : discovery.Link.nd_ready_len lm.mem s now = ok 0#usize := by
    have h := post.len_run; rw [hlen0] at h; exact h
  exact ⟨hdad_run, hns_run, hrs_run', hlen_run⟩

theorem nd_ready_len_zero {s : lm.State} {now : U64} {q : _root_.Link.Calls.State}
    (hne : NdEmpty s q) :
    discovery.Link.nd_ready_len lm.mem s now = ok 0#usize :=
  (nd_ready_idle_raw hne.own_len_zero hne.cache_empty hne.solicit_at_max).2.2.2

theorem ready_dad_zero {s : lm.State} {now : U64} {q : _root_.Link.Calls.State}
    (hne : NdEmpty s q) :
    discovery.Link.ready_dad lm.mem s now = ok 0#usize :=
  (nd_ready_idle_raw hne.own_len_zero hne.cache_empty hne.solicit_at_max).1

theorem ring_at_mem {s : lm.State} {k idx : Usize} {item : Owed}
    (hklt : k.val < s.owed_len.val)
    (hidxv : idx.val = (s.owed_start.val + k.val) % 8)
    (hitem : Slice.index_usize s.owed.to_slice idx = ok item) :
    item ∈ ringElems s.owed.val s.owed_start.val s.owed_len.val 8 := by
  have hlt8 : (s.owed_start.val + k.val) % 8 < s.owed.val.length := by
    rw [owed_len_8]; exact Nat.mod_lt _ (by decide)
  have hget : (ringElems s.owed.val s.owed_start.val s.owed_len.val 8)[k.val]? = some item := by
    simp only [ringElems, List.getElem?_map, List.getElem?_range hklt, Option.map_some, List.getD_eq_getElem _ _ hlt8]
    simp only [Slice.index_usize, Slice.getElem?_Usize_eq, Array.val_to_slice, hidxv, List.getElem?_eq_getElem hlt8] at hitem
    rw [ok.injEq] at hitem; rw [hitem]
  exact List.mem_of_getElem? hget

theorem prune_owed_noop {s : lm.State} {now : U64}
    (hnot_due : ¬ (now >= s.due))
    (hst : s.owed_start.val < 8) (hlen : s.owed_len.val ≤ 8)
    (hno_nd : ∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) :
    discovery.Link.prune_owed lm.mem s now = ok s := by
  rw [LinkEffect.prune_owed_eq, ite_eq_right hnot_due, Std.bind_ok]
  obtain ⟨final, sweep⟩ := sweep_total (gone := LinkEffect.anycastOver lm.mem now) (LinkEffect.anycastOver_total lm.mem now) _ s
    0#usize hst hlen (le_refl _)
  have same : final = s := sweep_none sweep hst hlen fun item owed => by
    cases item with
    | Arp _ => rfl
    | Nd out => exact absurd owed (hno_nd out)
  rw [same] at sweep
  exact (LinkEffect.expire_anycast_owed_effect lm.mem _ _ _).mpr ⟨_, mem_owed_ref _, by rw [owed_slice_len]; exact sweep⟩

theorem up_capacity_withMtu (mtu : U32) (s : lm.State) :
    Link.up_capacity lm.mem (withMtu mtu s) = Link.up_capacity lm.mem s :=
  LinkEffect.up_capacity_same lm.mem rfl

theorem neighbours_len_withMtu (mtu : U32) (s : lm.State) :
    Link.neighbours_len lm.mem (withMtu mtu s) = Link.neighbours_len lm.mem s :=
  LinkEffect.neighbours_len_same lm.mem rfl

theorem wanted_withMtu (mtu : U32) (s : lm.State) (now : U64) :
    Link.wanted lm.mem (withMtu mtu s) now = Link.wanted lm.mem s now := rfl

theorem arp_group4_withMtu (mtu : U32) (s : lm.State) (a : U32) :
    Link.arp_group4 lm.mem (withMtu mtu s) a = Link.arp_group4 lm.mem s a := by
  obtain ⟨b1, h1, iff1⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec (mi := lm.mem) (withMtu mtu s) s.ipv4_broadcasts.to_slice rfl a)
  obtain ⟨b2, h2, iff2⟩ := LinkStationSend.ok_of_spec
    (LinkStationSend.arp_group4_spec (mi := lm.mem) s s.ipv4_broadcasts.to_slice rfl a)
  rw [h1, h2]; congr 1
  exact Bool.eq_iff_iff.mpr (iff1.trans iff2.symm)

theorem free_place_withMtu (mtu : U32) (s : lm.State) (now : U64) :
    Link.free_place lm.mem (withMtu mtu s) now = Link.free_place lm.mem s now :=
  LinkEffect.free_place_same lm.mem (show (withMtu mtu s).neighbours = s.neighbours from rfl) now

theorem place_for_withMtu (mtu : U32) (s : lm.State) (now : U64) (orig : Origin) :
    Link.place_for lm.mem (withMtu mtu s) now orig = Link.place_for lm.mem s now orig :=
  LinkEffect.place_for_same lm.mem (show (withMtu mtu s).neighbours = s.neighbours from rfl) now orig

theorem next_arp_withMtu (mtu : U32) (s : lm.State) :
    Link.next_arp lm.mem (withMtu mtu s) = Link.next_arp lm.mem s :=
  next_arp_same rfl rfl

theorem write_arp_withMtu (mtu : U32) (s : lm.State) (arp : ArpOut) (out : Slice U8) :
    Link.write_arp lm.mem (withMtu mtu s) arp out = Link.write_arp lm.mem s arp out := rfl

theorem failed4_withMtu (mtu : U32) (s : lm.State) (now : U64) (a : U32) :
    Link.failed4 lm.mem (withMtu mtu s) now a = Link.failed4 lm.mem s now a := rfl

theorem freed_at_withMtu (mtu : U32) (s : lm.State) :
    Link.freed_at lm.mem (withMtu mtu s) = Link.freed_at lm.mem s :=
  freed_at_same rfl

theorem ready_at_withMtu (mtu : U32) (s : lm.State) (p : Usize) :
    Link.ready_at lm.mem (withMtu mtu s) p = Link.ready_at lm.mem s p := rfl

theorem has_resolution_credit_withMtu (mtu : U32) (s : lm.State) (ipv6 : Bool) :
    Link.has_resolution_credit lm.mem (withMtu mtu s) ipv6 = Link.has_resolution_credit lm.mem s ipv6 := rfl

theorem ask_at_withMtu (mtu : U32) (s : lm.State) (at_ : U64) :
    ∀ s', Link.ask_at lm.mem s at_ = ok s' →
      Link.ask_at lm.mem (withMtu mtu s) at_ = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  unfold Link.ask_at at h ⊢
  obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
  by_cases hlt : at1 < s.arp_due
  · rw [ite_eq_left hlt] at h
    have hlt' : at1 < (withMtu mtu s).arp_due := hlt
    rw [ite_eq_left hlt']
    rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rw [ite_eq_right hlt] at h
    have hlt' : ¬ (at1 < (withMtu mtu s).arp_due) := hlt
    rw [ite_eq_right hlt']
    rw [ok.injEq] at h; subst h; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem queue_up_withMtu (mtu : U32) (s : lm.State) (item : OwedUp) (limit : Usize) :
    ∀ b s', Link.queue_up lm.mem s item limit = ok (b, s') →
      Link.queue_up lm.mem (withMtu mtu s) item limit = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro b s' h
  refine ⟨(LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mpr ?_, ?_⟩ <;> cases (LinkEffect.queue_up_effect lm.mem _ _ _ _ _).mp h with
  | full full => first | exact .full full | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  | queued room places next read write count =>
    first
    | exact .queued (s := withMtu mtu s) room places next read write count
    | exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem pop_owed_withMtu (mtu : U32) (s : lm.State) (off : Usize) :
    ∀ item s', Link.pop_owed lm.mem s off = ok (item, s') →
      Link.pop_owed lm.mem (withMtu mtu s) off = ok (item, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro item s' h
  have keep := LinkEffect.pop_owed_keeps_parts lm.mem h
  refine ⟨(LinkEffect.pop_owed_effect lm.mem _ _ _ _).mpr ?_, keep.device_mtu, keep.nd, keep.due⟩
  cases (LinkEffect.pop_owed_effect lm.mem _ _ _ _).mp h with
  | first front read at_ found next count =>
    exact .first (s := withMtu mtu s) front read at_ found next count
  | later behind read at_ found write shift count =>
    exact .later (s := withMtu mtu s) behind read at_ found write shift count

theorem fail_due_arp_withMtu (mtu : U32) {now : U64} {s s' : lm.State} (run : Link.fail_due_arp lm.mem s now = ok s') :
    Link.fail_due_arp lm.mem (withMtu mtu s) now = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  rw [LinkEffect.fail_due_arp_eq] at run ⊢
  have frame := LinkEffect.fail_due_arp_from_frame lm.mem run
  refine ⟨?_, by rw [frame], by rw [frame], by rw [frame], by rw [frame], by rw [frame], by rw [frame]⟩
  rw [LinkEffect.fail_due_arp_from_reads lm.mem (a := s) (b := withMtu mtu s) rfl rfl rfl rfl rfl, run, bind_tc_ok]
  conv_rhs => rw [frame]
  rfl

theorem request_header_withMtu (mtu : U32) (s : lm.State) :
    ∀ o s', Link.request_header lm.mem s = ok (o, s') →
      Link.request_header lm.mem (withMtu mtu s) = ok (o, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro o s' h
  cases (LinkEffect.request_header_effect lm.mem s o s').mp h with
  | early hlt =>
    exact ⟨(LinkEffect.request_header_effect lm.mem (withMtu mtu s) none (withMtu mtu s)).mpr (.early hlt),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | @scanned s_mid _ _ hge hfail hscan =>
    obtain ⟨hfail', hd1, hnd1, hdue1, ho1, hos1, hol1⟩ :=
      fail_due_arp_withMtu mtu hfail
    cases hscan with
    | ready hw hl hne =>
      exact ⟨(LinkEffect.request_header_effect lm.mem (withMtu mtu s) _ (withMtu mtu _)).mpr
          (.scanned hge hfail' (.ready hw hl hne)),
        hd1, hnd1, hdue1, ho1, hos1, hol1⟩
    | idle hw hl heq hna hfp =>
      exact ⟨(LinkEffect.request_header_effect lm.mem (withMtu mtu s) none (withMtu mtu _)).mpr
          (.scanned hge hfail' (.idle hw hl heq (by rw [next_arp_withMtu]; exact hna) (by rw [free_place_withMtu]; exact hfp))),
        hd1, hnd1, hdue1, ho1, hos1, hol1⟩

theorem write_request_withMtu (mtu : U32) (s : lm.State) (out : Slice U8) :
    ∀ s' out', Link.write_request lm.mem s out = ok (s', out') →
      Link.write_request lm.mem (withMtu mtu s) out = ok (withMtu mtu s', out') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' out' h
  unfold Link.write_request at h ⊢
  rw [wanted_withMtu, neighbours_len_withMtu]
  dsimp only [withMtu]
  obtain ⟨idx, hidx, h⟩ := bind_ok_elim h; rw [hidx, Std.bind_ok]
  obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
  split_ifs at h ⊢
  · rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [link_places, Std.bind_ok, uncurry_apply_pair] at h ⊢
    obtain ⟨n, hn, h⟩ := bind_ok_elim h; rw [hn, Std.bind_ok]
    obtain ⟨⟨n1, bk⟩, hmut, h⟩ := bind_ok_elim h; rw [hmut, Std.bind_ok]
    simp only [uncurry_apply_pair] at h ⊢
    obtain ⟨sent1, hsent1, h⟩ := bind_ok_elim h; rw [hsent1, Std.bind_ok]
    obtain ⟨sender, hsender, h⟩ := bind_ok_elim h; rw [hsender, Std.bind_ok]
    let t := s.neighbours.back (bk { n1 with kept := .Unresolved, sent := sent1, asked := When.At s.now })
    let req : ArpOut := { operation := 1#u16, target_link := Array.repeat 6#usize 0#u8, target := n.address, sender := sender }
    obtain ⟨out1, hout1, h⟩ := bind_ok_elim h
    have hout1' : Link.write_arp lm.mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, neighbours := t } req out = ok out1 := by
      exact (write_arp_withMtu mtu { s with neighbours := t } req out).trans hout1
    rw [hout1', Std.bind_ok]
    obtain ⟨s1, rearmed, h⟩ := bind_ok_elim h
    have rearmed' : Link.rearm_arp lm.mem { s with device_mtu := mtu, nd := { s.nd with link_mtu := mtu }, neighbours := t } =
        ok { withMtu mtu { s with neighbours := t } with arp_due := s1.arp_due } :=
      LinkLayerArp.rearm_arp_same (s := { s with neighbours := t }) rfl rfl rfl rearmed
    rw [rearmed', Std.bind_ok]
    obtain ⟨due1, rfl⟩ := LinkLayerArp.rearm_arp_frame lm.mem rearmed
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem forget_neighbour_hint_withMtu (mtu : U32) (s : lm.State) (slot : Usize) :
    ∀ s', Link.forget_neighbour_hint lm.mem s slot = ok s' →
      Link.forget_neighbour_hint lm.mem (withMtu mtu s) slot = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro s' h
  unfold Link.forget_neighbour_hint at h ⊢
  by_cases hslot : s.neighbour_hint.at = slot
  · have hslot' : (withMtu mtu s).neighbour_hint.at = slot := hslot
    rw [ite_eq_left hslot] at h
    rw [ite_eq_left hslot']
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · have hslot' : ¬ (withMtu mtu s).neighbour_hint.at = slot := hslot
    rw [ite_eq_right hslot] at h
    rw [ite_eq_right hslot']
    rw [ok.injEq] at h; subst h
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem merge_withMtu (mtu : U32) (s : lm.State) (addr : U32) (link : Std.Array U8 6#usize)
    (now : U64) (ins : Insert) (ann : Announced) :
    ∀ b s', Link.merge lm.mem s addr link now ins ann = ok (b, s') →
      Link.merge lm.mem (withMtu mtu s) addr link now ins ann = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro b s' h
  have frame := ((LinkEffect.merge_effect lm.mem s addr link now ins ann b s').mp h).frame
  have ran := LinkEffect.merge_same (s := s) (t := withMtu mtu s) rfl rfl rfl rfl rfl rfl rfl (arp_group4_withMtu mtu s addr) h
  exact ⟨ran.trans (congrArg (fun l => ok (b, withMtu mtu l)) frame).symm,
    congrArg (·.device_mtu) frame, congrArg (·.nd) frame, congrArg (·.due) frame, congrArg (·.now) frame,
    congrArg (·.owed) frame, congrArg (·.owed_start) frame, congrArg (·.owed_len) frame,
    congrArg (·.owed_up) frame, congrArg (·.owed_up_start) frame, congrArg (·.owed_up_len) frame⟩

theorem owe_withMtu (mtu : U32) (s : lm.State) (item : Owed) :
    ∀ b s', Link.owe lm.mem s item = ok (b, s') →
      Link.owe lm.mem (withMtu mtu s) item = ok (b, withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len := by
  intro b s' h
  unfold Link.owe at h ⊢
  dsimp only [withMtu]
  simp only [link_places, Std.bind_ok, uncurry_apply_pair] at h ⊢
  by_cases hlt : s.owed_len < s.owed.to_slice.len
  · simp only [hlt, ↓reduceIte] at h ⊢
    obtain ⟨at0, hat0, h⟩ := bind_ok_elim h; rw [hat0, Std.bind_ok]
    obtain ⟨at1, hat1, h⟩ := bind_ok_elim h; rw [hat1, Std.bind_ok]
    obtain ⟨sl, hsl, h⟩ := bind_ok_elim h; rw [hsl, Std.bind_ok]
    obtain ⟨nlen, hnlen, h⟩ := bind_ok_elim h; rw [hnlen, Std.bind_ok]
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · simp only [hlt, ↓reduceIte] at h ⊢
    rw [ok.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem arp_withMtu (mtu : U32) (s : lm.State) (now : U64) (p : Slice U8) :
    ∀ s', Link.arp lm.mem s now p = ok s' →
      Link.arp lm.mem (withMtu mtu s) now p = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧ s'.now = s.now ∧
      s'.owed_up = s.owed_up ∧ s'.owed_up_start = s.owed_up_start ∧ s'.owed_up_len = s.owed_up_len ∧
      ((∀ out, Owed.Nd out ∉ ringElems s.owed.val s.owed_start.val s.owed_len.val 8) →
        s.owed_start.val < 8 → s.owed_len.val ≤ 8 →
        ∀ out, Owed.Nd out ∉ ringElems s'.owed.val s'.owed_start.val s'.owed_len.val 8) := by
  intro s' h
  cases (LinkEffect.arp_effect lm.mem s now p s').mp h with
  | undecoded hdec =>
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr (.undecoded hdec),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | refused hdec hhw hpr href =>
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr (.refused hdec hhw hpr href),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | unaddressed hdec hhw hpr hacc h0 =>
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr (.unaddressed hdec hhw hpr hacc h0),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | badSender hdr hbad =>
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr (.badSender { hdr with } hbad),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | groupSender hdr hok hspa htpa hg =>
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr
        (.groupSender { hdr with } hok hspa htpa (by rw [arp_group4_withMtu]; exact hg)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | groupTarget hdr hok hspa htpa hgs hgt =>
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr
        (.groupTarget { hdr with } hok hspa htpa
          (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)),
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun hno _ _ => hno⟩
  | elsewhere hdr hok hspa htpa hgs hgt hlearn hours =>
    obtain ⟨hl', hd1, hnd1, hdue1, hnow1, ho1, hos1, hol1, hou1, hous1, houl1⟩ :=
      merge_withMtu mtu s _ _ now .No _ _ _ hlearn
    exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p _).mpr
        (.elsewhere { hdr with } hok hspa htpa
          (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt) hl' hours),
      hd1, hnd1, hdue1, hnow1, hou1, hous1, houl1, fun hno _ _ => by rw [ho1, hos1, hol1]; exact hno⟩
  | @toUs d hardware protocol senderLink sender target merged s1 s2 s3_out hdr hok hspa htpa hgs hgt hlearn hours hadd hans =>
    obtain ⟨hl', hd1, hnd1, hdue1, hnow1, ho1, hos1, hol1, hou1, hous1, houl1⟩ :=
      merge_withMtu mtu s sender senderLink now .No (LinkEffect.arpAnnounced sender target) merged s1 hlearn
    have hadd' : LinkEffect.ArpAdd lm.mem (withMtu mtu s1) now sender senderLink
          (LinkEffect.arpAnnounced sender target) merged (withMtu mtu s2) ∧
        s2.device_mtu = s1.device_mtu ∧ s2.nd = s1.nd ∧ s2.due = s1.due ∧ s2.now = s1.now ∧
        s2.owed = s1.owed ∧ s2.owed_start = s1.owed_start ∧ s2.owed_len = s1.owed_len ∧
        s2.owed_up = s1.owed_up ∧ s2.owed_up_start = s1.owed_up_start ∧ s2.owed_up_len = s1.owed_up_len := by
      cases hadd with
      | merged => exact ⟨.merged, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      | added hlearn2 =>
        obtain ⟨hl2', hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩ :=
          merge_withMtu mtu s1 sender senderLink now .Peer (LinkEffect.arpAnnounced sender target) _ s2 hlearn2
        exact ⟨.added hl2', hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩
    obtain ⟨hadd_r, hd2, hnd2, hdue2, hnow2, ho2, hos2, hol2, hou2, hous2, houl2⟩ := hadd'
    cases hans with
    | request hop howe =>
      obtain ⟨howe', hd3, hnd3, hdue3, hnow3, hou3, hous3, houl3⟩ := owe_withMtu mtu s2 _ _ _ howe
      refine ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p (withMtu mtu _)).mpr
          (.toUs { hdr with } hok hspa htpa
            (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)
            hl' hours hadd_r (.request hop howe')),
        hd3.trans (hd2.trans hd1), hnd3.trans (hnd2.trans hnd1),
        hdue3.trans (hdue2.trans hdue1), hnow3.trans (hnow2.trans hnow1),
        hou3.trans (hou2.trans hou1), hous3.trans (hous2.trans hous1), houl3.trans (houl2.trans houl1), ?_⟩
      intro hno hst hlen out hout
      have hst2 : s2.owed_start.val < 8 := by rw [hos2, hos1]; exact hst
      have hlen2 : s2.owed_len.val ≤ 8 := by rw [hol2, hol1]; exact hlen
      by_cases hfull : s2.owed_len.val < 8
      · obtain ⟨s_out, post⟩ := owe_spec s2 (LinkEffect.arpReply senderLink sender target) hst2 hfull
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (ok.injEq.mp (post.run.symm.trans howe))
        rw [post.ring, List.mem_append, List.mem_singleton] at hout
        rcases hout with h1 | h2
        · rw [ho2, hos2, hol2, ho1, hos1, hol1] at h1
          exact hno out h1
        · cases h2
      · unfold Link.owe at howe
        simp only [link_places, Std.bind_ok, uncurry_apply_pair] at howe
        have hplen : s2.owed.to_slice.len.val = 8 := by simp [Slice.len, Array.val_to_slice, s2.owed.property]
        have hnotlt : ¬ (s2.owed_len < s2.owed.to_slice.len) := fun hc => by
          have : s2.owed_len.val < s2.owed.to_slice.len.val := hc; omega
        rw [ite_eq_right hnotlt, ok.injEq, Prod.mk.injEq] at howe
        rcases howe with ⟨-, rfl⟩
        have hmb : (arrayMutBack s2.owed s2.owed.to_slice).val = s2.owed.val :=
          (arrayMutBack_val s2.owed s2.owed.to_slice (by simp [Array.val_to_slice, s2.owed.property])).trans
            (Array.val_to_slice s2.owed)
        dsimp only at hout
        rw [hmb, ho2, hos2, hol2, ho1, hos1, hol1] at hout
        exact hno out hout
    | other hop hne =>
      exact ⟨(LinkEffect.arp_effect lm.mem (withMtu mtu s) now p (withMtu mtu _)).mpr
          (.toUs { hdr with } hok hspa htpa
            (by rw [arp_group4_withMtu]; exact hgs) (by rw [arp_group4_withMtu]; exact hgt)
            hl' hours hadd_r (.other hop hne)),
        hd2.trans hd1, hnd2.trans hnd1, hdue2.trans hdue1, hnow2.trans hnow1,
        hou2.trans hou1, hous2.trans hous1, houl2.trans houl1,
        fun hno _ _ => by rw [ho2, hos2, hol2, ho1, hos1, hol1]; exact hno⟩

private theorem resolve4Credit_withMtu (mtu : U32) {s : lm.State} {pend : Bool}
    (h : LinkEffect.Resolve4Credit lm.mem s pend) :
    LinkEffect.Resolve4Credit lm.mem (withMtu mtu s) pend := by
  cases h with
  | pending => exact .pending
  | credit hc => exact .credit hc

private theorem resolve4Refused_withMtu (mtu : U32) {s : lm.State} {now : U64} {addr : U32}
    (h : LinkEffect.Resolve4Refused lm.mem s now addr) : LinkEffect.Resolve4Refused lm.mem (withMtu mtu s) now addr := by
  cases h with
  | cooling failed => exact .cooling failed
  | owed cooled owes => exact .owed cooled owes

private theorem resolve4Open_withMtu (mtu : U32) {s : lm.State} {now : U64} {addr : U32}
    (h : LinkEffect.Resolve4Open lm.mem s now addr) : LinkEffect.Resolve4Open lm.mem (withMtu mtu s) now addr :=
  ⟨h.cooled, h.told⟩

private theorem resolve4Due_withMtu (mtu : U32) {s s1 : lm.State} {now : U64}
    (h : LinkEffect.Resolve4Due lm.mem s now s1) :
    LinkEffect.Resolve4Due lm.mem (withMtu mtu s) now (withMtu mtu s1) ∧
      s1.device_mtu = s.device_mtu ∧ s1.nd = s.nd ∧ s1.due = s.due ∧
      s1.owed = s.owed ∧ s1.owed_start = s.owed_start ∧ s1.owed_len = s.owed_len := by
  cases h with
  | skip early => exact ⟨.skip early, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | fail hge ran =>
    obtain ⟨ran', hd, hnd, hdue, ho, hos, hol⟩ := fail_due_arp_withMtu mtu ran
    exact ⟨.fail hge ran', hd, hnd, hdue, ho, hos, hol⟩

theorem resolve4_withMtu (mtu : U32) (s : lm.State) (now : U64) (addr : U32) :
    ∀ s', Link.resolve4 lm.mem s now addr = ok s' →
      Link.resolve4 lm.mem (withMtu mtu s) now addr = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due ∧
      s'.owed = s.owed ∧ s'.owed_start = s.owed_start ∧ s'.owed_len = s.owed_len := by
  intro s' h
  cases (LinkEffect.resolve4_effect lm.mem s now addr s').mp h with
  | group hg =>
    exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr _).mpr
        (.group (by rw [arp_group4_withMtu]; exact hg)),
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  | failed hg hf hdue =>
    obtain ⟨hdue', hd0, hnd0, hdue0, ho0, hos0, hol0⟩ := resolve4Due_withMtu mtu hdue
    exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr _).mpr
        (.failed (by rw [arp_group4_withMtu]; exact hg) (resolve4Refused_withMtu mtu hf) hdue'),
      hd0, hnd0, hdue0, ho0, hos0, hol0⟩
  | unaddressed hg hf h0 hdue =>
    obtain ⟨hdue', hd0, hnd0, hdue0, ho0, hos0, hol0⟩ := resolve4Due_withMtu mtu hdue
    exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr _).mpr
        (.unaddressed (by rw [arp_group4_withMtu]; exact hg) (resolve4Open_withMtu mtu hf) h0 hdue'),
      hd0, hnd0, hdue0, ho0, hos0, hol0⟩
  | held hg hf hpos hlen hpl hne hheld hdue =>
    obtain ⟨hdue', hd0, hnd0, hdue0, ho0, hos0, hol0⟩ := resolve4Due_withMtu mtu hdue
    exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr _).mpr
        (.held (by rw [arp_group4_withMtu]; exact hg) (resolve4Open_withMtu mtu hf) hpos hlen hpl hne hheld hdue'),
      hd0, hnd0, hdue0, ho0, hos0, hol0⟩
  | full hg hf hpos hlen hpl heq hnone hfr hna hask hdue =>
    obtain ⟨hrd', hd0, hnd0, hdue0, ho0, hos0, hol0⟩ := resolve4Due_withMtu mtu hdue
    obtain ⟨hask', hd', hnd', hdue', ho', hos', hol'⟩ := ask_at_withMtu mtu _ _ _ hask
    exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr _).mpr
        (.full (by rw [arp_group4_withMtu]; exact hg) (resolve4Open_withMtu mtu hf) hpos hlen hpl heq
          (by rw [place_for_withMtu]; exact hnone)
          (by rw [freed_at_withMtu]; exact hfr)
          (by rw [next_arp_withMtu]; exact hna) hask' hrd'),
      hd'.trans hd0, hnd'.trans hnd0, hdue'.trans hdue0, ho'.trans ho0, hos'.trans hos0, hol'.trans hol0⟩
  | @taken s1 _ count at_ p hg hf hpos hlen hpl hspot htail hdue =>
    obtain ⟨hrd', hd0, hnd0, hdue0, ho0, hos0, hol0⟩ := resolve4Due_withMtu mtu hdue
    have hspot' : LinkEffect.Resolve4Spot lm.mem (withMtu mtu s1) now at_ count p := by
      cases hspot with
      | fresh hl hoff hroom => exact .fresh hl (by rw [place_for_withMtu]; exact hoff) hroom
      | own hhas hnh => exact .own hhas hnh
    cases htail with
    | write href hread hcred hnext hforg hmut hwr hready hask =>
      obtain ⟨hforg', hd1, hnd1, hdue1, -, ho1, hos1, hol1, -, -, -⟩ :=
        forget_neighbour_hint_withMtu mtu _ _ _ hforg
      obtain ⟨hask', hd2, hnd2, hdue2, ho2, hos2, hol2⟩ := ask_at_withMtu mtu _ _ _ hask
      exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr (withMtu mtu _)).mpr
          (.taken (by rw [arp_group4_withMtu]; exact hg) (resolve4Open_withMtu mtu hf) hpos hlen hpl hspot'
            (.write href hread (resolve4Credit_withMtu mtu hcred) hnext hforg' hmut hwr hready hask') hrd'),
        (hd2.trans hd1).trans hd0, (hnd2.trans hnd1).trans hnd0, (hdue2.trans hdue1).trans hdue0,
        (ho2.trans ho1).trans ho0, (hos2.trans hos1).trans hos0, (hol2.trans hol1).trans hol0⟩
    | noCredit href hread hset hnc =>
      exact ⟨(LinkEffect.resolve4_effect lm.mem (withMtu mtu s) now addr _).mpr
          (.taken (by rw [arp_group4_withMtu]; exact hg) (resolve4Open_withMtu mtu hf) hpos hlen hpl hspot'
            (.noCredit href hread hset hnc) hrd'),
        hd0, hnd0, hdue0, ho0, hos0, hol0⟩

theorem address4_withMtu (mtu : U32) (s : lm.State) (rq : fictionet_interface_packets.Address4Request) :
    ∀ s', Link.address4 lm.mem s rq = ok s' →
      Link.address4 lm.mem (withMtu mtu s) rq = ok (withMtu mtu s') ∧
      s'.device_mtu = s.device_mtu ∧ s'.nd = s.nd ∧ s'.due = s.due := by
  intro s' h
  obtain ⟨t', run, like⟩ := LinkEffect.address4_reads (s := s) (t := withMtu mtu s) rfl rfl rfl rfl rfl h
  have shape := LinkEffect.address4_frame lm.mem h
  have kept := LinkEffect.address4_keeps_parts lm.mem h
  have same : t' = withMtu mtu s' := by
    rw [LinkEffect.address4_frame lm.mem run, like.addresses, like.count, like.owed, like.owedStart, like.owedLen,
      like.due rfl rfl rfl]
    conv_rhs => rw [shape]
    rfl
  exact ⟨by rw [run, same], kept.device_mtu, kept.nd, kept.due⟩

end LinkLayerDisabledV6Eth
