import RouterProofs.Contained.Link.PlacesEthConflict

/-! # Bidirectional `nd.Nd.listens` and `ndwire.read = ok none` conflict bridges on `Places`

Proves `places_listens_iff_listens6` (`nd.Nd.listens` <-> `View.listens6`) and
`conflicts_false_of_read_none` (`ndwire.read = ok none` -> `View.conflicts = false`
for every tentative `nd.Own` row). -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

theorem all_nodes_bytes : (core.num.U128.to_be_bytes nd.ALL_NODES).val = allNodes6 := by
  rw [LinkLayerNdWire.to_be_bytes16_val]
  have hv : nd.ALL_NODES.val = 338963523518870617245727861364146307073 := by
    unfold nd.ALL_NODES fictionet_proto_link.ndp.ALL_NODES; rfl
  rw [hv]; decide

theorem all_nodes_group_reaches {R : Type} (p : Nat) (v : View R) {mac : Std.Array U8 6#usize}
    (hgrp : nd.group_link nd.ALL_NODES = ok mac) :
    BroadcastFreeReaches p v (core.num.U128.to_be_bytes nd.ALL_NODES).val mac.val := by
  unfold nd.group_link at hgrp; simp only [lift, Std.bind_ok] at hgrp
  obtain ⟨b12, hb12, hgrp⟩ := Library.bind_ok_inv hgrp
  obtain ⟨b13, hb13, hgrp⟩ := Library.bind_ok_inv hgrp
  obtain ⟨b14, hb14, hgrp⟩ := Library.bind_ok_inv hgrp
  obtain ⟨b15, hb15, hgrp⟩ := Library.bind_ok_inv hgrp
  obtain rfl := Library.ok_inj hgrp
  have hlen : (core.num.U128.to_be_bytes nd.ALL_NODES).val.length = 16 := (core.num.U128.to_be_bytes nd.ALL_NODES).property
  have hget : ∀ (k : Usize) (b : U8) (hk : k.val < 16),
      Array.index_usize (core.num.U128.to_be_bytes nd.ALL_NODES) k = ok b →
      b = (core.num.U128.to_be_bytes nd.ALL_NODES).val[k.val]'(by rw [hlen]; exact hk) := fun k b hk hi => by
    obtain ⟨b', hb', hb'v⟩ := LinkStationSend.ok_of_spec
      (Array.index_usize_spec (core.num.U128.to_be_bytes nd.ALL_NODES) k (by simp [Array.length]; exact hk))
    obtain rfl := Library.ok_inj (hi.symm.trans hb'); exact hb'v
  rw [hget 12#usize b12 (by decide) hb12, hget 13#usize b13 (by decide) hb13,
      hget 14#usize b14 (by decide) hb14, hget 15#usize b15 (by decide) hb15]
  refine Or.inr (Or.inl ⟨Or.inr ⟨hlen, ?_⟩, hlen, ?_⟩)
  · unfold byte; rw [all_nodes_bytes]; decide
  · apply List.ext_getElem
    · simp [hlen]
    · intro i hi1 _
      have hi6 : i < 6 := by simpa using hi1
      rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [List.getElem_drop]
      omega

theorem ndMessage_envelope_fields {f : Octets} {data : Slice U8} {env : ndwire.Envelope}
    {kind flags : Nat} {src dst target : Octets} {nonce : Option Octets} {hasSlla : Bool}
    (hcar : EthCarries f 0x86dd data.val)
    (henv : ndwire.envelope data = ok (some env))
    (hend : env.end.val ≤ data.val.length)
    (hndm : ndMessage f = some (kind, flags, src, dst, target, nonce, hasSlla)) :
    src = (core.num.U128.to_be_bytes env.source).val ∧
    dst = (core.num.U128.to_be_bytes env.destination).val ∧
    kind = byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 := by
  obtain ⟨hraw40, hver, hhop7, hend_eq, hchain, hsrc, hdst⟩ := envelope_to_ip6_wire henv
  unfold ndMessage at hndm
  have hcar' : _root_.Link.Eth.carried (spec f) = some (0x86dd, spec data.val) := hcar
  rw [hcar'] at hndm
  have hsz_eq : 40 + (((spec data.val).getD 4 0).toNat * 256 + ((spec data.val).getD 5 0).toNat) = env.end.val := by omega
  have hraw_len : env.end.val ≤ (spec data.val).length := by simp [spec]; exact hend
  have htake_rt : ((spec data.val).take env.end.val).map (fun b => Wire.byte b.toNat) = data.val.take env.end.val := by
    rw [show (spec data.val).take env.end.val = spec (data.val.take env.end.val) by simp [spec, List.map_take]]
    induction data.val.take env.end.val with
    | nil => rfl
    | cons x xs ihx =>
      simp only [spec, List.map_cons, List.cons.injEq]
      exact ⟨UScalar.eq_of_val_eq (by rw [Wire.byte_val]; exact Nat.mod_eq_of_lt x.hBounds), ihx⟩
  split at hndm
  · rename_i raw' heq
    have hraw' : raw' = spec data.val := (Prod.mk.inj (Option.some.inj heq)).2.symm
    subst hraw'
    split at hndm
    · dsimp only at hndm
      split at hndm
      · have hicmp_eq : (data.val.take env.end.val).drop env.start.val =
            (data.val.drop env.start.val).take (env.end.val - env.start.val) := List.drop_take
        simp only [hsz_eq, htake_rt, hchain, hicmp_eq, hsrc, hdst] at hndm
        split at hndm
        · cases hopts : ndOptions (byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0)
              (((data.val.drop env.start.val).take (env.end.val - env.start.val)).drop 24) with
          | none => rw [hopts] at hndm; cases hndm
          | some pr =>
            rw [hopts] at hndm
            have htup := Option.some.inj hndm
            exact ⟨(congrArg (fun x => x.2.2.1) htup).symm, (congrArg (fun x => x.2.2.2.1) htup).symm,
              (congrArg Prod.fst htup).symm⟩
        · cases hndm
      · cases hndm
    · cases hndm
  · cases hndm

theorem conflicts_false_of_envelope_guard {R : Type} {p : Nat} {v : View R}
    {f : Octets} {data : Slice U8} {env : ndwire.Envelope}
    (hcar : EthCarries f 0x86dd data.val)
    (henv : ndwire.envelope data = ok (some env))
    (hend : env.end.val ≤ data.val.length)
    (hbad : v.listens6 p (core.num.U128.to_be_bytes env.destination).val = false ∨
      env.source = 1#u128 ∨
      (core.num.U128.to_be_bytes env.source).val.getD 0 0#u8 = 255#u8 ∨
      (byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 ≠ 135 ∧
       byte ((data.val.drop env.start.val).take (env.end.val - env.start.val)) 0 ≠ 136)) :
    ∀ a, v.conflicts p f a = false := by
  intro a; unfold View.conflicts
  split; · rfl
  cases v.ports[p]? with
  | none => rfl
  | some opt =>
    cases opt with
    | none => rfl
    | some set =>
      dsimp only
      cases hmed : set.device.medium <;> cases hhw : set.hardware <;> try rfl
      dsimp only
      generalize (if (byte f 12 == 0x81 && byte f 13 == 0) = true then 18 else 14) = tagLen
      split; · rfl
      cases hndm : ndMessage f with
      | none => rfl
      | some tup =>
        rcases tup with ⟨kind, flags, src, dst, target, nonce, hasSlla⟩
        obtain ⟨rfl, rfl, rfl⟩ := ndMessage_envelope_fields hcar henv hend hndm
        rcases hbad with hnl | hs1 | hsmc | ⟨hne135, hne136⟩
        · simp [hnl]
        · rw [hs1, CodecMeaning.u128_to_be_bytes]; simp
        · have hb : byte (core.num.U128.to_be_bytes env.source).val 0 = 0xff := by
            unfold byte; rw [hsmc]; rfl
          simp [hb]
        · simp [hne135, hne136]

/-! ## 4. Exact bijection `nd.Nd.listens` <-> `View.listens6` -/

private theorem solicitedNode_eq_iff (a dst : U128) :
    _root_.Link.Nd.solicitedNode (LinkLayerState.ip6Of a) = LinkLayerState.ip6Of dst ↔
    (core.num.U128.to_be_bytes dst).val = solicitedNode (core.num.U128.to_be_bytes a).val := by
  have hbytes : ∀ x : U128, (LinkLayerState.ip6Of x).toList = (core.num.U128.to_be_bytes x).val.map _root_.Link.ofWire :=
    fun x => (LinkLayerNdWire.to_be_bytes16_eq x).symm
  have hsol_bytes : (_root_.Link.Nd.solicitedNode (LinkLayerState.ip6Of a)).toList =
      (solicitedNode (core.num.U128.to_be_bytes a).val).map _root_.Link.ofWire := by
    apply List.ext_getElem
    · simp [_root_.Link.Nd.solicitedNode, solicitedNode, (core.num.U128.to_be_bytes a).property]
    · intro i hi1 _
      have hi16 : i < 16 := by simpa using hi1
      simp only [_root_.Link.Nd.solicitedNode, Vector.getElem_toList, Vector.getElem_ofFn, List.getElem_map]
      by_cases h13 : i < 13
      · rw [ite_eq_left h13]
        have hprefix : ∀ j (hj : j < 13),
            ((solicitedNode (core.num.U128.to_be_bytes a).val)[j]'(by simp [solicitedNode, (core.num.U128.to_be_bytes a).property]; omega)) =
            _root_.Link.toWire (([0xff, 0x02, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff] : List UInt8)[j]'(by simp; omega)) := by
          intro j hj; rcases j with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | j <;> first | rfl | omega
        rw [hprefix i h13, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
        simp
      · rw [ite_eq_right h13]
        have hget_ip : (LinkLayerState.ip6Of a)[i]'hi16 = _root_.Link.ofWire ((core.num.U128.to_be_bytes a).val[i]'(by rw [(core.num.U128.to_be_bytes a).property]; exact hi16)) := by
          have := congrArg (fun l => l[i]?) (hbytes a)
          rw [List.getElem?_eq_getElem (by simp; exact hi16), List.getElem?_map,
            List.getElem?_eq_getElem (by rw [(core.num.U128.to_be_bytes a).property]; exact hi16)] at this
          simpa using Option.some.inj this
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; exact hi16), Option.getD_some,
          Vector.getElem_toList, hget_ip]; congr 1
        simp only [solicitedNode,
          List.getElem_append_right (show ([0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8]).length ≤ i by simp; omega),
          List.getElem_drop]
        congr 1; simp; omega
  constructor
  · intro heq
    have hl := congrArg Vector.toList heq
    rw [hsol_bytes, hbytes dst] at hl
    exact (LinkLayerReceive.map_ofWire_inj hl).symm
  · intro heq
    apply Vector.ext; intro i hi
    have hl : (_root_.Link.Nd.solicitedNode (LinkLayerState.ip6Of a)).toList = (LinkLayerState.ip6Of dst).toList := by
      rw [hsol_bytes, hbytes dst, heq]
    have := congrArg (fun l => l[i]?) hl
    rw [List.getElem?_eq_getElem (by simp; exact hi), List.getElem?_eq_getElem (by simp; exact hi)] at this
    simpa using Option.some.inj this

theorem places_listens_iff_listens6 {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s : PLink} {dst : U128} {b : Bool}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hfresh_dl : ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o →
      o.state = .Tentative → o.dad.sent ≠ 0#u32 → s.now.val < o.deadline.val)
    (hlist : nd.Nd.listens Effect.Places.placesMem s.nd dst = ok b) :
    (b || decide (dst = nd.ALL_ROUTERS)) = v.listens6 p (core.num.U128.to_be_bytes dst).val := by
  have hho := h.own_inv heth; have hhu := h.untested_inv heth
  have hlist_iff : b = true ↔
      dst = nd.ALL_NODES ∨
      ∃ j < s.nd.own_len.val, ∃ o, s.nd.own.val[j]? = some o ∧
        ((o.state ≠ .Duplicate ∧ (core.num.U128.to_be_bytes dst).val = solicitedNode (core.num.U128.to_be_bytes o.address).val) ∨
         (o.state = .Assigned ∧ o.address = dst)) := by
    unfold nd.Nd.listens at hlist
    by_cases hall : dst = nd.ALL_NODES
    · rw [ite_eq_left hall] at hlist; obtain rfl := Library.ok_inj hlist; simp [hall]
    · rw [ite_eq_right hall] at hlist
      obtain ⟨sl, hsl, hloop⟩ := Library.bind_ok_inv hlist
      obtain ⟨sl0, hsl0, _⟩ := Top.places_nd_owned_ok s.nd h.inv.own_len_le
      obtain rfl := Library.ok_inj (hsl.symm.trans hsl0)
      obtain ⟨hsllen, hslget⟩ := Top.places_nd_owned_spec h.inv.own_len_le hsl
      have hsll : sl.val.length = s.nd.own_len.val := by simpa [Slice.length] using hsllen
      obtain ⟨b', hb', hb'iff⟩ := LinkLayerNdCore.listens_loop_spec sl dst sl.val.length 0#usize (by simp) (Nat.zero_le _)
      obtain rfl := Library.ok_inj (hloop.symm.trans hb')
      rw [hb'iff]
      constructor
      · rintro ⟨j, -, hj, o, hget, hdisj⟩
        have hj' : j < s.nd.own_len.val := by omega
        rw [hslget j hj'] at hget
        exact Or.inr ⟨j, hj', o, hget, hdisj.imp (fun h1 => ⟨h1.1, (solicitedNode_eq_iff o.address dst).mp h1.2⟩) id⟩
      · rintro (rfl | ⟨j, hj, o, hget, hdisj⟩)
        · exact absurd rfl hall
        · exact ⟨j, Nat.zero_le _, by omega, o, by rw [hslget j hj]; exact hget,
            hdisj.imp (fun h1 => ⟨h1.1, (solicitedNode_eq_iff o.address dst).mpr h1.2⟩) id⟩
  apply Bool.eq_iff_iff.mpr
  have hat_p : v.ports[p]? = some (some set) := h.at_port
  have hall_iff : dst = nd.ALL_NODES ↔ (core.num.U128.to_be_bytes dst).val = allNodes6 := by
    constructor
    · intro rfl; exact all_nodes_bytes
    · intro heq
      have h1 : core.num.U128.to_be_bytes dst = core.num.U128.to_be_bytes nd.ALL_NODES :=
        (Std.Array.eq_iff _ _).mpr (heq.trans all_nodes_bytes.symm)
      simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes h1
  have all_routers_bytes : (core.num.U128.to_be_bytes nd.ALL_ROUTERS).val = allRouters6 := by
    rw [LinkLayerNdWire.to_be_bytes16_val]
    have hv : nd.ALL_ROUTERS.val = 338963523518870617245727861364146307074 := by
      unfold nd.ALL_ROUTERS fictionet_proto_link.ndp.ALL_ROUTERS; rfl
    rw [hv]; decide
  have hrtr_iff : dst = nd.ALL_ROUTERS ↔ (core.num.U128.to_be_bytes dst).val = allRouters6 := by
    constructor
    · intro rfl; exact all_routers_bytes
    · intro heq
      have h1 : core.num.U128.to_be_bytes dst = core.num.U128.to_be_bytes nd.ALL_ROUTERS :=
        (Std.Array.eq_iff _ _).mpr (heq.trans all_routers_bytes.symm)
      simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes h1
  unfold View.listens6
  by_cases hdst_rtr : (core.num.U128.to_be_bytes dst).val = allRouters6
  · rw [hrtr_iff.mpr hdst_rtr, all_routers_bytes]; simp
  simp only [show (decide (dst = nd.ALL_ROUTERS)) = false by simp [hrtr_iff, hdst_rtr], Bool.or_false,
    show ((core.num.U128.to_be_bytes dst).val == allRouters6) = false by simp [hdst_rtr]]
  rw [hlist_iff]
  by_cases hdst_all : (core.num.U128.to_be_bytes dst).val = allNodes6
  · simp only [beq_iff_eq.mpr hdst_all, ↓reduceIte]; simp [hall_iff.mpr hdst_all]
  · simp only [show ((core.num.U128.to_be_bytes dst).val == allNodes6) = false by simp [hdst_all],
      Bool.false_eq_true, ↓reduceIte, hat_p, List.any_eq_true]
    constructor
    · rintro (hall | ⟨j, hj, o, hget, hdisj⟩)
      · exact absurd (hall_iff.mp hall) hdst_all
      · cases hany : o.anycast with
        | false =>
          have hown_in := hho.v6_own j hj o hget hany
          obtain ⟨c, hc, hce⟩ := (mem_own_iff_exists_cidr h.at_port _).mp hown_in
          refine ⟨c, hc, ?_⟩
          have h16 : (octetsOf c.address).length = 16 := hce.symm ▸ (core.num.U128.to_be_bytes o.address).property
          have hnf : (p, octetsOf c.address) ∉ v.failed := by
            rw [hce]; apply hhu.non_duplicate_not_failed j hj o hget
            rcases hdisj with ⟨hnd, _⟩ | ⟨has, _⟩
            · exact hnd
            · rw [has]; intro h'; cases h'
          rw [hce] at hnf
          simp only [show ((octetsOf c.address).length != 16) = false by simp [h16], Bool.false_eq_true, ↓reduceIte]
          rcases hdisj with ⟨_, hsol⟩ | ⟨has, heq⟩
          · simp [hce, hnf, hsol]
          · have hut := assigned_non_anycast_not_underTest h heth hj hget has hany
            subst heq; simp [hce, hnf, hut]
        | true =>
          have hnot_own := anycast_not_mem_own h heth hj hget hany
          obtain ⟨c, hc, hce | hanyc⟩ := (answersFor_of_at h.at_port _).mp (hho.v6_answers j hj o hget)
          · exact absurd ((mem_own_iff_exists_cidr h.at_port _).mpr ⟨c, hc, hce⟩) hnot_own
          · obtain ⟨hc16, hclt, hany_eq⟩ := anycastOf_eq_subnetAnycast hanyc
            obtain ⟨hv0, hv1, hvm⟩ := hho.v6_valid j hj o hget
            have hne0 : (core.num.U128.to_be_bytes o.address).val ≠ Wire.beBytes 16 0 := fun h0 =>
              hv0 (by have := (Std.Array.eq_iff _ _).mpr (h0.trans (CodecMeaning.u128_to_be_bytes 0#u128).symm)
                      simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes this)
            have hne1 : (core.num.U128.to_be_bytes o.address).val ≠ Wire.beBytes 16 1 := fun h1 =>
              hv1 (by have := (Std.Array.eq_iff _ _).mpr (h1.trans (CodecMeaning.u128_to_be_bytes 1#u128).symm)
                      simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes this)
            have hnm : byte (core.num.U128.to_be_bytes o.address).val 0 ≠ 0xff := fun hm =>
              hvm (UScalar.eq_of_val_eq hm)
            have hnot_owns : (set.addrs.map (octetsOf ·.address)).contains (core.num.U128.to_be_bytes o.address).val = false := by
              have : (core.num.U128.to_be_bytes o.address).val ∉ set.addrs.map (octetsOf ·.address) := by
                simpa [View.own, hat_p] using hnot_own
              simpa using this
            refine ⟨c, hc, ?_⟩
            simp only [show ((octetsOf c.address).length != 16) = false by simp [hc16], Bool.false_eq_true,
              ↓reduceIte, ← hany_eq, hclt, decide_true, hnot_owns, Bool.not_false, bne_iff_ne.mpr hne0,
              bne_iff_ne.mpr hne1, bne_iff_ne.mpr hnm, Bool.and_self, Bool.true_and]
            rcases hdisj with ⟨_, hsol⟩ | ⟨_, heq⟩
            · simp [hsol]
            · simp [heq]
    · rintro ⟨c, hc, hcond⟩
      by_cases h16 : (octetsOf c.address).length = 16
      swap
      · simp [h16] at hcond
      simp only [show ((octetsOf c.address).length != 16) = false by simp [h16], Bool.false_eq_true, ↓reduceIte,
        Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
      right
      rcases hcond with (⟨hnf, hsol⟩ | ⟨⟨hnf, hnut⟩, heq⟩) | ⟨hlt, ⟨⟨⟨⟨hnot_owns, hne0⟩, hne1⟩, hnm⟩, hdisj⟩⟩
      · have hnf' : (p, octetsOf c.address) ∉ v.failed := by simpa using hnf
        have hown_in : octetsOf c.address ∈ v.own p := (mem_own_iff_exists_cidr h.at_port _).mpr ⟨c, hc, rfl⟩
        let arr : Std.Array U8 16#usize := Std.Array.make 16#usize (octetsOf c.address) h16
        have harr_val : arr.val = octetsOf c.address := by simp [arr, Std.Array.make, Std.Array.from_val]
        obtain ⟨j, hj, o, hget, haddr, _⟩ := hho.v6_mem arr (harr_val.symm ▸ hown_in)
        have hob : (core.num.U128.to_be_bytes o.address).val = octetsOf c.address := by
          rw [haddr, AddressOctets.u128_to_from, harr_val]
        have hnd : o.state ≠ .Duplicate := fun hdup =>
          hnf' (hob ▸ (hhu.duplicate_failed j hj o hget hdup).2)
        exact ⟨j, hj, o, hget, Or.inl ⟨hnd, hsol.trans (by rw [hob])⟩⟩
      · have hnf' : (p, octetsOf c.address) ∉ v.failed := by simpa using hnf
        have hown_in : octetsOf c.address ∈ v.own p := (mem_own_iff_exists_cidr h.at_port _).mpr ⟨c, hc, rfl⟩
        let arr : Std.Array U8 16#usize := Std.Array.make 16#usize (octetsOf c.address) h16
        have harr_val : arr.val = octetsOf c.address := by simp [arr, Std.Array.make, Std.Array.from_val]
        obtain ⟨j, hj, o, hget, haddr, _⟩ := hho.v6_mem arr (harr_val.symm ▸ hown_in)
        have hob : (core.num.U128.to_be_bytes o.address).val = octetsOf c.address := by
          rw [haddr, AddressOctets.u128_to_from, harr_val]
        have has : o.state = .Assigned := by
          cases hst : o.state with
          | Assigned => rfl
          | Duplicate => exact absurd (hob ▸ (hhu.duplicate_failed j hj o hget hst).2) hnf'
          | Tentative =>
            have hut := tentative_underTest_of_not_failed h heth hnow (at_ := UScalar.ofNatCore j (by have := h.inv.own_len_le; scalar_tac))
              hj hget hst (hfresh_dl j hj o hget hst) (by rw [hob]; exact hnf')
            rw [hob, hnut] at hut; cases hut
        have hoaddr : o.address = dst := by
          have h1 : core.num.U128.to_be_bytes o.address = core.num.U128.to_be_bytes dst :=
            (Std.Array.eq_iff _ _).mpr (hob.trans heq.symm)
          simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes h1
        exact ⟨j, hj, o, hget, Or.inr ⟨has, hoaddr⟩⟩
      · have hnot_own : subnetAnycast (octetsOf c.address) c.length.val ∉ v.own p := by
          unfold View.own; rw [hat_p]; simpa using hnot_owns
        obtain ⟨j, hj, o, hget, hob, has⟩ :=
          hho.v6_anycast_mem set h.at_port c hc h16 hlt hnot_own (bne_iff_ne.mp hne0) (bne_iff_ne.mp hne1) (bne_iff_ne.mp hnm)
        rcases hdisj with heq | hsol
        · have hoaddr : o.address = dst := by
            have h1 : core.num.U128.to_be_bytes o.address = core.num.U128.to_be_bytes dst :=
              (Std.Array.eq_iff _ _).mpr (hob.trans heq.symm)
            simpa [AddressOctets.u128_from_to] using congrArg core.num.U128.from_be_bytes h1
          exact ⟨j, hj, o, hget, Or.inr ⟨has, hoaddr⟩⟩
        · exact ⟨j, hj, o, hget, Or.inl ⟨(by rw [has]; intro hc'; cases hc'), hsol.trans (by rw [hob])⟩⟩

/-! ## 5. `ndwire.read = ok none` -> `v.conflicts = false` for all tentative rows -/

private theorem onesSum_to_checksumValid (src dst : U128) (icmp : Octets)
    (hsum : Wire.onesSum (pseudo icmp.length (core.num.U128.to_be_bytes src).val
      (core.num.U128.to_be_bytes dst).val ++ icmp) = 65535) :
    _root_.Link.Nd.checksumValid
      { src := LinkWire.ip6 src.val, dst := LinkWire.ip6 dst.val,
        hopLimit := 255, extensionHeaders := [], securityOverhead := 0,
        checksumDestination := none } (icmp.map _root_.Link.ofWire) = true := by
  have hmap_id : ∀ l : Octets, (l.map _root_.Link.ofWire).map _root_.Link.toWire = l := fun l => by
    induction l with
    | nil => rfl
    | cons x xs ih => simp [ih]
  have hpseudo : (_root_.Link.Nd.pseudoHeader (LinkWire.ip6 src.val) (LinkWire.ip6 dst.val) icmp.length).map
      _root_.Link.toWire =
      pseudo icmp.length (core.num.U128.to_be_bytes src).val (core.num.U128.to_be_bytes dst).val := by
    unfold _root_.Link.Nd.pseudoHeader _root_.Link.u32 pseudo
    simp only [List.map_append, CodecMeaning.u128_to_be_bytes, LinkWire.ip6_bytes]
    have htail : ([0, 0, 0, 58] : _root_.Link.Bytes).map _root_.Link.toWire = Wire.beBytes 4 58 := by decide
    rw [hmap_id (Wire.beBytes 4 icmp.length), htail]
  simp only [_root_.Link.Nd.checksumValid, _root_.Link.Nd.IpFields.pseudoDestination,
    List.isEmpty_nil, ↓reduceIte, _root_.Link.Nd.onesSum, List.map_append, List.length_map,
    hpseudo, hmap_id, hsum, beq_self_eq_true]

private theorem optModel_isSome_of_ndOptions (rx : _root_.Link.Nd.Receiver) (src : _root_.Link.Nd.Ip6)
    (k : _root_.Link.Nd.Kind) (msgKind : Nat)
    (hk : (k = .neighborSolicitation ∧ msgKind = 135) ∨ (k = .neighborAdvertisement ∧ msgKind = 136)) :
    ∀ (opts : Octets) (seen : Bool) (found : Option Octets) (hasSlla : Bool)
      (resN : Option Octets) (resSlla : Bool),
      ndOptions msgKind opts seen found hasSlla = some (resN, resSlla) →
      (k = .neighborSolicitation → resSlla = false) →
      (LinkNdModel.optModel rx k src (opts.map _root_.Link.ofWire)).isSome = true := by
  intro opts
  induction opts using (measure List.length).wf.induction with
  | h opts ih =>
    intro seen found hasSlla resN resSlla hnd hns
    have hslla_mono : ∀ (os : Octets) (s : Bool) (f : Option Octets) (hs : Bool) (rn : Option Octets) (rs : Bool),
        ndOptions msgKind os s f hs = some (rn, rs) → hs = true → rs = true := by
      intro os; induction os using (measure List.length).wf.induction with
      | h os ihs =>
        intro s f hs rn rs hrun hst
        match os with
        | [] => rw [ndOptions.eq_1] at hrun; obtain ⟨_, rfl⟩ := Prod.mk.inj (Option.some.inj hrun); exact hst
        | [_] => rw [ndOptions.eq_2] at hrun; cases hrun
        | kd :: ln :: rst =>
          rw [ndOptions.eq_3] at hrun
          by_cases h0 : (ln.val == 0) = true
          · rw [dite_eq_left h0] at hrun; cases hrun
          rw [dite_eq_right h0] at hrun
          split at hrun; · cases hrun
          dsimp only at hrun
          split at hrun
          · rename_i hfit
            have hlt_d : (rst.drop (ln.val * 8 - 2)).length < (kd :: ln :: rst).length := by
              have : ln.val ≠ 0 := by simpa using h0
              simp; omega
            split at hrun
            · exact ihs _ hlt_d _ _ _ _ _ hrun (by simp [hst])
            · exact ihs _ hlt_d _ _ _ _ _ hrun (by simp [hst])
          · cases hrun
    match opts with
    | [] => rw [LinkNdModel.optModel.eq_def]; rfl
    | [_] => rw [ndOptions.eq_2] at hnd; cases hnd
    | kd :: ln :: rst =>
      rw [ndOptions.eq_3] at hnd
      by_cases h0 : (ln.val == 0) = true
      · rw [dite_eq_left h0] at hnd; cases hnd
      rw [dite_eq_right h0] at hnd
      have hln_nz : ln.val ≠ 0 := by simpa using h0
      by_cases hbad_tlla : (msgKind == 136 && kd.val == 2 && ln.val != 1) = true
      · rw [ite_eq_left hbad_tlla] at hnd; cases hnd
      rw [ite_eq_right hbad_tlla] at hnd
      dsimp only at hnd
      by_cases hfit : ln.val * 8 ≤ rst.length + 2
      · rw [ite_eq_left hfit] at hnd
        have hlt_d : (rst.drop (ln.val * 8 - 2)).length < (kd :: ln :: rst).length := by simp; omega
        have htail_some : (LinkNdModel.optModel rx k src ((rst.drop (ln.val * 8 - 2)).map _root_.Link.ofWire)).isSome = true := by
          split at hnd
          · exact ih _ hlt_d _ _ _ _ _ hnd hns
          · exact ih _ hlt_d _ _ _ _ _ hnd hns
        have hnot_slla_1 : k = .neighborSolicitation → kd.val ≠ 1 := fun hks hk1 => by
          have hs_t : (hasSlla || kd.val == 1) = true := by simp [hk1]
          have hrs : resSlla = true := by
            split at hnd
            · exact hslla_mono _ _ _ _ _ _ hnd hs_t
            · exact hslla_mono _ _ _ _ _ _ hnd hs_t
          rw [hns hks] at hrs; cases hrs
        have hslla_f : LinkNdModel.slla k src kd.val = false := by
          unfold LinkNdModel.slla
          rcases hk with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · have hk1 := hnot_slla_1 rfl; simp [_root_.Link.Nd.optSourceLinkAddr, hk1]
          · simp
        have hunusable_f : ((k.usesWithNonce true).contains kd.val &&
            _root_.Link.Nd.unusableOnEthernet (_root_.Link.Nd.interpret ⟨kd.val, ln.val, (rst.map _root_.Link.ofWire).take (8 * ln.val - 2)⟩)) = false := by
          rcases hk with ⟨rfl, _⟩ | ⟨rfl, rfl⟩
          · have hk1 := hnot_slla_1 rfl
            by_cases h14 : kd.val = 14
            · simp [_root_.Link.Nd.interpret, h14, _root_.Link.Nd.unusableOnEthernet,
                _root_.Link.Nd.optSourceLinkAddr, _root_.Link.Nd.optTargetLinkAddr,
                _root_.Link.Nd.optPrefixInfo, _root_.Link.Nd.optRedirectedHeader, _root_.Link.Nd.optMtu]
            · simp [_root_.Link.Nd.Kind.usesWithNonce, _root_.Link.Nd.optSourceLinkAddr,
                _root_.Link.Nd.optNonce, hk1, h14]
          · by_cases h2 : kd.val = 2
            · have hln1 : ln.val = 1 := by
                by_contra hne1; exact hbad_tlla (by simp [h2, hne1])
              have hbl6 : ((rst.map _root_.Link.ofWire).take (8 * ln.val - 2)).length = 6 := by
                simp [hln1]; omega
              simp [_root_.Link.Nd.interpret, h2, _root_.Link.Nd.unusableOnEthernet,
                _root_.Link.Nd.ethLinkAddr, hbl6, _root_.Link.Nd.optSourceLinkAddr,
                _root_.Link.Nd.optTargetLinkAddr]
            · simp [_root_.Link.Nd.Kind.usesWithNonce, _root_.Link.Nd.Kind.uses,
                _root_.Link.Nd.optTargetLinkAddr, h2]
        rw [LinkNdModel.optModel.eq_def]
        simp only [List.map_cons]
        have hlen_val : (_root_.Link.ofWire ln).toNat = ln.val := rfl
        have hkind_val : (_root_.Link.ofWire kd).toNat = kd.val := rfl
        have hnot_short : ¬ (8 * ln.val - 2 > (rst.map _root_.Link.ofWire).length) := by simp; omega
        simp only [hkind_val, hlen_val, hslla_f, Bool.false_eq_true, ↓reduceIte, hln_nz, hnot_short, hunusable_f]
        rw [show (rst.map _root_.Link.ofWire).drop (8 * ln.val - 2) =
            (rst.drop (ln.val * 8 - 2)).map _root_.Link.ofWire by rw [List.map_drop, Nat.mul_comm]]
        cases hrec : LinkNdModel.optModel rx k src ((rst.drop (ln.val * 8 - 2)).map _root_.Link.ofWire) with
        | none => rw [hrec] at htail_some; cases htail_some
        | some _ => rfl
      · rw [ite_eq_right hfit] at hnd; cases hnd

theorem conflicts_false_of_read_none {R : Type} {p : Nat} {v : View R}
    {s : PLink} {f : Octets} {data : Slice U8} {env : ndwire.Envelope}
    {role : fictionet_proto_link.ndp.Role}
    {ownSl : Slice nd.Own} {dests : Slice nd.Dest6} {cache : Slice nd.Neighbour6}
    {routers : Slice nd.Router6} {max_mtu : U32}
    (hcar : EthCarries f 0x86dd data.val)
    (henv : ndwire.envelope data = ok (some env))
    (h40 : 40 ≤ env.start.val) (hlt : env.start.val < env.end.val)
    (hend : env.end.val ≤ data.val.length) (h65 : env.end.val - env.start.val ≤ 65535)
    (howned : nd.Nd.owned Effect.Places.placesMem s.nd = ok ownSl)
    (hown_le : s.nd.own_len.val ≤ 8)
    (hnodup : (ownSl.val.map nd.Own.address).Nodup)
    (hread : ndwire.read_as data env { role, max_mtu, own := ownSl, dests, cache, routers } = ok none) :
    ∀ j < s.nd.own_len.val, ∀ o, s.nd.own.val[j]? = some o → o.state = .Tentative →
      v.conflicts p f (core.num.U128.to_be_bytes o.address).val = false := by
  let vw : ndwire.View := { role, max_mtu, own := ownSl, dests, cache, routers }
  let rx := rxOfView vw
  obtain ⟨hcalls, hmtu_v⟩ := view_receiverCalls_standalone vw hnodup
  obtain ⟨ext_len, hext_ok, hext_v⟩ := LinkStationSend.ok_of_spec
    (Usize.sub_spec (x := env.start) (y := 40#usize) (by scalar_tac))
  let codec : fictionet_proto_link.ndp.Envelope :=
    { source := env.source, destination := env.destination, hop_limit := env.hop_limit,
      extension_length := ext_len, security_overhead := 0#usize, checksum_destination := none }
  let ip : _root_.Link.Nd.IpFields :=
    { src := LinkWire.ip6 env.source.val, dst := LinkWire.ip6 env.destination.val,
      hopLimit := env.hop_limit.val,
      extensionHeaders := LinkLayerReceive.wireSlice data 40 env.start.val,
      securityOverhead := 0, checksumDestination := none }
  let icmpU8 : List U8 := (data.val.drop env.start.val).take (env.end.val - env.start.val)
  have hicmp_len : icmpU8.length = env.end.val - env.start.val := by simp [icmpU8]; omega
  have hmax_len : icmpU8.length ≤ LinkNdRun.MAX := by unfold LinkNdRun.MAX; omega
  have hsource : Wire.beBytes 16 codec.source.val = ip.src.toList.map _root_.Link.toWire := by
    simp [ip, codec, LinkWire.ip6_bytes]
  have hdestination : Wire.beBytes 16 (LinkNdChecksum.destination codec).val =
      ip.pseudoDestination.toList.map _root_.Link.toWire := by
    have hext_eq : ip.extensionHeaders.length = codec.extension_length.val := by
      have h40v : (40#usize).val = 40 := rfl
      simp [ip, codec, LinkLayerReceive.wireSlice_length data 40 env.start.val h40 (by omega)]; omega
    exact (LinkRfc.envelope_fields codec ip rfl rfl hext_eq rfl).2.2.2
  obtain ⟨r, hr_drive, hmod⟩ := LinkNdReceive.received_model
    ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView rx vw hcalls
    ⟨some max_mtu, hmtu_v, rfl⟩ codec ip rfl rfl rfl hsource hdestination icmpU8 hmax_len
  -- Deduce `LinkNdModel.ndModel rx ip (icmpU8.map ofWire) = none` from `hread = ok none`
  have hndm_none : LinkNdModel.ndModel rx ip (icmpU8.map _root_.Link.ofWire) = none := by
    cases r with
    | error _ => exact hmod
    | ok evs =>
      exfalso
      obtain ⟨H, os, hevs, _, hsp⟩ := hmod
      have hans : LinkNdRun.Answers ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (some vw) := by
        intro v' hv'; cases hv'; exact ⟨⟨_, hcalls.role⟩, ⟨_, hmtu_v⟩⟩
      unfold LinkNdDrive.received at hr_drive
      obtain ⟨r0, hr0, hr_after⟩ := Library.bind_ok_inv hr_drive
      unfold ndwire.read_as at hread
      simp only [LinkEffect.ipv6_header_eq, hext_ok, Std.bind_ok] at hread
      rw [hr0, Std.bind_ok] at hread
      cases r0 with
      | Err _ => cases Library.ok_inj hr_after
      | Ok m =>
        dsimp only at hread hr_after
        have hm_props : m.receiver = some vw ∧ m.done = false ∧ m.out = none ∧ m.ended = false ∧ m.total = 0#usize := by
          obtain ⟨_, _, hrecv_eq⟩ := LinkNdDriveHeader.receiving_spec
            ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView codec vw
          rw [hrecv_eq] at hr0
          split at hr0
          · simp only [ok.injEq, core.result.Result.Ok.injEq] at hr0; subst hr0; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
          · simp only [ok.injEq] at hr0; cases hr0
        obtain ⟨hm_rec, hm_done, hm_out, hm_end, hm_tot⟩ := hm_props
        obtain ⟨final, hfold, hclose⟩ := Library.bind_ok_inv hr_after
        cases final with
        | error _ => cases Library.ok_inj hclose
        | ok pair =>
          rcases pair with ⟨evs', pf⟩
          have hrange : env.start ≤ env.end ∧ env.end ≤ data.length := ⟨by scalar_tac, by scalar_tac⟩
          let sl : Slice U8 := Slice.from icmpU8 (by have := data.property; simp [icmpU8]; omega)
          have hsl_idx : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8) data
              { start := env.start, «end» := env.end } = ok sl := by
            simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index,
              hrange, and_self, ↓reduceIte, ok.injEq]
            apply Slice.ext; simp [sl, icmpU8, List.slice]
          have hpnew : fictionet_core.piece.Piece.new
              fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl =
              ok ⟨sl, 0#usize, Slice.len sl⟩ :=
            CodecMeaning.piece_new fictionet_codec.parse.Borrowed.Insts.CoreConvertAsRefSliceU8 sl sl rfl
          let inp : fictionet_core.piece.Piece fictionet_codec.parse.Borrowed := ⟨sl, 0#usize, Slice.len sl⟩
          have hinp_held : CodecMeaning.pieceHeld id inp = icmpU8 := by
            simp [CodecMeaning.pieceHeld, inp, List.slice, sl]
          obtain ⟨res_loop, hloop_eq, hloop_prop⟩ :=
            LinkLayerReceive.read_loop_eq_drive rx vw hcalls hans icmpU8.length m inp
              { header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize }
              [] (.ok (evs', pf)) (by rw [hinp_held]) ⟨Nat.zero_le _, le_refl _⟩ hm_rec hm_done hm_out hm_end
              (by rw [hinp_held, hm_tot]; simp; omega) rfl (hinp_held.symm ▸ hfold)
          rw [hsl_idx, Std.bind_ok, hpnew, Std.bind_ok, hloop_eq, Std.bind_ok] at hread
          rcases res_loop with ⟨e, o, i1, i2, h1, f1, b1, no, i3, i4, i5, f2, o1, b2, b3, b4, got', valid'⟩
          obtain ⟨rfl, hp_eq, hgot'⟩ := hloop_prop
          have hp_mk : (⟨e, o, i1, i2, h1, f1, b1, no, i3, i4, i5, f2, o1, b2, b3, b4⟩ :
              fictionet_proto_link.ndp.Message ndwire.View) = pf := hp_eq
          unfold LinkNdDrive.close at hclose
          obtain ⟨⟨r1, parser'⟩, hend_eq, hclose2⟩ := Library.bind_ok_inv hclose
          cases r1 with
          | Err _ => cases Library.ok_inj hclose2
          | Ok _ =>
            obtain ⟨⟨o2, parser2⟩, hnext2, hclose3⟩ := Library.bind_ok_inv hclose2
            have hpf_out_done : pf.done = false ∧ pf.out = none ∧ pf.ended = false := by
              have hgen_ok : ∀ (xs : List U8) (ev0 : List fictionet_proto_link.ndp.Event)
                  (u : fictionet_proto_link.ndp.Message ndwire.View)
                  (ev1 : List fictionet_proto_link.ndp.Event)
                  (w : fictionet_proto_link.ndp.Message ndwire.View),
                  xs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView)
                    (ok (.ok (ev0, u))) = ok (.ok (ev1, w)) →
                  u.done = false → u.out = none → u.ended = false →
                  w.done = false ∧ w.out = none ∧ w.ended = false := by
                intro xs; induction xs with
                | nil =>
                  intro ev0 u ev1 w hf hud huo hue
                  simp only [List.foldl_nil, ok.injEq, Except.ok.injEq, Prod.mk.injEq] at hf
                  obtain ⟨-, rfl⟩ := hf; exact ⟨hud, huo, hue⟩
                | cons b ys ihys =>
                  intro ev0 u ev1 w hf hud huo hue
                  simp only [List.foldl_cons] at hf
                  have hne_fold : ∀ (zs : List U8) (e1 : Result _), (∀ x, e1 ≠ ok x) →
                      ∀ x, zs.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) e1 ≠ ok x := by
                    intro zs; induction zs with
                    | nil => intro e1 hne x; exact hne x
                    | cons _ zt ihz =>
                      intro e1 hne x; apply ihz; intro y hst
                      unfold LinkNdDrive.step at hst
                      obtain ⟨_, hok, _⟩ := Library.bind_ok_inv hst; exact hne _ hok
                  have hstep_ok' : ∃ a, LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView
                      (ok (.ok (ev0, u))) b = ok a ∧
                      ys.foldl (LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView) (ok a) =
                        ok (.ok (ev1, w)) := by
                    cases h1 : LinkNdDrive.step ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView (ok (.ok (ev0, u))) b with
                    | ret a => exact ⟨a, rfl, by rwa [h1] at hf⟩
                    | vis _ _ => rw [h1] at hf; exact False.elim (hne_fold ys _ (fun _ h => by simp at h) _ hf)
                    | div => rw [h1] at hf; exact False.elim (hne_fold ys _ (fun _ h => by simp at h) _ hf)
                  obtain ⟨a, hst, hys⟩ := hstep_ok'
                  unfold LinkNdDrive.step at hst; rw [Std.bind_ok] at hst
                  obtain ⟨m1, hm1, hst⟩ := Library.bind_ok_inv hst
                  obtain ⟨hpm, hme⟩ := (LinkLayerReceive.mbyte_props _ u m1 b hm1).2.2.2 hud huo
                  have hme' : m1.ended = false := hme.trans hue
                  rw [LinkNdRun.full_spec, Std.bind_ok] at hst
                  rcases hpm with ⟨hmd, hmo | ⟨ev, hmo⟩⟩ | ⟨hmd, e, hmo⟩
                  · simp only [hmd, hmo, Option.isSome_none, Bool.or_self, Bool.false_eq_true, ↓reduceIte, ok.injEq] at hst
                    subst hst; exact ihys ev0 m1 ev1 w hys hmd hmo hme'
                  · simp only [hmd, hmo, Option.isSome_some, Bool.or_true, ↓reduceIte] at hst
                    rw [LinkNdControl.next_spec, Std.bind_ok] at hst
                    simp only [LinkNdControl.takeOutput, hmo, ok.injEq] at hst
                    subst hst; exact ihys (ev0 ++ [ev]) { m1 with out := none } ev1 w hys hmd rfl hme'
                  · simp only [hmd, hmo, Option.isSome_some, Bool.or_true, ↓reduceIte] at hst
                    rw [LinkNdControl.next_spec, Std.bind_ok] at hst
                    simp only [LinkNdControl.takeOutput, hmo, ok.injEq] at hst
                    subst hst; rw [LinkNdDrive.fold_error] at hys; cases Library.ok_inj hys
              exact hgen_ok icmpU8 [] m evs' pf hfold hm_done hm_out hm_end
            have hend_call := hend_eq
            obtain ⟨v_cs, _, hend_spec⟩ := LinkNdControl.end_spec ndwire.View.Insts.Fictionet_proto_linkNdpReceiverView pf
            rw [hend_spec] at hend_eq
            unfold LinkNdControl.finish at hend_eq
            simp only [hpf_out_done.1, Bool.false_eq_true, ↓reduceIte] at hend_eq
            have hparser'_eq : parser' = { pf with done := true, ended := true } := by
              cases hhd : pf.header_done
              · simp [hhd] at hend_eq
              · simp only [hhd, ↓reduceIte] at hend_eq
                by_cases hoh : (pf.option_have != 0#usize) = true
                · simp [hoh] at hend_eq
                · simp only [hoh, Bool.false_eq_true, ↓reduceIte] at hend_eq
                  by_cases hcs : (pf.sending || (v_cs == 0#u16)) = true
                  · simp only [hcs, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hend_eq; exact hend_eq.2.symm
                  · simp [hcs] at hend_eq
            have hnext_call := hnext2
            rw [LinkNdControl.next_spec] at hnext2
            obtain ⟨ho2_eq, -⟩ := Prod.mk.inj (Library.ok_inj hnext2)
            rw [hparser'_eq, hpf_out_done.2.1] at ho2_eq
            simp only [↓reduceIte] at ho2_eq
            subst ho2_eq
            have hevs_eq : evs' ++ [.End] = .Header H :: os.map .Option ++ [.End] :=
              (Except.ok.inj (Library.ok_inj hclose3)).trans hevs
            have hevs'_eq : evs' = .Header H :: os.map .Option := by
              have := List.append_inj_left' hevs_eq rfl; simpa using this
            rw [hevs'_eq] at hgot'
            have hgot_hdr : got'.header = some H := by
              have h1 : LinkLayerReceive.gatherOne
                  ({ header := none, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } : ndwire.Gathered)
                  (.Header H) =
                  ({ header := some H, slla := none, tlla := none, mtu := 0#u32, nonce_start := 0#usize, nonce_end := 0#usize } : ndwire.Gathered) := rfl
              rw [List.foldl_cons, h1] at hgot'
              have hfold_hdr : ∀ (l : List fictionet_proto_link.ndp.NdOption) (g : ndwire.Gathered),
                  ((l.map .Option).foldl LinkLayerReceive.gatherOne g).header = g.header := fun l => by
                induction l with
                | nil => intro _; rfl
                | cons x xs ihx =>
                  intro g; simp only [List.map_cons, List.foldl_cons]
                  rw [ihx]; cases x <;> simp only [LinkLayerReceive.gatherOne] <;> split <;> rfl
              rw [hgot', hfold_hdr]
            simp [hp_mk, hend_call, hnext_call] at hread
            obtain ⟨nonceVal, _, hread_end⟩ := Library.bind_ok_inv hread
            rw [hgot_hdr] at hread_end; cases Library.ok_inj hread_end
  -- Now contradict `hndm_none` if `v.conflicts p f o = true` for any tentative `o`
  obtain ⟨hraw40, hver, hhop7, hend_eq, hchain, hsrc, hdst⟩ := envelope_to_ip6_wire henv
  obtain ⟨hsllen, hslget⟩ := Top.places_nd_owned_spec hown_le howned
  intro j hj o hget hst
  by_contra hne
  have htrue : v.conflicts p f (core.num.U128.to_be_bytes o.address).val = true := Bool.eq_true_of_not_eq_false hne
  unfold View.conflicts at htrue
  split at htrue; · cases htrue
  rename_i haddr_ok
  have hnot_mc_o : byte (core.num.U128.to_be_bytes o.address).val 0 ≠ 0xff := by
    intro hm; exact haddr_ok (by simp [hm])
  cases hp : v.ports[p]? with
  | none => rw [hp] at htrue; cases htrue
  | some opt =>
    rw [hp] at htrue
    cases opt with
    | none => cases htrue
    | some set =>
      dsimp only at htrue
      cases hmed : set.device.medium <;> cases hhw : set.hardware <;> rw [hmed, hhw] at htrue <;> try cases htrue
      dsimp only at htrue
      generalize (if (byte f 12 == 0x81 && byte f 13 == 0) = true then 18 else 14) = tagLen at htrue
      split at htrue; · cases htrue
      cases hndm : ndMessage f with
      | none => rw [hndm] at htrue; cases htrue
      | some tup =>
        rcases tup with ⟨kind, flags, src, dst, target, nonce, hasSlla⟩
        rw [hndm] at htrue
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, bne_iff_ne] at htrue
        obtain ⟨⟨⟨⟨htgt_eq, _⟩, _⟩, _⟩, hns_or_na⟩ := htrue
        -- Unpack `ndMessage f = some ...` against `envelope_to_ip6_wire henv`
        unfold ndMessage at hndm
        have hcar' : _root_.Link.Eth.carried (spec f) = some (0x86dd, spec data.val) := hcar
        rw [hcar'] at hndm
        split at hndm
        swap; · cases hndm
        rename_i raw' heq
        have hraw' : raw' = spec data.val := (Prod.mk.inj (Option.some.inj heq)).2.symm
        subst hraw'
        have hsz_eq : 40 + (((spec data.val).getD 4 0).toNat * 256 + ((spec data.val).getD 5 0).toNat) = env.end.val := by omega
        have hraw_len : env.end.val ≤ (spec data.val).length := by simp [spec]; exact hend
        have htake_rt : ((spec data.val).take env.end.val).map (fun b => Wire.byte b.toNat) = data.val.take env.end.val := by
          rw [show (spec data.val).take env.end.val = spec (data.val.take env.end.val) by simp [spec, List.map_take]]
          induction data.val.take env.end.val with
          | nil => rfl
          | cons x xs ihx =>
            simp only [spec, List.map_cons, List.cons.injEq]
            exact ⟨UScalar.eq_of_val_eq (by rw [Wire.byte_val]; exact Nat.mod_eq_of_lt x.hBounds), ihx⟩
        have hhop255 : env.hop_limit.val = 255 := by
          split at hndm
          · rename_i hc
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
            have h1 := hc.2; rw [hhop7] at h1
            have hlt256 : env.hop_limit.val < 256 := env.hop_limit.hBounds
            have := congrArg UInt8.toNat h1; simp [Nat.mod_eq_of_lt hlt256] at this; exact this
          · cases hndm
        have hhop_spec : (spec data.val).getD 7 0 = 255 := by rw [hhop7, hhop255]; rfl
        have hicmp_eq : (data.val.take env.end.val).drop env.start.val = icmpU8 := List.drop_take
        simp only [hraw40, hver, hhop_spec, hsz_eq, hraw_len, htake_rt, hchain, hicmp_eq, hsrc, hdst,
          beq_self_eq_true, decide_true, Bool.and_self, ↓reduceIte] at hndm
        split at hndm
        · rename_i hicmp_ok
          simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hicmp_ok
          obtain ⟨⟨h24, hcode0⟩, hcsum⟩ := hicmp_ok
          cases hopts : ndOptions (byte icmpU8 0) (icmpU8.drop 24) with
          | none => rw [hopts] at hndm; cases hndm
          | some pr =>
            rw [hopts] at hndm
            have htup := Option.some.inj hndm
            have hkind_eq : byte icmpU8 0 = kind := by simpa using congrArg Prod.fst htup
            have hfl_eq : byte icmpU8 4 = flags := by simpa using congrArg (fun x => x.2.1) htup
            have hsrc_eq : (core.num.U128.to_be_bytes env.source).val = src := by simpa using congrArg (fun x => x.2.2.1) htup
            have hdst_eq : (core.num.U128.to_be_bytes env.destination).val = dst := by simpa using congrArg (fun x => x.2.2.2.1) htup
            have htgt_u8 : part icmpU8 8 16 = target := by simpa using congrArg (fun x => x.2.2.2.2.1) htup
            have hpr_eq : pr = (nonce, hasSlla) := by simpa using congrArg (fun x => x.2.2.2.2.2) htup
            subst hpr_eq
            -- Evaluate `LinkNdModel.ndModel rx ip (icmpU8.map ofWire)` and show it is `some _`
            have hcsum_ok : _root_.Link.Nd.checksumValid ip (icmpU8.map _root_.Link.ofWire) = true := by
              simpa [_root_.Link.Nd.checksumValid, _root_.Link.Nd.IpFields.pseudoDestination, ip] using
                onesSum_to_checksumValid env.source env.destination icmpU8 hcsum
            have hcode0_w : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 1 = 0 := by
              rw [LinkLayerReceive.byteAt_map]; exact hcode0
            have htgt_ip : _root_.Link.Nd.ip6At (icmpU8.map _root_.Link.ofWire) 8 = LinkWire.ip6 o.address.val := by
              have h1 : _root_.Link.Nd.ip6At (icmpU8.map _root_.Link.ofWire) 8 = LinkLayerState.ip6Of o.address := by
                apply Vector.ext; intro i hi
                have hpt := congrArg (fun l => l[i]?) (htgt_u8.trans htgt_eq)
                rw [part, List.getElem?_take_of_lt hi, List.getElem?_drop,
                  List.getElem?_eq_getElem (by omega),
                  List.getElem?_eq_getElem (by rw [(core.num.U128.to_be_bytes o.address).property]; exact hi)] at hpt
                have hbi := Option.some.inj hpt
                simp only [_root_.Link.Nd.ip6At, LinkLayerState.ip6Of, Vector.getElem_ofFn,
                  List.getD_eq_getElem?_getD, List.getElem?_map,
                  List.getElem?_eq_getElem (by omega : 8 + i < icmpU8.length), Option.map_some, Option.getD_some]
                rw [← LinkLayerNdWire.to_be_bytes16_eq, List.getElem?_map,
                  List.getElem?_eq_getElem (by rw [(core.num.U128.to_be_bytes o.address).property]; simp; exact hi),
                  Option.map_some, Option.getD_some, hbi]
                simp
              rw [h1, ← LinkRfc.ip6At_beBytes]; rfl
            have hnot_mc_ip : _root_.Link.Nd.isMulticast (LinkWire.ip6 o.address.val) = false := by
              rw [LinkNdAddressFacts.multicast o.address.val o.address.hBounds]
              apply decide_eq_false
              rw [CodecMeaning.u128_to_be_bytes] at hnot_mc_o
              have hb0 : byte (Wire.beBytes 16 o.address.val) 0 = (o.address.val / 2 ^ 120) % 256 := by
                unfold byte Wire.beBytes; simp [Wire.byte]; exact BitVec.toNat_ofNat _ 8
              have hlt128 : o.address.val < 2 ^ 128 := o.address.hBounds
              omega
            rcases hns_or_na with ⟨⟨⟨⟨hk135, hsrc0⟩, hsllaf⟩, hsol_dst⟩, _⟩ | ⟨hk136, hna_mc⟩
            · have hb0 : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 = 135 := by
                rw [LinkLayerReceive.byteAt_map]; exact hkind_eq.trans hk135
              have hall_t : LinkNdHeaderFacts.allowed rx ip.src
                  (_root_.Link.Nd.bodyOf .neighborSolicitation (icmpU8.map _root_.Link.ofWire)) = true := by
                simp only [LinkNdHeaderFacts.allowed, _root_.Link.Nd.bodyOf, htgt_ip, Bool.or_eq_true]
                right; simp only [rx, rxOfView, vw, List.any_eq_true]
                have ho_mem : o ∈ ownSl.val := by
                  have hlt_sl : j < ownSl.val.length := by simp [Slice.length] at hsllen; omega
                  exact List.mem_of_getElem? (by rw [hslget j hj]; exact hget)
                exact ⟨o, ho_mem, by simp [hst]⟩
              have hvalid_ns : LinkNdAddressFacts.AddressValid
                  (_root_.Link.Nd.bodyOf .neighborSolicitation (icmpU8.map _root_.Link.ofWire)) ip.src ip.dst := by
                simp only [LinkNdAddressFacts.AddressValid, _root_.Link.Nd.bodyOf, htgt_ip]
                refine ⟨hnot_mc_ip, fun _ => ?_⟩
                unfold _root_.Link.Nd.isSolicitedNode
                apply beq_iff_eq.mpr
                apply Vector.ext; intro i hi
                simp only [_root_.Link.Nd.solicitedNode, Vector.getElem_ofFn]
                by_cases h13 : i < 13
                · rw [ite_eq_left h13]
                  have hd_i := congrArg (fun l => l[i]?) (hdst_eq ▸ hsol_dst)
                  have hd_b : (core.num.U128.to_be_bytes env.destination).val[i]'(by rw [(core.num.U128.to_be_bytes env.destination).property]; simp; omega) =
                      ([0xff#u8, 2#u8] ++ List.replicate 9 0#u8 ++ [1#u8, 0xff#u8])[i]'(by simp; omega) := by
                    rw [part, List.getElem?_take_of_lt h13, List.getElem?_drop, Nat.zero_add,
                      List.getElem?_eq_getElem (by rw [(core.num.U128.to_be_bytes env.destination).property]; simp; omega),
                      List.getElem?_eq_getElem (by simp; omega)] at hd_i
                    exact Option.some.inj hd_i
                  have hip_i : ip.dst[i]'hi = _root_.Link.ofWire ((core.num.U128.to_be_bytes env.destination).val[i]'(by rw [(core.num.U128.to_be_bytes env.destination).property]; simp; omega)) := by
                    have hbi : ip.dst.toList = (core.num.U128.to_be_bytes env.destination).val.map _root_.Link.ofWire := by
                      rw [CodecMeaning.u128_to_be_bytes, ← LinkWire.ip6_bytes, List.map_map]; simp [ip, Function.comp_def]
                    have := congrArg (fun l => l[i]?) hbi
                    rw [List.getElem?_eq_getElem (by simp; exact hi), List.getElem?_map,
                      List.getElem?_eq_getElem (by rw [(core.num.U128.to_be_bytes env.destination).property]; simp; omega)] at this
                    simpa using Option.some.inj this
                  rw [hip_i, hd_b]
                  rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;> first | rfl | omega
                · rw [ite_eq_right h13, List.getD_eq_getElem?_getD,
                    List.getElem?_eq_getElem (by simp; exact hi), Option.getD_some, Vector.getElem_toList]
              have hopt_some := optModel_isSome_of_ndOptions rx ip.src .neighborSolicitation 135 (Or.inl ⟨rfl, rfl⟩)
                (icmpU8.drop 24) false none false nonce hasSlla (by rw [hkind_eq, hk135] at hopts; exact hopts) (fun _ => hsllaf)
              unfold LinkNdModel.ndModel at hndm_none
              simp only [ip, hhop255, ne_eq, not_true_eq_false, ↓reduceIte, hb0, _root_.Link.Nd.kindOf,
                _root_.Link.Nd.Kind.fixedLen, List.length_map, show ¬ icmpU8.length < 24 by omega,
                hcode0_w, hall_t, hvalid_ns] at hndm_none
              rw [show (icmpU8.map _root_.Link.ofWire).drop 24 = (icmpU8.drop 24).map _root_.Link.ofWire by rw [List.map_drop]] at hndm_none
              cases hom : LinkNdModel.optModel rx .neighborSolicitation ip.src ((icmpU8.drop 24).map _root_.Link.ofWire) with
              | none => rw [hom] at hopt_some; cases hopt_some
              | some os =>
                simp only [ip, hhop255] at hcsum_ok
                rw [hom] at hndm_none; simp [hcsum_ok] at hndm_none
            · have hb0 : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 0 = 136 := by
                rw [LinkLayerReceive.byteAt_map]; exact hkind_eq.trans hk136
              have hvalid_na : LinkNdAddressFacts.AddressValid
                  (_root_.Link.Nd.bodyOf .neighborAdvertisement (icmpU8.map _root_.Link.ofWire)) ip.src ip.dst := by
                simp only [LinkNdAddressFacts.AddressValid, _root_.Link.Nd.bodyOf, htgt_ip]
                refine ⟨hnot_mc_ip, fun hsol => ?_⟩
                rcases hna_mc with hnmc | hsol0
                · rw [← hdst_eq] at hnmc
                  rw [LinkNdAddressFacts.multicast env.destination.val env.destination.hBounds]
                  apply decide_eq_false
                  rw [CodecMeaning.u128_to_be_bytes] at hnmc
                  have hb0d : byte (Wire.beBytes 16 env.destination.val) 0 = (env.destination.val / 2 ^ 120) % 256 := by
                    unfold byte Wire.beBytes; simp [Wire.byte]; exact BitVec.toNat_ofNat _ 8
                  have hlt128 : env.destination.val < 2 ^ 128 := env.destination.hBounds
                  omega
                · exfalso
                  have h4 : _root_.Link.byteAt (icmpU8.map _root_.Link.ofWire) 4 = flags := by
                    rw [LinkLayerReceive.byteAt_map]; exact hfl_eq
                  rw [h4, hsol0] at hsol; simp at hsol
              have hopt_some := optModel_isSome_of_ndOptions rx ip.src .neighborAdvertisement 136 (Or.inr ⟨rfl, rfl⟩)
                (icmpU8.drop 24) false none false nonce hasSlla (by rw [hkind_eq, hk136] at hopts; exact hopts) (fun h => by cases h)
              unfold LinkNdModel.ndModel at hndm_none
              simp only [ip, hhop255, ne_eq, not_true_eq_false, ↓reduceIte, hb0, _root_.Link.Nd.kindOf,
                _root_.Link.Nd.Kind.fixedLen, List.length_map, show ¬ icmpU8.length < 24 by omega,
                hcode0_w, LinkNdHeaderFacts.allowed, _root_.Link.Nd.bodyOf] at hndm_none
              rw [show (icmpU8.map _root_.Link.ofWire).drop 24 = (icmpU8.drop 24).map _root_.Link.ofWire by rw [List.map_drop]] at hndm_none
              cases hom : LinkNdModel.optModel rx .neighborAdvertisement ip.src ((icmpU8.drop 24).map _root_.Link.ofWire) with
              | none => rw [hom] at hopt_some; cases hopt_some
              | some os =>
                simp only [ip, hhop255] at hcsum_ok
                simp only [ip, _root_.Link.Nd.bodyOf] at hvalid_na
                rw [hom] at hndm_none; simp [hcsum_ok, hvalid_na] at hndm_none
        · cases hndm

end RouterProofs.Contained.Link
