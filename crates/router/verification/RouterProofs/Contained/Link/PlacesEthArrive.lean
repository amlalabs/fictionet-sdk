import RouterProofs.Contained.Link.PlacesEthArriveNd
import LinkLayer.Effect.Arrive
import LinkLayer.Effect.ArriveShort
import LinkLayer.Lemmas.Eth.Arrive
import LinkEthDecode
import Link.Facts.NoVlan

/-! # Ethernet `Link::arrive` containment on `Places`

Proves `places_arrive_eth`, discharging the Ethernet `Link::arrive`
containment obligation for router `Places` links against `RouterAccept.View`. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_layer_link RouterAccept
open RouterProofs.Effect.Places (PLink)
open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Contained.Link

/-! ## 1. Ethernet header, cast, and `EthCarries` helpers -/

private theorem cast_of_unicast_even {dst : Std.Array U8 6#usize}
    (hcast : cast_of dst = ok .Unicast) :
    (dst.val.getD 0 0#u8).val % 2 = 0 := by
  obtain ⟨c, hc⟩ := LinkLayerEthArrive.cast_of_spec dst
  have heq : c = .Unicast := Library.ok_inj (hc.run.symm.trans hcast)
  have hng := hc.unicast_iff.mp heq
  rw [LinkLayerEthArrive.isGroup_macOf] at hng
  have h1 := of_decide_eq_false hng
  omega

private theorem byte0_even_of_take6 {bs : Octets} {dst : Std.Array U8 6#usize}
    (htake : bs.take 6 = dst.val) (hcast : cast_of dst = ok .Unicast) :
    byte bs 0 % 2 = 0 := by
  have hev := cast_of_unicast_even hcast
  have h0 : dst.val.getD 0 0#u8 = bs.getD 0 0#u8 := by
    rw [← htake, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt (by decide)]
  rw [h0] at hev
  exact hev

private theorem unicast4_here_facts {s : PLink} {b : Slice U8}
    (hfast : Link.unicast4_here Effect.Places.placesMem s b = ok true) :
    60 ≤ b.val.length ∧
    EthCarries b.val 0x0800 (b.val.drop 14) ∧
    byte b.val 0 % 2 = 0 := by
  unfold Link.unicast4_here at hfast
  by_cases h60 : Slice.len b ≥ MIN_FRAME
  · rw [ite_eq_left h60] at hfast
    by_cases h1996 : Slice.len b ≤ ENVELOPE
    · rw [ite_eq_left h1996] at hfast
      have hlen60 : 60 ≤ b.val.length := by simpa [LinkEffect.min_frame_eq] using h60
      have hidx : ∀ (k : Usize) (n : Nat) (_hn : n < 14), k.val = n →
          Slice.index_usize b k = ok (b.val[n]'(by omega)) := fun k n hn hkn => by
        obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec b k (by simp [Slice.length]; omega))
        have hxv' : x = b.val[n]'(by omega) := by simpa [hkn] using hxv
        subst hxv'; exact hx
      rw [hidx 12#usize 12 (by decide) rfl, Std.bind_ok,
          hidx 13#usize 13 (by decide) rfl, Std.bind_ok,
          hidx 0#usize 0 (by decide) rfl, Std.bind_ok] at hfast
      simp only [lift, Std.bind_ok] at hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      obtain ⟨_, _, hfast⟩ := Library.bind_ok_inv hfast
      have ht := Library.ok_inj hfast
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ht
      have h12 : b.val[12]'(by omega) = 8#u8 := ht.1.1.1.1.1.1.1.1
      have h13 : b.val[13]'(by omega) = 0#u8 := ht.1.1.1.1.1.1.1.2
      have h0and : (b.val[0]'(by omega)) &&& 1#u8 = 0#u8 := ht.1.1.1.1.1.1.2
      have hbe12 : _root_.Link.be16At (spec b.val) 12 = 0x0800 := by
        unfold _root_.Link.be16At _root_.Link.byteAt spec
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_map, List.getElem?_map,
          List.getElem?_eq_getElem (show 12 < b.val.length by omega),
          List.getElem?_eq_getElem (show 12 + 1 < b.val.length by omega),
          h12, h13]
        rfl
      have hcar : EthCarries b.val 0x0800 (b.val.drop 14) := by
        unfold EthCarries
        have hc := _root_.Link.Eth.carried_untagged (b := spec b.val)
          (by simp [spec]; omega) (by rw [hbe12]; decide) (by rw [hbe12]; decide)
        rw [hbe12] at hc
        simpa [spec, List.map_drop] using hc
      have hev : byte b.val 0 % 2 = 0 := by
        unfold byte
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        have hv := congrArg UScalar.val h0and
        rw [UScalar.val_and] at hv
        change (b.val[0]'(by omega)).val &&& 1 = 0 at hv
        rwa [Nat.and_one_is_mod] at hv
      exact ⟨hlen60, hcar, hev⟩
    · rw [ite_eq_right h1996] at hfast; cases Library.ok_inj hfast
  · rw [ite_eq_right h60] at hfast; cases Library.ok_inj hfast

private theorem be16_shift_or_val {hi lo : U8} {sh : U16}
    (hsh : (core.convert.num.FromU16U8.from hi) <<< 8#i32 = ok sh) :
    (sh ||| core.convert.num.FromU16U8.from lo).val = hi.val * 256 + lo.val := by
  change (sh ||| UScalar.cast .U16 lo).val = _
  change (UScalar.cast .U16 hi) <<< 8#i32 = ok sh at hsh
  obtain ⟨sh', hsh', _, hbv⟩ := LinkStationSend.ok_of_spec
    (U16.ShiftLeft_IScalar_spec (UScalar.cast .U16 hi) 8#i32 (by scalar_tac) (by scalar_tac))
  obtain rfl := Library.ok_inj (hsh.symm.trans hsh')
  have hi_lt : hi.val < 256 := by scalar_tac
  have lo_lt : lo.val < 256 := by scalar_tac
  have hi_c : (UScalar.cast .U16 hi).val = hi.val := by scalar_tac
  have lo_c : (UScalar.cast .U16 lo).val = lo.val := by scalar_tac
  have sh_v : sh.val = hi.val <<< 8 := by
    have h1 : sh.bv = (UScalar.cast .U16 hi).bv <<< (8 : Nat) := by simpa using hbv
    change sh.bv.toNat = hi.val <<< 8
    rw [h1, BitVec.toNat_shiftLeft, show (UScalar.cast .U16 hi).bv.toNat = hi.val from hi_c]
    rw [Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by change hi.val * 256 < 65536; omega)
  rw [UScalar.val_or, sh_v, lo_c, ← Nat.shiftLeft_add_eq_or_of_lt lo_lt, Nat.shiftLeft_eq]

private theorem be16At_spec_eq {bs : Octets} {off : Nat} (hlt : off + 1 < bs.length) :
    _root_.Link.be16At (spec bs) off =
      (bs[off]'(by omega)).val * 256 + (bs[off + 1]'hlt).val := by
  unfold _root_.Link.be16At _root_.Link.byteAt spec
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_map,
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hlt]
  rfl

private theorem slice_index_get {s : Slice U8} {i : Usize} {v : U8} (n : Nat) (hkn : i.val = n)
    (h : Slice.index_usize s i = ok v) :
    n < s.val.length ∧ s.val[n]? = some v := by
  unfold Slice.index_usize at h
  rw [Slice.getElem?_Usize_eq, hkn] at h
  cases hg : s.val[n]? with
  | none => rw [hg] at h; simp at h
  | some x =>
    rw [hg] at h; obtain rfl := Library.ok_inj h
    exact ⟨(List.getElem?_eq_some_iff.mp hg).1, rfl⟩

private theorem slice_range_from_val {s out : Slice U8} {start : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
      s { start := start } = ok out) :
    start.val ≤ s.val.length ∧ out.val = s.val.drop start.val := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index] at h
  split at h
  · obtain rfl := Library.ok_inj h
    exact ⟨‹_›, by simp [Slice.drop]⟩
  · simp at h

private theorem slice_range_val {s out : Slice U8} {start stop : Usize}
    (h : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      s { start := start, «end» := stop } = ok out) :
    start.val ≤ stop.val ∧ stop.val ≤ s.val.length ∧
      out.val = (s.val.drop start.val).take (stop.val - start.val) := by
  simp only [core.slice.index.Slice.index, core.slice.index.SliceIndexRangeUsizeSlice.index] at h
  split at h
  · rename_i hc
    obtain rfl := Library.ok_inj h
    refine ⟨hc.1, hc.2, ?_⟩
    simp [List.slice]
  · simp at h

private theorem arrive_short_client_facts {s : PLink} {b : Slice U8}
    {res : LinkEffect.ArriveOut memory.RouterLink (Std.Array U32 4#usize) (Std.Array Neighbour 8#usize)
      (Std.Array nd.Own 8#usize) (Std.Array nd.Neighbour6 8#usize) (Std.Array nd.Router6 2#usize)
      (Std.Array nd.Dest6 8#usize) (Std.Array Owed 8#usize) (Std.Array OwedUp 32#usize)}
    (hrun : Link.arrive_short Effect.Places.placesMem s b = ok res) :
    res = (.Done, s) ∨
    ∃ (source : Std.Array U8 6#usize) (kind : U16) (cast : fictionet_interface_packets.LinkCast)
      (data : Slice U8),
      Link.client Effect.Places.placesMem s source kind cast data = ok res ∧
      (kind = IPV4 ∨ kind = IPV6 ∨ kind = ARP → EthCarries b.val kind.val data.val) ∧
      (cast = .Unicast → byte b.val 0 % 2 = 0) := by
  have htake6 : ∀ {a0 a1 a2 a3 a4 a5 : U8},
      b.val[0]? = some a0 → b.val[1]? = some a1 → b.val[2]? = some a2 →
      b.val[3]? = some a3 → b.val[4]? = some a4 → b.val[5]? = some a5 →
      b.val.take 6 = (Std.Array.make 6#usize [a0, a1, a2, a3, a4, a5]).val := by
    intro a0 a1 a2 a3 a4 a5 r0 r1 r2 r3 r4 r5
    change _ = [a0, a1, a2, a3, a4, a5]
    apply List.ext_getElem?; intro i
    rcases i with _ | _ | _ | _ | _ | _ | i <;> simp [*]
  have hbind_lift : ∀ {α β : Type} {x : α} {f : α → Result β} {r : β},
      Std.bind (lift x) f = ok r → f x = ok r := fun h => by simpa [lift] using h
  unfold Link.arrive_short at hrun
  obtain ⟨ok_short, _, hrun⟩ := Library.bind_ok_inv hrun
  cases ok_short with
  | false =>
    rw [ite_eq_right Bool.false_ne_true] at hrun
    exact Or.inl (Library.ok_inj hrun).symm
  | true =>
    rw [ite_eq_left rfl] at hrun
    obtain ⟨b12, r12, hrun⟩ := Library.bind_ok_inv hrun
    replace hrun := hbind_lift hrun
    obtain ⟨sh12, hsh12, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨b13, r13, hrun⟩ := Library.bind_ok_inv hrun
    replace hrun := hbind_lift hrun; replace hrun := hbind_lift hrun
    obtain ⟨hlt12, hg12⟩ := slice_index_get 12 rfl r12
    obtain ⟨hlt13, hg13⟩ := slice_index_get 13 rfl r13
    have hbe12 : _root_.Link.be16At (spec b.val) 12 = (sh12 ||| core.convert.num.FromU16U8.from b13).val := by
      rw [be16At_spec_eq hlt13, be16_shift_or_val hsh12]
      have h1 : b.val[12]'(by omega) = b12 := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hg12])
      have h2 : b.val[13]'hlt13 = b13 := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt13, hg13])
      rw [h1, h2]
    by_cases htag : (sh12 ||| core.convert.num.FromU16U8.from b13) = 33024#u16
    · rw [ite_eq_left htag] at hrun
      obtain ⟨b14, r14, hrun⟩ := Library.bind_ok_inv hrun
      replace hrun := hbind_lift hrun
      obtain ⟨sh14, hsh14, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨b15, r15, hrun⟩ := Library.bind_ok_inv hrun
      replace hrun := hbind_lift hrun; replace hrun := hbind_lift hrun
      obtain ⟨vlan, hvlan, hrun⟩ := Library.bind_ok_inv hrun
      cases vlan with
      | true =>
        rw [ite_eq_left rfl] at hrun; exact Or.inl (Library.ok_inj hrun).symm
      | false =>
        rw [ite_eq_right Bool.false_ne_true] at hrun
        obtain ⟨b16, r16, hrun⟩ := Library.bind_ok_inv hrun
        replace hrun := hbind_lift hrun
        obtain ⟨sh16, hsh16, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨b17, r17, hrun⟩ := Library.bind_ok_inv hrun
        replace hrun := hbind_lift hrun; replace hrun := hbind_lift hrun
        obtain ⟨a0, r0, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨a1, r1, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨a2, r2, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨a3, r3, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨a4, r4, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨a5, r5, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨cast, hcast, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
        split at hrun
        · exact Or.inl (Library.ok_inj hrun).symm
        · obtain ⟨data, hdata, hclient⟩ := Library.bind_ok_inv hrun
          obtain ⟨h18le, hdatav⟩ := slice_range_from_val hdata
          obtain ⟨_, hg14⟩ := slice_index_get 14 rfl r14
          obtain ⟨hlt15, hg15⟩ := slice_index_get 15 rfl r15
          obtain ⟨_, hg16⟩ := slice_index_get 16 rfl r16
          obtain ⟨hlt17, hg17⟩ := slice_index_get 17 rfl r17
          have hbe14 : _root_.Link.be16At (spec b.val) 14 = (sh14 ||| core.convert.num.FromU16U8.from b15).val := by
            rw [be16At_spec_eq hlt15, be16_shift_or_val hsh14]
            have h1 : b.val[14]'(by omega) = b14 := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hg14])
            have h2 : b.val[15]'hlt15 = b15 := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt15, hg15])
            rw [h1, h2]
          have hbe16 : _root_.Link.be16At (spec b.val) 16 = (sh16 ||| core.convert.num.FromU16U8.from b17).val := by
            rw [be16At_spec_eq hlt17, be16_shift_or_val hsh16]
            have h1 : b.val[16]'(by omega) = b16 := Option.some.inj (by rw [← List.getElem?_eq_getElem (by omega), hg16])
            have h2 : b.val[17]'hlt17 = b17 := Option.some.inj (by rw [← List.getElem?_eq_getElem hlt17, hg17])
            rw [h1, h2]
          have hvid0 : _root_.Link.be16At (spec b.val) 14 % 4096 = 0 := by
            rw [LinkEffect.on_a_vlan_run] at hvlan
            have hnv := Library.ok_inj hvlan
            unfold LinkEthDecode.onVlan at hnv
            simp only [bne_eq_false_iff_eq] at hnv
            have hv := congrArg UScalar.val hnv
            rw [UScalar.val_and] at hv
            change (sh14 ||| core.convert.num.FromU16U8.from b15).val &&& (2 ^ 12 - 1) = 0 at hv
            rw [Nat.and_two_pow_sub_one_eq_mod] at hv
            rw [hbe14]; exact hv
          refine Or.inr ⟨_, _, cast, data, hclient, fun hkind => ?_, fun huni => ?_⟩
          · have hbounds : _root_.Link.Eth.minType ≤ (sh16 ||| core.convert.num.FromU16U8.from b17).val ∧
                (sh16 ||| core.convert.num.FromU16U8.from b17).val ≠ _root_.Link.Eth.tpidCTag := by
              rcases hkind with h1 | h1 | h1 <;> rw [h1]
              · simp [LinkEffect.ipv4_eq, _root_.Link.Eth.minType, _root_.Link.Eth.tpidCTag]
              · simp [LinkEffect.ipv6_eq, _root_.Link.Eth.minType, _root_.Link.Eth.tpidCTag]
              · simp [LinkEffect.arp_eq, _root_.Link.Eth.minType, _root_.Link.Eth.tpidCTag]
            unfold EthCarries
            have hc := _root_.Link.Eth.carried_priority (b := spec b.val)
              (by simp [spec]; change 18 ≤ b.val.length at h18le; omega) (by rw [hbe12, htag]; rfl) hvid0
              (by rw [hbe16]; exact hbounds.1) (by rw [hbe16]; exact hbounds.2)
            rw [hbe16] at hc; simpa [spec, hdatav, List.map_drop] using hc
          · subst huni
            exact byte0_even_of_take6
              (htake6 (slice_index_get 0 rfl r0).2 (slice_index_get 1 rfl r1).2 (slice_index_get 2 rfl r2).2
                (slice_index_get 3 rfl r3).2 (slice_index_get 4 rfl r4).2 (slice_index_get 5 rfl r5).2) hcast
    · rw [ite_eq_right htag] at hrun
      obtain ⟨a0, r0, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨a1, r1, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨a2, r2, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨a3, r3, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨a4, r4, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨a5, r5, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨cast, hcast, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      obtain ⟨_, _, hrun⟩ := Library.bind_ok_inv hrun
      split at hrun
      · exact Or.inl (Library.ok_inj hrun).symm
      · obtain ⟨data, hdata, hclient⟩ := Library.bind_ok_inv hrun
        obtain ⟨h14le, hdatav⟩ := slice_range_from_val hdata
        refine Or.inr ⟨_, _, cast, data, hclient, fun hkind => ?_, fun huni => ?_⟩
        · have hbounds : _root_.Link.Eth.minType ≤ (sh12 ||| core.convert.num.FromU16U8.from b13).val ∧
              (sh12 ||| core.convert.num.FromU16U8.from b13).val ≠ _root_.Link.Eth.tpidCTag := by
            rcases hkind with h1 | h1 | h1 <;> rw [h1]
            · simp [LinkEffect.ipv4_eq, _root_.Link.Eth.minType, _root_.Link.Eth.tpidCTag]
            · simp [LinkEffect.ipv6_eq, _root_.Link.Eth.minType, _root_.Link.Eth.tpidCTag]
            · simp [LinkEffect.arp_eq, _root_.Link.Eth.minType, _root_.Link.Eth.tpidCTag]
          unfold EthCarries
          have hc := _root_.Link.Eth.carried_untagged (b := spec b.val)
            (by simp [spec]; simp [LinkEffect.header_eq] at h14le; omega)
            (by rw [hbe12]; exact hbounds.1) (by rw [hbe12]; exact hbounds.2)
          rw [hbe12] at hc; simpa [spec, hdatav, LinkEffect.header_eq, List.map_drop] using hc
        · subst huni
          exact byte0_even_of_take6
            (htake6 (slice_index_get 0 rfl r0).2 (slice_index_get 1 rfl r1).2 (slice_index_get 2 rfl r2).2
              (slice_index_get 3 rfl r3).2 (slice_index_get 4 rfl r4).2 (slice_index_get 5 rfl r5).2) hcast

private theorem decodeAt_typed_facts {s : PLink} {b sub : Slice U8}
    {frame : fictionet_proto_link.ethernet.Frame} {kind : U16} {span : fictionet_codec.parse.Span}
    {cast : fictionet_interface_packets.LinkCast}
    (hdec : LinkEffect.decodeAt Effect.Places.placesMem s b = ok (.Ok frame))
    (huntagged : LinkEthDecode.onVlan frame.tag = false)
    (hcast : cast_of frame.destination = ok cast)
    (hpay : frame.payload = .Typed kind span)
    (hsub : core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice U8)
      b { start := span.start, «end» := span.end } = ok sub) :
    (kind = IPV4 ∨ kind = IPV6 ∨ kind = ARP → EthCarries b.val kind.val sub.val) ∧
    (cast = .Unicast → byte b.val 0 % 2 = 0) := by
  unfold LinkEffect.decodeAt at hdec
  obtain ⟨longest, hlong, hdec_up⟩ := Library.bind_ok_inv hdec
  have hwide := LinkEffect.longestAt_envelope hlong
  obtain ⟨out, hout, hrec⟩ := LinkEthDecode.ethDecodeUpTo b longest hwide
  obtain rfl := Library.ok_inj (hdec_up.symm.trans hout)
  obtain ⟨_, _, hsubv⟩ := slice_range_val hsub
  have hrec' : _root_.Link.Eth.Receives (spec b.val) (.ok (LinkEthDecode.frameOf b.val frame)) := hrec
  have hnovlan : (LinkEthDecode.frameOf b.val frame).NoVlan := LinkEthDecode.noVlan_iff.mpr huntagged
  have hpay' : (LinkEthDecode.frameOf b.val frame).payload = .typed kind.val (spec sub.val) := by
    simp only [LinkEthDecode.frameOf, LinkEthDecode.payloadOf, hpay, LinkEthDecode.span, spec, hsubv,
      List.map_take, List.map_drop]; rfl
  constructor
  · intro hkind
    have hnot_tag : kind.val ≠ _root_.Link.Eth.tpidCTag := by
      rcases hkind with h1 | h1 | h1 <;> rw [h1]
      · simp [LinkEffect.ipv4_eq, _root_.Link.Eth.tpidCTag]
      · simp [LinkEffect.ipv6_eq, _root_.Link.Eth.tpidCTag]
      · simp [LinkEffect.arp_eq, _root_.Link.Eth.tpidCTag]
    exact _root_.Link.Eth.carried_iff.mpr ⟨LinkEthDecode.frameOf b.val frame, hrec', hnovlan, hpay', hnot_tag⟩
  · intro huni; subst huni
    obtain ⟨out', hout', hres'⟩ := LinkEthDecode.decode_up_to_refines b longest
    obtain rfl := Library.ok_inj (hdec_up.symm.trans hout')
    have hlen60 : 60 ≤ b.val.length := by
      by_contra hlt
      split at hres'
      · simp [LinkEthDecode.resultOf] at hres'
      · simp [LinkEthDecode.resultOf, _root_.Link.Eth.decodeFor, _root_.Link.Eth.decodeLeast,
          _root_.Link.Eth.minFrameNoFcs, show b.val.length < 60 by omega] at hres'
    have hdst_eq : LinkEthDecode.mac frame.destination = _root_.Link.Eth.macAt (spec b.val) 0 := by
      split at hres'
      · simp [LinkEthDecode.resultOf] at hres'
      · have h1 : Except.ok (LinkEthDecode.frameOf b.val frame) =
            _root_.Link.Eth.decodeFor .envelope false (spec b.val) := hres'
        by_cases ht : _root_.Link.be16At (spec b.val) 12 = 0x8100
        · rw [LinkEthFacts.taggedOpen _ (by simp [spec]; omega) ht] at h1
          dsimp only at h1
          split at h1
          · cases h1
          · cases hc : LinkEthFacts.client (spec b.val) 18 (_root_.Link.be16At (spec b.val) 16) <;>
              simp [hc, Except.map, LinkEthDecode.frameOf] at h1
            exact h1.1
        · rw [LinkEthFacts.untaggedOpen _ (by simp [spec]; omega) ht] at h1
          cases hc : LinkEthFacts.client (spec b.val) 14 (_root_.Link.be16At (spec b.val) 12) <;>
            simp [hc, Except.map, LinkEthDecode.frameOf] at h1
          exact h1.1
    have hev := cast_of_unicast_even hcast
    have h0 : (LinkEthDecode.mac frame.destination)[0] = (_root_.Link.Eth.macAt (spec b.val) 0)[0] := by
      rw [hdst_eq]
    simp only [LinkEthDecode.mac, _root_.Link.Eth.macAt, Vector.getElem_ofFn, Nat.zero_add,
      spec, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem (show 0 < b.val.length by omega)] at h0
    have h0' : (frame.destination.val.getD 0 0#u8).val = (b.val[0]'(by omega)).val := by
      simpa [_root_.Link.ofWire] using congrArg UInt8.toNat h0
    unfold byte
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some, ← h0']
    exact hev

/-! ## 2. `Link::client` and `places_arrive_eth` -/

private theorem places_client_eth_preserves {R : Type} {p : Nat} {set : PortSet} {v : View R}
    {s s' : PLink} {f : Octets} {source : Std.Array U8 6#usize} {kind : U16}
    {cast : fictionet_interface_packets.LinkCast} {data : Slice U8}
    {arr : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    (h : PlacesLinkStateRel p set v s) (heth : s.medium = .Ethernet) (hnow : s.now.val = v.ms)
    (hheard : (p, f) ∈ v.heard)
    (hcar : kind = IPV4 ∨ kind = IPV6 ∨ kind = ARP → EthCarries f kind.val data.val)
    (huni : cast = .Unicast → byte f 0 % 2 = 0)
    (hpre_fn : kind = IPV6 → 1280 ≤ s.device_mtu.val → 60 ≤ f.length → EthConflictsPrefix p v f)
    (hother_false : kind ≠ IPV6 → ∀ a, v.conflicts p f a = false)
    (hrun : Link.client Effect.Places.placesMem s source kind cast data = ok (arr, s')) :
    ArrivalPayload set f arr ∧
    PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)], failed := v.failed ++ readFailed v p set f } s' := by
  have hwrap_f : ∀ {l : PLink}, PlacesLinkStateRel p set v l → l.medium = .Ethernet →
      (∀ a, v.conflicts p f a = false) →
      PlacesLinkStateRel p set { v with owed := v.owed ++ [(p, f)], failed := v.failed ++ readFailed v p set f } l :=
    fun hl hle hf => placesLinkStateRel_readFailed_append_of_false (placesLinkStateRel_owed_append f hl) hle hf
  have hset_eth : set.device.medium = .Ethernet := by
    rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, _⟩
    · rw [heth] at hip; cases hip
    · exact hdev
  unfold Link.client at hrun
  obtain ⟨sh, hsh, hrun⟩ := Library.bind_ok_inv hrun
  cases sh with
  | true =>
    simp only [↓reduceIte] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
    have hk4 : kind = IPV4 := by
      unfold Link.sent_here at hsh
      obtain ⟨b, _, hsh⟩ := Library.bind_ok_inv hsh
      cases b with
      | false => rw [ite_eq_right Bool.false_ne_true] at hsh; cases Library.ok_inj hsh
      | true =>
        rw [ite_eq_left rfl] at hsh
        by_cases h4 : kind = IPV4
        · exact h4
        · rw [ite_eq_right h4] at hsh; cases Library.ok_inj hsh
    have hne6 : kind ≠ IPV6 := by rw [hk4]; simp [LinkEffect.ipv4_eq, LinkEffect.ipv6_eq]
    exact ⟨trivial, hwrap_f h heth (hother_false hne6)⟩
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hrun
    obtain ⟨oin, hin, hrun⟩ := Library.bind_ok_inv hrun
    obtain ⟨oin', hin'⟩ := LinkLayerEthArrive.input_of_spec kind cast data
    obtain rfl := Library.ok_inj (hin.symm.trans hin'.run)
    by_cases hk4 : kind = IPV4
    · rw [hin'.ipv4 hk4] at hrun; dsimp only at hrun
      have hne6 : kind ≠ IPV6 := by rw [hk4]; simp [LinkEffect.ipv4_eq, LinkEffect.ipv6_eq]
      rw [ite_eq_right hne6] at hrun
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
      refine ⟨Or.inr ⟨hset_eth, ⟨data.val, ?_, List.prefix_refl _⟩, huni⟩, hwrap_f h heth (hother_false hne6)⟩
      have hc := hcar (Or.inl hk4)
      rw [hk4, LinkEffect.ipv4_eq] at hc; exact hc
    · by_cases hk6 : kind = IPV6
      · rw [hin'.ipv6 hk6] at hrun; dsimp only at hrun
        rw [ite_eq_left hk6] at hrun
        obtain ⟨dis, hdis, hrun⟩ := Library.bind_ok_inv hrun
        cases dis with
        | true =>
          simp only [↓reduceIte] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
          exact ⟨trivial, hwrap_f h heth (conflicts_false_of_ipv6_disabled h heth hdis)⟩
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hrun
          obtain ⟨⟨cons, s1⟩, hdisc, hrun⟩ := Library.bind_ok_inv hrun
          simp only [Std.uncurry_apply_pair] at hrun
          have hc6 : EthCarries f 0x86dd data.val := by
            have hc := hcar (Or.inr (Or.inl hk6)); rw [hk6, LinkEffect.ipv6_eq] at hc; exact hc
          obtain ⟨hs1, _, _⟩ := places_discovery_eth_preserves h heth hnow (hpre_fn hk6) hheard hc6 hdisc
          cases cons with
          | true =>
            simp only [↓reduceIte] at hrun; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
            exact ⟨trivial, hs1⟩
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hrun
            obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
            refine ⟨Or.inr ⟨hset_eth, ⟨data.val, hc6, List.prefix_refl _⟩, fun hm => ?_⟩, hs1⟩
            cases cast with
            | Unicast => exact huni rfl
            | Multicast | Broadcast => cases hm
      · rw [hin'.other hk4 hk6] at hrun; dsimp only at hrun
        by_cases hka : kind = ARP
        · rw [ite_eq_left hka] at hrun
          obtain ⟨s1, haf, hrun⟩ := Library.bind_ok_inv hrun
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
          have hca : EthCarries f 0x0806 data.val := by
            have hc := hcar (Or.inr (Or.inr hka)); rw [hka, LinkEffect.arp_eq] at hc; exact hc
          obtain ⟨hs1, hs1_eth, _⟩ := places_arp_frame_eth_preserves h heth hheard hca haf
          exact ⟨trivial, placesLinkStateRel_readFailed_append_of_false hs1 hs1_eth (hother_false hk6)⟩
        · rw [ite_eq_right hka] at hrun
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj hrun
          exact ⟨trivial, hwrap_f h heth (hother_false hk6)⟩

/-- Ethernet `Link::arrive` containment theorem for router `Places` links. -/
theorem places_arrive_eth {R : Type} {p : Nat} {set : PortSet} {v : View R} {l : PLink}
    (now : U64) (wire : fictionet_interface_frames.Wire (Slice U8)) (more : List Octets)
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hms : now.val = v.ms)
    (hcom : v.coming p = wire.bytes.val :: more) :
    ∃ arr l',
      fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l now wire = ok (arr, l') ∧
      ArrivalPayload set wire.bytes.val arr ∧
      PlacesLinkStateRel p set
        { v with
          coming := Function.update v.coming p more
          heard := v.heard ++ [(p, wire.bytes.val)]
          owed := v.owed ++ [(p, wire.bytes.val)]
          failed := v.failed ++ readFailed v p set wire.bytes.val } l' := by
  have _ := hcom
  obtain ⟨arr, l', harr, _, _⟩ := Top.places_arrive_ok l now wire.bytes h.inv h.extra.hint_at_lt
  refine ⟨arr, l', harr, ?_⟩
  let vH : View R :=
    { v with
      coming := Function.update v.coming p more
      heard := v.heard ++ [(p, wire.bytes.val)] }
  have hrf_eq : readFailed vH p set wire.bytes.val = readFailed v p set wire.bytes.val := rfl
  have hvH_ms : vH.ms = v.ms := rfl
  have hheard : (p, wire.bytes.val) ∈ vH.heard := List.mem_append_right _ List.mem_cons_self
  have hrelH : PlacesLinkStateRel p set vH l := placesLinkStateRel_heard_append more wire.bytes.val h
  have hwrapH_f : ∀ {l1 : PLink}, PlacesLinkStateRel p set vH l1 → l1.medium = .Ethernet →
      (∀ a, vH.conflicts p wire.bytes.val a = false) →
      PlacesLinkStateRel p set
        { v with
          coming := Function.update v.coming p more
          heard := v.heard ++ [(p, wire.bytes.val)]
          owed := v.owed ++ [(p, wire.bytes.val)]
          failed := v.failed ++ readFailed v p set wire.bytes.val } l1 :=
    fun hl1 hle hf => placesLinkStateRel_readFailed_append_of_false (placesLinkStateRel_owed_append wire.bytes.val hl1) hle hf
  have hset_eth : set.device.medium = .Ethernet := by
    rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, _⟩
    · rw [heth] at hip; cases hip
    · exact hdev
  cases LinkEffect.arrive_to_run Effect.Places.placesMem l now wire (arr, l') harr with
  | overLimitIp _ hip _ | ip _ hip _ _ => rw [heth] at hip; cases hip
  | overLimitEth _ _ _ hover =>
    exfalso
    have hmax := (h.own_inv heth).receive_limit_eq
    rw [hmax] at hover
    exact LinkEffect.slice_len_not_gt_max wire.bytes hover
  | fast4 htime _ hadv _ hfast hdata =>
    obtain ⟨hs1, hs1_eth, _⟩ := places_advance_eth_preserves hrelH heth (hvH_ms.symm ▸ hms) htime hadv
    obtain ⟨_, hcar, hev⟩ := unicast4_here_facts hfast
    obtain ⟨_, hdatav⟩ := slice_range_from_val hdata
    rw [LinkEffect.header_eq] at hdatav
    exact ⟨Or.inr ⟨hset_eth, ⟨wire.bytes.val.drop 14, hcar, by rw [hdatav]; exact List.prefix_refl _⟩,
      fun _ => hev⟩, hwrapH_f hs1 hs1_eth (conflicts_false_of_ethCarries_ne hcar (by decide))⟩
  | short htime _ hadv _ _ hshort_len hshort =>
    obtain ⟨hs1, hs1_eth, hs1_now⟩ := places_advance_eth_preserves hrelH heth (hvH_ms.symm ▸ hms) htime hadv
    have hlt60 : wire.bytes.val.length < 60 := by
      have : wire.bytes.val.length < MIN_FRAME.val := hshort_len
      rwa [LinkEffect.min_frame_eq] at this
    have hconf_f : ∀ a, vH.conflicts p wire.bytes.val a = false := conflicts_false_of_short hlt60
    rcases arrive_short_client_facts hshort with heq | ⟨source, kind, cast, data, hclient, hcar, huni⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
      exact ⟨trivial, hwrapH_f hs1 hs1_eth hconf_f⟩
    · have hc := places_client_eth_preserves hs1 hs1_eth hs1_now hheard hcar huni
        (fun _ _ h60 => absurd h60 (by omega))
        (fun _ => hconf_f) hclient
      rw [hrf_eq] at hc; exact hc
  | eth htime _ hadv _ hethRun _ hlong =>
    obtain ⟨hs1, hs1_eth, hs1_now⟩ := places_advance_eth_preserves hrelH heth (hvH_ms.symm ▸ hms) htime hadv
    have h60 : 60 ≤ wire.bytes.val.length := by
      have hnot : ¬ wire.bytes.val.length < MIN_FRAME.val := hlong
      rw [LinkEffect.min_frame_eq] at hnot; scalar_tac
    cases hethRun with
    | decodeErr hdec =>
      exact ⟨trivial, hwrapH_f hs1 hs1_eth (conflicts_false_of_decodeErr hs1 hs1_eth h60 hdec)⟩
    | tagged hdec htag =>
      exact ⟨trivial, hwrapH_f hs1 hs1_eth (conflicts_false_of_tagged hdec htag)⟩
    | otherUnicast hdec _ huni hne =>
      exact ⟨trivial, hwrapH_f hs1 hs1_eth (conflicts_false_of_otherUnicast hs1 hs1_eth hdec huni hne)⟩
    | llc hdec _ _ _ _ hllc =>
      exact ⟨trivial, hwrapH_f hs1 hs1_eth (conflicts_false_of_llc hdec hllc)⟩
    | client hdec huntagged hcast hneq hrec hpay hsub hclient =>
      obtain ⟨hcar, huni⟩ := decodeAt_typed_facts hdec huntagged hcast hpay hsub
      have hc := places_client_eth_preserves hs1 hs1_eth hs1_now hheard hcar huni
        (fun _ hmtu1280 _ => ethConflictsPrefix_of_client hs1 hs1_eth hdec hcast hneq hrec hmtu1280)
        (fun hne6 => conflicts_false_of_typed_ne_ipv6 hdec hpay hne6) hclient
      rw [hrf_eq] at hc; exact hc

/-- Two-way agreement between `View.conflicts` and `Link::arrive` for an own
IPv6 address under Duplicate Address Detection on an Ethernet router link:
`v.conflicts p wire.bytes.val a = true` holds if and only if `Link::arrive`
marks that address `OwnState.Duplicate`. -/
theorem places_arrive_eth_conflicts_iff
    {R : Type} {p : Nat} {set : PortSet} {v : View R} {l l' : PLink}
    {now : U64} {wire : fictionet_interface_frames.Wire (Slice U8)}
    {arr : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    {more : List Octets} {j : Nat} {o : nd.Own}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hms : now.val = v.ms)
    (hcom : v.coming p = wire.bytes.val :: more)
    (harr : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l now wire = ok (arr, l'))
    (hj : j < l.nd.own_len.val) (hget : l.nd.own.val[j]? = some o) (hst : o.state = .Tentative)
    (hfresh : o.dad.sent ≠ 0#u32 → v.ms < o.last.val + 1000) :
    let a := (core.num.U128.to_be_bytes o.address).val
    v.underTest p a = true ∧
    (∃ j' < l'.nd.own_len.val, ∃ o', l'.nd.own.val[j']? = some o' ∧ o'.address = o.address) ∧
    ∀ j' < l'.nd.own_len.val, ∀ o', l'.nd.own.val[j']? = some o' → o'.address = o.address →
      (v.conflicts p wire.bytes.val a = true ↔ o'.state = .Duplicate) := by
  intro a
  have hu := h.untested_inv heth
  have hnf : (p, a) ∉ v.failed := hu.non_duplicate_not_failed j hj o hget (by rw [hst]; simp)
  have hut : v.underTest p a = true := by
    unfold View.underTest
    rw [show (!v.failed.contains (p, a)) = true by simp [hnf], Bool.true_and]
    by_cases h0 : o.dad.sent = 0#u32
    · have hnt : (v.tested.any fun t => t.1 == p && t.2.1 == a) = false := by
        apply List.any_eq_false.mpr; intro t ht; simp only [Bool.and_eq_true, beq_iff_eq, not_and]
        intro h1 h2
        exact absurd h0 (hu.tested_nonce_eq j hj o hget hst t.2.2.1 t.2.2.2
          (by rcases t with ⟨x1, x2, x3, x4⟩; dsimp only at h1 h2 ⊢; rw [h1, h2] at ht; exact ht)).1
      simp only [hnt, Bool.false_eq_true, ↓reduceIte]
      simp [a, hu.tentative_untested j hj o hget hst h0]
    · have hmem := hu.tentative_tested j hj o hget hst h0
      have hlt1000 := hfresh h0
      have hyt : (v.tested.any fun t => t.1 == p && t.2.1 == a) = true :=
        List.any_eq_true.mpr ⟨(_, _, o.last.val, nonceOpt o.nonce), hmem, by simp [a]⟩
      simp only [hyt, ↓reduceIte]
      exact List.any_eq_true.mpr ⟨(_, _, o.last.val, nonceOpt o.nonce), hmem, by simp [a, hlt1000]⟩
  obtain ⟨arr1, l1', harr1, _, hrel'⟩ := places_arrive_eth now wire more h heth hms hcom
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (harr.symm.trans harr1)
  have hset_eth : set.device.medium = .Ethernet := by
    rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, _⟩
    · rw [heth] at hip; cases hip
    · exact hdev
  have heth' : l'.medium = .Ethernet := by
    rcases hrel'.medium_eq with ⟨_, hdev⟩ | ⟨hm', _, _⟩
    · rw [hset_eth] at hdev; cases hdev
    · exact hm'
  have hna : o.anycast = false := (h.own_inv heth).tentative_non_anycast j hj o hget hst
  have ha_own : a ∈ v.own p := (h.own_inv heth).v6_own j hj o hget hna
  obtain ⟨j0, hj0, o0, hget0, haddr0, _⟩ :=
    (hrel'.own_inv heth').v6_mem (core.num.U128.to_be_bytes o.address) ha_own
  rw [AddressOctets.u128_from_to] at haddr0
  refine ⟨hut, ⟨j0, hj0, o0, hget0, haddr0⟩, fun j' hj' o' hget' haddr' => ?_⟩
  have hmem_rf_iff : (p, a) ∈ readFailed v p set wire.bytes.val ↔ v.conflicts p wire.bytes.val a = true := by
    unfold readFailed; rw [hset_eth]
    constructor
    · intro hmem
      obtain ⟨x, hx, heq⟩ := List.mem_map.mp hmem
      have hxa : x = a := (Prod.mk.inj heq).2
      subst hxa; exact (Bool.and_eq_true _ _).mp (List.mem_filter.mp hx).2 |>.2
    · intro hconf
      exact List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha_own, by simp [hut, hconf]⟩, rfl⟩
  constructor
  · intro hconf
    have hfail' : (p, (core.num.U128.to_be_bytes o'.address).val) ∈ v.failed ++ readFailed v p set wire.bytes.val := by
      rw [haddr']; exact List.mem_append_right _ (hmem_rf_iff.mpr hconf)
    by_contra hndup
    exact (hrel'.untested_inv heth').non_duplicate_not_failed j' hj' o' hget' hndup hfail'
  · intro hdup
    have hfail' : (p, a) ∈ v.failed ++ readFailed v p set wire.bytes.val := by
      dsimp only [a]; rw [← haddr']; exact ((hrel'.untested_inv heth').duplicate_failed j' hj' o' hget' hdup).2
    exact hmem_rf_iff.mp ((List.mem_append.mp hfail').resolve_left hnf)

/-- Companion to `places_arrive_eth_conflicts_iff` for non-tentative own IPv6
unicast addresses on an Ethernet router link: `v.underTest` is `false`, an
already-`Assigned` address is never marked `Duplicate` by `Link::arrive`, and
an already-`Duplicate` address stays `Duplicate`. -/
theorem places_arrive_eth_non_tentative
    {R : Type} {p : Nat} {set : PortSet} {v : View R} {l l' : PLink}
    {now : U64} {wire : fictionet_interface_frames.Wire (Slice U8)}
    {arr : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8))
      fictionet_interface_frames.Device}
    {more : List Octets} {j : Nat} {o : nd.Own}
    (h : PlacesLinkStateRel p set v l) (heth : l.medium = .Ethernet) (hms : now.val = v.ms)
    (hcom : v.coming p = wire.bytes.val :: more)
    (harr : fictionet_layer_link.Link.Insts.Fictionet_coreLayerTakesAWireSharedASliceU8ToIpSharedASliceU8DeviceTakenFrameU32DeviceSendRefusalTuple.arrive
        Effect.Places.placesMem l now wire = ok (arr, l'))
    (hj : j < l.nd.own_len.val) (hget : l.nd.own.val[j]? = some o)
    (hna : o.anycast = false) (hnt : o.state ≠ .Tentative) :
    let a := (core.num.U128.to_be_bytes o.address).val
    v.underTest p a = false ∧
    ∀ j' < l'.nd.own_len.val, ∀ o', l'.nd.own.val[j']? = some o' → o'.address = o.address →
      (o.state = .Assigned → o'.state ≠ .Duplicate) ∧ (o.state = .Duplicate → o'.state = .Duplicate) := by
  intro a
  obtain ⟨arr1, l1', harr1, _, hrel'⟩ := places_arrive_eth now wire more h heth hms hcom
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (harr.symm.trans harr1)
  have hset_eth : set.device.medium = .Ethernet := by
    rcases h.medium_eq with ⟨hip, _⟩ | ⟨_, hdev, _⟩
    · rw [heth] at hip; cases hip
    · exact hdev
  have heth' : l'.medium = .Ethernet := by
    rcases hrel'.medium_eq with ⟨_, hdev⟩ | ⟨hm', _, _⟩
    · rw [hset_eth] at hdev; cases hdev
    · exact hm'
  cases hst : o.state with
  | Tentative => exact absurd hst hnt
  | Assigned =>
    have hut : v.underTest p a = false := assigned_non_anycast_not_underTest h heth hj hget hst hna
    refine ⟨hut, fun j' hj' o' hget' haddr' => ⟨fun _ hdup => ?_, fun hc => by cases hc⟩⟩
    have hfail' : (p, a) ∈ v.failed ++ readFailed v p set wire.bytes.val := by
      dsimp only [a]; rw [← haddr']; exact ((hrel'.untested_inv heth').duplicate_failed j' hj' o' hget' hdup).2
    rcases List.mem_append.mp hfail' with hf | hrf
    · exact (h.untested_inv heth).non_duplicate_not_failed j hj o hget (by rw [hst]; simp) hf
    · exact assigned_not_mem_readFailed h heth hj hget hst hrf
  | Duplicate =>
    have hfail : (p, a) ∈ v.failed := ((h.untested_inv heth).duplicate_failed j hj o hget hst).2
    have hut : v.underTest p a = false := by
      unfold View.underTest; simp [hfail]
    refine ⟨hut, fun j' hj' o' hget' haddr' => ⟨fun hc => (by cases hc), fun _ => ?_⟩⟩
    by_contra hndup
    exact (hrel'.untested_inv heth').non_duplicate_not_failed j' hj' o' hget' hndup
      (by rw [haddr']; exact List.mem_append_left _ hfail)

end RouterProofs.Contained.Link
