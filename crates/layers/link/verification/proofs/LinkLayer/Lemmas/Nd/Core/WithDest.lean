import LinkLayer.Effect.Nd.DrawNonceFrom
import LinkLayer.Effect.Schedule
import LinkLayer.Lemmas.Nd.Core.WithDest.Dest
import LinkLayer.Effect.Constants

/-! # `wrapping6`, own-address withdrawal/installation, and timer helpers -/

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

/-- Loop invariant for `Link.wrapping6_loop`: reads 16 big-endian bytes at `HEADER + 24 = 38`,
zero-padding any out-of-bounds indices. -/
theorem wrapping6_loop_spec (out : Slice U8) :
    ∀ (k : Nat) (i : Usize) (acc : U128),
      16 - i.val = k → i.val ≤ 16 → acc.val < 256 ^ i.val →
      ∃ r, Link.wrapping6_loop out acc i = ok r ∧
        r.val = acc.val * 256 ^ k +
          Wire.beNat ((List.range k).map fun j => out.val.getD (38 + i.val + j) 0#u8) := by
  intro k
  induction k with
  | zero =>
    intro i acc hk hi _
    have hi16 : i = 16#usize := UScalar.eq_of_val_eq (by have : (16#usize).val = 16 := rfl; omega)
    rw [hi16, Link.wrapping6_loop]; simp [Wire.beNat]
  | succ k ih =>
    intro i acc hk hi hacc
    have hilt : i < 16#usize := by scalar_tac
    have h14 : HEADER = 14#usize := by simp [LinkEffect.header_eq]
    have h38 : HEADER + 24#usize = ok 38#usize := by
      have hsp := Usize.add_spec (x := HEADER) (y := 24#usize) (by rw [h14]; scalar_tac)
      obtain ⟨r, hr, hrv⟩ := LinkStationSend.ok_of_spec hsp
      have : r = 38#usize := UScalar.eq_of_val_eq (by rw [hrv, h14]; rfl)
      rwa [this] at hr
    obtain ⟨at1, hat1, hat1v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := 38#usize) (y := i) (by scalar_tac))
    have hat1v' : at1.val = 38 + i.val := by simpa using hat1v
    let bval := out.val.getD (38 + i.val) 0#u8
    have hbyte : (if at1 < Slice.len out then Slice.index_usize out at1 else ok 0#u8) = ok bval := by
      by_cases hlt : at1 < Slice.len out
      · have hlt_nat : 38 + i.val < out.val.length := by rw [← hat1v']; simpa [Slice.length] using hlt
        rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]
        obtain ⟨x, hx, hxv⟩ := LinkStationSend.ok_of_spec
          (Slice.index_usize_spec out at1 (by simp [Slice.length]; rw [hat1v']; exact hlt_nat))
        rw [hx]; congr 1
        dsimp only [bval]; rw [LinkStationSend.getD_eq _ _ _ hlt_nat, hxv]; congr 1
      · have hge_nat : out.val.length ≤ 38 + i.val := by
          rw [← hat1v']; have h1 : ¬ (at1.val < out.val.length) := fun hc => hlt (by simpa [Slice.length] using hc); omega
        rw [ite_eq_right_of_eq_false _ _ (eq_false hlt)]
        dsimp only [bval]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge_nat]
    have hshl : ∃ s1 : U128, acc <<< 8#i32 = ok s1 ∧ s1.val = acc.val * 256 := by
      obtain ⟨s1, hs1, hs1v, _⟩ := LinkStationSend.ok_of_spec
        (U128.ShiftLeft_IScalar_spec (x := acc) (y := 8#i32) (by decide) (by decide))
      refine ⟨s1, hs1, ?_⟩
      have hpow : acc.val * 256 < U128.size := by
        have h1 : 256 ^ i.val * 256 ≤ 256 ^ 16 := by
          have : i.val + 1 ≤ 16 := by omega
          calc 256 ^ i.val * 256 = 256 ^ (i.val + 1) := by rw [Nat.pow_succ]
            _ ≤ 256 ^ 16 := Nat.pow_le_pow_right (by omega) this
        have h2 : (256 : Nat) ^ 16 = U128.size := by
          simp [U128.size, U128.numBits, UScalarTy.numBits]
        omega
      have hval : s1.val = (acc.val <<< 8) % U128.size := by
        simpa [U128.size, UScalar.size, UScalarTy.numBits] using hs1v
      rw [hval, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hpow]
    obtain ⟨s1, hs1, hs1v⟩ := hshl
    let b128 : U128 := UScalar.cast .U128 bval
    have hb128 : b128.val = bval.val := by
      rw [UScalar.cast_val_eq]
      have := bval.hBounds
      simp [UScalarTy.numBits] at this ⊢; omega
    have hor : (s1 ||| b128).val = acc.val * 256 + bval.val := by
      rw [UScalar.val_or, hs1v, hb128]
      have hlt : bval.val < 2 ^ 8 := bval.hBounds
      rw [show (256 : Nat) = 2 ^ 8 by decide, ← Nat.shiftLeft_eq]
      exact (Nat.shiftLeft_add_eq_or_of_lt hlt acc.val).symm
    obtain ⟨i5, hi5, hi5v⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    have hi5v' : i5.val = i.val + 1 := by simpa using hi5v
    have hacc1 : (s1 ||| b128).val < 256 ^ i5.val := by
      rw [hor, hi5v', Nat.pow_succ]
      have hlt : bval.val < 256 := bval.hBounds
      have hmul : acc.val * 256 + 256 ≤ 256 ^ i.val * 256 := by
        have : acc.val + 1 ≤ 256 ^ i.val := by omega
        calc acc.val * 256 + 256 = (acc.val + 1) * 256 := by omega
          _ ≤ 256 ^ i.val * 256 := Nat.mul_le_mul_right 256 this
      omega
    obtain ⟨r, hr, hrv⟩ := ih i5 (s1 ||| b128) (by omega) (by omega) hacc1
    refine ⟨r, ?_, ?_⟩
    · rw [Link.wrapping6_loop]
      simp only [hilt, ↓reduceIte, h38, hat1, hbyte, hs1, lift, hi5, Std.bind_ok]
      exact hr
    · have hmap : ((List.range (k + 1)).map fun j => out.val.getD (38 + i.val + j) 0#u8) =
          bval :: ((List.range k).map fun j => out.val.getD (38 + i5.val + j) 0#u8) := by
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        refine congrArg₂ List.cons (by simp [bval]) ?_
        apply List.map_congr_left; intro j _
        simp only [Function.comp_apply, hi5v']; congr 1; omega
      rw [hmap, Wire.beNat_cons, hrv, hor, Nat.add_mul, Nat.mul_assoc, ← Nat.pow_succ']
      rw [List.length_map, List.length_range, show k.succ = k + 1 from rfl]; omega

/-- `Link.wrapping6_loop out 0 0` extracts the IPv6 destination address at IPv6 header offset 24
(Ethernet frame offset 38), matching `ip6At ((out.val.drop 14).map ofWire) 24`. -/
theorem wrapping6_dst_spec (out : Slice U8) :
    ∃ dst, Link.wrapping6_loop out 0#u128 0#usize = ok dst ∧
      ip6Of dst = _root_.Link.Nd.ip6At ((out.val.drop 14).map _root_.Link.ofWire) 24 := by
  obtain ⟨r, hr, hrv⟩ := wrapping6_loop_spec out 16 0#usize 0#u128 rfl (by decide) (by decide)
  refine ⟨r, hr, ?_⟩
  simp only [show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl,
    Nat.zero_mul, Nat.zero_add, Nat.add_zero] at hrv
  let bs := (List.range 16).map fun j => out.val.getD (38 + j) 0#u8
  have hbytes : Wire.beBytes 16 r.val = bs := by
    rw [hrv]
    have h := Wire.beBytes_beNat bs
    have hl : bs.length = 16 := by simp [bs]
    rwa [hl] at h
  apply Vector.ext
  intro j hj
  have h1 : (ip6Of r)[j] = _root_.Link.ofWire (Wire.byte (r.val / 256 ^ (15 - j))) := by
    simpa [ip6Of, bytes16] using LinkNdHostRfc.addr_get r.val j hj
  rw [h1]
  have hget := Wire.beBytes_getElem? 16 r.val j hj
  rw [hbytes] at hget
  have hget2 : bs[j]? = some (out.val.getD (38 + j) 0#u8) := by
    simp only [bs, List.getElem?_map, List.getElem?_range hj, Option.map_some]
  rw [hget2] at hget
  have hbeq : Wire.byte (r.val / 256 ^ (15 - j)) = out.val.getD (38 + j) 0#u8 := Option.some.inj hget.symm
  rw [hbeq]
  simp only [_root_.Link.Nd.ip6At, Vector.getElem_ofFn, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_drop, show 14 + (24 + j) = 38 + j by omega]
  cases out.val[38 + j]? with
  | none => rfl
  | some b => rfl

/-- Loop invariant for `discovery.Link.withdraw_own_loop`: shifts `t[at+1 .. i)` left by 1 into
`t[at .. i-1)`, leaving indices `< at` and `≥ i` untouched. -/
theorem withdraw_own_loop_spec (i : Usize) (hi : i.val ≤ 4) :
    ∀ (k : Nat) (at' : Usize) (cur : Std.Array nd.Own 4#usize),
      i.val - 1 - at'.val = k → at'.val < i.val →
      ∃ t', discovery.Link.withdraw_own_loop lm.mem cur i at' = ok t' ∧
        (∀ j < at'.val, t'.val[j]? = cur.val[j]?) ∧
        (∀ j, at'.val ≤ j → j + 1 < i.val → t'.val[j]? = cur.val[j + 1]?) ∧
        (∀ j, i.val ≤ j → j < 4 → t'.val[j]? = cur.val[j]?) := by
  intro k
  induction k with
  | zero =>
    intro at' cur hk hat
    have hi1 : at'.val + 1 = i.val := by omega
    obtain ⟨i1, hi1_eq, hi1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hi1v : i1.val = at'.val + 1 := by simpa using hi1_val
    have hnlt : ¬ (i1 < i) := by
      intro hlt; have : i1.val < i.val := hlt; omega
    refine ⟨cur, ?_, fun _ _ => rfl, fun j hj1 hj2 => by omega, fun _ _ _ => rfl⟩
    rw [discovery.Link.withdraw_own_loop, hi1_eq, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hnlt)]
  | succ k ih =>
    intro at' cur hk hat
    have hi1_lt : at'.val + 1 < i.val := by omega
    obtain ⟨i1, hi1_eq, hi1_val⟩ := LinkStationSend.ok_of_spec
      (Usize.add_spec (x := at') (y := 1#usize) (by scalar_tac))
    have hi1v : i1.val = at'.val + 1 := by simpa using hi1_val
    have hlt : i1 < i := by scalar_tac
    have hcur_len : cur.val.length = 4 := cur.property
    obtain ⟨nxt, hnxt, hnxtv⟩ := LinkStationSend.ok_of_spec
      (Slice.index_usize_spec cur.to_slice i1 (by simp [Slice.length, Array.val_to_slice, hcur_len]; omega))
    have hnxt_eq : cur.val[at'.val + 1]? = some nxt := by
      have h := List.getElem?_eq_getElem (by rw [hcur_len]; omega : at'.val + 1 < cur.val.length)
      simp only [Array.val_to_slice, hi1v] at hnxtv; rw [hnxtv]; exact h
    obtain ⟨sl2, hsl2, hsl2v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec cur.to_slice at' nxt (by simp [Slice.length, Array.val_to_slice, hcur_len]; omega))
    let cur1 : Std.Array nd.Own 4#usize := arrayMutBack cur sl2
    have hcur1_val : cur1.val = cur.val.set at'.val nxt := by
      have hb : sl2.val = cur.val.set at'.val nxt := by rw [hsl2v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val cur sl2 (by rw [hb, List.length_set, hcur_len]; rfl), hb]
    obtain ⟨t', ht', hpre, hmid, hpost⟩ := ih i1 cur1 (by omega) (by omega)
    refine ⟨t', ?_, ?_, ?_, ?_⟩
    · rw [discovery.Link.withdraw_own_loop, hi1_eq, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hlt),
          mem_own_ref, Std.bind_ok, hnxt, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
      simp only [uncurry_apply_pair, hsl2, Std.bind_ok]; exact ht'
    · intro j hj
      rw [hpre j (by omega), hcur1_val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      by_cases hjeq : j = at'.val
      · subst hjeq
        rw [hpre at'.val (by omega), hcur1_val, List.getElem?_set_self (by rw [hcur_len]; omega), hnxt_eq]
      · rw [hmid j (by omega) hj2, hcur1_val, List.getElem?_set_ne (by omega)]
    · intro j hj1 hj2
      rw [hpost j hj1 hj2, hcur1_val, List.getElem?_set_ne (by omega)]

/-- Helper: removing an element at `at < len` from a slice `l.take len` whose keys are `Nodup`
equals filtering out that key. -/
private theorem take_remove_at_eq_filter {α : Type} (key : α → U128) (l : List α)
    (len at_ : Nat) (a : U128) (hlen : len ≤ l.length) (hat : at_ < len)
    (hnodup : ((l.take len).map key).Nodup)
    (hkey : key (l[at_]'(by omega)) = a) :
    l.take at_ ++ (l.take len).drop (at_ + 1) = (l.take len).filter (fun o => key o != a) := by
  have htl : (l.take len).length = len := by rw [List.length_take]; omega
  have hsplit : l.take len = l.take at_ ++ l[at_]'(by omega) :: (l.take len).drop (at_ + 1) := by
    have h1 : (l.take len).take at_ = l.take at_ := by rw [List.take_take, Nat.min_eq_left (by omega)]
    have h2 : (l.take len)[at_]'(by rw [htl]; exact hat) = l[at_]'(by omega) := List.getElem_take
    conv_lhs => rw [← List.take_append_drop at_ (l.take len), h1, List.drop_eq_getElem_cons (by rw [htl]; exact hat), h2]
  have hmap_nodup : ((l.take at_).map key ++ a :: ((l.take len).drop (at_ + 1)).map key).Nodup := by
    rw [← hkey, ← List.map_cons, ← List.map_append, ← hsplit]; exact hnodup
  have hnot_pre : ∀ x ∈ l.take at_, key x ≠ a := by
    intro x hx heq
    have hm := List.mem_map.mpr ⟨x, hx, heq⟩
    have hnd := (List.nodup_append.mp hmap_nodup).2.2 a hm a (List.mem_cons_self)
    exact hnd rfl
  have hnot_post : ∀ x ∈ (l.take len).drop (at_ + 1), key x ≠ a := by
    intro x hx heq
    have hm := List.mem_map.mpr ⟨x, hx, heq⟩
    have hnd := List.nodup_cons.mp (List.nodup_append.mp hmap_nodup).2.1
    exact hnd.1 hm
  conv_rhs => rw [hsplit, List.filter_append, List.filter_cons]
  have hf1 : (l.take at_).filter (fun o => key o != a) = l.take at_ :=
    List.filter_eq_self.mpr (fun x hx => by simp [hnot_pre x hx])
  have hf2 : ((l.take len).drop (at_ + 1)).filter (fun o => key o != a) = (l.take len).drop (at_ + 1) :=
    List.filter_eq_self.mpr (fun x hx => by simp [hnot_post x hx])
  simp [hf1, hf2, hkey]

/-- What `withdraw_own_pure` gives about `s'`. -/
structure WithdrawOwnPurePost (s : lm.State) (address : U128) (s' : lm.State) : Prop where
  run : discovery.Link.withdraw_own lm.mem s address = ok s'
  frame : s' = { s with
      nd := { s.nd with own := s'.nd.own, own_len := s'.nd.own_len, generation := s'.nd.generation }
      due := s'.due }
  own_len : s'.nd.own_len.val = (if ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address
      then s.nd.own_len.val - 1 else s.nd.own_len.val)
  take_eq : s'.nd.own.val.take s'.nd.own_len.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address)
  due_bound : (dueBound s → dueBound s')

/-- Pure spec for `discovery.Link.withdraw_own`: removes `address` from `s.nd.own` (if present),
recomputes `due := next_due`, and preserves `dueBound`. -/
theorem withdraw_own_pure (s : lm.State) (address : U128)
    (hlen : s.nd.own_len.val ≤ 4)
    (hnodup : ((s.nd.own.val.take s.nd.own_len.val).map nd.Own.address).Nodup) :
    ∃ s', WithdrawOwnPurePost s address s' := by
  obtain ⟨at0, own_place_post⟩ := own_place_spec s.nd address hlen
  have hat0 := own_place_post.run
  have hat0_le := own_place_post.le
  have hat0_ne := own_place_post.before
  have hat0_lt := own_place_post.found
  have hown_len4 : s.nd.own.val.length = 4 := s.nd.own.property
  by_cases hat_eq : at0 = s.nd.own_len
  · have hnot_ex : ¬ ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address := by
      rintro ⟨i, hi, hget⟩
      exact hat0_ne i (by rw [hat_eq]; exact hi) hget
    have hfilt_id : (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) =
        s.nd.own.val.take s.nd.own_len.val := by
      rw [List.filter_eq_self]; intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hj_lt : j < s.nd.own_len.val := by rw [List.length_take] at hj; omega
      have hget : s.nd.own.val[j]? = some ((s.nd.own.val.take s.nd.own_len.val)[j]'hj) := by
        rw [← List.getElem?_take_of_lt hj_lt, List.getElem?_eq_getElem hj]
      have hne : ((s.nd.own.val.take s.nd.own_len.val)[j]'hj).address ≠ address := fun heq =>
        hat0_ne j (by rw [hat_eq]; exact hj_lt) (by rw [hget, Option.map_some, heq])
      exact bne_iff_ne.mpr hne
    refine ⟨s, { run := ?_,
                 frame := rfl,
                 own_len := by rw [ite_eq_right hnot_ex],
                 take_eq := hfilt_id.symm,
                 due_bound := id }⟩
    unfold discovery.Link.withdraw_own
    rw [hat0, Std.bind_ok, ite_eq_left_of_eq_true _ _ (eq_true hat_eq)]
  · have hat_lt : at0.val < s.nd.own_len.val := by
      have : at0.val ≠ s.nd.own_len.val := fun e => hat_eq (UScalar.eq_of_val_eq e)
      omega
    obtain ⟨ofound, hof_get, hof_addr⟩ := hat0_lt hat_lt
    have hex : ∃ i < s.nd.own_len.val, (s.nd.own.val[i]?).map nd.Own.address = some address :=
      ⟨at0.val, hat_lt, by rw [hof_get, Option.map_some, hof_addr]⟩
    obtain ⟨t, ht_exec, ht_pre, ht_mid, ht_post⟩ :=
      withdraw_own_loop_spec s.nd.own_len hlen (s.nd.own_len.val - 1 - at0.val) at0 s.nd.own rfl hat_lt
    obtain ⟨len1, hlen1, hlen1v⟩ := LinkStationSend.ok_of_spec
      (Usize.sub_spec (x := s.nd.own_len) (y := 1#usize) (by have h1 : (1#usize).val = 1 := rfl; omega))
    have hlen1v' : len1.val = s.nd.own_len.val - 1 := by
      have h1 : (1#usize).val = 1 := rfl; have := hlen1v.1; omega
    have ht_len4 : t.val.length = 4 := t.property
    obtain ⟨sl1, hsl1, hsl1v⟩ := LinkStationSend.ok_of_spec
      (Slice.update_spec t.to_slice len1 nd.NO_OWN (by simp [Slice.length, Array.val_to_slice, ht_len4]; omega))
    let t1 : Std.Array nd.Own 4#usize := arrayMutBack t sl1
    have ht1_val : t1.val = t.val.set len1.val nd.NO_OWN := by
      have hb : sl1.val = t.val.set len1.val nd.NO_OWN := by rw [hsl1v, slice_set_val, Array.val_to_slice]
      rw [arrayMutBack_val t sl1 (by rw [hb, List.length_set, ht_len4]; rfl), hb]
    have ht1_take : t1.val.take len1.val = (s.nd.own.val.take s.nd.own_len.val).filter (fun o => o.address != address) := by
      have hlen_l : (t1.val.take len1.val).length = s.nd.own_len.val - 1 := by
        rw [List.length_take, ht1_val, List.length_set, ht_len4]; omega
      have hlen_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1)).length =
          s.nd.own_len.val - 1 := by
        rw [List.length_append, List.length_take, List.length_drop, List.length_take, hown_len4]; omega
      have h_eq_cat : t1.val.take len1.val = s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1) := by
        apply List.ext_getElem (by omega)
        intro j hj1 hj2
        have hjl : j < len1.val := by rw [hlen_l] at hj1; omega
        have hget_l : (t1.val.take len1.val)[j]? = t.val[j]? := by
          rw [List.getElem?_take_of_lt hjl, ht1_val, List.getElem?_set_ne (by omega)]
        by_cases hja : j < at0.val
        · have hget_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? =
              s.nd.own.val[j]? := by
            have htk : (s.nd.own.val.take at0.val).length = at0.val := by rw [List.length_take, hown_len4]; omega
            rw [List.getElem?_append_left (by omega), List.getElem?_take_of_lt hja]
          have heq_opt : (t1.val.take len1.val)[j]? =
              (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? := by
            rw [hget_l, ht_pre j hja, hget_r]
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at heq_opt
          exact Option.some.inj heq_opt
        · have hget_r : (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? =
              s.nd.own.val[j + 1]? := by
            have htk : (s.nd.own.val.take at0.val).length = at0.val := by rw [List.length_take, hown_len4]; omega
            rw [List.getElem?_append_right (by omega), htk, List.getElem?_drop,
                List.getElem?_take_of_lt (by omega), show at0.val + 1 + (j - at0.val) = j + 1 by omega]
          have heq_opt : (t1.val.take len1.val)[j]? =
              (s.nd.own.val.take at0.val ++ (s.nd.own.val.take s.nd.own_len.val).drop (at0.val + 1))[j]? := by
            rw [hget_l, ht_mid j (by omega) (by omega), hget_r]
          rw [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2] at heq_opt
          exact Option.some.inj heq_opt
      rw [h_eq_cat]
      have hget_at : s.nd.own.val[at0.val]? = some (s.nd.own.val[at0.val]'(by rw [hown_len4]; omega)) :=
        List.getElem?_eq_getElem (by rw [hown_len4]; omega)
      have hkey_at : (s.nd.own.val[at0.val]'(by rw [hown_len4]; omega)).address = address := by
        rw [hof_get] at hget_at; cases hget_at; exact hof_addr
      exact take_remove_at_eq_filter nd.Own.address s.nd.own.val s.nd.own_len.val at0.val address
        (by rw [hown_len4]; exact hlen) hat_lt hnodup hkey_at
    let gen1 := core.num.U64.wrapping_add s.nd.generation 1#u64
    let s2_pre : lm.State := { s with nd := { s.nd with own := t1, own_len := len1, generation := gen1 } }
    obtain ⟨d2, hd2, hd2_bound, _⟩ := next_due_spec s2_pre (by change len1.val ≤ 4; omega)
    let s' : lm.State := { s2_pre with due := d2 }
    refine ⟨s', { run := ?_,
                  frame := rfl,
                  own_len := by rw [ite_eq_left hex]; exact hlen1v',
                  take_eq := ht1_take,
                  due_bound := fun _ => hd2_bound }⟩
    unfold discovery.Link.withdraw_own
    rw [hat0, Std.bind_ok, ite_eq_right_of_eq_false _ _ (eq_false hat_eq),
        ht_exec, Std.bind_ok, hlen1, Std.bind_ok, mem_own_mut, array_as_mut_eq, Std.bind_ok]
    simp only [uncurry_apply_pair, hsl1, Std.bind_ok, lift]
    change (do let i2 ← discovery.Link.next_due lm.mem s2_pre; ok { s2_pre with due := i2 }) = ok s'
    rw [hd2, Std.bind_ok]

/-- Spec for `discovery.Link.new_own` on an Ethernet link. -/
theorem new_own_spec (s : lm.State) (hmed : s.medium = .Ethernet)
    (hnonces : LinkEffect.Nd.StreamOk s.nd.nonces) (address : U128) (anycast : Bool) :
    ∃ own s',
      discovery.Link.new_own lm.mem s s.now address anycast = ok (own, s') ∧
      if _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val anycast then
        ∃ (dl nonce : U64) (nonces' : fictionet_core.entropy.Stream fictionet_core.entropy.ChaCha20),
          dl.val = activeAt s.now.val ∧
          LinkEffect.Nd.DrawNonceRun s.nd.nonces nonce nonces' ∧
          own = { nd.NO_OWN with
                    address := address, anycast := anycast, state := .Tentative,
                    deadline := dl, nonce := nonce } ∧
          s' = { s with nd := { s.nd with nonces := nonces' }, due := if dl < s.due then dl else s.due }
      else
        own = { nd.NO_OWN with address := address, anycast := anycast, state := .Assigned } ∧
        s' = s := by
  obtain ⟨b, hb_exec, hb_eq⟩ := LinkStationSend.ok_of_spec
    (LinkNdHostRfc.needs_dad_rfc s.nd.dad_transmits anycast)
  have hmed_eq : { s with medium := Medium.Ethernet } = s := by cases s; simp at hmed; subst hmed; rfl
  cases hnd : _root_.Link.Nd.Host.NeedsDad s.nd.dad_transmits.val anycast with
  | true =>
    rw [hnd] at hb_eq; subst hb_eq
    obtain ⟨dl, hdl, hdlv, _⟩ := active_at_val s.now
    obtain ⟨nonce, nonces', hdraw, hrun⟩ := LinkEffect.Nd.draw_nonce_spec lm.mem s.nd hnonces
    let s_mid : lm.State := { s with nd := { s.nd with nonces := nonces' } }
    have hsch := schedule_spec s_mid dl
    have hs_mid_eq : { s with medium := Medium.Ethernet, nd := { s.nd with nonces := nonces' } } = s_mid := by
      cases s; simp at hmed; subst hmed; rfl
    refine ⟨{ nd.NO_OWN with
                address := address, anycast := anycast, state := .Tentative,
                deadline := dl, nonce := nonce },
      { s with nd := { s.nd with nonces := nonces' }, due := if dl < s.due then dl else s.due }, ?_, ?_⟩
    · unfold discovery.Link.new_own
      rw [hmed]; simp only [Std.bind_ok, uncurry_apply_pair, hb_exec, Bool.true_and, ↓reduceIte, hdl, hdraw]
      rw [hs_mid_eq, hsch]; simp only [Std.bind_ok, s_mid, hmed]
    · simp only [↓reduceIte]; exact ⟨dl, nonce, nonces', hdlv, hrun, rfl, rfl⟩
  | false =>
    rw [hnd] at hb_eq; subst hb_eq
    refine ⟨{ nd.NO_OWN with address := address, anycast := anycast, state := .Assigned }, s, ?_, ?_⟩
    · unfold discovery.Link.new_own
      rw [hmed]; simp only [Std.bind_ok, uncurry_apply_pair, hb_exec, Bool.true_and, Bool.false_eq_true, ↓reduceIte, hmed_eq]
    · simp

/-- On either medium, a run of `discovery.Link.new_own` that returned gives a row of the address, and leaves the
rows held and the device MTU as they are. -/
theorem new_own_rows_kept {s s' : lm.State} {now : U64} {address : U128} {anycast : Bool} {row : nd.Own}
    (run : discovery.Link.new_own lm.mem s now address anycast = ok (row, s')) :
    row.address = address ∧ s'.nd.own = s.nd.own ∧ s'.nd.own_len = s.nd.own_len ∧ s'.device_mtu = s.device_mtu := by
  unfold discovery.Link.new_own at run
  obtain ⟨⟨_, _⟩, _, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
  split at run
  · obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, nonce, run⟩ := Library.bind_ok_inv run
    obtain ⟨own, own_len⟩ := LinkEffect.Nd.draw_nonce_own nonce
    obtain ⟨_, schedule, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    have keeps := LinkEffect.schedule_keeps_parts lm.mem schedule
    exact ⟨rfl, Eq.trans (keeps .ndOwn (by decide)) own, Eq.trans (keeps .ndOwnLen (by decide)) own_len,
      keeps .deviceMtu (by decide)⟩
  · obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl, rfl, rfl⟩

private theorem nodup_eraseDupsBy_loop {α : Type} [BEq α] [LawfulBEq α]
    (l acc : List α) (hacc : acc.Nodup) :
    (List.eraseDupsBy.loop (· == ·) l acc).Nodup := by
  induction l generalizing acc with
  | nil => simpa [List.eraseDupsBy.loop] using List.nodup_reverse.mpr hacc
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop; split
    · exact ih acc hacc
    · rename_i h
      apply ih (x :: acc)
      rw [List.nodup_cons]
      refine ⟨fun hmem => ?_, hacc⟩
      rw [List.any_eq_true.mpr ⟨x, hmem, beq_self_eq_true x⟩] at h
      cases h

private theorem nodup_eraseDups {α : Type} [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups.Nodup :=
  nodup_eraseDupsBy_loop l [] List.nodup_nil

/-- Exact count of occupied IPv6 address slots in `s.nd.own`: live entries in
`q.nd.own` plus distinct duplicate addresses in `q.dups`. -/
theorem own_dups_count_eq {c : _root_.Link.Calls.Config} {s : lm.State} {q : _root_.Link.Calls.State}
    (inv : StateInv c s q) :
    q.nd.own.length + (q.dups.map Prod.fst).eraseDups.length = s.nd.own_len.val := by
  let l := s.nd.own.val.take s.nd.own_len.val
  have hl_len : l.length = s.nd.own_len.val := by
    simp [l, List.length_take, s.nd.own.property]; exact inv.own_len_le
  let dupsInL : List _root_.Link.Nd.Ip6 :=
    (l.filter (fun o => decide (o.state = .Duplicate))).map (fun o => ip6Of o.address)
  have hsum : q.nd.own.length + dupsInL.length = l.length := by
    rw [inv.own_eq]
    dsimp only [dupsInL, l]
    rw [List.length_map]
    generalize s.nd.own.val.take s.nd.own_len.val = xs
    induction xs with
    | nil => simp
    | cons o os ih =>
      cases hst : o.state <;> simp [hst] <;> omega
  have hnod_L : dupsInL.Nodup := by
    have hsub : (l.filter (fun o => decide (o.state = .Duplicate))).map nd.Own.address |>.Nodup :=
      inv.own_nodup.sublist (List.Sublist.map nd.Own.address List.filter_sublist)
    have hmap : dupsInL = ((l.filter (fun o => decide (o.state = .Duplicate))).map nd.Own.address).map ip6Of := by
      simp [dupsInL, List.map_map, Function.comp]
    rw [hmap]
    exact hsub.map (fun _ _ h => ip6Of_inj h)
  have hnod_Q : (q.dups.map Prod.fst).eraseDups.Nodup := nodup_eraseDups _
  have hperm : (q.dups.map Prod.fst).eraseDups.Perm dupsInL := by
    rw [List.perm_ext_iff_of_nodup hnod_Q hnod_L]
    intro a
    rw [List.mem_eraseDups, List.mem_map]
    constructor
    · rintro ⟨⟨a', d⟩, hmem, rfl⟩
      obtain ⟨o, ho, hst, hip⟩ := (inv.dups_mem a').mp ⟨d, hmem⟩
      exact List.mem_map.mpr ⟨o, List.mem_filter.mpr ⟨ho, by simp [hst]⟩, hip⟩
    · intro hm
      obtain ⟨o, ho, rfl⟩ := List.mem_map.mp hm
      obtain ⟨ho_l, hst⟩ := List.mem_filter.mp ho
      obtain ⟨d, hd⟩ := (inv.dups_mem (ip6Of o.address)).mpr ⟨o, ho_l, of_decide_eq_true hst, rfl⟩
      exact ⟨(ip6Of o.address, d), hd, rfl⟩
  rw [hperm.length_eq, hsum, hl_len]

/-! ## Part 4A: `dad_timer`, `neighbour_timer`, `timers_loop0/1/2`, and `timers` -/

/-- Helper: `FromU32U8.from 1#u8 = 1#u32`. -/
theorem from_u32_u8_one : core.convert.num.FromU32U8.from 1#u8 = 1#u32 := by decide

/-- Helper: setting a single tentative `own[at']` to `.Assigned` matches `List.map` in `TestEnds`. -/
theorem own_filterMap_set_assigned (l : List nd.Own) (k : Nat) (o : nd.Own) (dl : U64)
    (hk : k < l.length) (hget : l[k]? = some o) (hnd : (l.map nd.Own.address).Nodup)
    (hst : o.state = .Tentative) :
    let f : nd.Own → Option _root_.Link.Nd.Host.OwnAddress := fun x =>
      match x.state with
      | .Tentative => some ⟨ip6Of x.address, x.anycast, .tentative ⟨x.dad.sent.val, 0⟩, none, none⟩
      | .Assigned => some ⟨ip6Of x.address, x.anycast, .assigned false, none, none⟩
      | .Duplicate => none
    (l.set k { o with state := .Assigned, deadline := dl }).filterMap f =
      (l.filterMap f).map (fun x => if x.address = ip6Of o.address then { x with status := .assigned false } else x) := by
  intro f
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      simp only [List.set_cons_zero, List.filterMap_cons, f, hst, List.map_cons, ↓reduceIte]
      congr 1
      have hmap_id : ∀ ys : List _root_.Link.Nd.Host.OwnAddress,
          (∀ y ∈ ys, y.address ≠ ip6Of x.address) →
          ys.map (fun y => if y.address = ip6Of x.address then { y with status := .assigned false } else y) = ys := by
        intro ys hys
        induction ys with
        | nil => rfl
        | cons u us ihu =>
          have hu := hys u List.mem_cons_self
          simp only [List.map_cons, hu, ↓reduceIte, ihu (fun v hv => hys v (List.mem_cons_of_mem _ hv))]
      symm; refine hmap_id _ fun y hy => ?_
      obtain ⟨z, hz, hfz⟩ := List.mem_filterMap.mp hy
      have hne : z.address ≠ x.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem hz)
      have hne_ip : ip6Of z.address ≠ ip6Of x.address := fun e => hne (ip6Of_inj e)
      cases hzs : z.state <;> simp only [hzs, Option.some.injEq] at hfz
      · subst hfz; exact hne_ip
      · subst hfz; exact hne_ip
      · cases hfz
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hget
      have hmem : o ∈ xs := List.mem_of_getElem? hget
      have hne : x.address ≠ o.address := fun e => hnd.1 (e ▸ List.mem_map_of_mem hmem)
      have hne_ip : ip6Of x.address ≠ ip6Of o.address := fun e => hne (ip6Of_inj e)
      simp only [List.set_cons_succ, List.filterMap_cons, f]
      cases hxs : x.state with
      | Tentative | Assigned =>
        simp only [List.map_cons, hne_ip, ↓reduceIte]
        congr 1; exact ih k' (by simpa using hk) hget hnd.2
      | Duplicate =>
        exact ih k' (by simpa using hk) hget hnd.2

end LinkLayerNdCore
