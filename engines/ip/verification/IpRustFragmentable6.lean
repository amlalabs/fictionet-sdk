import IpRustSendJumbo6
import IpRustProbe4
import IpRustDispatch6

/-! # Which IPv6 sends the host can fragment

`fragmentable6` decides `IpSpec.Fragmentable6` (RFC 8200 4.5, RFC 6980 5,
RFC 7112 5): the request is `Sendable6` but for its size, no Neighbor
Discovery message, within what the receiver takes, with no Jumbo option or
Fragment header of its own, too large for EMTU_S whole, and RFC 8200 4.5's
plan of fragments (`fragmentPlan6`) exists for it and has no more fragments
than the transmit queue has rows. The pieces: `per_fragment6` is the spec's
`perFragment6` (the Per-Fragment headers), `plan6` and `plan_for6` the
spec's plan, `neighbor_message6` the spec's `neighborMessage6`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

open FictionetSpec.Ip (byteAt)

/-! ## The Per-Fragment headers -/

/-- One header of `per_fragment6`'s walk is one step of `IpSpec.perFragment6`:
done with the spec's answer for any fuel, or the spec's next step. -/
theorem split_step6_spec (p : Slice U8) (hl : p.val.length ≤ 65535) (nh : U8)
    (at_ end_ field : Usize) (hat : at_.val ≤ p.val.length) :
    ∃ ss, send6.split_step6 p nh at_ end_ field = ok ss ∧
      match ss with
      | .Done r => ∀ fuel, r.map (fun x => (x.1.val, x.2.val)) =
          IpSpec.perFragment6 (octets p.val) (fuel + 1) nh.val at_.val end_.val field.val
      | .Next nh' at' end' field' => at'.val ≤ p.val.length ∧ ∀ fuel,
          IpSpec.perFragment6 (octets p.val) (fuel + 1) nh.val at_.val end_.val field.val =
            IpSpec.perFragment6 (octets p.val) fuel nh'.val at'.val end'.val field'.val := by
  have ol : (octets p.val).length = p.val.length := octets_length _
  have plen : p.val.length = (Slice.len p).val := rfl
  unfold send6.split_step6
  by_cases first : nh.val = 0 ∧ at_.val ≠ 0
  · have c : ((nh = 0#u8) && (at_ != 0#usize)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, u_eq]
      exact ⟨first.1, first.2⟩
    refine ⟨_, by rw [ite_yes c], ?_⟩
    intro fuel
    simp [IpSpec.perFragment6, first]
  have c : ¬ ((nh = 0#u8) && (at_ != 0#usize)) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq, u_eq]
    exact fun h => first ⟨h.1, h.2⟩
  rw [ite_no c]
  by_cases ext : nh.val = 0 ∨ nh.val = 43 ∨ nh.val = 60
  · have ce : (((nh = 0#u8) || (nh = 43#u8)) || (nh = 60#u8)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, u_eq]
      rcases ext with e | e | e
      · exact .inl (.inl e)
      · exact .inl (.inr e)
      · exact .inr e
    rw [ite_yes ce]
    obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 2#usize) (by scalar_tac))
    have i1v : i1.val = at_.val + 2 := hi1v
    simp only [hi1, bind_ok]
    by_cases short : p.val.length < at_.val + 2
    · have cs : Slice.len p < i1 := by
        show (Slice.len p).val < i1.val; rw [← plen]; omega
      refine ⟨_, by rw [ite_yes cs], ?_⟩
      intro fuel
      simp [IpSpec.perFragment6, first, ext, ol, short]
    have cs : ¬ Slice.len p < i1 := by
      show ¬ (Slice.len p).val < i1.val; rw [← plen]; omega
    rw [ite_no cs]
    obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) (by scalar_tac))
    have i2v : i2.val = at_.val + 1 := hi2v
    obtain ⟨len, hlen, lenv⟩ := jumbo_index_spec p i2 (by omega)
    have lenb : len.val < 256 := by scalar_tac
    obtain ⟨i5, hi5, hi5v⟩ := ok_of_spec
      (Usize.mul_spec (x := 8#usize) (y := UScalar.cast .Usize len) (by scalar_tac))
    have i5v : i5.val = 8 * len.val := by simpa [U8.cast_Usize_val_eq] using hi5v
    obtain ⟨size, hsize, sizev⟩ := ok_of_spec
      (Usize.add_spec (x := 8#usize) (y := i5) (by scalar_tac))
    have sv : size.val = 8 + 8 * len.val := by simpa [i5v] using sizev
    obtain ⟨i7, hi7, hi7v⟩ := ok_of_spec
      (Usize.add_spec (x := at_) (y := size) (by scalar_tac))
    have i7v : i7.val = at_.val + (8 + 8 * len.val) := by simpa [sv] using hi7v
    simp only [hi2, hlen, lift, hi5, hsize, hi7, bind_ok]
    have lenv' : byteAt (octets p.val) (at_.val + 1) = len.val := by rw [← i2v]; exact lenv.symm
    by_cases over : p.val.length < at_.val + (8 + 8 * len.val)
    · have co : Slice.len p < i7 := by
        show (Slice.len p).val < i7.val; rw [← plen]; omega
      refine ⟨_, by rw [ite_yes co], ?_⟩
      intro fuel
      simp [IpSpec.perFragment6, first, ext, ol, short, lenv', over]
    have co : ¬ Slice.len p < i7 := by
      show ¬ (Slice.len p).val < i7.val; rw [← plen]; omega
    rw [ite_no co]
    obtain ⟨nx, hnx, nxv⟩ := jumbo_index_spec p at_ (by omega)
    have step : ∀ fuel, IpSpec.perFragment6 (octets p.val) (fuel + 1) nh.val at_.val end_.val
        field.val = IpSpec.perFragment6 (octets p.val) fuel nx.val (at_.val + (8 + 8 * len.val))
          (if nh.val = 60 then end_.val else at_.val + (8 + 8 * len.val))
          (if nh.val = 60 then field.val else at_.val) := by
      intro fuel
      rw [IpSpec.perFragment6]
      simp only [first, ext, ol, short, lenv', over, ↓reduceIte, nxv, not_true_eq_false]
    by_cases d : nh = 60#u8
    · have dv : nh.val = 60 := by rw [d]; rfl
      refine ⟨.Next nx i7 end_ field, by rw [ite_yes d, hnx, bind_ok], ?_⟩
      refine ⟨by omega, ?_⟩
      intro fuel
      rw [step fuel, i7v]
      simp [dv]
    · have dv : nh.val ≠ 60 := fun h => d (by rw [u_eq]; exact h)
      refine ⟨.Next nx i7 i7 at_, by rw [ite_no d, hnx, bind_ok], ?_⟩
      refine ⟨by omega, ?_⟩
      intro fuel
      rw [step fuel, i7v]
      simp [dv]
  · have ce : ¬ (((nh = 0#u8) || (nh = 43#u8)) || (nh = 60#u8)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, u_eq]
      intro h
      rcases h with (e | e) | e
      · exact ext (.inl e)
      · exact ext (.inr (.inl e))
      · exact ext (.inr (.inr e))
    refine ⟨_, by rw [ite_no ce], ?_⟩
    intro fuel
    simp [IpSpec.perFragment6, first, ext]

theorem per_fragment6_loop_spec (p : Slice U8) (hl : p.val.length ≤ 65535) :
    ∀ (fuel : Nat) (left : Usize) (nh : U8) (at_ end_ field : Usize), left.val = fuel →
      at_.val ≤ p.val.length →
      ∃ o, send6.per_fragment6_loop p nh at_ end_ field left = ok o ∧
        o.map (fun x => (x.1.val, x.2.val)) =
          IpSpec.perFragment6 (octets p.val) fuel nh.val at_.val end_.val field.val
  | 0, left, nh, at_, end_, field, hf, _ => by
    rw [send6.per_fragment6_loop]
    have c : ¬ left > 0#usize := by
      show ¬ (0#usize).val < left.val; simp [hf]
    rw [ite_no c]
    exact ⟨none, rfl, by simp [IpSpec.perFragment6]⟩
  | fuel + 1, left, nh, at_, end_, field, hf, hat => by
    rw [send6.per_fragment6_loop]
    have c : left > 0#usize := by
      show (0#usize).val < left.val; simp [hf]
    rw [ite_yes c]
    obtain ⟨l1, hl1, hl1v⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have l1v : l1.val = fuel := by have : l1.val = left.val - 1 := hl1v.1; omega
    obtain ⟨ss, hss, out⟩ := split_step6_spec p hl nh at_ end_ field hat
    simp only [hl1, hss, bind_ok]
    cases ss with
    | Done r =>
      exact ⟨r, rfl, out fuel⟩
    | Next nh' at' end' field' =>
      obtain ⟨ha', step⟩ := out
      rw [step fuel]
      exact per_fragment6_loop_spec p hl fuel l1 nh' at' end' field' l1v ha'

/-- `per_fragment6` is `IpSpec.perFragment6` with fuel one past the payload. -/
theorem per_fragment6_spec (p : Slice U8) (protocol : U8) (hl : p.val.length ≤ 65535) :
    ∃ o, send6.per_fragment6 p protocol = ok o ∧
      o.map (fun x => (x.1.val, x.2.val)) =
        IpSpec.perFragment6 (octets p.val) (p.val.length + 1) protocol.val 0 0 0 := by
  unfold send6.per_fragment6
  obtain ⟨fuel, hf, hfv⟩ := ok_of_spec
    (Usize.add_spec (x := Slice.len p) (y := 1#usize) (by scalar_tac))
  simp only [hf, bind_ok]
  exact per_fragment6_loop_spec p hl (p.val.length + 1) fuel protocol 0#usize 0#usize 0#usize
    (by simpa using hfv) (by simp)

/-- The walk keeps the Per-Fragment headers inside the payload, the last of
them whole before their end. -/
theorem perFragment6_bounds_from (p : List UInt8) :
    ∀ (fuel nh pos finish field k f : Nat), pos ≤ p.length → finish ≤ pos →
      ((finish = 0 ∧ field = 0) ∨ field + 8 ≤ finish) →
      IpSpec.perFragment6 p fuel nh pos finish field = some (k, f) →
      k ≤ p.length ∧ ((k = 0 ∧ f = 0) ∨ f + 8 ≤ k)
  | 0, _, _, _, _, _, _, _, _, _, h => by simp [IpSpec.perFragment6] at h
  | fuel + 1, nh, pos, finish, field, k, f, hp, hf, hfield, h => by
    rw [IpSpec.perFragment6] at h
    by_cases a : nh = 0 ∧ pos ≠ 0
    · simp [a] at h
    rw [ite_no a] at h
    by_cases b : ¬ (nh = 0 ∨ nh = 43 ∨ nh = 60)
    · rw [ite_yes b] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨by omega, hfield⟩
    rw [ite_no b] at h
    by_cases c : p.length < pos + 2
    · simp [c] at h
    rw [ite_no c] at h
    by_cases d : p.length < pos + (8 + 8 * byteAt p (pos + 1))
    · simp [d] at h
    rw [ite_no d] at h
    refine perFragment6_bounds_from p fuel _ _ _ _ k f (by omega) ?_ ?_ h
    · split <;> omega
    · by_cases e : nh = 60
      · simp only [e, ↓reduceIte]; exact hfield
      · simp only [e, ↓reduceIte]; right; omega

theorem perFragment6_bounds (p : List UInt8) (k f : Nat) (nh : Nat)
    (h : IpSpec.perFragment6 p (p.length + 1) nh 0 0 0 = some (k, f)) :
    k ≤ p.length ∧ ((k = 0 ∧ f = 0) ∨ f + 8 ≤ k) :=
  perFragment6_bounds_from p _ _ _ _ _ k f (by omega) (by omega) (.inl ⟨rfl, rfl⟩) h

/-! ## The plan -/

theorem fragment_headers_eq : send6.FRAGMENT_HEADERS = 48#u64 := by
  unfold send6.FRAGMENT_HEADERS; rfl

theorem fragmentPlan6_length (emtu headers length : Nat) :
    (IpSpec.fragmentPlan6 emtu headers length).length =
      (if length ≤ emtu - 48 - headers then 1
        else 1 + (length - (emtu - 48 - headers) + ((emtu - 48 - headers) / 8 * 8 - 1)) /
          ((emtu - 48 - headers) / 8 * 8)) := by
  simp [IpSpec.fragmentPlan6]

theorem map_range_head {α : Type} (n : Nat) (f : Nat → α) (h : 1 ≤ n) :
    ((List.range n).map f).head? = some (f 0) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp [List.range_succ_eq_map]

theorem zero_add_one_u64 : (0#u64 : U64) + 1#u64 = ok 1#u64 := by
  obtain ⟨x, hx, hxv⟩ := ok_of_spec (U64.add_spec (x := 0#u64) (y := 1#u64) (by scalar_tac))
  rw [hx]; congr 1; apply UScalar.eq_of_val_eq; simpa using hxv

theorem one_mul_u64 (c : U64) : (1#u64 : U64) * c = ok c := by
  obtain ⟨e, he, hev⟩ := ok_of_spec (U64.mul_spec (x := 1#u64) (y := c) (by scalar_tac))
  rw [he]; congr 1; apply UScalar.eq_of_val_eq; simpa using hev

theorem fragmentPlan6_head (emtu headers length : Nat) :
    (IpSpec.fragmentPlan6 emtu headers length).head? =
      some (0, if (IpSpec.fragmentPlan6 emtu headers length).length = 1 then length
        else (emtu - 48 - headers) / 8 * 8) := by
  unfold IpSpec.fragmentPlan6
  simp only [List.length_map, List.length_range]
  generalize (length - (emtu - 48 - headers) + ((emtu - 48 - headers) / 8 * 8 - 1)) /
    ((emtu - 48 - headers) / 8 * 8) = q
  generalize (emtu - 48 - headers) / 8 * 8 = ch
  generalize emtu - 48 - headers = room
  rw [map_range_head _ _ (by split <;> omega)]
  simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul, Option.some.injEq, Prod.mk.injEq, true_and]
  split_ifs <;> omega

/-- RFC 8200 4.5's plan (`IpSpec.fragmentPlan6`): `plan6` finds it when a
fragment after the headers holds eight octets and there is something to send. -/
theorem plan6_spec (emtu pre field length : U64) (hl : length.val ≤ 65535) (hp : pre.val ≤ 65535) :
    ∃ o, send6.plan6 emtu pre field length = ok o ∧
      (o.isSome = true ↔ (48 + pre.val < emtu.val ∧ 8 ≤ (emtu.val - 48 - pre.val) / 8 * 8 ∧
        0 < length.val)) ∧
      ∀ pl, o = some pl → pl.«prefix» = pre ∧ pl.field = field ∧ pl.length = length ∧
        pl.chunk.val = (emtu.val - 48 - pre.val) / 8 * 8 ∧
        pl.count.val = (IpSpec.fragmentPlan6 emtu.val pre.val length.val).length ∧
        ∃ e, send6.Plan6.«end» pl 0#u64 = ok e ∧ e.val ≤ length.val ∧
          some (0, e.val) = (IpSpec.fragmentPlan6 emtu.val pre.val length.val).head? := by
  unfold send6.plan6
  rw [fragment_headers_eq]
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := 48#u64) (y := pre) (by scalar_tac))
  have iv : i.val = 48 + pre.val := by simpa using hiv
  rw [hi, bind_ok]
  by_cases small : emtu.val ≤ 48 + pre.val
  · have c : emtu <= i := by show emtu.val ≤ i.val; omega
    refine ⟨none, by rw [ite_yes c], by simp; omega, by simp⟩
  have c : ¬ emtu <= i := by show ¬ emtu.val ≤ i.val; omega
  rw [ite_no c]
  obtain ⟨i1, hi1, hi1v⟩ := ok_of_spec (U64.sub_spec (x := emtu) (y := 48#u64) (by scalar_tac))
  have i1v : i1.val = emtu.val - 48 := by simpa using hi1v.1
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (U64.sub_spec (x := i1) (y := pre) (by
    show pre.val ≤ i1.val; omega))
  have roomv : room.val = emtu.val - 48 - pre.val := by rw [hroomv.1, i1v]
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec (U64.div_spec (x := room) (y := 8#u64) (by simp))
  obtain ⟨chunk, hchunk, hchunkv⟩ := ok_of_spec (U64.mul_spec (x := i2) (y := 8#u64) (by
    have : i2.val = room.val / 8 := by simpa using hi2v
    scalar_tac))
  have chunkv : chunk.val = (emtu.val - 48 - pre.val) / 8 * 8 := by
    have : i2.val = room.val / 8 := by simpa using hi2v
    simp only [UScalar.val] at hchunkv
    rw [← roomv, ← this]; simpa using hchunkv
  simp only [hi1, hroom, hi2, hchunk, bind_ok]
  by_cases none_ : chunk.val < 8 ∨ length.val = 0
  · have cn : ((chunk < 8#u64) || (length = 0#u64)) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq, u_eq]
      rcases none_ with h | h
      · exact .inl h
      · exact .inr h
    refine ⟨none, by rw [ite_yes cn], by simp; omega, by simp⟩
  have cn : ¬ ((chunk < 8#u64) || (length = 0#u64)) = true := by
    simp only [Bool.or_eq_true, decide_eq_true_eq, u_eq]
    intro h; rcases h with h | h
    · exact none_ (.inl h)
    · exact none_ (.inr h)
  rw [ite_no cn]
  have yes : 48 + pre.val < emtu.val ∧ 8 ≤ (emtu.val - 48 - pre.val) / 8 * 8 ∧ 0 < length.val :=
    ⟨by omega, by omega, by omega⟩
  have planLen := fragmentPlan6_length emtu.val pre.val length.val
  have planHead := fragmentPlan6_head emtu.val pre.val length.val
  by_cases one : length.val ≤ room.val
  · have co : length <= room := by show length.val ≤ room.val; exact one
    refine ⟨_, by rw [ite_yes co], by simp [yes], ?_⟩
    intro pl hpl
    simp only [Option.some.injEq] at hpl
    subst hpl
    have cnt : (IpSpec.fragmentPlan6 emtu.val pre.val length.val).length = 1 := by
      rw [planLen, ite_yes (show length.val ≤ emtu.val - 48 - pre.val by omega)]
    refine ⟨rfl, rfl, rfl, chunkv, by rw [cnt]; rfl, ?_⟩
    refine ⟨length, ?_, le_refl _, ?_⟩
    · unfold send6.Plan6.«end»
      simp only [zero_add_one_u64, bind_ok]
      exact ite_yes trivial
    · rw [planHead, cnt]; simp
  have co : ¬ length <= room := by show ¬ length.val ≤ room.val; exact one
  rw [ite_no co]
  obtain ⟨i3, hi3, hi3v⟩ := ok_of_spec (U64.sub_spec (x := length) (y := room) (by
    show room.val ≤ length.val; omega))
  have cpos : chunk.val ≠ 0 := by omega
  obtain ⟨i4, hi4, hi4v⟩ := ok_of_spec (UScalar.div_ceil.spec i3 chunk cpos)
  have i4v : i4.val = (length.val - room.val + (chunk.val - 1)) / chunk.val := by
    rw [hi4v, Nat.ceilDiv_eq_add_pred_div, hi3v.1]
    congr 1
    omega
  have i4pos : 1 ≤ i4.val := by
    rw [i4v]
    exact (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have i4b : i4.val ≤ 65535 := by
    rw [i4v]
    have h1 : (length.val - room.val + (chunk.val - 1)) / chunk.val ≤
        (length.val - room.val) / chunk.val + 1 :=
      calc (length.val - room.val + (chunk.val - 1)) / chunk.val
          ≤ (length.val - room.val + chunk.val) / chunk.val := Nat.div_le_div_right (by omega)
        _ = (length.val - room.val) / chunk.val + 1 := Nat.add_div_right _ (by omega)
    have h2 := Nat.div_le_self (length.val - room.val) chunk.val
    omega
  obtain ⟨count, hcount, hcountv⟩ := ok_of_spec (U64.add_spec (x := 1#u64) (y := i4) (by
    scalar_tac))
  have countv : count.val = 1 + i4.val := by simpa using hcountv
  simp only [core.num.U64.div_ceil, hi3, hi4, hcount, bind_ok]
  refine ⟨_, rfl, by simp [yes], ?_⟩
  intro pl hpl
  simp only [Option.some.injEq] at hpl
  subst hpl
  have cnt : (IpSpec.fragmentPlan6 emtu.val pre.val length.val).length = count.val := by
    rw [planLen, ite_no (show ¬ length.val ≤ emtu.val - 48 - pre.val by omega), countv, i4v,
      chunkv, roomv]
  refine ⟨rfl, rfl, rfl, chunkv, cnt.symm, ?_⟩
  have two : count.val ≠ 1 := by omega
  refine ⟨chunk, ?_, ?_, ?_⟩
  · unfold send6.Plan6.«end»
    have c1 : ¬ ((1#u64 : U64) = count) := by
      rw [u_eq]; show ¬ 1 = count.val; omega
    simp only [zero_add_one_u64, bind_ok]
    rw [ite_no c1]
    exact one_mul_u64 chunk
  · have : chunk.val ≤ room.val := by rw [chunkv, ← roomv]; exact Nat.div_mul_le_self _ _
    show chunk.val ≤ length.val
    omega
  · rw [planHead, cnt, ite_no two, chunkv]

/-- `plan_for6` for a send once `per_fragment6` has found the Per-Fragment
headers: the plan after them and the first fragment's header walk. -/
theorem plan_for6_split (protocol : U8) (body : Slice U8) (emtu : U64) (pre fld : Usize)
    (h : send6.per_fragment6 body protocol = ok (some (pre, fld))) :
    send6.plan_for6 protocol body 0#u64 emtu = (do
      let i2 ← 0#u64 + UScalar.cast UScalarTy.U64 (Slice.len body)
      let length ← i2 - UScalar.cast UScalarTy.U64 pre
      let o1 ← send6.plan6 emtu (UScalar.cast UScalarTy.U64 pre) (UScalar.cast UScalarTy.U64 fld)
        length
      match o1 with
      | none => ok none
      | some plan =>
        if (0#u64 : U64) = 0#u64 then do
          let next ← if pre = 0#usize then ok protocol else Slice.index_usize body fld
          let i6 ← send6.Plan6.«end» plan 0#u64
          let first ← pre + UScalar.cast UScalarTy.Usize i6
          let b ← walk6.headers_end body first next pre
          if b = true then ok o1 else ok none
        else ok o1) := by
  unfold send6.plan_for6
  simp only [h, bind_ok, lift]
  rfl

theorem plan_for6_none (protocol : U8) (body : Slice U8) (emtu : U64)
    (hl : body.val.length ≤ 65535)
    (h : IpSpec.perFragment6 (octets body.val) (body.val.length + 1) protocol.val 0 0 0 = none) :
    send6.plan_for6 protocol body 0#u64 emtu = ok none := by
  unfold send6.plan_for6
  obtain ⟨o, ho, hov⟩ := per_fragment6_spec body protocol hl
  rw [ho, bind_ok]
  rw [h] at hov
  rcases o with _ | _
  · rfl
  · simp at hov


/-- `plan_for6` for a send (no ICMP header, `lead` zero): the request's
Per-Fragment headers, RFC 8200 4.5's plan after them, and a first fragment
that holds every header through the upper-layer header as a receiver walks
them (RFC 7112 5, `IpSpec.firstHeaderEnd`). -/
theorem plan_for6_spec (c : config.Config) (Q S F H : Usize) (protocol : U8) (body : Slice U8)
    (emtu : U64) (hl : body.val.length ≤ 65535) :
    ∃ o, send6.plan_for6 protocol body 0#u64 emtu = ok o ∧
      ∀ k f, IpSpec.perFragment6 (octets body.val) (body.val.length + 1) protocol.val 0 0 0 =
          some (k, f) →
        ((o.isSome = true ↔ (48 + k < emtu.val ∧ k < body.val.length ∧
          8 ≤ (emtu.val - 48 - k) / 8 * 8 ∧
          (IpSpec.firstHeaderEnd (conf c Q S F H) (octets body.val)
            (k + ((IpSpec.fragmentPlan6 emtu.val k (body.val.length - k)).head?.map
              Prod.snd).getD 0)
            (k + ((IpSpec.fragmentPlan6 emtu.val k (body.val.length - k)).head?.map
              Prod.snd).getD 0 + 1)
            (if k = 0 then protocol.val else FictionetSpec.Ip.byteAt (octets body.val) f)
            k).isSome)) ∧
        ∀ pl, o = some pl → pl.«prefix».val = k ∧ pl.field.val = f ∧
          pl.length.val = body.val.length - k ∧
          pl.chunk.val = (emtu.val - 48 - k) / 8 * 8 ∧
          pl.count.val = (IpSpec.fragmentPlan6 emtu.val k (body.val.length - k)).length) := by
  have ol : (octets body.val).length = body.val.length := octets_length _
  obtain ⟨o, ho, hov⟩ := per_fragment6_spec body protocol hl
  rcases o with _ | ⟨pre, fld⟩
  · refine ⟨none, plan_for6_none protocol body emtu hl (by rw [← hov]; rfl), ?_⟩
    intro k f hk
    rw [← hov] at hk
    cases hk
  simp only [Option.map_some] at hov
  have bounds := perFragment6_bounds (octets body.val) pre.val fld.val protocol.val
    (by rw [ol]; exact hov.symm)
  rw [ol] at bounds
  obtain ⟨preLe, fieldOk⟩ := bounds
  rw [plan_for6_split protocol body emtu pre fld ho]
  have lenv : (UScalar.cast .U64 (Slice.len body)).val = body.val.length := cast_u64_usize _
  have prev : (UScalar.cast .U64 pre).val = pre.val := cast_u64_usize _
  have fldv : (UScalar.cast .U64 fld).val = fld.val := cast_u64_usize _
  obtain ⟨i2, hi2, hi2v⟩ := ok_of_spec
    (U64.add_spec (x := 0#u64) (y := UScalar.cast .U64 (Slice.len body)) (by scalar_tac))
  have i2v : i2.val = body.val.length := by rw [hi2v]; simp [lenv]
  obtain ⟨length, hlength, hlengthv⟩ := ok_of_spec
    (U64.sub_spec (x := i2) (y := UScalar.cast .U64 pre) (by rw [prev, i2v]; exact preLe))
  have lengthv : length.val = body.val.length - pre.val := by rw [hlengthv.1, prev, i2v]
  simp only [hi2, bind_ok, hlength]
  obtain ⟨o1, ho1, iff1, out1⟩ := plan6_spec emtu (UScalar.cast .U64 pre)
    (UScalar.cast .U64 fld) length (by omega) (by rw [prev]; omega)
  rw [prev, lengthv] at iff1
  rcases o1 with _ | pl
  · simp only [ho1, bind_ok]
    refine ⟨none, rfl, ?_⟩
    intro k f hk
    rw [← hov] at hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    intro ⟨a, b, c', _⟩
    exact absurd (iff1.mpr ⟨a, c', by omega⟩) (by simp)
  simp only [ho1, bind_ok]
  obtain ⟨pp, pf, plen, pchunk, pcount, e, he, ele, ehead⟩ := out1 pl rfl
  rw [prev] at pchunk
  rw [prev, lengthv] at pcount ehead
  rw [lengthv] at ele
  have plSome := iff1.mp (by simp)
  have zero : True := trivial
  rw [ite_yes zero]
  -- The Next Header the Per-Fragment headers name.
  obtain ⟨next, hnext, nextv⟩ : ∃ next : U8,
      (if pre = 0#usize then ok protocol else Slice.index_usize body fld) = ok next ∧
        next.val = (if pre.val = 0 then protocol.val
          else FictionetSpec.Ip.byteAt (octets body.val) fld.val) := by
    by_cases p0 : pre = 0#usize
    · have : pre.val = 0 := by rw [p0]; rfl
      exact ⟨protocol, by rw [ite_yes p0], by simp [this]⟩
    · have : pre.val ≠ 0 := fun h => p0 (by rw [u_eq]; exact h)
      have flt : fld.val < body.val.length := by omega
      obtain ⟨b, hb, hbv⟩ := jumbo_index_spec body fld flt
      exact ⟨b, by rw [ite_no p0]; exact hb, by simp [this, hbv]⟩
  rw [hnext, bind_ok, he, bind_ok]
  have ecast : (UScalar.cast .Usize e).val = e.val := cast_usize_small e (by omega)
  obtain ⟨first, hfirst, hfirstv⟩ := ok_of_spec
    (Usize.add_spec (x := pre) (y := UScalar.cast .Usize e) (by rw [ecast]; scalar_tac))
  have firstv : first.val = pre.val + e.val := by rw [hfirstv, ecast]
  rw [hfirst, bind_ok]
  have endEq : ((IpSpec.fragmentPlan6 emtu.val pre.val (body.val.length - pre.val)).head?.map
      Prod.snd).getD 0 = e.val := by rw [← ehead]; rfl
  have walk : walk6.headers_end body first next pre =
      ok (IpSpec.firstHeaderEnd (conf c Q S F H) (octets body.val) first.val (first.val + 1)
        next.val pre.val).isSome := by
    unfold walk6.headers_end
    exact headers_end_loop_spec c Q S F H body first (by omega) (by omega) first.val first next
      pre rfl (by omega)
  rw [walk, bind_ok]
  by_cases w : (IpSpec.firstHeaderEnd (conf c Q S F H) (octets body.val) first.val
      (first.val + 1) next.val pre.val).isSome = true
  · rw [ite_yes w]
    refine ⟨some pl, rfl, ?_⟩
    intro k f hk
    rw [← hov] at hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [endEq, ← firstv, ← nextv]
    refine ⟨?_, ?_⟩
    · simp only [Option.isSome_some, true_iff]
      exact ⟨plSome.1, by omega, plSome.2.1, w⟩
    · intro pl' hpl'
      simp only [Option.some.injEq] at hpl'
      subst hpl'
      exact ⟨by rw [pp, prev], by rw [pf, fldv], by rw [plen, lengthv], pchunk, pcount⟩
  · rw [ite_no w]
    refine ⟨none, rfl, ?_⟩
    intro k f hk
    rw [← hov] at hk
    simp only [Option.some.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [endEq, ← firstv, ← nextv]
    refine ⟨?_, by simp⟩
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
    exact fun h => w h.2.2.2

/-! ## Neighbor Discovery messages (RFC 6980 5) -/

set_option linter.unusedSimpArgs false in
theorem neighbor_message6_spec (protocol : U8) (p : Slice U8) (req : IpSpec.Send)
    (hp : req.payload = octets p.val) (hn : req.protocol = protocol.val) :
    send6.neighbor_message6 protocol p = ok (IpSpec.neighborMessage6 req) := by
  have ol : (octets p.val).length = p.val.length := octets_length _
  unfold send6.neighbor_message6 IpSpec.neighborMessage6
  obtain ⟨o, ho, hov⟩ := quoted_upper_spec p protocol 0#usize
  rw [ho, bind_ok, hp, hn, ol]
  simp only [show (0#usize : Usize).val = 0 from rfl] at hov
  rw [← hov]
  rcases o with _ | ⟨nh, at_⟩
  · rfl
  simp only [Option.map_some]
  show (if (nh != 58#u8) = true then ok false else do
      let kind ← wire.byte_at p at_
      ok (decide (kind ≥ 133#u8) && decide (kind ≤ 137#u8) || decide (kind = 148#u8))) = _
  by_cases n58 : nh.val = 58
  · have c : ¬ (nh != 58#u8) = true := by simp [u_eq, n58]
    rw [ite_no c]
    obtain ⟨kind, hk, hkv⟩ := byte_at_spec p at_
    rw [hk, bind_ok, ← hkv]
    by_cases h148 : kind.val = 148 <;> simp [n58, h148, u_eq, UScalar.le_equiv, ge_iff_le]
  · have c : (nh != 58#u8) = true := by simp [n58]
    rw [ite_yes c]
    simp [n58]



/-! ## `fragmentable6` -/

section Fragmentable6
variable {B : Type} (bytes : B → List U8)

/-- `sendable6` does not read the request's IPv4 options. -/
theorem sendable6_options {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (r : engine.Send B) (o : types.Held B) (src dst : U128)
    (emtu : U64) :
    send.Ip.sendable6 inst s { r with options := o } src dst emtu =
      send.Ip.sendable6 inst s r src dst emtu := by
  simp only [send.Ip.sendable6, send6.send_payload_length6, send6.supplied_jumbo_ok]

/-- `sendable6` answering true bounds the packet's Payload Length below 2^32
(RFC 2675 2), whatever IPv4 options the request carries. -/
theorem sendable6_length {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (hin : SendIn bytes r) (src dst : U128)
    (hs : r.source = .V6 src) (hd : r.destination = .V6 dst) (emtu : U64)
    (small : (send bytes r).payload.length + 8 < 2 ^ 64)
    (yes : send.Ip.sendable6 inst s r src dst emtu = ok true) :
    IpSpec.sendPayloadLength6 (send bytes r) < 2 ^ 32 := by
  let o0 : types.Held B :=
    { r.payload with span := { start := r.payload.span.«end», «end» := r.payload.span.«end» } }
  have o0in : HeldIn bytes o0 := ⟨le_refl _, hin.2.2⟩
  have o0held : held bytes o0 = [] := by simp [held, o0, octets]
  obtain ⟨b', hb', iff'⟩ := sendable6_at bytes inst laws s m
    (m.setPathMtu true (a16 src) (a16 dst) r.tos.val emtu.val) rel rfl { r with options := o0 }
    ⟨o0in, hin.2⟩ src dst hs hd emtu (setPathMtu_emtuS6 _ _ _ _ _ _) small
    ⟨_, supplied_jumbo_ok_spec bytes inst laws { r with options := o0 } hin.2, Iff.rfl⟩
  rw [sendable6_options, yes] at hb'
  simp only [ok.injEq] at hb'
  subst hb'
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, len, -⟩ := iff'.mp ⟨rfl, o0held⟩
  exact len


set_option maxHeartbeats 4000000 in
/-- `fragmentable6` decides `Fragmentable6` of a request without IPv4
options (RFC 8200 4.5 and 5, RFC 6980 5, RFC 7112 5, RFC 2675 3). -/
theorem fragmentable6_spec {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    {draft : Draft → List U8} (laws : BufferLaws bytes inst draft)
    (s : engine.Ip B Q S F H) (m : IpSpec.Machine) (rel : Rel bytes s m)
    (r : engine.Send B) (hin : SendIn bytes r) (src dst : U128)
    (hs : r.source = .V6 src) (hd : r.destination = .V6 dst)
    (small : (send bytes r).payload.length + 8 < 2 ^ 64) :
    ∃ b, send6.Ip.fragmentable6 inst s r src dst = ok b ∧
      (b = true ∧ (send bytes r).options = [] ↔
        IpSpec.Fragmentable6 (conf s.config Q S F H) m (send bytes r)) := by
  have vs : (send bytes r).source = a16 src := by simp [send, hs, addr]
  have vd : (send bytes r).destination = a16 dst := by simp [send, hd, addr]
  have v6 : (send bytes r).ipv6 = true := by simp [send, hd, isV6]
  have vp : (send bytes r).protocol = r.protocol.val := rfl
  have vt : (send bytes r).tos = r.tos.val := rfl
  have vl : (send bytes r).receiverLimit = r.receiver_limit.map (fun v => v.val) := rfl
  have heldP : (send bytes r).payload = held bytes r.payload := rfl
  obtain ⟨sl, hsl, slv⟩ := held_bytes bytes laws r.payload hin.2
  obtain ⟨n, hn, hnv⟩ := held_len bytes inst.coreconvertAsRefSelfSliceU8Inst r.payload hin.2
  have pay : (send bytes r).payload = octets sl.val := by rw [heldP, slv]
  have nlen : n.val = (send bytes r).payload.length := by rw [hnv, heldP]
  have sllen : sl.val.length = (send bytes r).payload.length := by rw [pay, octets_length]
  -- `Sendable6` at the path's largest size.
  obtain ⟨b, hb, hbiff⟩ := sendable6_at bytes inst laws s m
    (m.setPathMtu true (a16 src) (a16 dst) r.tos.val (65575#u64 : U64).val) rel rfl r hin src dst
    hs hd 65575#u64 (setPathMtu_emtuS6 _ _ _ _ _ _) small
    ⟨_, supplied_jumbo_ok_spec bytes inst laws r hin.2, Iff.rfl⟩
  have e65575 : (65575#u64 : U64).val = 65575 := rfl
  rw [e65575, ← vs, ← vd, ← vt] at hbiff
  have long : b = true → IpSpec.sendPayloadLength6 (send bytes r) < 2 ^ 32 := by
    intro hbt
    rw [hbt] at hb
    exact sendable6_length bytes inst laws s m rel r hin src dst hs hd 65575#u64 small hb
  obtain ⟨emtu, he, hev⟩ := emtu_s6_spec inst bytes s m rel src dst
  rw [← vs, ← vd] at hev
  generalize hreq : send bytes r = req at *
  unfold send6.Ip.fragmentable6
  rw [hb, bind_ok]
  cases b
  · refine ⟨false, by simp, ?_⟩
    simp only [Bool.false_eq_true, false_and, false_iff]
    intro h
    exact absurd (hbiff.mpr h.2.2.1).1 (by simp)
  have lenSmall : req.payload.length < 2 ^ 32 := by
    have := long rfl
    unfold IpSpec.sendPayloadLength6 at this; omega
  have sendOk : req.options = [] ↔ IpSpec.Sendable6 (conf s.config Q S F H)
      (m.setPathMtu true req.source req.destination req.tos 65575) req :=
    ⟨fun h => hbiff.mp ⟨rfl, h⟩, fun h => (hbiff.mpr h).2⟩
  rw [ite_yes rfl, hsl, bind_ok]
  rw [neighbor_message6_spec r.protocol sl req pay vp, bind_ok]
  by_cases nd : IpSpec.neighborMessage6 req = true
  · rw [ite_yes nd]
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_and, false_iff]
    intro h
    rw [h.2.2.2.1] at nd
    cases nd
  rw [ite_no nd, hn, bind_ok]
  have ndf : IpSpec.neighborMessage6 req = false := by simpa using nd
  obtain ⟨total, ht, htv⟩ := ok_of_spec (U64.add_spec (x := 40#u64) (y := n) (by
    have : n.val < 2 ^ 32 := by rw [nlen]; exact lenSmall
    scalar_tac))
  have totalv : total.val = 40 + req.payload.length := by rw [htv, ← nlen]; rfl
  rw [ht, bind_ok]
  -- The clauses from the length on, the same after either Jumbo test.
  have tail : ∀ (assuredOk : 1500 < 40 + req.payload.length →
        40 + req.payload.length ≤ req.receiverLimit.getD 1500)
      (jumbo : req.protocol = 0 → IpSpec.jumboFieldFrom req.payload
        req.payload.length 2 (8 + 8 * byteAt req.payload 1) = none),
      ∃ b, (if n > 65535#u64 then ok false
        else do
          let b3 ← send6.chain_has_fragment r.protocol sl
          if b3 = true then ok false
          else do
            let emtu ← engine.Ip.emtu_s6 inst s src dst
            let i1 ← ok total
            if i1 ≤ emtu then ok false
            else do
              let o1 ← send6.plan_for6 r.protocol sl 0#u64 emtu
              match o1 with
              | none => ok false
              | some plan => do
                let i2 ← lift (UScalar.cast .U64 Q)
                ok (decide (plan.count ≤ i2))) = ok b ∧
        (b = true ∧ req.options = [] ↔ IpSpec.Fragmentable6 (conf s.config Q S F H) m req) := by
    intro assuredOk jumbo
    by_cases big : 65535 < req.payload.length
    · have c : n > 65535#u64 := by
        show (65535#u64 : U64).val < n.val; rw [nlen]; exact big
      rw [ite_yes c]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_and, false_iff]
      intro h; have := h.2.2.2.2.2.2.1; omega
    have c : ¬ n > 65535#u64 := by
      show ¬ (65535#u64 : U64).val < n.val; rw [nlen]; exact big
    rw [ite_no c]
    rw [chain_has_fragment_spec, bind_ok, ← pay, ← vp]
    by_cases ch : FictionetSpec.Ip.chainHasFragment req.protocol req.payload = true
    · rw [ite_yes ch]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_and, false_iff]
      intro h; rw [h.2.2.2.2.2.2.2.1] at ch; cases ch
    rw [ite_no ch]
    have chf : FictionetSpec.Ip.chainHasFragment req.protocol req.payload = false := by
      simpa using ch
    rw [he, bind_ok, bind_ok]
    by_cases fits : 40 + req.payload.length ≤ emtu.val
    · have c : total ≤ emtu := by show total.val ≤ emtu.val; rw [totalv]; exact fits
      rw [ite_yes c]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_and, false_iff]
      intro h; have := h.2.1; omega
    have c : ¬ total ≤ emtu := by show ¬ total.val ≤ emtu.val; rw [totalv]; exact fits
    rw [ite_no c]
    have plen : sl.val.length ≤ 65535 := by omega
    have psplit : IpSpec.split6 req =
        IpSpec.perFragment6 (octets sl.val) (sl.val.length + 1) r.protocol.val 0 0 0 := by
      unfold IpSpec.split6; rw [pay, octets_length, vp]
    have rows : (conf s.config Q S F H).transmittedRows = Q.val := rfl
    have qcast : (UScalar.cast .U64 Q).val = Q.val := cast_u64_usize Q
    rw [hev] at fits
    cases hsp : IpSpec.perFragment6 (octets sl.val) (sl.val.length + 1) r.protocol.val 0 0 0 with
    | none =>
      rw [plan_for6_none r.protocol sl emtu plen hsp, bind_ok]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_and, false_iff]
      intro h
      obtain ⟨k, f, hkf, -⟩ := h.2.2.2.2.2.2.2.2
      rw [psplit, hsp] at hkf
      cases hkf
    | some kf =>
      obtain ⟨k, f⟩ := kf
      obtain ⟨o1, ho1, out⟩ := plan_for6_spec s.config Q S F H r.protocol sl emtu plen
      obtain ⟨iff1, out1⟩ := out k f hsp
      rw [ho1, bind_ok]
      rw [← pay, sllen, ← vp, hev] at iff1
      rw [sllen, hev] at out1
      rcases o1 with _ | pl
      · refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_and, false_iff]
        intro h
        obtain ⟨k', f', hkf, a, b', c', d, -⟩ := h.2.2.2.2.2.2.2.2
        rw [psplit, hsp] at hkf
        simp only [Option.some.injEq, Prod.mk.injEq] at hkf
        obtain ⟨rfl, rfl⟩ := hkf
        exact absurd (iff1.mpr ⟨a, b', c', d⟩) (by simp)
      obtain ⟨-, -, -, -, pcount⟩ := out1 pl rfl
      obtain ⟨a, b', c', d⟩ := iff1.mp rfl
      simp only [lift, bind_ok]
      refine ⟨_, rfl, ?_⟩
      have cnt : decide (pl.count ≤ UScalar.cast .U64 Q) = true ↔
          (IpSpec.fragmentPlan6 (IpSpec.emtuS6 (conf s.config Q S F H) m req.source
            req.destination) k (req.payload.length - k)).length ≤
            (conf s.config Q S F H).transmittedRows := by
        rw [decide_eq_true_iff, rows, ← pcount, ← qcast]
        exact UScalar.le_equiv _ _
      rw [cnt, sendOk]
      constructor
      · rintro ⟨hc, hsend⟩
        exact ⟨v6, by omega, hsend, ndf, assuredOk, jumbo, by omega, chf, k, f,
          by rw [psplit, hsp], a, b', c', d, hc⟩
      · rintro ⟨-, -, hsend, -, -, -, -, -, k', f', hkf, -, -, -, -, hc⟩
        rw [psplit, hsp] at hkf
        simp only [Option.some.injEq, Prod.mk.injEq] at hkf
        obtain ⟨rfl, rfl⟩ := hkf
        exact ⟨hc, hsend⟩
  -- The receiver's limit, then the Jumbo test.
  have rest : ∀ assured : U64, assured.val = req.receiverLimit.getD 1500 →
      ∃ b, (if (decide (total > 1500#u64) && decide (total > assured)) = true then ok false
        else if r.protocol = 0#u8 then do
          let o ← send6.supplied_jumbo sl
          let b2 := core.option.Option.is_some o
          if b2 = true then ok false
          else if n > 65535#u64 then ok false
          else do
            let b3 ← send6.chain_has_fragment r.protocol sl
            if b3 = true then ok false
            else do
              let emtu ← engine.Ip.emtu_s6 inst s src dst
              let i1 ← ok total
              if i1 ≤ emtu then ok false
              else do
                let o1 ← send6.plan_for6 r.protocol sl 0#u64 emtu
                match o1 with
                | none => ok false
                | some plan => do
                  let i2 ← lift (UScalar.cast .U64 Q)
                  ok (decide (plan.count ≤ i2))
        else if n > 65535#u64 then ok false
        else do
          let b2 ← send6.chain_has_fragment r.protocol sl
          if b2 = true then ok false
          else do
            let emtu ← engine.Ip.emtu_s6 inst s src dst
            let i1 ← ok total
            if i1 ≤ emtu then ok false
            else do
              let o ← send6.plan_for6 r.protocol sl 0#u64 emtu
              match o with
              | none => ok false
              | some plan => do
                let i2 ← lift (UScalar.cast .U64 Q)
                ok (decide (plan.count ≤ i2))) = ok b ∧
        (b = true ∧ req.options = [] ↔ IpSpec.Fragmentable6 (conf s.config Q S F H) m req) := by
    intro assured hav
    by_cases unassured : 1500 < 40 + req.payload.length ∧
        req.receiverLimit.getD 1500 < 40 + req.payload.length
    · have c : (decide (total > 1500#u64) && decide (total > assured)) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv]
        exact ⟨by rw [totalv]; exact unassured.1, by rw [totalv, hav]; exact unassured.2⟩
      rw [ite_yes c]
      refine ⟨false, rfl, ?_⟩
      simp only [Bool.false_eq_true, false_and, false_iff]
      intro h
      have := h.2.2.2.2.1 unassured.1
      omega
    have c : ¬ (decide (total > 1500#u64) && decide (total > assured)) = true := by
      simp only [Bool.and_eq_true, decide_eq_true_eq, gt_iff_lt, UScalar.lt_equiv]
      rw [totalv, hav]
      intro h
      exact unassured h
    rw [ite_no c]
    have assuredOk : 1500 < 40 + req.payload.length →
        40 + req.payload.length ≤ req.receiverLimit.getD 1500 := by
      intro h; by_contra h'; exact unassured ⟨h, by omega⟩
    by_cases p0 : r.protocol = 0#u8
    · rw [ite_yes p0]
      obtain ⟨o, ho, hov⟩ := supplied_jumbo_spec sl
      rw [ho, bind_ok, is_some_eq]
      have p0v : req.protocol = 0 := by rw [vp, p0]; rfl
      rw [sllen, ← pay] at hov
      by_cases js : o.isSome = true
      · rw [ite_yes js]
        refine ⟨false, rfl, ?_⟩
        simp only [Bool.false_eq_true, false_and, false_iff]
        intro h
        have := h.2.2.2.2.2.1 p0v
        rw [this] at hov
        simp only [Option.isNone_none, Option.isNone_iff_eq_none] at hov
        rw [hov] at js
        cases js
      rw [ite_no js]
      apply tail assuredOk
      intro _
      have : o.isNone = true := by simpa using js
      rw [hov] at this
      simpa using this
    · rw [ite_no p0]
      apply tail assuredOk
      intro h
      exact absurd (by rw [← vp, h] : r.protocol.val = 0) (fun e => p0 (by rw [u_eq]; exact e))
  split
  · rename_i heq
    rw [bind_ok]
    exact rest _ (by rw [vl, heq]; rfl)
  · rename_i v heq
    rw [bind_ok]
    exact rest _ (by rw [vl, heq]; exact U32.cast_U64_val_eq v)

#print axioms IpRust.sendable6_length
#print axioms IpRust.fragmentable6_spec

end Fragmentable6
end IpRust

#print axioms IpRust.split_step6_spec
#print axioms IpRust.per_fragment6_loop_spec
#print axioms IpRust.per_fragment6_spec
#print axioms IpRust.perFragment6_bounds
#print axioms IpRust.plan6_spec
#print axioms IpRust.plan_for6_spec
#print axioms IpRust.plan_for6_none
#print axioms IpRust.neighbor_message6_spec
