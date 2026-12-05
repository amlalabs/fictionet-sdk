import MptcpProofs.Lemmas.Decode

/-! # Each MPTCP subtype's decoder against its RFC 8684 layout

One theorem per subtype decoder of `protocols/mptcp/src/mptcp.rs`
(`capable`, `join`, `dss`, `add_addr`), each against the spec's decoder of
that subtype (`MptcpSpec.decodeCapable`, `decodeJoin`, `decodeDss`,
`decodeAddAddr`), in the form `RelOf` states: a value exactly when the
spec decodes the option on the segments `Fits` names, to `abs`. -/

open Aeneas Aeneas.Std Result
open fictionet_proto_mptcp MptcpOptionBytes

namespace MptcpOptionDecode

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unnecessarySeqFocus false

/-- An inner decoder's result against the spec's decoder of its subtype. -/
def RelOf {α : Type} (opt : List U8)
    (spec : MptcpSpec.SegFlags → Except MptcpSpec.DecodeError MptcpSpec.MptcpOption)
    (wrap : α → mptcp.MptcpOption) : core.result.Result α mptcp.Error → Prop
  | .Ok v => ∀ ctx o, spec ctx = .ok o ↔ (Fits ctx (wrap v) ∧ o = abs ctx opt (wrap v))
  | .Err _ => ∀ ctx o, spec ctx ≠ .ok o

/-- The fitting segments decode to the value and the others to nothing. -/
theorem iff_of {spec : MptcpSpec.SegFlags → Except MptcpSpec.DecodeError MptcpSpec.MptcpOption}
    {P : MptcpSpec.SegFlags → Prop} {val : MptcpSpec.SegFlags → MptcpSpec.MptcpOption}
    (yes : ∀ ctx, P ctx → spec ctx = .ok (val ctx)) (no : ∀ ctx, ¬ P ctx → ∀ o, spec ctx ≠ .ok o) :
    ∀ ctx o, spec ctx = .ok o ↔ (P ctx ∧ o = val ctx) := by
  intro ctx o
  by_cases hp : P ctx
  · rw [yes ctx hp]
    constructor
    · intro e
      cases e
      exact ⟨hp, rfl⟩
    · rintro ⟨_, rfl⟩
      rfl
  · constructor
    · intro e
      exact absurd e (no ctx hp o)
    · rintro ⟨hp', _⟩
      exact absurd hp' hp

theorem wire_take (l : List U8) (n : Nat) : wire (l.take n) = (wire l).take n := by
  simp [wire, List.map_take]

theorem wire_drop (l : List U8) (n : Nat) : wire (l.drop n) = (wire l).drop n := by
  simp [wire, List.map_drop]

/-! ## MP_JOIN (RFC 8684 §3.2) -/

theorem lit_ne {L : U8} {n : Nat} (h : L = (⟨BitVec.ofNat _ n⟩ : U8) → False) (hn : n < 256) :
    L.val ≠ n := by
  intro e
  apply h
  apply UScalar.eq_of_val_eq
  rw [e]
  show n = (BitVec.ofNat 8 n).toNat
  rw [BitVec.toNat_ofNat]
  omega

theorem cons_of_length {rest : List U8} {n : Nat} (h : rest.length = n + 1) :
    ∃ a b, rest = a :: b ∧ b.length = n := by
  cases rest with
  | nil => simp at h
  | cons a b => exact ⟨a, b, rfl, by simpa using h⟩

theorem cast32_of {x : U64} {l : List U8} (h : x.val = Wire.beNat l) (hl : l.length = 4) :
    MptcpSpec.u32 (wire l) = UInt32.ofNat (x.val % 4294967296) := by
  have := cast32_eq h hl
  rw [UScalar.cast_val_eq] at this
  simpa using this.symm

theorem join_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) :
    ∃ r, mptcp.join buf L (b2.val % 16 % 2 == 1) (rest.headD 0#u8) = ok r ∧
      RelOf (k :: len :: b2 :: rest)
        (fun ctx => MptcpSpec.decodeJoin ctx (b2.val % 16) (wire rest)) .Join r := by
  unfold mptcp.join
  split
  · have hr : rest.length = 8 + 1 := by
      simp [UScalar.val] at hL
      omega
    obtain ⟨aid, body, rfl, hb⟩ := cons_of_length hr
    obtain ⟨x, hx, hxv⟩ := be_at h 4#usize 4#usize (by decide) (by decide)
    obtain ⟨y, hy, hyv⟩ := be_at h 8#usize 4#usize (by decide) (by decide)
    have hxv' : x.val = Wire.beNat (body.take 4) := by simpa using hxv (by simp; omega)
    have hyv' : y.val = Wire.beNat (body.drop 4) := by
      have := hyv (by simp; omega)
      simp at this
      rwa [List.take_of_length_le (by simp; omega)] at this
    have e1 := cast32_of hxv' (by simp; omega)
    have e2 := cast32_of hyv' (by simp; omega)
    rw [wire_take] at e1
    rw [wire_drop] at e2
    refine ⟨_, by simp only [hx, hy, lift, bind_ok]; rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · rintro ⟨syn, ack, rst⟩ ⟨hs, ha⟩
      simp only at hs ha
      subst hs
      subst ha
      simp [MptcpSpec.decodeJoin, hb, abs]
      exact ⟨e1, e2⟩
    · rintro ⟨syn, ack, rst⟩ hn o
      cases syn <;> cases ack <;> simp_all [MptcpSpec.decodeJoin, Fits]
  · have hr : rest.length = 12 + 1 := by
      simp [UScalar.val] at hL
      omega
    obtain ⟨aid, body, rfl, hb⟩ := cons_of_length hr
    obtain ⟨a, ha, hav⟩ := octets_at h 8#usize 4#usize (by simp; omega) (by simp; omega)
    obtain ⟨y, hy, hyv⟩ := be_at h 12#usize 4#usize (by decide) (by decide)
    have hav' : a.val = body.take 8 := by simpa using hav
    have hyv' : y.val = Wire.beNat (body.drop 8) := by
      have := hyv (by simp; omega)
      simp at this
      rwa [List.take_of_length_le (by simp; omega)] at this
    have e2 := cast32_of hyv' (by simp; omega)
    rw [wire_drop] at e2
    refine ⟨_, by simp only [ha, hy, lift, bind_ok]; rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · rintro ⟨syn, ack, rst⟩ ⟨hs, ha⟩
      simp only at hs ha
      subst hs
      subst ha
      simp [MptcpSpec.decodeJoin, hb, abs, hav']
      exact e2
    · rintro ⟨syn, ack, rst⟩ hn o
      cases syn <;> cases ack <;> simp_all [MptcpSpec.decodeJoin, Fits]
  · have hr : rest.length = 20 + 1 := by
      simp [UScalar.val] at hL
      omega
    obtain ⟨r0, body, rfl, hb⟩ := cons_of_length hr
    obtain ⟨a, ha, hav⟩ := octets_at h 20#usize 4#usize (by simp; omega) (by simp; omega)
    have hav' : a.val = body := by
      simp at hav
      rwa [List.take_of_length_le (by omega)] at hav
    refine ⟨_, by simp only [ha, lift, bind_ok]; rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · rintro ⟨syn, ack, rst⟩ ⟨hs, ha⟩
      simp only at hs ha
      subst hs
      subst ha
      simp [MptcpSpec.decodeJoin, hb, abs, hav']
    · rintro ⟨syn, ack, rst⟩ hn o
      cases syn <;> cases ack <;> simp_all [MptcpSpec.decodeJoin, Fits]
  · rename_i h12 h16 h24
    have n12 := lit_ne h12 (by decide)
    have n16 := lit_ne h16 (by decide)
    have n24 := lit_ne h24 (by decide)
    refine ⟨_, rfl, ?_⟩
    simp only [RelOf]
    rintro ⟨syn, ack, rst⟩ o
    cases rest with
    | nil => cases syn <;> cases ack <;> simp [MptcpSpec.decodeJoin]
    | cons a body =>
      simp only [List.length_cons] at hL
      cases syn <;> cases ack <;> simp [MptcpSpec.decodeJoin]
      all_goals (split <;> first | omega | simp)


/-! ## ADD_ADDR (RFC 8684 §3.4.1) -/

@[simp] theorem lit_val (n : Nat) : ((⟨BitVec.ofNat _ n⟩ : U8)).val = n % 256 := by
  show (BitVec.ofNat 8 n).toNat = _
  simp

@[simp] theorem uscalar_mk_val (n : BitVec 8) : (UScalar.mk n : U8).val = n.toNat := rfl

theorem u8_lit {L : U8} {n : Nat} (h : L.val = n) (hn : n < 256) : L = (⟨BitVec.ofNat _ n⟩ : U8) := by
  apply UScalar.eq_of_val_eq
  rw [h]
  show n = (BitVec.ofNat 8 n).toNat
  rw [BitVec.toNat_ofNat]
  omega


theorem cast16_of {x : U64} {l : List U8} (h : x.val = Wire.beNat l) (hl : l.length = 2) :
    MptcpSpec.u16 (wire l) = UInt16.ofNat (x.val % 65536) := by
  have := cast16_eq h hl
  rw [UScalar.cast_val_eq] at this
  simpa using this.symm

theorem take_all {l : List U8} {n : Nat} (h : l.length = n) : l.take n = l :=
  List.take_of_length_le (by omega)

theorem drop_take {l : List U8} {j w : Nat} (h : l.length = j + w) : (l.drop j).take w = l.drop j :=
  List.take_of_length_le (by simp; omega)

/-- The ADD_ADDR form with this many octets after its Address ID: the
address and port octets, and the truncated HMAC unless `echo`. -/
theorem add_addr_valid {buf : Std.Array U8 40#usize} {k len b2 aid : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: aid :: body)) (hL : L.val = body.length + 4)
    (h40 : body.length + 4 ≤ 40) (echo : Bool) (lo : Nat) (he : (lo % 2 == 1) = echo)
    (aw p : Nat) (haw : aw = 4 ∨ aw = 16) (hp : p = 0 ∨ p = 2)
    (hb : body.length = aw + p + (if echo then 0 else 8)) :
    ∃ r, mptcp.add_addr buf L echo aid = ok r ∧
      RelOf (k :: len :: b2 :: aid :: body)
        (fun _ => MptcpSpec.decodeAddAddr lo (wire (aid :: body))) .AddAddr r := by
  have win := window h
  have hlen : (k :: len :: b2 :: aid :: body).length = body.length + 4 := by simp
  obtain ⟨a4, ha4, ha4v⟩ := octets_val 4#usize buf 4#usize (by decide)
  obtain ⟨a16, ha16, ha16v⟩ := octets_val 16#usize buf 4#usize (by decide)
  obtain ⟨p8, hp8, hp8v⟩ := be_val buf 8#usize 2#usize (by decide) (by decide)
  obtain ⟨p20, hp20, hp20v⟩ := be_val buf 20#usize 2#usize (by decide) (by decide)
  obtain ⟨m8, hm8, hm8v⟩ := octets_val 8#usize buf 8#usize (by decide)
  obtain ⟨m10, hm10, hm10v⟩ := octets_val 8#usize buf 10#usize (by decide)
  obtain ⟨m20, hm20, hm20v⟩ := octets_val 8#usize buf 20#usize (by decide)
  obtain ⟨m22, hm22, hm22v⟩ := octets_val 8#usize buf 22#usize (by decide)
  have hecho : lo % 2 = (if echo then 1 else 0) := by
    cases echo <;> simp at he <;> simp <;> omega
  rcases haw with rfl | rfl <;> rcases hp with rfl | rfl <;> cases echo <;> simp at hb hecho
  · -- V4, no port, HMAC
    have hl := u8_lit (show L.val = 16 by omega) (by decide)
    subst hl
    have v4 : a4.val = body.take 4 := by
      rw [ha4v]; show List.take 4 (List.drop 4 buf.val) = _; rw [win 4 4 (by omega)]; simp
    have vm : m8.val = body.drop 4 := by
      rw [hm8v]; show List.take 8 (List.drop 8 buf.val) = _; rw [win 8 8 (by omega)]; simp
      omega
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha4, hm8, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v4, vm]
      first
        | done
        | (constructor
           · simp [List.take_take]
           · rw [List.drop_take, ← ep]
             simp [wire, List.map_take, List.map_drop])
    · intro ctx hn
      simp [Fits] at hn
  · -- V4, no port, echo
    have hl := u8_lit (show L.val = 8 by omega) (by decide)
    subst hl
    have v4 : a4.val = body.take 4 := by
      rw [ha4v]; show List.take 4 (List.drop 4 buf.val) = _; rw [win 4 4 (by omega)]; simp
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha4, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v4]
    · intro ctx hn
      simp [Fits] at hn
  · -- V4, port, HMAC
    have hl := u8_lit (show L.val = 18 by omega) (by decide)
    subst hl
    have v4 : a4.val = body.take 4 := by
      rw [ha4v]; show List.take 4 (List.drop 4 buf.val) = _; rw [win 4 4 (by omega)]; simp
    have vp : p8.val = Wire.beNat ((body.drop 4).take 2) := by
      rw [hp8v]; show Wire.beNat (List.take 2 (List.drop 8 buf.val)) = _; rw [win 8 2 (by omega)]; simp
    have ep := cast16_of vp (by simp; omega)
    have vm : m10.val = body.drop 6 := by
      rw [hm10v]; show List.take 8 (List.drop 10 buf.val) = _; rw [win 10 8 (by omega)]; simp
      omega
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha4, hp8, hm10, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v4, vm]
      constructor
      · simp [List.take_take]
      · rw [List.drop_take, ← ep]
        simp [wire, List.map_take, List.map_drop]
    · intro ctx hn
      simp [Fits] at hn
  · -- V4, port, echo
    have hl := u8_lit (show L.val = 10 by omega) (by decide)
    subst hl
    have v4 : a4.val = body.take 4 := by
      rw [ha4v]; show List.take 4 (List.drop 4 buf.val) = _; rw [win 4 4 (by omega)]; simp
    have vp : p8.val = Wire.beNat ((body.drop 4).take 2) := by
      rw [hp8v]; show Wire.beNat (List.take 2 (List.drop 8 buf.val)) = _; rw [win 8 2 (by omega)]; simp
    have ep := cast16_of vp (by simp; omega)
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha4, hp8, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v4]
      first
        | done
        | (constructor
           · simp [List.take_take]
           · rw [List.drop_take, ← ep]
             simp [wire, List.map_take, List.map_drop])
    · intro ctx hn
      simp [Fits] at hn
  · -- V6, no port, HMAC
    have hl := u8_lit (show L.val = 28 by omega) (by decide)
    subst hl
    have v16 : a16.val = body.take 16 := by
      rw [ha16v]; show List.take 16 (List.drop 4 buf.val) = _; rw [win 4 16 (by omega)]; simp
    have vm : m20.val = body.drop 16 := by
      rw [hm20v]; show List.take 8 (List.drop 20 buf.val) = _; rw [win 20 8 (by omega)]; simp
      omega
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha16, hm20, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v16, vm]
      first
        | done
        | (constructor
           · simp [List.take_take]
           · rw [List.drop_take, ← ep]
             simp [wire, List.map_take, List.map_drop])
    · intro ctx hn
      simp [Fits] at hn
  · -- V6, no port, echo
    have hl := u8_lit (show L.val = 20 by omega) (by decide)
    subst hl
    have v16 : a16.val = body.take 16 := by
      rw [ha16v]; show List.take 16 (List.drop 4 buf.val) = _; rw [win 4 16 (by omega)]; simp
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha16, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v16]
      first
        | done
        | (constructor
           · simp [List.take_take]
           · rw [List.drop_take, ← ep]
             simp [wire, List.map_take, List.map_drop])
    · intro ctx hn
      simp [Fits] at hn
  · -- V6, port, HMAC
    have hl := u8_lit (show L.val = 30 by omega) (by decide)
    subst hl
    have v16 : a16.val = body.take 16 := by
      rw [ha16v]; show List.take 16 (List.drop 4 buf.val) = _; rw [win 4 16 (by omega)]; simp
    have vp : p20.val = Wire.beNat ((body.drop 16).take 2) := by
      rw [hp20v]; show Wire.beNat (List.take 2 (List.drop 20 buf.val)) = _; rw [win 20 2 (by omega)]
      simp
    have ep := cast16_of vp (by simp; omega)
    have vm : m22.val = body.drop 18 := by
      rw [hm22v]; show List.take 8 (List.drop 22 buf.val) = _; rw [win 22 8 (by omega)]; simp
      omega
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha16, hp20, hm22, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v16, vm]
      first
        | done
        | (constructor
           · simp [List.take_take]
           · rw [List.drop_take, ← ep]
             simp [wire, List.map_take, List.map_drop])
    · intro ctx hn
      simp [Fits] at hn
  · -- V6, port, echo
    have hl := u8_lit (show L.val = 22 by omega) (by decide)
    subst hl
    have v16 : a16.val = body.take 16 := by
      rw [ha16v]; show List.take 16 (List.drop 4 buf.val) = _; rw [win 4 16 (by omega)]; simp
    have vp : p20.val = Wire.beNat ((body.drop 16).take 2) := by
      rw [hp20v]; show Wire.beNat (List.take 2 (List.drop 20 buf.val)) = _; rw [win 20 2 (by omega)]
      simp
    have ep := cast16_of vp (by simp; omega)
    refine ⟨_, by
      unfold mptcp.add_addr
      simp [ha16, hp20, lift, u8_add_eq, u8_checked_sub_some, usize_add_eq,
        core.convert.num.FromUsizeU8.from_val_eq] <;> rfl, ?_⟩
    simp only [RelOf]
    apply iff_of
    · intro ctx _
      simp [MptcpSpec.decodeAddAddr, abs, hb, hecho, v16]
      first
        | done
        | (constructor
           · simp [List.take_take]
           · rw [List.drop_take, ← ep]
             simp [wire, List.map_take, List.map_drop])
    · intro ctx hn
      simp [Fits] at hn

theorem add_addr_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) :
    ∃ r, mptcp.add_addr buf L (b2.val % 16 % 2 == 1) (rest.headD 0#u8) = ok r ∧
      RelOf (k :: len :: b2 :: rest)
        (fun _ => MptcpSpec.decodeAddAddr (b2.val % 16) (wire rest)) .AddAddr r := by
  cases rest with
  | nil =>
    have hl := u8_lit (show L.val = 3 by simp at hL; omega) (by decide)
    subst hl
    have hr : mptcp.add_addr buf (⟨BitVec.ofNat _ 3⟩ : U8) (b2.val % 16 % 2 == 1) 0#u8 =
        ok (.Err .Length) := by
      unfold mptcp.add_addr
      cases (b2.val % 16 % 2 == 1) <;> simp [lift, u8_add_eq, u8_checked_sub_none]
    refine ⟨_, hr, ?_⟩
    simp only [RelOf]
    intro ctx o
    simp [MptcpSpec.decodeAddAddr]
  | cons aid body =>
    simp only [List.length_cons] at hL h40
    have hL' : L.val = body.length + 4 := by omega
    have h40' : body.length + 4 ≤ 40 := by omega
    simp only [List.headD_cons]
    by_cases hv : ∃ aw p, (aw = 4 ∨ aw = 16) ∧ (p = 0 ∨ p = 2) ∧
        body.length = aw + p + (if (b2.val % 16 % 2 == 1) then 0 else 8)
    · obtain ⟨aw, p, haw, hp, hb⟩ := hv
      exact add_addr_valid h hL' h40' _ _ rfl aw p haw hp hb
    · have hn : ∀ aw p, (aw = 4 ∨ aw = 16) → (p = 0 ∨ p = 2) →
          body.length ≠ aw + p + (if (b2.val % 16 % 2 == 1) then 0 else 8) :=
        fun aw p ha hp e => hv ⟨aw, p, ha, hp, e⟩
      have n1 := hn 4 0 (by simp) (by simp)
      have n2 := hn 4 2 (by simp) (by simp)
      have n3 := hn 16 0 (by simp) (by simp)
      have n4 := hn 16 2 (by simp) (by simp)
      generalize he : (b2.val % 16 % 2 == 1) = e at n1 n2 n3 n4 ⊢
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.reduceAdd] at n1 n2 n3 n4
      have hr : mptcp.add_addr buf L e aid = ok (.Err .Length) := by
        unfold mptcp.add_addr
        cases e
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.reduceAdd] at n1 n2 n3 n4
          by_cases hlt : L.val < 12
          · simp [lift, u8_add_eq, u8_checked_sub_none, hlt]
          · by_cases h16 : 16 ≤ L.val - 12
            · simp [lift, u8_add_eq, u8_checked_sub_some, show 12 ≤ L.val by omega, h16,
                show L.val - 12 ≠ 16 by omega, show L.val - 12 ≠ 18 by omega]
            · simp [lift, u8_add_eq, u8_checked_sub_some, show 12 ≤ L.val by omega, h16,
                show L.val - 12 ≠ 4 by omega, show L.val - 12 ≠ 6 by omega]
        · simp only [↓reduceIte, Nat.add_zero, Nat.reduceAdd] at n1 n2 n3 n4
          by_cases hlt : L.val < 4
          · simp [lift, u8_add_eq, u8_checked_sub_none, hlt]
          · by_cases h16 : 16 ≤ L.val - 4
            · simp [lift, u8_add_eq, u8_checked_sub_some, show 4 ≤ L.val by omega, h16,
                show L.val - 4 ≠ 16 by omega, show L.val - 4 ≠ 18 by omega]
            · simp [lift, u8_add_eq, u8_checked_sub_some, show 4 ≤ L.val by omega, h16,
                show L.val - 4 ≠ 4 by omega, show L.val - 4 ≠ 6 by omega]
      refine ⟨_, hr, ?_⟩
      simp only [RelOf]
      intro ctx o
      simp [MptcpSpec.decodeAddAddr]
      cases e
      · have hlo : b2.val % 2 = 0 := by simp at he; omega
        simp at n1 n2 n3 n4
        simp [hlo]
        split_ifs <;> first | omega | simp
      · have hlo : b2.val % 2 = 1 := by simp at he; omega
        simp at n1 n2 n3 n4
        simp [hlo]
        split_ifs <;> first | omega | simp

/-! ## DSS (RFC 8684 §3.3) -/

theorem dss_0000_4 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 0)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 4 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0000_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 0) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 4 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_0001_4 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 0)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 4 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0001_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 0) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 4 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_0010_14 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 10)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 14 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0010_16 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 12)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 16 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0010_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 10) (hb1 : body.length ≠ 12) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 14 by omega, show L.val ≠ 16 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_0011_18 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 14)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 18 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0011_20 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 16)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 20 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0011_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 14) (hb1 : body.length ≠ 16) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 18 by omega, show L.val ≠ 20 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_0100_4 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 0)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 4 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0100_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 0) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 4 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_0101_4 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 0)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 4 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0101_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 0) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 4 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_0110_14 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 10)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 14 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0110_16 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 12)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 16 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0110_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 10) (hb1 : body.length ≠ 12) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 14 by omega, show L.val ≠ 16 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_0111_18 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 14)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 18 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0111_20 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 16)
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 20 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_0111_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 14) (hb1 : body.length ≠ 16) 
    (hA : fl.val % 2 = 0) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 18 by omega, show L.val ≠ 20 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_1000_8 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 4)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 8 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1000_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 4) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 8 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_1001_8 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 4)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 8 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1001_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 4) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 8 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_1010_18 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 14)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 18 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1010_20 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 16)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 20 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1010_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 14) (hb1 : body.length ≠ 16) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 18 by omega, show L.val ≠ 20 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_1011_22 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 18)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 22 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1011_24 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 20)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 24 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1011_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 18) (hb1 : body.length ≠ 20) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 0) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 22 by omega, show L.val ≠ 24 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_1100_12 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 8)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 12 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1100_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 8) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 12 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_1101_12 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 8)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 12 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1101_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 8) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 0)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 12 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0]

theorem dss_1110_22 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 18)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 22 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1110_24 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 20)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 24 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1110_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 18) (hb1 : body.length ≠ 20) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 0) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 22 by omega, show L.val ≠ 24 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_1111_26 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 22)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 26 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1111_28 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 24)
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  have hl := u8_lit (show L.val = 28 by omega) (by decide)
  subst hl
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · intro ctx _
    simp [MptcpSpec.decodeDss, abs, hA, ha, hM, hm, hb, window h, seq, mapping,
      MptcpSpec.seqField, List.take_of_length_le, u16_ofNat_mod, u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · intro ctx hn
    simp [Fits] at hn

theorem dss_1111_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb0 : body.length ≠ 22) (hb1 : body.length ≠ 24) 
    (hA : fl.val % 2 = 1) (ha : fl.val / 2 % 2 = 1) (hM : fl.val / 4 % 2 = 1)
    (hm : fl.val / 8 % 2 = 1) :
    ∃ r, mptcp.dss buf L fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body) (fun _ => MptcpSpec.decodeDss (wire (fl :: body))) .Dss r := by
  have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
  have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
  have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
  have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
  have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
  refine ⟨_, by
    unfold mptcp.dss mptcp.sequence
    simp only [lift, bind_ok, eA, ea, em, eM, eF]
    simp [hA, ha, hM, hm, u8_add_eq, usize_add_eq, be_eq,
      core.convert.num.FromUsizeU8.from_val_eq, show L.val ≠ 26 by omega, show L.val ≠ 28 by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  intro ctx o
  simp [MptcpSpec.decodeDss, hA, ha, hM, hm, hb0, hb1]

theorem dss_rel {buf : Std.Array U8 40#usize} {k len b2 : U8} {rest : List U8} {L : U8}
    (h : Holds buf (k :: len :: b2 :: rest)) (hL : L.val = rest.length + 3)
    (h40 : rest.length + 3 ≤ 40) :
    ∃ r, mptcp.dss buf L (rest.headD 0#u8) = ok r ∧
      RelOf (k :: len :: b2 :: rest) (fun _ => MptcpSpec.decodeDss (wire rest)) .Dss r := by
  cases rest with
  | nil =>
    have hl := u8_lit (show L.val = 3 by simp at hL; omega) (by decide)
    subst hl
    have eA := u8_bit_and 0#u8 mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
    have ea := u8_bit_and 0#u8 mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
    have em := u8_bit_and 0#u8 mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
    have eM := u8_and_zero 0#u8 mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
    have eF := u8_bit_and 0#u8 mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
    refine ⟨_, by
      unfold mptcp.dss mptcp.sequence
      simp only [lift, bind_ok, eA, ea, em, eM, eF]
      simp [u8_add_eq, usize_add_eq, be_eq, core.convert.num.FromUsizeU8.from_val_eq]
      <;> rfl, ?_⟩
    simp only [RelOf]
    intro ctx o
    simp [MptcpSpec.decodeDss]
  | cons fl body =>
    simp only [List.length_cons] at hL h40
    replace hL : L.val = body.length + 4 := by omega
    simp only [List.headD_cons]
    have eA := u8_bit_and fl mptcp.DSS_ACK 0 (by simp [mptcp.DSS_ACK]) (by decide)
    have ea := u8_bit_and fl mptcp.DSS_LONG_ACK 1 (by simp [mptcp.DSS_LONG_ACK]) (by decide)
    have em := u8_bit_and fl mptcp.DSS_LONG_DSN 3 (by simp [mptcp.DSS_LONG_DSN]) (by decide)
    have eM := u8_and_zero fl mptcp.DSS_MAPPING 2 (by simp [mptcp.DSS_MAPPING]) (by decide)
    have eF := u8_bit_and fl mptcp.DSS_DATA_FIN 4 (by simp [mptcp.DSS_DATA_FIN]) (by decide)
    have bA : fl.val % 2 = 0 ∨ fl.val % 2 = 1 := by omega
    have ba : fl.val / 2 % 2 = 0 ∨ fl.val / 2 % 2 = 1 := by omega
    have bM : fl.val / 4 % 2 = 0 ∨ fl.val / 4 % 2 = 1 := by omega
    have bm : fl.val / 8 % 2 = 0 ∨ fl.val / 8 % 2 = 1 := by omega
    rcases bA with hA | hA <;> rcases ba with ha | ha <;> rcases bM with hM | hM <;>
      rcases bm with hm | hm
    · -- A = 0, a = 0, M = 0, m = 0
      by_cases hb : body.length = 0
      · exact dss_0000_4 h hL hb hA ha hM hm
      · exact dss_0000_bad h hL hb hA ha hM hm
    · -- A = 0, a = 0, M = 0, m = 1
      by_cases hb : body.length = 0
      · exact dss_0001_4 h hL hb hA ha hM hm
      · exact dss_0001_bad h hL hb hA ha hM hm
    · -- A = 0, a = 0, M = 1, m = 0
      by_cases hb : body.length = 10
      · exact dss_0010_14 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 12
        · exact dss_0010_16 h hL hb' hA ha hM hm
        · exact dss_0010_bad h hL hb hb' hA ha hM hm
    · -- A = 0, a = 0, M = 1, m = 1
      by_cases hb : body.length = 14
      · exact dss_0011_18 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 16
        · exact dss_0011_20 h hL hb' hA ha hM hm
        · exact dss_0011_bad h hL hb hb' hA ha hM hm
    · -- A = 0, a = 1, M = 0, m = 0
      by_cases hb : body.length = 0
      · exact dss_0100_4 h hL hb hA ha hM hm
      · exact dss_0100_bad h hL hb hA ha hM hm
    · -- A = 0, a = 1, M = 0, m = 1
      by_cases hb : body.length = 0
      · exact dss_0101_4 h hL hb hA ha hM hm
      · exact dss_0101_bad h hL hb hA ha hM hm
    · -- A = 0, a = 1, M = 1, m = 0
      by_cases hb : body.length = 10
      · exact dss_0110_14 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 12
        · exact dss_0110_16 h hL hb' hA ha hM hm
        · exact dss_0110_bad h hL hb hb' hA ha hM hm
    · -- A = 0, a = 1, M = 1, m = 1
      by_cases hb : body.length = 14
      · exact dss_0111_18 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 16
        · exact dss_0111_20 h hL hb' hA ha hM hm
        · exact dss_0111_bad h hL hb hb' hA ha hM hm
    · -- A = 1, a = 0, M = 0, m = 0
      by_cases hb : body.length = 4
      · exact dss_1000_8 h hL hb hA ha hM hm
      · exact dss_1000_bad h hL hb hA ha hM hm
    · -- A = 1, a = 0, M = 0, m = 1
      by_cases hb : body.length = 4
      · exact dss_1001_8 h hL hb hA ha hM hm
      · exact dss_1001_bad h hL hb hA ha hM hm
    · -- A = 1, a = 0, M = 1, m = 0
      by_cases hb : body.length = 14
      · exact dss_1010_18 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 16
        · exact dss_1010_20 h hL hb' hA ha hM hm
        · exact dss_1010_bad h hL hb hb' hA ha hM hm
    · -- A = 1, a = 0, M = 1, m = 1
      by_cases hb : body.length = 18
      · exact dss_1011_22 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 20
        · exact dss_1011_24 h hL hb' hA ha hM hm
        · exact dss_1011_bad h hL hb hb' hA ha hM hm
    · -- A = 1, a = 1, M = 0, m = 0
      by_cases hb : body.length = 8
      · exact dss_1100_12 h hL hb hA ha hM hm
      · exact dss_1100_bad h hL hb hA ha hM hm
    · -- A = 1, a = 1, M = 0, m = 1
      by_cases hb : body.length = 8
      · exact dss_1101_12 h hL hb hA ha hM hm
      · exact dss_1101_bad h hL hb hA ha hM hm
    · -- A = 1, a = 1, M = 1, m = 0
      by_cases hb : body.length = 18
      · exact dss_1110_22 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 20
        · exact dss_1110_24 h hL hb' hA ha hM hm
        · exact dss_1110_bad h hL hb hb' hA ha hM hm
    · -- A = 1, a = 1, M = 1, m = 1
      by_cases hb : body.length = 22
      · exact dss_1111_26 h hL hb hA ha hM hm
      · by_cases hb' : body.length = 24
        · exact dss_1111_28 h hL hb' hA ha hM hm
        · exact dss_1111_bad h hL hb hb' hA ha hM hm

/-! ## MP_CAPABLE (RFC 8684 §3.1, RFC 6824 §3.1) -/

/-- The facts about the flag octet the decoder's tests read. -/
structure CapFlags (fl : U8) : Prop where
  b : ((fl &&& mptcp.CAPABLE_B) != 0#u8) = (fl.val / 2 ^ 6 % 2 == 1)
  a : ((fl &&& mptcp.CAPABLE_A) != 0#u8) = (fl.val / 2 ^ 7 % 2 == 1)
  c : ((fl &&& mptcp.CAPABLE_C) != 0#u8) = (fl.val / 2 ^ 5 % 2 == 1)
  all : (fl &&& mptcp.algorithm.ALL).val = fl.val % 2 ^ 5
  all0 : (fl &&& mptcp.algorithm.ALL_V0).val = fl.val % 2 ^ 6

theorem capFlags (fl : U8) : CapFlags fl where
  b := u8_bit_and fl _ 6 (by simp [mptcp.CAPABLE_B]) (by decide)
  a := u8_bit_and fl _ 7 (by simp [mptcp.CAPABLE_A]) (by decide)
  c := u8_bit_and fl _ 5 (by simp [mptcp.CAPABLE_C]) (by decide)
  all := u8_and_mod fl _ 5 (by simp [mptcp.algorithm.ALL])
  all0 := u8_and_mod fl _ 6 (by simp [mptcp.algorithm.ALL_V0])

theorem u8_eq_zero (x : U8) : (x = 0#u8) = (x.val = 0) := by
  apply propext
  constructor
  · intro e; rw [e]; rfl
  · intro e; exact UScalar.eq_of_val_eq (by rw [e]; rfl)

theorem cap_v0_12 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 8) (hv : ver.val = 0) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 64 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 12 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = True := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    subst hf
    cases ack
    all_goals
      simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
        window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
        u32_ofNat_mod, u64_ofNat_mod]
      try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
        MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_v0_20 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 16) (hv : ver.val = 0) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 64 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 20 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = True := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_v1_4 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 0) (hv : ver.val = 1) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 32 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 4 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_v1_12 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 8) (hv : ver.val = 1) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 32 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 12 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_v1_20 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 16) (hv : ver.val = 1) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 32 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 20 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_v1_22 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 18) (hv : ver.val = 1) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 32 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 22 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_v1_24 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 20) (hv : ver.val = 1) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 32 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 24 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb]

theorem cap_vn_4 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hb : body.length = 0) (hv : 2 ≤ ver.val) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % 32 ≠ 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hl := u8_lit (show L.val = 4 by omega) (by decide)
  subst hl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨_, by
    unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq, show ver.val ≠ 0 by omega, show 1 < ver.val by omega]
    <;> rfl, ?_⟩
  simp only [RelOf]
  apply iff_of
  · rintro ⟨syn, ack, rst⟩ hf
    simp [Fits, hv, show ver.val ≠ 0 by omega, show 1 < ver.val by omega] at hf
    obtain ⟨rfl, rfl⟩ := hf
    simp [MptcpSpec.decodeCapable, abs, capable, flags1, flags0, hv, hB, halg, hb, F.all, F.all0, show ver.val ≠ 0 by omega, show 1 < ver.val by omega,
      window h, MptcpSpec.flagsV1, MptcpSpec.flagsV0, List.take_of_length_le, u16_ofNat_mod,
      u32_ofNat_mod, u64_ofNat_mod]
    try simp only [← List.map_take, ← List.map_drop, MptcpSpec.u32, MptcpSpec.u16,
      MptcpSpec.u64, beNat_wire, and_self, and_true, true_and]
  · rintro ⟨syn, ack, rst⟩ hn o
    cases syn <;> cases ack <;> simp [Fits, hv, show ver.val ≠ 0 by omega, show 1 < ver.val by omega] at hn <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, MptcpSpec.flagsV0, hv, hB, halg, hb, show ver.val ≠ 0 by omega, show 1 < ver.val by omega]


theorem cap_B {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hB : fl.val / 64 % 2 = 1) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  refine ⟨.Err .Extensibility, ?_, ?_⟩
  · unfold mptcp.capable mptcp.capable_keys
    by_cases hv : ver.val = 0
    · have hv0 : (ver = 0#u8) = True := by rw [u8_eq_zero]; simp; omega
      simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
      simp [hB]
    · have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
      simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
      simp [hB]
  · simp only [RelOf]
    rintro ⟨syn, ack, rst⟩ o
    cases syn <;> cases ack <;> simp [MptcpSpec.decodeCapable, hB] <;> (try split_ifs) <;> simp

theorem cap_alg0 {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hB : fl.val / 64 % 2 = 0)
    (halg : fl.val % (if ver.val = 0 then 64 else 32) = 0) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  refine ⟨.Err .Value, ?_, ?_⟩
  · unfold mptcp.capable mptcp.capable_keys
    by_cases hv : ver.val = 0
    · have hv0 : (ver = 0#u8) = True := by rw [u8_eq_zero]; simp; omega
      simp only [hv, ↓reduceIte] at halg
      simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
      simp [hB, halg]
    · have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
      simp only [hv, ↓reduceIte] at halg
      simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
      simp [hB, halg]
  · simp only [RelOf]
    rintro ⟨syn, ack, rst⟩ o
    by_cases hv : ver.val = 0
    · simp only [hv, ↓reduceIte] at halg
      cases syn <;> cases ack <;>
        simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, hB, halg, hv]
    · simp only [hv, ↓reduceIte] at halg
      cases syn <;> cases ack <;>
        simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hB, halg, hv] <;> (try split_ifs) <;> simp

theorem cap_v0_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hv : ver.val = 0) (hB : fl.val / 64 % 2 = 0) (halg : fl.val % 64 ≠ 0)
    (h12 : L.val ≠ 12) (h20 : L.val ≠ 20) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hv0 : (ver = 0#u8) = True := by rw [u8_eq_zero]; simp; omega
  refine ⟨.Err .Length, ?_, ?_⟩
  · unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    split <;> simp_all
  · simp only [RelOf]
    rintro ⟨syn, ack, rst⟩ o
    cases syn <;> cases ack <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV0, hB, halg, hv] <;> (try split_ifs) <;>
      first | omega | simp

theorem cap_v1_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hv : ver.val = 1) (hB : fl.val / 64 % 2 = 0) (halg : fl.val % 32 ≠ 0)
    (h4 : L.val ≠ 4) (h12 : L.val ≠ 12) (h20 : L.val ≠ 20) (h22 : L.val ≠ 22) (h24 : L.val ≠ 24) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨.Err .Length, ?_, ?_⟩
  · unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, hv, be_eq]
    split <;> simp_all
  · simp only [RelOf]
    rintro ⟨syn, ack, rst⟩ o
    have hb0 : body.length ≠ 0 := by omega
    have hb0' : body ≠ [] := fun e => hb0 (by rw [e]; rfl)
    cases syn <;> cases ack <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hB, halg, hv, hb0, hb0'] <;> (try split_ifs) <;>
      first | omega | simp

theorem cap_vn_bad {buf : Std.Array U8 40#usize} {k len b2 fl : U8} {body : List U8} {L ver : U8}
    (h : Holds buf (k :: len :: b2 :: fl :: body)) (hL : L.val = body.length + 4)
    (hv : 2 ≤ ver.val) (hB : fl.val / 64 % 2 = 0) (halg : fl.val % 32 ≠ 0) (h4 : L.val ≠ 4) :
    ∃ r, mptcp.capable buf L ver fl = ok r ∧
      RelOf (k :: len :: b2 :: fl :: body)
        (fun ctx => MptcpSpec.decodeCapable ctx ver.val (wire (fl :: body))) .Capable r := by
  have F := capFlags fl
  have hv0 : (ver = 0#u8) = False := by rw [u8_eq_zero]; simp; omega
  refine ⟨.Err .Version, ?_, ?_⟩
  · unfold mptcp.capable mptcp.capable_keys
    simp only [lift, bind_ok, hv0, ↓reduceIte, F.b, F.a, F.c, u8_eq_zero, F.all, F.all0]
    simp [hB, halg, mptcp.VERSION, show 1 < ver.val by omega, h4]
  · simp only [RelOf]
    rintro ⟨syn, ack, rst⟩ o
    have hb0 : body.length ≠ 0 := by omega
    have hb0' : body ≠ [] := fun e => hb0 (by rw [e]; rfl)
    cases syn <;> cases ack <;>
      simp [MptcpSpec.decodeCapable, MptcpSpec.flagsV1, hB, halg, hv, show ver.val ≠ 0 by omega, hb0,
        hb0']
      <;> (try split_ifs) <;> first | omega | simp

end MptcpOptionDecode
