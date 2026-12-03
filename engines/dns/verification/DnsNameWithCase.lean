import DnsQueryWire

/-! # The 0x20 case of a query's name keeps it a valid domain name

`names::Name::with_case` (draft-vixie-dnsext-dns0x20) flips the case of
label octets only: it walks the name's length octets and writes only the
octets of each label, never a length octet, and keeps the length. So a name
whose octets are a valid domain name's (`Dns.Name.Valid`, RFC 1035 2.3.4 and
3.1) stays one, with the same label lengths. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsNameWithCase

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false

local macro "wire(" x:term ")" : term =>
  `(List.map (fun b : Std.U8 => UInt8.ofBitVec b.bv) $x)

private theorem bind_eq_ok {α β : Type _} {m : Result α} {f : α → Result β} {y : β}
    (h : (m >>= f) = ok y) : ∃ x, m = ok x ∧ f x = ok y := by
  cases hm : m with
  | ret x => rw [hm] at h; simp only [bind_tc_ok] at h; exact ⟨x, rfl, h⟩
  | vis e k =>
    rw [hm, bind_tc_vis] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1
  | div =>
    rw [hm, bind_tc_div] at h
    have h1 : (ok y : Result β) ⦃ fun _ => True ⦄ := by simp
    rw [← h] at h1; simp at h1

private theorem spec_ok {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem usize_add_val {x y z : Std.Usize} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  simp at this
  omega

/-! ## The length octets of a name's encoding -/

/-- The offsets of the length octets in `Dns.Name.flat n` (the last one is
the root's zero). -/
def bnds : Dns.Name → List Nat
  | [] => [0]
  | l :: r => 0 :: (bnds r).map (· + (l.length + 1))

theorem zero_mem_bnds (n : Dns.Name) : 0 ∈ bnds n := by
  cases n <;> simp [bnds]

theorem flat_cons (l : Dns.Label) (r : Dns.Name) :
    Dns.Name.flat (l :: r) = (l.length.toUInt8 :: l) ++ Dns.Name.flat r := by
  simp [Dns.Name.flat]

theorem flat_nil : Dns.Name.flat [] = [0] := by
  simp [Dns.Name.flat]

theorem flat_length (n : Dns.Name) : (Dns.Name.flat n).length = Dns.Name.wireLength n := by
  induction n with
  | nil => simp [flat_nil, Dns.Name.wireLength]
  | cons l r ih =>
    rw [flat_cons]
    simp only [List.length_append, List.length_cons, ih]
    simp only [Dns.Name.wireLength, List.foldr_cons]

/-- At a length octet of a valid name's encoding with a nonzero value `t`,
the next length octet is `t + 1` further on and none lies in between. -/
theorem bnds_step (n : Dns.Name) (hv : ∀ l ∈ n, Dns.Label.Valid l) :
    ∀ at_ ∈ bnds n, ∃ h : at_ < (Dns.Name.flat n).length,
      ((Dns.Name.flat n)[at_]'h).toNat ≠ 0 →
        at_ + ((Dns.Name.flat n)[at_]'h).toNat + 1 ∈ bnds n ∧
        ∀ k, 1 ≤ k → k ≤ ((Dns.Name.flat n)[at_]'h).toNat → at_ + k ∉ bnds n := by
  induction n with
  | nil =>
    intro at_ hat
    simp only [bnds, List.mem_singleton] at hat
    subst hat
    refine ⟨by simp [flat_nil], ?_⟩
    intro h0
    simp [flat_nil] at h0
  | cons l r ih =>
    intro at_ hat
    have hl := hv l (List.mem_cons_self ..)
    have hr : ∀ l ∈ r, Dns.Label.Valid l := fun l' h' => hv l' (List.mem_cons_of_mem _ h')
    have hll : l.length ≤ 63 := hl.2
    have hl1 : 1 ≤ l.length := hl.1
    have hlen : (Dns.Name.flat (l :: r)).length = l.length + 1 + (Dns.Name.flat r).length := by
      rw [flat_cons]; simp; omega
    simp only [bnds, List.mem_cons, List.mem_map] at hat
    rcases hat with rfl | ⟨x, hx, rfl⟩
    · have h0 : 0 < (Dns.Name.flat (l :: r)).length := by rw [hlen]; omega
      have hv0 : ((Dns.Name.flat (l :: r))[0]'h0).toNat = l.length := by
        simp only [flat_cons, List.cons_append, List.getElem_cons_zero]
        simp [Nat.toUInt8, UInt8.toNat_ofNat]
        omega
      refine ⟨h0, fun _ => ?_⟩
      rw [hv0]
      refine ⟨?_, ?_⟩
      · simp only [bnds, List.mem_cons, List.mem_map]
        exact Or.inr ⟨0, zero_mem_bnds r, by omega⟩
      · intro k hk1 hk2
        simp only [bnds, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        exact ⟨by omega, fun y _ => by omega⟩
    · obtain ⟨hx, hstep⟩ := ih hr x hx
      have hxl : x + (l.length + 1) < (Dns.Name.flat (l :: r)).length := by rw [hlen]; omega
      have hget : (Dns.Name.flat (l :: r))[x + (l.length + 1)]'hxl = (Dns.Name.flat r)[x]'hx := by
        simp only [flat_cons]
        rw [List.getElem_append_right (by simp)]
        congr 1
        simp
      refine ⟨hxl, fun hne => ?_⟩
      rw [hget] at hne ⊢
      obtain ⟨hnext, hnone⟩ := hstep hne
      refine ⟨?_, ?_⟩
      · simp only [bnds, List.mem_cons, List.mem_map]
        exact Or.inr ⟨_, hnext, by omega⟩
      · intro k hk1 hk2
        simp only [bnds, List.mem_cons, List.mem_map, not_or, not_exists, not_and]
        refine ⟨by omega, fun y hy hyk => ?_⟩
        have : y = x + k := by omega
        subst this
        exact hnone k hk1 hk2 hy

/-- Octets of the length of a name's encoding that agree with it at every
length octet are themselves a name's encoding, with the same label lengths. -/
theorem of_agree (n : Dns.Name) :
    ∀ L : Dns.Bytes, L.length = (Dns.Name.flat n).length →
      (∀ i ∈ bnds n, L[i]? = (Dns.Name.flat n)[i]?) →
      ∃ n' : Dns.Name, L = Dns.Name.flat n' ∧ n'.map List.length = n.map List.length := by
  induction n with
  | nil =>
    intro L hlen hag
    have h0 := hag 0 (by simp [bnds])
    rw [flat_nil] at hlen h0
    match L, hlen with
    | [b], _ =>
      simp at h0
      exact ⟨[], by rw [flat_nil, h0], rfl⟩
  | cons l r ih =>
    intro L hlen hag
    have hflen : (Dns.Name.flat (l :: r)).length = l.length + 1 + (Dns.Name.flat r).length := by
      rw [flat_cons]; simp; omega
    match L, hlen with
    | b :: L', hlen =>
      have h0 := hag 0 (zero_mem_bnds _)
      simp only [flat_cons, List.cons_append, List.getElem?_cons_zero, Option.some.injEq] at h0
      have hL' : L'.length = l.length + (Dns.Name.flat r).length := by
        simp at hlen; rw [hflen] at hlen; omega
      obtain ⟨r', hr', hrl⟩ := ih (L'.drop l.length) (by simp; omega) (by
        intro i hi
        have := hag (i + (l.length + 1)) (by
          simp only [bnds, List.mem_cons, List.mem_map]
          exact Or.inr ⟨i, hi, rfl⟩)
        rw [List.getElem?_drop]
        simp only [flat_cons, List.cons_append] at this
        rw [show i + (l.length + 1) = (l.length + i) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_cons_succ] at this
        rw [this, List.getElem?_append_right (by omega)]
        congr 1
        omega)
      refine ⟨L'.take l.length :: r', ?_, ?_⟩
      · have hm : (L'.take l.length).length = l.length := by simp; omega
        rw [flat_cons, hm, h0, ← hr']
        simp
      · simp [hrl]
        omega

theorem valid_of_lengths (n n' : Dns.Name) (hv : Dns.Name.Valid n)
    (hl : n'.map List.length = n.map List.length) : Dns.Name.Valid n' := by
  have hw : ∀ m : Dns.Name, Dns.Name.wireLength m = ((m.map List.length).map (· + 1)).sum + 1 := by
    intro m
    induction m with
    | nil => simp [Dns.Name.wireLength]
    | cons l r ih =>
      simp only [Dns.Name.wireLength, List.foldr_cons] at ih ⊢
      simp [ih]
      omega
  refine ⟨fun l hl' => ?_, by rw [hw, hl, ← hw]; exact hv.2⟩
  have : l.length ∈ n.map List.length := by rw [← hl]; exact List.mem_map_of_mem hl'
  obtain ⟨l0, hl0, he⟩ := List.mem_map.mp this
  have := hv.1 l0 hl0
  exact ⟨he ▸ this.1, he ▸ this.2⟩

/-! ## The loops of `with_case` -/

/-- The inner loop writes only the label octets `at + k .. at + tag`. -/
theorem inner_frame (a : Array Std.U8 255#usize) (case : Array Std.U8 32#usize)
    (at_ tag : Std.Usize) :
    ∀ (n : Nat) (out res : names.Name) (k : Std.Usize), tag.val + 1 - k.val ≤ n →
      names.Name.with_case_loop0_loop0 a case out at_ tag k = ok res →
      res.len = out.len ∧ ∀ j, (∀ k', k.val ≤ k' → k' ≤ tag.val → j ≠ at_.val + k') →
        res.wire.val[j]? = out.wire.val[j]? := by
  intro n
  induction n with
  | zero =>
    intro out res k hn h
    unfold names.Name.with_case_loop0_loop0 at h
    have hk : ¬ (k ≤ tag) := by scalar_tac
    simp only [hk, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    intro out res k hn h
    unfold names.Name.with_case_loop0_loop0 at h
    by_cases hk : k ≤ tag
    · simp only [hk, ↓reduceIte] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      have hiv := usize_add_val hi
      obtain ⟨out1, hout1, h⟩ := bind_eq_ok h
      obtain ⟨k1, hk1, h⟩ := bind_eq_ok h
      have hk1v := usize_add_val hk1
      obtain ⟨hlen, hwire⟩ := ih out1 res k1 (by simp at hk1v; scalar_tac) h
      have hfr : out1.len = out.len ∧ ∀ j, j ≠ i.val → out1.wire.val[j]? = out.wire.val[j]? := by
        split at hout1
        · obtain ⟨i1, -, hout1⟩ := bind_eq_ok hout1
          obtain ⟨i2, -, hout1⟩ := bind_eq_ok hout1
          obtain ⟨i3, -, hout1⟩ := bind_eq_ok hout1
          obtain ⟨i4, -, hout1⟩ := bind_eq_ok hout1
          obtain ⟨i5, -, hout1⟩ := bind_eq_ok hout1
          obtain ⟨i6, -, hout1⟩ := bind_eq_ok hout1
          obtain ⟨a1, ha1, hout1⟩ := bind_eq_ok hout1
          rw [ok.injEq] at hout1
          subst hout1
          rename_i hi255
          obtain ⟨nv, hnv, rfl⟩ := spec_ok (Array.update_spec out.wire i i6 (by scalar_tac))
          rw [hnv, ok.injEq] at ha1
          subst ha1
          refine ⟨rfl, fun j hj => ?_⟩
          simp [Ne.symm hj]
        · rw [ok.injEq] at hout1; subst hout1
          exact ⟨rfl, fun _ _ => rfl⟩
      refine ⟨hlen.trans hfr.1, fun j hj => ?_⟩
      rw [hwire j (fun k' h1 h2 => hj k' (by simp at hk1v; omega) h2)]
      exact hfr.2 j (by
        have := hj k.val (le_refl _) (by scalar_tac)
        omega)
    · simp only [hk, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ => rfl⟩

/-- The outer loop, started at a length octet of a valid name's encoding,
keeps the name's length and every length octet. -/
theorem outer_frame (nm : names.Name) (case : Array Std.U8 32#usize) (len : Std.Usize)
    (n : Dns.Name) (hv : ∀ l ∈ n, Dns.Label.Valid l)
    (hw : wire(nm.wire.val.take len.val) = Dns.Name.flat n) (hlen : len.val ≤ 255) :
    ∀ (f : Nat) (out res : names.Name) (at_ : Std.Usize), len.val - at_.val ≤ f →
      at_.val ∈ bnds n →
      names.Name.with_case_loop0 nm.wire case out len at_ = ok res →
      res.len = out.len ∧ ∀ j ∈ bnds n, res.wire.val[j]? = out.wire.val[j]? := by
  have hfl : (Dns.Name.flat n).length = len.val := by
    rw [← hw]; simp; have := nm.wire.property; scalar_tac
  intro f
  induction f with
  | zero =>
    intro out res at_ hf hat h
    unfold names.Name.with_case_loop0 at h
    have hk : ¬ (at_ < len) := by scalar_tac
    simp only [hk, ↓reduceIte, ok.injEq] at h
    subst h
    exact ⟨rfl, fun _ _ => rfl⟩
  | succ f ih =>
    intro out res at_ hf hat h
    unfold names.Name.with_case_loop0 at h
    by_cases hlt : at_ < len
    · simp only [hlt, ↓reduceIte] at h
      obtain ⟨x, hx, h⟩ := bind_eq_ok h
      obtain ⟨tag, htag, h⟩ := bind_eq_ok h
      have hatv : at_.val < 255 := by scalar_tac
      have hwl : at_.val < nm.wire.val.length := by rw [nm.wire.property]; exact hatv
      have hxv : x = nm.wire.val[at_.val]'hwl := by
        simp [Array.index_usize, Slice.index_usize, List.getElem?_eq_getElem hwl] at hx
        exact hx.symm
      have htagv : tag.val = x.val := by
        simp only [lift, ok.injEq] at htag
        subst htag
        simp
      obtain ⟨hatl, hstep⟩ := bnds_step n hv at_.val hat
      have hflat : ((Dns.Name.flat n)[at_.val]'hatl).toNat = tag.val := by
        have : (Dns.Name.flat n)[at_.val]'hatl =
            UInt8.ofBitVec (nm.wire.val[at_.val]'hwl).bv := by
          simp only [← hw]
          simp [List.getElem_map, List.getElem_take]
        rw [this, htagv, hxv]
        simp
      split at h
      · rw [ok.injEq] at h; subst h
        exact ⟨rfl, fun _ _ => rfl⟩
      · rename_i htag0
        have htag0' : tag.val ≠ 0 := by
          intro h0; exact htag0 (UScalar.eq_of_val_eq (by simpa using h0))
        rw [← hflat] at htag0'
        obtain ⟨hnext, hnone⟩ := hstep htag0'
        rw [hflat] at hnext hnone
        obtain ⟨out1, hout1, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨at1, hat1, h⟩ := bind_eq_ok h
        have hi1v := usize_add_val hi1
        have hat1v := usize_add_val hat1
        obtain ⟨hl1, hw1⟩ := inner_frame nm.wire case at_ tag (tag.val + 1) out out1 1#usize
          (by simp) hout1
        obtain ⟨hl2, hw2⟩ := ih out1 res at1 (by scalar_tac)
          (by rw [hat1v, hi1v]; simpa [Nat.add_assoc] using hnext) h
        refine ⟨hl2.trans hl1, fun j hj => ?_⟩
        rw [hw2 j hj]
        exact hw1 j (fun k' h1 h2 he => hnone k' (by simpa using h1) h2 (he ▸ hj))
    · simp only [hlt, ↓reduceIte, ok.injEq] at h
      subst h
      exact ⟨rfl, fun _ _ => rfl⟩

/-- `names::Name::with_case` keeps a name whose octets are a valid domain
name's a valid domain name's octets. -/
theorem with_case_valid (nm out : names.Name) (case : Array Std.U8 32#usize)
    (h : names.Name.with_case nm case = ok out) (n : Dns.Name) (hv : Dns.Name.Valid n)
    (hw : DnsQueryWire.nameOf ⟨nm, 0#u16, 0#u16⟩ = Dns.Name.flat n) :
    ∃ n', Dns.Name.Valid n' ∧ DnsQueryWire.nameOf ⟨out, 0#u16, 0#u16⟩ = Dns.Name.flat n' := by
  unfold names.Name.with_case at h
  obtain ⟨len, hlen, h⟩ := bind_eq_ok h
  have hlenv : len.val = nm.len.val := by
    simp only [lift, ok.injEq] at hlen
    subst hlen
    simp
  unfold DnsQueryWire.nameOf at hw ⊢
  simp only at hw ⊢
  rw [← hlenv] at hw
  have hle : len.val ≤ 255 := by rw [hlenv]; scalar_tac
  obtain ⟨hl, hag⟩ := outer_frame nm case len n hv.1 hw hle len.val nm out 0#usize (by simp)
    (zero_mem_bnds n) h
  have hfl : (Dns.Name.flat n).length = len.val := by
    rw [← hw]; simp; have := nm.wire.property; scalar_tac
  obtain ⟨n', hn', hlens⟩ := of_agree n (wire(out.wire.val.take out.len.val)) (by
      rw [hl, hfl, ← hlenv]; simp; have := out.wire.property; scalar_tac) (by
      intro i hi
      obtain ⟨hil, -⟩ := bnds_step n hv.1 i hi
      rw [← hw, hl, ← hlenv]
      simp only [List.getElem?_map, List.getElem?_take]
      rw [hag i hi])
  exact ⟨n', valid_of_lengths n n' hv hlens, hn'⟩

end DnsNameWithCase
