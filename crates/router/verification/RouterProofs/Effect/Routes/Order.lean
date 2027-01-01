import FictionetRouter.Groups.order_key_lt
import FictionetRouter.Groups.order_build_index_loop
import IpLayer.Lemmas.Host.IsDirect4Loop
import CidrFacts
import Library

/-! # Route sort order and prefix-length index

Defines the canonical route sort key `(family, length, masked_prefix)`, the
stable-sorting and index predicates `StableSorted`, `IndexMatches`, and
`RoutesIndexed`, and specifies `routes::key_lt` and `routes::build_index`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Routes

/-- True when `a` is an IPv4 address. -/
def isV4Addr : fictionet_core.addresses.Address → Bool
  | .V4 _ => true
  | .V6 _ => false

/-- Canonical sort key of a route: `(family, length, masked_prefix)`.
IPv4 has family `0`, IPv6 has family `1`. -/
def routeKey (r : fictionet_net.iface.types.Route) : Nat × Nat × Nat :=
  match r.cidr.address with
  | .V4 aa =>
    (0, r.cidr.length.val,
      ((core.num.U32.from_be_bytes aa).bv &&& IpLayerHost.maskOf r.cidr.length.val).toNat)
  | .V6 aa =>
    (1, r.cidr.length.val,
      ((core.num.U128.from_be_bytes aa).bv &&& IpLayerHost.mask6Of r.cidr.length.val).toNat)

/-- Strict lexicographic order on route keys. -/
def routeKeyLt (a b : fictionet_net.iface.types.Route) : Prop :=
  let ka := routeKey a
  let kb := routeKey b
  ka.1 < kb.1 ∨ (ka.1 = kb.1 ∧ (ka.2.1 < kb.2.1 ∨ (ka.2.1 = kb.2.1 ∧ ka.2.2 < kb.2.2)))

instance (a b : fictionet_net.iface.types.Route) : Decidable (routeKeyLt a b) := by
  unfold routeKeyLt
  infer_instance

/-- Weak lexicographic order on route keys. -/
def routeKeyLe (a b : fictionet_net.iface.types.Route) : Prop :=
  ¬ routeKeyLt b a

/-- Sort key of a table entry `(port, route)`. -/
def entryKey (e : Usize × fictionet_net.iface.types.Route) : Nat × Nat × Nat :=
  routeKey e.2

/-- Weak key order on table entries. -/
def entryKeyLe (a b : Usize × fictionet_net.iface.types.Route) : Prop :=
  routeKeyLe a.2 b.2

theorem routeKeyLt_irrefl (a : fictionet_net.iface.types.Route) : ¬ routeKeyLt a a := by
  unfold routeKeyLt; omega

theorem routeKeyLt_asymm {a b : fictionet_net.iface.types.Route}
    (h : routeKeyLt a b) : ¬ routeKeyLt b a := by
  unfold routeKeyLt at *; omega

theorem routeKeyLe_refl (a : fictionet_net.iface.types.Route) : routeKeyLe a a :=
  routeKeyLt_irrefl a

theorem routeKeyLe_trans {a b c : fictionet_net.iface.types.Route}
    (hab : routeKeyLe a b) (hbc : routeKeyLe b c) : routeKeyLe a c := by
  unfold routeKeyLe routeKeyLt at *; omega

theorem routeKeyLe_of_lt {a b : fictionet_net.iface.types.Route}
    (h : routeKeyLt a b) : routeKeyLe a b :=
  routeKeyLt_asymm h

theorem routeKeyLt_of_le_of_lt {a b c : fictionet_net.iface.types.Route}
    (hab : routeKeyLe a b) (hbc : routeKeyLt b c) : routeKeyLt a c := by
  unfold routeKeyLe routeKeyLt at *; omega

theorem routeKeyLt_of_lt_of_le {a b c : fictionet_net.iface.types.Route}
    (hab : routeKeyLt a b) (hbc : routeKeyLe b c) : routeKeyLt a c := by
  unfold routeKeyLe routeKeyLt at *; omega

theorem routeKey_ne_of_lt {a b : fictionet_net.iface.types.Route}
    (h : routeKeyLt a b) : routeKey a ≠ routeKey b := by
  intro heq
  unfold routeKeyLt at h
  rw [heq] at h
  omega

theorem entryKeyLe_v4_of_v4 {a b : Usize × fictionet_net.iface.types.Route}
    (hle : entryKeyLe a b) (hb : isV4Addr b.2.cidr.address = true) :
    isV4Addr a.2.cidr.address = true := by
  unfold entryKeyLe routeKeyLe routeKeyLt routeKey at hle
  cases ha : a.2.cidr.address <;> cases hb' : b.2.cidr.address <;> simp_all [isV4Addr]

/-- `routes::key_lt` decides `routeKeyLt`. -/
theorem key_lt_spec (a b : fictionet_net.iface.types.Route) :
    order.key_lt a b = ok (decide (routeKeyLt a b)) := by
  unfold order.key_lt
  simp only [CidrFacts.address_eq, bind_ok]
  cases ha : a.cidr.address with
  | V4 aa =>
    cases hb : b.cidr.address with
    | V4 bb =>
      simp only [CidrFacts.length_eq, bind_ok]
      by_cases hlen : a.cidr.length = b.cidr.length
      · simp only [hlen, ↓reduceIte]
        obtain ⟨m, hm, hmbv⟩ := Library.ok_of_spec (IpLayerHost.mask4_spec b.cidr.length)
        simp only [hm, lift, bind_ok, ok.injEq]
        have hbv1 : ((core.num.U32.from_be_bytes aa) &&& m).val =
            ((core.num.U32.from_be_bytes aa).bv &&& IpLayerHost.maskOf b.cidr.length.val).toNat := by
          change ((core.num.U32.from_be_bytes aa).bv &&& m.bv).toNat = _
          rw [hmbv]
        have hbv2 : ((core.num.U32.from_be_bytes bb) &&& m).val =
            ((core.num.U32.from_be_bytes bb).bv &&& IpLayerHost.maskOf b.cidr.length.val).toNat := by
          change ((core.num.U32.from_be_bytes bb).bv &&& m.bv).toNat = _
          rw [hmbv]
        have hlt : decide (((core.num.U32.from_be_bytes aa) &&& m) <
            ((core.num.U32.from_be_bytes bb) &&& m)) =
            decide (((core.num.U32.from_be_bytes aa).bv &&& IpLayerHost.maskOf b.cidr.length.val).toNat <
              ((core.num.U32.from_be_bytes bb).bv &&& IpLayerHost.maskOf b.cidr.length.val).toNat) := by
          change decide (((core.num.U32.from_be_bytes aa) &&& m).val <
            ((core.num.U32.from_be_bytes bb) &&& m).val) = _
          rw [hbv1, hbv2]
        rw [hlt]
        unfold routeKeyLt routeKey
        simp [ha, hb, hlen]
      · simp only [hlen, ↓reduceIte, ok.injEq]
        have hne : a.cidr.length.val ≠ b.cidr.length.val :=
          fun h => hlen (UScalar.eq_of_val_eq h)
        unfold routeKeyLt routeKey
        simp only [ha, hb, Nat.lt_irrefl, false_or, true_and, hne, false_and, or_false]
        rfl
    | V6 bb =>
      simp only [ok.injEq]
      unfold routeKeyLt routeKey
      simp [ha, hb]
  | V6 aa =>
    cases hb : b.cidr.address with
    | V4 bb =>
      simp only [ok.injEq]
      unfold routeKeyLt routeKey
      simp [ha, hb]
    | V6 bb =>
      simp only [CidrFacts.length_eq, bind_ok]
      by_cases hlen : a.cidr.length = b.cidr.length
      · simp only [hlen, ↓reduceIte]
        obtain ⟨m, hm, hmbv⟩ := Library.ok_of_spec (IpLayerHost.mask6_spec b.cidr.length)
        simp only [hm, lift, bind_ok, ok.injEq]
        have hbv1 : ((core.num.U128.from_be_bytes aa) &&& m).val =
            ((core.num.U128.from_be_bytes aa).bv &&& IpLayerHost.mask6Of b.cidr.length.val).toNat := by
          change ((core.num.U128.from_be_bytes aa).bv &&& m.bv).toNat = _
          rw [hmbv]
        have hbv2 : ((core.num.U128.from_be_bytes bb) &&& m).val =
            ((core.num.U128.from_be_bytes bb).bv &&& IpLayerHost.mask6Of b.cidr.length.val).toNat := by
          change ((core.num.U128.from_be_bytes bb).bv &&& m.bv).toNat = _
          rw [hmbv]
        have hlt : decide (((core.num.U128.from_be_bytes aa) &&& m) <
            ((core.num.U128.from_be_bytes bb) &&& m)) =
            decide (((core.num.U128.from_be_bytes aa).bv &&& IpLayerHost.mask6Of b.cidr.length.val).toNat <
              ((core.num.U128.from_be_bytes bb).bv &&& IpLayerHost.mask6Of b.cidr.length.val).toNat) := by
          change decide (((core.num.U128.from_be_bytes aa) &&& m).val <
            ((core.num.U128.from_be_bytes bb) &&& m).val) = _
          rw [hbv1, hbv2]
        rw [hlt]
        unfold routeKeyLt routeKey
        simp [ha, hb, hlen]
      · simp only [hlen, ↓reduceIte, ok.injEq]
        have hne : a.cidr.length.val ≠ b.cidr.length.val :=
          fun h => hlen (UScalar.eq_of_val_eq h)
        unfold routeKeyLt routeKey
        simp only [ha, hb, Nat.lt_irrefl, false_or, true_and, hne, false_and, or_false]
        rfl

/-- `sorted` is a stable sort of `orig` by `entryKey`: sorted in nondecreasing
key order while preserving the exact original subsequence for every key. -/
structure StableSorted (orig sorted : List (Usize × fictionet_net.iface.types.Route)) : Prop where
  isSorted : sorted.Pairwise entryKeyLe
  stable : ∀ k, sorted.filter (fun e => decide (entryKey e = k)) =
                orig.filter (fun e => decide (entryKey e = k))

theorem StableSorted.perm {orig sorted : List (Usize × fictionet_net.iface.types.Route)}
    (h : StableSorted orig sorted) : sorted.Perm orig := by
  classical
  rw [List.perm_iff_count]
  intro x
  have hfilt : ∀ l : List (Usize × fictionet_net.iface.types.Route),
      l.count x = (l.filter (fun e => decide (entryKey e = entryKey x))).count x := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      by_cases hax : a = x
      · subst hax
        rw [List.filter_cons, ite_eq_left (decide_eq_true rfl),
          List.count_cons_self, List.count_cons_self, ih]
      · rw [List.count_cons_of_ne hax, List.filter_cons]
        by_cases hk : entryKey a = entryKey x
        · rw [ite_eq_left (decide_eq_true hk), List.count_cons_of_ne hax, ih]
        · rw [ite_eq_right (by simp [hk]), ih]
  rw [hfilt sorted, hfilt orig, h.stable (entryKey x)]

theorem StableSorted.length_eq {orig sorted : List (Usize × fictionet_net.iface.types.Route)}
    (h : StableSorted orig sorted) : sorted.length = orig.length :=
  h.perm.length_eq

theorem StableSorted.mem_iff {orig sorted : List (Usize × fictionet_net.iface.types.Route)}
    (h : StableSorted orig sorted) (e : Usize × fictionet_net.iface.types.Route) :
    e ∈ sorted ↔ e ∈ orig :=
  h.perm.mem_iff

/-- Recover the exact first matching occurrence in `orig` from a matching split
of `orig.filter p`. -/
theorem exists_split_of_filter_eq {α : Type _} {p : α → Bool} {P : α → Prop}
    {orig pre post : List α} {r : α}
    (hf : orig.filter p = pre ++ r :: post)
    (hpre : ∀ x ∈ pre, ¬ P x) :
    ∃ before after, orig = before ++ r :: after ∧
      ∀ x ∈ before, p x = true → ¬ P x := by
  induction orig generalizing pre with
  | nil =>
    simp at hf
  | cons a t ih =>
    cases hpa : p a with
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte] at hf
      obtain ⟨before, after, hsplit, hbef⟩ := ih hf hpre
      refine ⟨a :: before, after, by simp [hsplit], ?_⟩
      intro x hx hpx
      rcases List.mem_cons.mp hx with rfl | hx'
      · simp [hpa] at hpx
      · exact hbef x hx' hpx
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte] at hf
      cases pre with
      | nil =>
        simp only [List.nil_append, List.cons.injEq] at hf
        rcases hf with ⟨rfl, _⟩
        exact ⟨[], t, rfl, by simp⟩
      | cons b pre' =>
        simp only [List.cons_append, List.cons.injEq] at hf
        rcases hf with ⟨rfl, htail⟩
        obtain ⟨before, after, hsplit, hbef⟩ :=
          ih htail (fun x hx => hpre x (List.mem_cons_of_mem a hx))
        refine ⟨a :: before, after, by simp [hsplit], ?_⟩
        intro x hx hpx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hpre x (List.mem_cons_self ..)
        · exact hbef x hx' hpx

/-- `idx` summarizes the family boundary and active prefix-length bitsets of
a sorted route list `sorted`. -/
structure IndexMatches (sorted : List (Usize × fictionet_net.iface.types.Route))
    (idx : order.RouteIndex) : Prop where
  v4_end_le : idx.v4_end.val ≤ sorted.length
  v4_end_iff : ∀ (i : Nat) (hi : i < sorted.length),
    i < idx.v4_end.val ↔ isV4Addr (sorted[i]'hi).2.cidr.address = true
  v4_lens_iff : ∀ n < 64,
    idx.v4_lens.bv.getLsbD n = true ↔
      n ≤ 32 ∧ ∃ e ∈ sorted, isV4Addr e.2.cidr.address = true ∧ e.2.cidr.length.val = n
  v6_lens_lo_iff : ∀ n < 64,
    idx.v6_lens_lo.bv.getLsbD n = true ↔
      ∃ e ∈ sorted, isV4Addr e.2.cidr.address = false ∧ e.2.cidr.length.val = n
  v6_lens_hi_iff : ∀ n < 64,
    idx.v6_lens_hi.bv.getLsbD n = true ↔
      ∃ e ∈ sorted, isV4Addr e.2.cidr.address = false ∧ e.2.cidr.length.val = 64 + n
  v6_len_128_iff :
    idx.v6_len_128 = true ↔
      ∃ e ∈ sorted, isV4Addr e.2.cidr.address = false ∧ e.2.cidr.length.val = 128

/-- Combined invariant linking the caller's original route list `orig` to the
table's stored `sorted` routes and `idx`. -/
structure RoutesIndexed (orig sorted : List (Usize × fictionet_net.iface.types.Route))
    (idx : order.RouteIndex) : Prop where
  stableSorted : StableSorted orig sorted
  indexMatches : IndexMatches sorted idx

theorem RoutesIndexed.perm {orig sorted : List (Usize × fictionet_net.iface.types.Route)}
    {idx : order.RouteIndex} (h : RoutesIndexed orig sorted idx) : sorted.Perm orig :=
  h.stableSorted.perm

theorem RoutesIndexed.length_eq {orig sorted : List (Usize × fictionet_net.iface.types.Route)}
    {idx : order.RouteIndex} (h : RoutesIndexed orig sorted idx) :
    sorted.length = orig.length :=
  h.stableSorted.length_eq

theorem RoutesIndexed.mem_iff {orig sorted : List (Usize × fictionet_net.iface.types.Route)}
    {idx : order.RouteIndex} (h : RoutesIndexed orig sorted idx)
    (e : Usize × fictionet_net.iface.types.Route) : e ∈ sorted ↔ e ∈ orig :=
  h.stableSorted.mem_iff e

private theorem bit_or_shift_one {x : U64} {k : U8} (hk : k.val < 64) :
    ∃ s : U64, (1#u64 <<< k) = ok s ∧
      ∀ n < 64, (x ||| s).bv.getLsbD n = (x.bv.getLsbD n || decide (n = k.val)) := by
  obtain ⟨s, hs, hsv, _⟩ := Library.ok_of_spec (U64.ShiftLeft_spec 1#u64 k hk)
  refine ⟨s, hs, fun n hn => ?_⟩
  have hpow_lt : 2 ^ k.val < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hsv' : s.val = 2 ^ k.val := by
    rw [hsv, Nat.shiftLeft_eq, show (1#u64 : U64).val = 1 from rfl, Nat.one_mul]
    simp only [U64.size, U64.numBits, UScalarTy.numBits]
    exact Nat.mod_eq_of_lt hpow_lt
  change ((x ||| s).val).testBit n = (x.val.testBit n || decide (n = k.val))
  rw [UScalar.val_or, Nat.testBit_or, hsv', Nat.testBit_two_pow]
  simp [eq_comm]

private theorem mem_take_succ_iff {α : Type _} (l : List α) {i : Nat} (hi : i < l.length) (x : α) :
    x ∈ l.take (i + 1) ↔ x ∈ l.take i ∨ x = l[i]'hi := by
  rw [List.take_succ_eq_append_getElem hi, List.mem_append, List.mem_singleton]

private theorem build_index_loop_spec
    (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (hSorted : routes.val.Pairwise entryKeyLe)
    (v4_end : Usize) (v4_lens v6_lens_lo v6_lens_hi : U64) (v6_len_128 : Bool) (at_ : Usize)
    (hat : at_.val ≤ routes.length)
    (hv4_le : v4_end.val ≤ at_.val)
    (hv4_iff : ∀ (i : Nat) (hi : i < at_.val),
      i < v4_end.val ↔ isV4Addr (routes.val[i]'(by show i < routes.length; omega)).2.cidr.address = true)
    (hv4_bits : ∀ n < 64,
      v4_lens.bv.getLsbD n = true ↔
        n ≤ 32 ∧ ∃ e ∈ routes.val.take at_.val,
          isV4Addr e.2.cidr.address = true ∧ e.2.cidr.length.val = n)
    (hv6_lo : ∀ n < 64,
      v6_lens_lo.bv.getLsbD n = true ↔
        ∃ e ∈ routes.val.take at_.val,
          isV4Addr e.2.cidr.address = false ∧ e.2.cidr.length.val = n)
    (hv6_hi : ∀ n < 64,
      v6_lens_hi.bv.getLsbD n = true ↔
        ∃ e ∈ routes.val.take at_.val,
          isV4Addr e.2.cidr.address = false ∧ e.2.cidr.length.val = 64 + n)
    (hv6_128 : v6_len_128 = true ↔
      ∃ e ∈ routes.val.take at_.val,
        isV4Addr e.2.cidr.address = false ∧ e.2.cidr.length.val = 128) :
    ∃ res, order.build_index_loop routes v4_end v4_lens v6_lens_lo v6_lens_hi v6_len_128 at_ =
        ok res ∧
      IndexMatches routes.val
        { v4_end := res.1, v4_lens := res.2.1, v6_lens_lo := res.2.2.1,
          v6_lens_hi := res.2.2.2.1, v6_len_128 := res.2.2.2.2 } := by
  have hrl : routes.val.length = routes.length := rfl
  generalize hk : routes.length - at_.val = k
  induction k generalizing v4_end v4_lens v6_lens_lo v6_lens_hi v6_len_128 at_ with
  | zero =>
    have heq : at_.val = routes.length := by omega
    have hge : ¬ (at_ < Slice.len routes) := by
      show ¬ (at_.val < (Slice.len routes).val); rw [Slice.len_val]; omega
    have htake : routes.val.take at_.val = routes.val := by
      rw [heq, ← hrl]; exact List.take_length
    refine ⟨(v4_end, v4_lens, v6_lens_lo, v6_lens_hi, v6_len_128), ?_, ?_⟩
    · rw [order.build_index_loop]; simp only [hge, ↓reduceIte]
    · exact
        { v4_end_le := by show v4_end.val ≤ routes.val.length; omega
          v4_end_iff := fun i hi => hv4_iff i (by omega)
          v4_lens_iff := fun n hn => by simpa [htake] using hv4_bits n hn
          v6_lens_lo_iff := fun n hn => by simpa [htake] using hv6_lo n hn
          v6_lens_hi_iff := fun n hn => by simpa [htake] using hv6_hi n hn
          v6_len_128_iff := by simpa [htake] using hv6_128 }
  | succ k ih =>
    have hlt : at_.val < routes.length := by omega
    have hlt_v : at_.val < routes.val.length := by omega
    have hlt_s : at_ < Slice.len routes := by
      show at_.val < (Slice.len routes).val; rw [Slice.len_val]; exact hlt
    obtain ⟨⟨port, r⟩, hidx, hr_eq⟩ := Library.ok_of_spec (Slice.index_usize_spec routes at_ hlt)
    have hr_snd : (routes.val[at_.val]'hlt_v).2 = r := congrArg Prod.snd hr_eq.symm
    have hat1_lt : at_.val + 1 ≤ Usize.max := by
      have hlen_le : routes.length ≤ Usize.max := by
        have h1 : (Slice.len routes).val = routes.length := Slice.len_val routes
        have h2 := (Slice.len routes).hBounds
        scalar_tac
      omega
    obtain ⟨at1, hat1, hat1v⟩ := Library.ok_of_spec (Usize.add_spec (x := at_) (y := 1#usize) hat1_lt)
    have hat1_eq : at1.val = at_.val + 1 := by
      have h1 : (1#usize : Usize).val = 1 := rfl
      omega
    cases haddr : r.cidr.address with
    | V4 aa =>
      have hv4_at : isV4Addr (routes.val[at_.val]'hlt_v).2.cidr.address = true := by
        rw [hr_snd, haddr]; rfl
      have hall_v4 : ∀ (i : Nat) (hi : i < at_.val + 1),
          isV4Addr (routes.val[i]'(by omega)).2.cidr.address = true := by
        intro i hi
        by_cases hil : i < at_.val
        · have hle : entryKeyLe (routes.val[i]'(by omega)) (routes.val[at_.val]'hlt_v) :=
            List.pairwise_iff_getElem.mp hSorted i at_.val (by omega) hlt_v hil
          exact entryKeyLe_v4_of_v4 hle hv4_at
        · have hieq : i = at_.val := by omega
          subst hieq; exact hv4_at
      by_cases hle32 : r.cidr.length ≤ 32#u8
      · have hle32v : r.cidr.length.val ≤ 32 := hle32
        obtain ⟨s, hs, hsb⟩ := bit_or_shift_one (x := v4_lens) (k := r.cidr.length) (by omega)
        obtain ⟨res, hrec, hmatch⟩ := ih at1 (v4_lens ||| s) v6_lens_lo v6_lens_hi v6_len_128 at1
          (by omega) (by omega)
          (fun i hi => by simp only [hi, hall_v4 i (by omega)])
          (fun n hn => by
            rw [hsb n hn, Bool.or_eq_true, decide_eq_true_eq, hv4_bits n hn, hat1_eq]
            constructor
            · rintro (⟨hn32, e, he, hv4e, hlene⟩ | rfl)
              · exact ⟨hn32, e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv4e, hlene⟩
              · refine ⟨hle32v, routes.val[at_.val]'hlt_v,
                  (mem_take_succ_iff routes.val hlt_v _).mpr (Or.inr rfl), hv4_at, ?_⟩
                rw [hr_snd]
            · rintro ⟨hn32, e, he, hv4e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact Or.inl ⟨hn32, e, he', hv4e, hlene⟩
              · exact Or.inr (by rw [← hlene, hr_snd]))
          (fun n hn => by
            rw [hv6_lo n hn, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hv4_at] at hv6e; cases hv6e)
          (fun n hn => by
            rw [hv6_hi n hn, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hv4_at] at hv6e; cases hv6e)
          (by
            rw [hv6_128, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hv4_at] at hv6e; cases hv6e)
          (by omega)
        refine ⟨res, ?_, hmatch⟩
        rw [order.build_index_loop]
        simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq,
          CidrFacts.address_eq, haddr, hat1, hle32, hs]
        exact hrec
      · have hgt32v : 32 < r.cidr.length.val := Nat.lt_of_not_le hle32
        obtain ⟨res, hrec, hmatch⟩ := ih at1 v4_lens v6_lens_lo v6_lens_hi v6_len_128 at1
          (by omega) (by omega)
          (fun i hi => by simp only [hi, hall_v4 i (by omega)])
          (fun n hn => by
            rw [hv4_bits n hn, hat1_eq]
            constructor
            · rintro ⟨hn32, e, he, hv4e, hlene⟩
              exact ⟨hn32, e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv4e, hlene⟩
            · rintro ⟨hn32, e, he, hv4e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨hn32, e, he', hv4e, hlene⟩
              · rw [hr_snd] at hlene; omega)
          (fun n hn => by
            rw [hv6_lo n hn, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hv4_at] at hv6e; cases hv6e)
          (fun n hn => by
            rw [hv6_hi n hn, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hv4_at] at hv6e; cases hv6e)
          (by
            rw [hv6_128, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hv4_at] at hv6e; cases hv6e)
          (by omega)
        refine ⟨res, ?_, hmatch⟩
        rw [order.build_index_loop]
        simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq,
          CidrFacts.address_eq, haddr, hat1, hle32]
        exact hrec
    | V6 aa =>
      have hv6_at : isV4Addr (routes.val[at_.val]'hlt_v).2.cidr.address = false := by
        rw [hr_snd, haddr]; rfl
      have hv4_iff' : ∀ (i : Nat) (hi : i < at1.val),
          i < v4_end.val ↔ isV4Addr (routes.val[i]'(by omega)).2.cidr.address = true := by
        intro i hi
        by_cases hil : i < at_.val
        · exact hv4_iff i hil
        · have hieq : i = at_.val := by omega
          subst hieq
          simp [hv6_at, show ¬ (at_.val < v4_end.val) by omega]
      have hv4_bits' : ∀ n < 64,
          v4_lens.bv.getLsbD n = true ↔
            n ≤ 32 ∧ ∃ e ∈ routes.val.take at1.val,
              isV4Addr e.2.cidr.address = true ∧ e.2.cidr.length.val = n := by
        intro n hn
        rw [hv4_bits n hn, hat1_eq]
        constructor
        · rintro ⟨hn32, e, he, hv4e, hlene⟩
          exact ⟨hn32, e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv4e, hlene⟩
        · rintro ⟨hn32, e, he, hv4e, hlene⟩
          rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
          · exact ⟨hn32, e, he', hv4e, hlene⟩
          · rw [hv6_at] at hv4e; cases hv4e
      by_cases hlt64 : r.cidr.length < 64#u8
      · have hlt64v : r.cidr.length.val < 64 := hlt64
        obtain ⟨s, hs, hsb⟩ := bit_or_shift_one (x := v6_lens_lo) (k := r.cidr.length) hlt64v
        obtain ⟨res, hrec, hmatch⟩ := ih v4_end v4_lens (v6_lens_lo ||| s) v6_lens_hi v6_len_128 at1
          (by omega) (by omega) hv4_iff' hv4_bits'
          (fun n hn => by
            rw [hsb n hn, Bool.or_eq_true, decide_eq_true_eq, hv6_lo n hn, hat1_eq]
            constructor
            · rintro (⟨e, he, hv6e, hlene⟩ | rfl)
              · exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
              · exact ⟨routes.val[at_.val]'hlt_v,
                  (mem_take_succ_iff routes.val hlt_v _).mpr (Or.inr rfl), hv6_at, by rw [hr_snd]⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact Or.inl ⟨e, he', hv6e, hlene⟩
              · exact Or.inr (by rw [← hlene, hr_snd]))
          (fun n hn => by
            rw [hv6_hi n hn, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hr_snd] at hlene; omega)
          (by
            rw [hv6_128, hat1_eq]
            constructor
            · rintro ⟨e, he, hv6e, hlene⟩
              exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
            · rintro ⟨e, he, hv6e, hlene⟩
              rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
              · exact ⟨e, he', hv6e, hlene⟩
              · rw [hr_snd] at hlene; omega)
          (by omega)
        refine ⟨res, ?_, hmatch⟩
        rw [order.build_index_loop]
        simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq,
          CidrFacts.address_eq, haddr, hlt64, hs, lift, hat1]
        exact hrec
      · have hge64v : 64 ≤ r.cidr.length.val := Nat.le_of_not_lt hlt64
        by_cases hlt128 : r.cidr.length < 128#u8
        · have hlt128v : r.cidr.length.val < 128 := hlt128
          obtain ⟨sh, hsh, hshv⟩ := Library.ok_of_spec
            (U8.sub_spec (x := r.cidr.length) (y := 64#u8) hge64v)
          have hsh_eq : sh.val = r.cidr.length.val - 64 := hshv.1
          obtain ⟨s, hs, hsb⟩ := bit_or_shift_one (x := v6_lens_hi) (k := sh) (by omega)
          obtain ⟨res, hrec, hmatch⟩ := ih v4_end v4_lens v6_lens_lo (v6_lens_hi ||| s) v6_len_128 at1
            (by omega) (by omega) hv4_iff' hv4_bits'
            (fun n hn => by
              rw [hv6_lo n hn, hat1_eq]
              constructor
              · rintro ⟨e, he, hv6e, hlene⟩
                exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
              · rintro ⟨e, he, hv6e, hlene⟩
                rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                · exact ⟨e, he', hv6e, hlene⟩
                · rw [hr_snd] at hlene; omega)
            (fun n hn => by
              rw [hsb n hn, Bool.or_eq_true, decide_eq_true_eq, hv6_hi n hn, hat1_eq]
              constructor
              · rintro (⟨e, he, hv6e, hlene⟩ | rfl)
                · exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
                · refine ⟨routes.val[at_.val]'hlt_v,
                    (mem_take_succ_iff routes.val hlt_v _).mpr (Or.inr rfl), hv6_at, ?_⟩
                  rw [hr_snd]; omega
              · rintro ⟨e, he, hv6e, hlene⟩
                rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                · exact Or.inl ⟨e, he', hv6e, hlene⟩
                · exact Or.inr (by rw [hr_snd] at hlene; omega))
            (by
              rw [hv6_128, hat1_eq]
              constructor
              · rintro ⟨e, he, hv6e, hlene⟩
                exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
              · rintro ⟨e, he, hv6e, hlene⟩
                rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                · exact ⟨e, he', hv6e, hlene⟩
                · rw [hr_snd] at hlene; omega)
            (by omega)
          refine ⟨res, ?_, hmatch⟩
          rw [order.build_index_loop]
          simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq,
            CidrFacts.address_eq, haddr, hlt64, hlt128, hsh, hs, lift, hat1]
          exact hrec
        · have hge128v : 128 ≤ r.cidr.length.val := Nat.le_of_not_lt hlt128
          by_cases heq128 : r.cidr.length = 128#u8
          · have h128v : r.cidr.length.val = 128 := by rw [heq128]; rfl
            obtain ⟨res, hrec, hmatch⟩ := ih v4_end v4_lens v6_lens_lo v6_lens_hi true at1
              (by omega) (by omega) hv4_iff' hv4_bits'
              (fun n hn => by
                rw [hv6_lo n hn, hat1_eq]
                constructor
                · rintro ⟨e, he, hv6e, hlene⟩
                  exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
                · rintro ⟨e, he, hv6e, hlene⟩
                  rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                  · exact ⟨e, he', hv6e, hlene⟩
                  · rw [hr_snd] at hlene; omega)
              (fun n hn => by
                rw [hv6_hi n hn, hat1_eq]
                constructor
                · rintro ⟨e, he, hv6e, hlene⟩
                  exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
                · rintro ⟨e, he, hv6e, hlene⟩
                  rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                  · exact ⟨e, he', hv6e, hlene⟩
                  · rw [hr_snd] at hlene; omega)
              (by
                rw [hat1_eq]
                constructor
                · intro _
                  exact ⟨routes.val[at_.val]'hlt_v,
                    (mem_take_succ_iff routes.val hlt_v _).mpr (Or.inr rfl), hv6_at,
                    by rw [hr_snd, h128v]⟩
                · intro _; rfl)
              (by omega)
            refine ⟨res, ?_, hmatch⟩
            rw [order.build_index_loop]
            have hn64 : ¬ (128#u8 < 64#u8) := by decide
            have hn128 : ¬ (128#u8 < 128#u8) := by decide
            simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq,
              CidrFacts.address_eq, haddr, heq128, hn64, hn128, hat1]
            exact hrec
          · have hgt128v : 128 < r.cidr.length.val := by
              have hne : r.cidr.length.val ≠ 128 :=
                fun h => heq128 (UScalar.eq_of_val_eq (by simpa using h))
              omega
            obtain ⟨res, hrec, hmatch⟩ := ih v4_end v4_lens v6_lens_lo v6_lens_hi v6_len_128 at1
              (by omega) (by omega) hv4_iff' hv4_bits'
              (fun n hn => by
                rw [hv6_lo n hn, hat1_eq]
                constructor
                · rintro ⟨e, he, hv6e, hlene⟩
                  exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
                · rintro ⟨e, he, hv6e, hlene⟩
                  rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                  · exact ⟨e, he', hv6e, hlene⟩
                  · rw [hr_snd] at hlene; omega)
              (fun n hn => by
                rw [hv6_hi n hn, hat1_eq]
                constructor
                · rintro ⟨e, he, hv6e, hlene⟩
                  exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
                · rintro ⟨e, he, hv6e, hlene⟩
                  rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                  · exact ⟨e, he', hv6e, hlene⟩
                  · rw [hr_snd] at hlene; omega)
              (by
                rw [hv6_128, hat1_eq]
                constructor
                · rintro ⟨e, he, hv6e, hlene⟩
                  exact ⟨e, (mem_take_succ_iff routes.val hlt_v e).mpr (Or.inl he), hv6e, hlene⟩
                · rintro ⟨e, he, hv6e, hlene⟩
                  rcases (mem_take_succ_iff routes.val hlt_v e).mp he with he' | rfl
                  · exact ⟨e, he', hv6e, hlene⟩
                  · rw [hr_snd] at hlene; omega)
              (by omega)
            refine ⟨res, ?_, hmatch⟩
            rw [order.build_index_loop]
            simp only [hlt_s, ↓reduceIte, hidx, bind_ok, uncurry_apply_pair, CidrFacts.length_eq,
              CidrFacts.address_eq, haddr, hlt64, hlt128, heq128, hat1]
            exact hrec

/-- `routes::build_index` builds an index matching any sorted route slice. -/
theorem build_index_spec (routes : Slice (Usize × fictionet_net.iface.types.Route))
    (hSorted : routes.val.Pairwise entryKeyLe) :
    ∃ idx, order.build_index routes = ok idx ∧ IndexMatches routes.val idx := by
  have h0 : (0#usize).val = 0 := by decide
  obtain ⟨res, hloop, hmatch⟩ := build_index_loop_spec routes hSorted
    0#usize 0#u64 0#u64 0#u64 false 0#usize (by omega) (by omega)
    (fun i hi => by omega)
    (fun n _ => by simp [h0])
    (fun n _ => by simp [h0])
    (fun n _ => by simp [h0])
    (by simp [h0])
  rcases res with ⟨v4e, v4l, v6lo, v6hi, v6128⟩
  refine ⟨{ v4_end := v4e, v4_lens := v4l, v6_lens_lo := v6lo,
            v6_lens_hi := v6hi, v6_len_128 := v6128 }, ?_, hmatch⟩
  unfold order.build_index
  simp only [hloop, bind_ok]
  rfl

end RouterProofs.Routes
