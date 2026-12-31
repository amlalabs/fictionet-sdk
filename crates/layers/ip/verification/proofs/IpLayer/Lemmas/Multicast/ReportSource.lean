import IpLayer.Lemmas.Wire
import IpLayer.Top.Form.Groups

/-! The source of a group's report is read from the addresses IP holds. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire IpLayerTop

set_option autoImplicit false

namespace IpLayerMulticast

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The first IPv4 address of `held`, or 0.0.0.0 when there is none. -/
def firstSource4 (held : List Cidr4) : U32 := (held.head?.map (·.address)).getD 0#u32

theorem report_source4 {table : Slice Cidr4}
    (read : mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4 = ok table) (fits : h.v4_len.val ≤ table.val.length) :
    (if h.v4_len > 0#usize then do
      let s ← mem.coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref h.v4
      let c ← Slice.index_usize s 0#usize
      ok c.address
    else ok 0#u32) = ok (firstSource4 (table.val.take h.v4_len.val)) := by
  unfold firstSource4
  by_cases held : h.v4_len > 0#usize
  · obtain ⟨c, hc, cv⟩ := ok_of_spec (Slice.index_usize_spec table 0#usize (by show 0 < table.val.length; scalar_tac))
    have some_ : table.val[0]? = some c := cv ▸ List.getElem?_eq_getElem _
    simp only [held, ↓reduceIte, read, hc, bind_ok]
    rw [List.head?_take, ite_eq_right (by scalar_tac), List.head?_eq_getElem?, some_]
    rfl
  · have zero : h.v4_len.val = 0 := by scalar_tac
    simp [held, zero]

private theorem linkLocal_run (addr : U128) :
    ∃ b, multicast.is_link_local6 addr = ok b ∧
      (b = true ↔ MulticastWire.v6IsLinkLocal addr.bv.toNat = true) := by
  apply ok_of_spec
  unfold multicast.is_link_local6 MulticastWire.v6IsLinkLocal
  step as ⟨i, hi, _⟩
  have value : i.val = addr.bv.toNat / 2 ^ 118 := by rw [hi, Nat.shiftRight_eq_div_pow]; rfl
  simp only [decide_eq_true_eq]
  constructor
  · intro h; rw [← value, h]; rfl
  · intro h; exact UScalar.eq_of_val_eq (by rw [value, h]; rfl)

private theorem source6_loop (addresses : Slice Cidr6) (len : Usize)
    (fits : len.val ≤ addresses.val.length) : ∀ (n : Nat) (at' : Usize), len.val - at'.val ≤ n →
    Host.mld_report_source_loop len addresses at' =
      ok (linkLocalSource6 ((addresses.val.take len.val).drop at'.val)) := by
  intro n
  induction n with
  | zero =>
    intro at' gap
    have stop : ¬ at' < len := by scalar_tac
    rw [Host.mld_report_source_loop, List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
    simp [stop, linkLocalSource6]
  | succ n ih =>
    intro at' gap
    rw [Host.mld_report_source_loop]
    by_cases more : at' < len
    · have lt : at'.val < len.val := by scalar_tac
      obtain ⟨c, hc, cv⟩ := ok_of_spec (Slice.index_usize_spec addresses at'
        (by show at'.val < addresses.val.length; omega))
      obtain ⟨b, hb, local6⟩ := linkLocal_run c.address
      obtain ⟨next, hnext, nextv⟩ := ok_of_spec (UScalar.add_spec (x := at') (y := 1#usize)
        (by scalar_tac))
      have nextv' : next.val = at'.val + 1 := nextv
      have split : (addresses.val.take len.val).drop at'.val =
          c :: (addresses.val.take len.val).drop next.val := by
        rw [nextv', List.drop_eq_getElem_cons (by rw [List.length_take]; omega), List.getElem_take]
        congr 1; exact cv.symm
      rw [split]
      simp only [more, ↓reduceIte, hc, hb, bind_ok]
      unfold linkLocalSource6
      cases b with
      | true => rw [ite_eq_left (local6.mp rfl)]; simp
      | false =>
        have no : ¬ MulticastWire.v6IsLinkLocal c.address.bv.toNat = true := fun h => by
          cases local6.mpr h
        simp only [no, Bool.false_eq_true, ↓reduceIte, hnext, bind_ok]
        exact ih next (by omega)
    · have stop : len.val ≤ at'.val := by scalar_tac
      rw [List.drop_eq_nil_of_le (by rw [List.length_take]; omega)]
      simp [more, linkLocalSource6]

theorem report_source6 {table : Slice Cidr6}
    (read : mem.coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref h.v6 = ok table) (fits : h.v6_len.val ≤ table.val.length) :
    Host.mld_report_source mem h = ok (linkLocalSource6 (table.val.take h.v6_len.val)) := by
  unfold Host.mld_report_source
  rw [read, bind_ok, source6_loop table h.v6_len fits _ 0#usize (Nat.le_refl _)]
  rfl

/-- The MLDv2 source is `::` when no link-local address is held, and otherwise the first one. -/
theorem linkLocalSource6_cases : ∀ held : List Cidr6,
    (linkLocalSource6 held = 0#u128 ∧ ∀ e ∈ held,
        MulticastWire.v6IsLinkLocal e.address.bv.toNat = false) ∨
    ∃ before first after, held = before ++ first :: after ∧
      linkLocalSource6 held = first.address ∧
      MulticastWire.v6IsLinkLocal first.address.bv.toNat = true ∧
      ∀ e ∈ before, MulticastWire.v6IsLinkLocal e.address.bv.toNat = false
  | [] => .inl ⟨rfl, by simp⟩
  | e :: rest => by
    unfold linkLocalSource6
    by_cases here : MulticastWire.v6IsLinkLocal e.address.bv.toNat = true
    · rw [ite_eq_left here]
      exact .inr ⟨[], e, rest, rfl, rfl, here, by simp⟩
    · rw [ite_eq_right here]
      have no : MulticastWire.v6IsLinkLocal e.address.bv.toNat = false := by simpa using here
      rcases linkLocalSource6_cases rest with ⟨none, all⟩ | ⟨before, first, after, split, eq, yes, all⟩
      · exact .inl ⟨none, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact no
          · exact all x hx⟩
      · exact .inr ⟨e :: before, first, after, by rw [split]; rfl, eq, yes, fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact no
          · exact all x hx⟩

theorem linkLocalSource6_valid (held : List Cidr6) : mldValidReportSource (linkLocalSource6 held).bv := by
  rcases linkLocalSource6_cases held with ⟨none, -⟩ | ⟨_, _, _, -, eq, yes, -⟩
  · exact .inr (by rw [none]; rfl)
  · exact .inl (by rw [eq]; exact yes)

end IpLayerMulticast
