import StackProofs.Top.Glue.PollPublicMulticastApplicationState

/-! The source a group call writes is read from the addresses IP holds. -/

open Aeneas Aeneas.Std Result
open _root_.Ip.Calls (IpMemory)
open fictionet_stack fictionet_layer_ip
open FictionetSpec.Ip IpLayerWire
open StackEffect.Tx (ipMem)
open IpLayerTop

set_option autoImplicit false

namespace StackGlue.Poll

variable {im : IpMemory}

theorem multicastSource4_run (ip : StackDriven.IpState im) (fits : ip.host.v4_len.val ≤ 4) :
    (if ip.host.v4_len > 0#usize then do
      let s ← (ipMem im).coreconvertAsRefSelf_Addresses4SliceCidr4Inst.as_ref ip.host.v4
      let c ← Slice.index_usize s 0#usize
      ok c.address
    else ok 0#u32) = ok (multicastSource4 ip) := by
  have len : ip.host.v4.val.length = 4 := by simp
  by_cases held : ip.host.v4_len > 0#usize
  · have pos : 0 < ip.host.v4_len.val := by scalar_tac
    obtain ⟨c, hc, cv⟩ := ok_of_spec (Slice.index_usize_spec ip.host.v4.to_slice 0#usize
      (by simp [Array.to_slice, Slice.length]))
    have ref : Array.Insts.CoreConvertAsRefSlice.as_ref ip.host.v4 =
      ok ip.host.v4.to_slice := rfl
    simp only [held, ↓reduceIte, ref, hc, bind_ok]
    have first : ip.host.v4.val[0]? = some c := by
      rw [List.getElem?_eq_getElem (by omega), cv]; simp [Array.to_slice]
    unfold multicastSource4 liveAddrs4
    obtain ⟨n, hn⟩ : ∃ n, ip.host.v4_len.val = n + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
    cases shape : ip.host.v4.val with
    | nil => rw [shape] at len; cases len
    | cons e rest =>
      rw [shape] at first
      rw [hn, List.take_succ_cons, ← Option.some.inj first]
  · have zero : ip.host.v4_len.val = 0 := by scalar_tac
    simp only [held, ↓reduceIte]
    simp [multicastSource4, liveAddrs4, zero]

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

theorem multicastSource6_run (ip : StackDriven.IpState im) (fits : ip.host.v6_len.val ≤ 4) :
    Host.mld_report_source (ipMem im) ip.host = ok (multicastSource6 ip) := by
  have len : ip.host.v6.val.length = 4 := by simp
  unfold Host.mld_report_source
  have ref : (ipMem im).coreconvertAsRefSelf_Addresses6SliceCidr6Inst.as_ref ip.host.v6 =
    ok ip.host.v6.to_slice := rfl
  have loop := source6_loop ip.host.v6.to_slice ip.host.v6_len
    (by rw [Array.val_to_slice]; omega) _ 0#usize (Nat.le_refl _)
  rw [ref, bind_ok, loop, Array.val_to_slice]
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

theorem multicastSource6_valid (ip : StackDriven.IpState im) :
    mldValidReportSource (multicastSource6 ip).bv := by
  rcases linkLocalSource6_cases (liveAddrs6 ip) with ⟨none, -⟩ | ⟨_, _, _, -, eq, yes, -⟩
  · exact .inr (by unfold multicastSource6; rw [none]; rfl)
  · exact .inl (by unfold multicastSource6; rw [eq]; exact yes)

end StackGlue.Poll
