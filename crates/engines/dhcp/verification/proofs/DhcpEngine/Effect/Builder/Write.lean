import FictionetEngineDhcp.Groups.setup_write_maybe
import FictionetEngineDhcp.Groups.setup_write_addresses_loop
import FictionetEngineDhcp.Groups.setup_write_each_loop
import FictionetEngineDhcp.Groups.setup_Coded
import DhcpEngine.Effect.Result
import DhcpEngine.Record.Address
import DhcpEngine.Effect.Send.Defs

/-! # How the builder writes a program's lists to the client's memory

`setup.write` and the functions on top of it write one list after the other.
`Wrote` is what one of them leaves; `Keeps` says that a write leaves what is
before its start alone, so a list is read back as the program gave it
(`Wrote.held`). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpEngineSend (spanOctets)

set_option autoImplicit false

namespace DhcpEffect

/-- `w` is as long as `v` and has the same octets before `at_`. -/
def Keeps (at_ : Nat) (v w : Slice U8) : Prop :=
  w.val.length = v.val.length ∧ ∀ k < at_, w.val[k]? = v.val[k]?

theorem Keeps.refl (at_ : Nat) (v : Slice U8) : Keeps at_ v v := ⟨rfl, fun _ _ => rfl⟩

theorem Keeps.trans {a b : Nat} {u v w : Slice U8} (first : Keeps a u v) (next : Keeps b v w)
    (le : a ≤ b) : Keeps a u w :=
  ⟨next.1.trans first.1, fun k hk => (next.2 k (by omega)).trans (first.2 k hk)⟩

/-- The octets `x` are where `span` says. -/
structure Held (x : List U8) (span : server.config.Span) (vals : List U8) : Prop where
  length : span.length.val = x.length
  inside : x ≠ [] → span.start.val + span.length.val ≤ vals.length
  octets : spanOctets vals span = x

/-- A list a program may leave out, and the span that has it. -/
def HeldMaybe (vals : List U8) : Option (Slice U8) → Option server.config.Span → Prop
  | none, span => span = none
  | some x, span => ∃ s, span = some s ∧ Held x.val s vals

/-- A write of `x` from `at_`: the list after it goes to `next`, and a write
from there on leaves `x` where `span` says. -/
structure Wrote (x : List U8) (at_ next : Usize) (span : server.config.Span) (v w : Slice U8) :
    Prop where
  keeps : Keeps at_.val v w
  start : span.start = at_
  ends : next.val = at_.val + x.length
  held : ∀ z, Keeps next.val w z → Held x span z.val

theorem Wrote.after {x : List U8} {at_ next : Usize} {span : server.config.Span} {v w : Slice U8}
    (wrote : Wrote x at_ next span v w) : at_.val ≤ next.val := by
  have := wrote.ends
  omega

/-- One octet written. -/
theorem update_ok {v w : Slice U8} {i : Usize} {x : U8} (run : Slice.update v i x = ok w) :
    Keeps i.val v w ∧ w.val[i.val]? = some x := by
  unfold Slice.update at run
  split at run
  · simp at run
  · next old at_ =>
    obtain rfl := ok_inj run
    have inside := (List.getElem?_eq_some_iff.mp at_).1
    refine ⟨⟨by simp, fun k hk => ?_⟩, ?_⟩
    · simp [List.getElem?_set_ne (by omega : i.val ≠ k)]
    · simp [inside]

private theorem write_loop_ok (x : Slice U8) (at_ : Usize) (n : Nat) :
    ∀ (v w : Slice U8) (i : Usize), x.val.length - i.val = n →
      setup.write_loop x v at_ i = ok w →
      Keeps (at_.val + i.val) v w ∧
        ∀ k, i.val ≤ k → k < x.val.length → w.val[at_.val + k]? = x.val[k]? := by
  induction n with
  | zero =>
    intro v w i size run
    have done : ¬ i < Slice.len x := fun h => by have : i.val < x.val.length := h; omega
    rw [setup.write_loop, ite_eq_right done] at run
    obtain rfl := ok_inj run
    exact ⟨.refl _ _, fun k _ _ => by omega⟩
  | succ n ih =>
    intro v w i size run
    have more : i < Slice.len x := by change i.val < x.val.length; omega
    rw [setup.write_loop, ite_eq_left more] at run
    obtain ⟨o, read, run⟩ := bind_eq_ok.mp run
    obtain ⟨p, place, run⟩ := bind_eq_ok.mp run
    obtain ⟨u, put, run⟩ := bind_eq_ok.mp run
    obtain ⟨j, step, run⟩ := bind_eq_ok.mp run
    have place := add_val place
    have step : j.val = i.val + 1 := add_val step
    obtain ⟨kept, new⟩ := update_ok put
    obtain ⟨later, rest⟩ := ih u w j (by omega) run
    rw [place] at kept new
    refine ⟨kept.trans later (by omega), fun k from_ below => ?_⟩
    rcases Nat.eq_or_lt_of_le from_ with rfl | past
    · rw [later.2 _ (by omega), new, index_ok read]
    · exact rest k (by omega) below

/-- `setup.write`. -/
theorem write_ok {x v w : Slice U8} {at_ next : Usize} {span : server.config.Span}
    (run : setup.write x v at_ = ok ((span, next), w)) : Wrote x.val at_ next span v w := by
  unfold setup.write at run
  obtain ⟨u, loop, run⟩ := bind_eq_ok.mp run
  obtain ⟨e, sum, run⟩ := bind_eq_ok.mp run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
  obtain ⟨kept, new⟩ := write_loop_ok x at_ _ v u 0#usize rfl loop
  have sum : e.val = at_.val + x.val.length := add_val sum
  refine ⟨by simpa using kept, rfl, sum, fun z later => ?_⟩
  have get : ∀ k < x.val.length, z.val[at_.val + k]? = x.val[k]? := fun k hk => by
    rw [later.2 _ (by omega), new k (Nat.zero_le k) hk]
  have inside : x.val ≠ [] → at_.val + x.val.length ≤ z.val.length := fun some_ => by
    have pos := List.length_pos_iff.mpr some_
    have last := get (x.val.length - 1) (by omega)
    rw [List.getElem?_eq_getElem (show x.val.length - 1 < x.val.length by omega)] at last
    have := (List.getElem?_eq_some_iff.mp last).1
    omega
  refine ⟨rfl, inside, ?_⟩
  change (if at_.val + x.val.length ≤ z.val.length then
    (z.val.drop at_.val).take x.val.length else []) = x.val
  by_cases none_ : x.val = []
  · simp [none_]
  · rw [ite_eq_left (inside none_)]
    apply List.ext_getElem?
    intro k
    by_cases hk : k < x.val.length
    · rw [List.getElem?_take_of_lt hk, List.getElem?_drop, get k hk]
    · rw [List.getElem?_eq_none (by simp; omega),
        List.getElem?_eq_none (by omega)]

/-- `setup.write_maybe`: no list, or a write of it. -/
theorem write_maybe_ok {x : Option (Slice U8)} {v w : Slice U8} {at_ next : Usize}
    {span : Option server.config.Span}
    (run : setup.write_maybe x v at_ = ok ((span, next), w)) :
    Keeps at_.val v w ∧ at_.val ≤ next.val ∧
      ∀ z, Keeps next.val w z → HeldMaybe z.val x span := by
  unfold setup.write_maybe at run
  cases x with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    exact ⟨.refl _ _, le_rfl, fun _ _ => rfl⟩
  | some x =>
    obtain ⟨⟨⟨s, n⟩, u⟩, write, run⟩ := bind_eq_ok.mp run
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := run
    have wrote := write_ok write
    exact ⟨wrote.keeps, wrote.after, fun z later => ⟨s, rfl, wrote.held z later⟩⟩

private theorem write_addresses_loop_ok (x : Slice core.net.ip_addr.Ipv4Addr) (at_ : Usize)
    (n : Nat) :
    ∀ (v w : Slice U8) (i : Usize), x.val.length - i.val = n →
      setup.write_addresses_loop x v at_ i = ok w → Keeps at_.val v w := by
  induction n with
  | zero =>
    intro v w i size run
    have done : ¬ i < Slice.len x := fun h => by have : i.val < x.val.length := h; omega
    rw [setup.write_addresses_loop, ite_eq_right done] at run
    exact ok_inj run ▸ .refl _ _
  | succ n ih =>
    intro v w i size run
    have more : i < Slice.len x := by change i.val < x.val.length; omega
    rw [setup.write_addresses_loop, ite_eq_left more] at run
    obtain ⟨a, -, run⟩ := bind_eq_ok.mp run
    simp only [DhcpAddress.octets_eq, lift, bind_ok] at run
    obtain ⟨m, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨p, place, run⟩ := bind_eq_ok.mp run
    obtain ⟨⟨⟨s, q⟩, u⟩, write, run⟩ := bind_eq_ok.mp run
    obtain ⟨j, step, run⟩ := bind_eq_ok.mp run
    have place := add_val place
    have step : j.val = i.val + 1 := add_val step
    exact ((Keeps.refl at_.val v).trans (write_ok write).keeps (by omega)).trans
      (ih u w j (by omega) run) le_rfl

/-- `setup.write_addresses`. -/
theorem write_addresses_ok {x : Option (Slice core.net.ip_addr.Ipv4Addr)} {v w : Slice U8}
    {at_ next : Usize}
    {span : Option server.config.Span}
    (run : setup.write_addresses x v at_ = ok ((span, next), w)) :
    Keeps at_.val v w ∧ at_.val ≤ next.val := by
  unfold setup.write_addresses at run
  cases x with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨-, rfl⟩, rfl⟩ := run
    exact ⟨.refl _ _, le_rfl⟩
  | some x =>
    obtain ⟨u, loop, run⟩ := bind_eq_ok.mp run
    obtain ⟨l, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨e, sum, run⟩ := bind_eq_ok.mp run
    simp only [ok.injEq, Prod.mk.injEq] at run
    obtain ⟨⟨-, rfl⟩, rfl⟩ := run
    have := add_val sum
    exact ⟨write_addresses_loop_ok x at_ _ v u 0#usize rfl loop, by omega⟩

private theorem write_codes_loop_ok {T : Type} (coded : setup.Coded T) (x : Slice T)
    (at_ : Usize) (n : Nat) :
    ∀ (v w : Slice U8) (i : Usize), x.val.length - i.val = n →
      setup.write_codes_loop coded x v at_ i = ok w → Keeps at_.val v w := by
  induction n with
  | zero =>
    intro v w i size run
    have done : ¬ i < Slice.len x := fun h => by have : i.val < x.val.length := h; omega
    rw [setup.write_codes_loop, ite_eq_right done] at run
    exact ok_inj run ▸ .refl _ _
  | succ n ih =>
    intro v w i size run
    have more : i < Slice.len x := by change i.val < x.val.length; omega
    rw [setup.write_codes_loop, ite_eq_left more] at run
    obtain ⟨t, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨o, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨p, place, run⟩ := bind_eq_ok.mp run
    obtain ⟨u, put, run⟩ := bind_eq_ok.mp run
    obtain ⟨j, step, run⟩ := bind_eq_ok.mp run
    have place := add_val place
    have step : j.val = i.val + 1 := add_val step
    exact ((Keeps.refl at_.val v).trans (update_ok put).1 (by omega)).trans
      (ih u w j (by omega) run) le_rfl

/-- `setup.write_codes`. -/
theorem write_codes_ok {T : Type} {coded : setup.Coded T} {x : Slice T} {v w : Slice U8}
    {at_ next : Usize} {span : server.config.Span}
    (run : setup.write_codes coded x v at_ = ok ((span, next), w)) :
    Keeps at_.val v w ∧ at_.val ≤ next.val := by
  unfold setup.write_codes at run
  obtain ⟨u, loop, run⟩ := bind_eq_ok.mp run
  obtain ⟨e, sum, run⟩ := bind_eq_ok.mp run
  simp only [ok.injEq, Prod.mk.injEq] at run
  obtain ⟨⟨-, rfl⟩, rfl⟩ := run
  have := add_val sum
  exact ⟨write_codes_loop_ok coded x at_ _ v u 0#usize rfl loop, by omega⟩

/-- `setup.write_each`. -/
theorem write_each_ok {T : Type} {read : core.convert.AsRef T (Slice U8)} {x : Slice T} (n : Nat) :
    ∀ {v w : Slice U8} {rows out : Slice server.config.Span} {at_ i : Usize},
      x.val.length - i.val = n →
      setup.write_each_loop read x rows v at_ i = ok (out, w) → Keeps at_.val v w := by
  induction n with
  | zero =>
    intro v w rows out at_ i size run
    have done : ¬ i < Slice.len x := fun h => by have : i.val < x.val.length := h; omega
    rw [setup.write_each_loop, ite_eq_right done] at run
    exact (Prod.mk.inj (ok_inj run)).2 ▸ .refl _ _
  | succ n ih =>
    intro v w rows out at_ i size run
    have more : i < Slice.len x := by change i.val < x.val.length; omega
    rw [setup.write_each_loop, ite_eq_left more] at run
    obtain ⟨t, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨o, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨⟨⟨s, q⟩, u⟩, write, run⟩ := bind_eq_ok.mp run
    simp only [uncurry_apply_pair] at run
    obtain ⟨r, -, run⟩ := bind_eq_ok.mp run
    obtain ⟨j, step, run⟩ := bind_eq_ok.mp run
    have step : j.val = i.val + 1 := add_val step
    have wrote := write_ok write
    exact wrote.keeps.trans (ih (by omega) run) wrote.after

end DhcpEffect
