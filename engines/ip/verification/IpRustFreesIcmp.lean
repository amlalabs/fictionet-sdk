import IpRustFrees

/-! # A held row through the ICMP actions and `dispatch4`

The commutation of `IpRustFrees` (an action with a held row is the action
from the freed engine with `END`, a refusal leaving the engine as it was)
for the Redirect, the Packet Too Big and `icmp4`, and then for `dispatch4`
as a whole. The loops these read take the engine whole; the
`*_loop_with` lemmas show they read only the table they walk, so the freed
engine gives the same answer. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ip
open TableProofs (ok_of_spec)

namespace IpRust

section FreesIcmp

variable {B : Type} (bytes : B → List U8)

/-- The freed engine: `s` with the slot tables, the fragments table and the
storage replaced. -/
abbrev freedOf {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) : engine.Ip B Q S F H :=
  { s with slots := l, slot_chain := ch, fragments := f, storage := v }

/-- The walk over the kept sent packets reads only them. -/
theorem sent_named4_loop_with {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s : engine.Ip B Q S F H) (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (q : Slice U8) (i found : Usize) :
    pmtu.Ip.sent_named4_loop inst (freedOf s l ch f v) q i found =
      pmtu.Ip.sent_named4_loop inst s q i found := by
  suffices h : ∀ k (i found : Usize), s.sent.len.val - i.val = k →
      pmtu.Ip.sent_named4_loop inst (freedOf s l ch f v) q i found =
        pmtu.Ip.sent_named4_loop inst s q i found from h _ i found rfl
  intro k
  induction k with
  | zero =>
    intro i found hk
    have hi : ¬ i.val < s.sent.len.val := by omega
    rw [pmtu.Ip.sent_named4_loop, pmtu.Ip.sent_named4_loop]
    simp [fictionet_core.deque.Deque.impl.len, hi]
  | succ k ih =>
    intro i found hk
    have hi : i < s.sent.len := (UScalar.lt_equiv _ _).mpr (by omega)
    have hiv := (UScalar.lt_equiv _ _).mp hi
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [pmtu.Ip.sent_named4_loop, pmtu.Ip.sent_named4_loop]
    simp only [fictionet_core.deque.Deque.impl.len, bind_ok, hi, ↓reduceIte, h2]
    refine congrArg _ (funext fun found1 => ?_)
    exact ih i2 found1 (by simp at v2; omega)

/-- The search of the Path MTU table reads only the table. -/
theorem path_index_loop_with {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (src dst : fictionet_core.net.header.Address) (tos : U8)
    (i found : Usize) :
    pmtu.Ip.path_index_loop (freedOf s l ch f v) src dst tos i found =
      pmtu.Ip.path_index_loop s src dst tos i found := by
  suffices h : ∀ k (i found : Usize), s.paths.len.val - i.val = k →
      pmtu.Ip.path_index_loop (freedOf s l ch f v) src dst tos i found =
        pmtu.Ip.path_index_loop s src dst tos i found from h _ i found rfl
  intro k
  induction k with
  | zero =>
    intro i found hk
    have hi : ¬ i.val < s.paths.len.val := by omega
    rw [pmtu.Ip.path_index_loop, pmtu.Ip.path_index_loop]
    simp [types.Rows.impl.len, hi]
  | succ k ih =>
    intro i found hk
    have hi : i < s.paths.len := (UScalar.lt_equiv _ _).mpr (by omega)
    have hiv := (UScalar.lt_equiv _ _).mp hi
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [pmtu.Ip.path_index_loop, pmtu.Ip.path_index_loop]
    simp only [types.Rows.impl.len, bind_ok, hi, ↓reduceIte, h2]
    refine congrArg _ (funext fun found1 => ?_)
    exact ih i2 found1 (by simp at v2; omega)

/-- The routes a Redirect names are counted from the route cache only. -/
theorem redirected_routes_loop_with {Draft : Type} {Q S F H : Usize}
    (inst : buffer.Buffer B Draft) (s : engine.Ip B Q S F H)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (sender destination : fictionet_core.net.header.Address)
    (tos : Option U8) (gateway : fictionet_core.net.header.Address) (named changes octets : U64) (i : Usize) :
    send.Ip.redirected_routes_loop inst (freedOf s l ch f v) sender destination tos gateway
        named changes octets i =
      send.Ip.redirected_routes_loop inst s sender destination tos gateway named changes
        octets i := by
  suffices h : ∀ k (named changes octets : U64) (i : Usize), s.routes.len.val - i.val = k →
      send.Ip.redirected_routes_loop inst (freedOf s l ch f v) sender destination tos gateway
          named changes octets i =
        send.Ip.redirected_routes_loop inst s sender destination tos gateway named changes
          octets i from h _ named changes octets i rfl
  intro k
  induction k with
  | zero =>
    intro named changes octets i hk
    have hi : ¬ i.val < s.routes.len.val := by omega
    rw [send.Ip.redirected_routes_loop, send.Ip.redirected_routes_loop]
    simp [types.Rows.impl.len, hi]
  | succ k ih =>
    intro named changes octets i hk
    have hi : i < s.routes.len := (UScalar.lt_equiv _ _).mpr (by omega)
    have hiv := (UScalar.lt_equiv _ _).mp hi
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [send.Ip.redirected_routes_loop, send.Ip.redirected_routes_loop]
    have ra : engine.Ip.route_at inst (freedOf s l ch f v) i = engine.Ip.route_at inst s i := rfl
    simp only [types.Rows.impl.len, bind_ok, hi, ↓reduceIte, h2, ra]
    refine congrArg _ (funext fun pr => ?_)
    obtain ⟨present, r⟩ := pr
    simp only [uncurry_apply_pair]
    refine congrArg _ (funext fun b => ?_)
    refine congrArg _ (funext fun t => ?_)
    obtain ⟨n1, c1, o1⟩ := t
    simp only [uncurry_apply_pair]
    exact ih n1 c1 o1 i2 (by simp at v2; omega)

/-- The marks of a gateway are counted from the failed list only. -/
theorem marks_loop_with {Q S F H : Usize} (s : engine.Ip B Q S F H)
    (l : types.Links (engine.Reassembly B) S) (ch : types.Chain)
    (f : types.Links (engine.Fragment B) F) (v : U64) (g : fictionet_core.net.header.Address) (n i : Usize) :
    engine.Ip.marks_loop (freedOf s l ch f v) g n i = engine.Ip.marks_loop s g n i := by
  suffices h : ∀ k (n i : Usize), s.failed.len.val - i.val = k →
      engine.Ip.marks_loop (freedOf s l ch f v) g n i = engine.Ip.marks_loop s g n i
    from h _ n i rfl
  intro k
  induction k with
  | zero =>
    intro n i hk
    have hi : ¬ i.val < s.failed.len.val := by omega
    rw [engine.Ip.marks_loop, engine.Ip.marks_loop]
    simp [types.Rows.impl.len, hi]
  | succ k ih =>
    intro n i hk
    have hi : i < s.failed.len := (UScalar.lt_equiv _ _).mpr (by omega)
    have hiv := (UScalar.lt_equiv _ _).mp hi
    obtain ⟨i2, h2, v2⟩ := ok_of_spec (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
    rw [engine.Ip.marks_loop, engine.Ip.marks_loop]
    simp only [types.Rows.impl.len, bind_ok, hi, ↓reduceIte, h2]
    refine congrArg _ (funext fun o => ?_)
    refine congrArg _ (funext fun hit => ?_)
    refine congrArg _ (funext fun n1 => ?_)
    exact ih n1 i2 (by simp at v2; omega)

/-- `redirect_freeing` with a held row is `redirect` from the freed engine,
a refusal leaving `s`. -/
theorem redirect_freeing_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (sender destination : fictionet_core.net.header.Address) (tos : Option U8) (gateway : fictionet_core.net.header.Address) :
    send.Ip.redirect_freeing inst s sender destination tos gateway release =
      fromFreed s (send.Ip.redirect_freeing inst s1 sender destination tos gateway types.END) := by
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  obtain ⟨c, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  unfold send.Ip.redirect_freeing send.Ip.redirected_routes engine.Ip.marks
  simp only [redirected_routes_loop_with, marks_loop_with, hc,
    slot_charge_end bytes inst _ m1 rel1, free_slot_end bytes inst _ m1 rel1, hfree,
    fits_after_freed bytes inst s m rel c le l ch f v hv, fromFreed_bind, fromFreed_ite,
    fromFreed_uncurry, fromFreed_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]

/-- `redirect4` with a held row is `redirect4` from the freed engine, a
refusal leaving `s`. -/
theorem redirect4_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (c : engine.Control B) :
    receive.Ip.redirect4 inst s c release = fromFreed s (receive.Ip.redirect4 inst s1 c types.END) := by
  have rf := redirect_freeing_freed bytes inst s s1 m m1 rel rel1 release fr
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  unfold receive.Ip.redirect4
  simp only [fromFreed_bind, fromFreed_ite, rf, ft]

/-- `too_big4` with a held row is `too_big4` from the freed engine, a
refusal leaving `s`. -/
theorem too_big4_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (c : engine.Control B) :
    pmtu.Ip.too_big4 inst s c release = fromFreed s (pmtu.Ip.too_big4 inst s1 c types.END) := by
  have te := transport_error_freed bytes inst s s1 m m1 rel rel1 release fr
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  have pe : ∀ at_ src dst tos, pmtu.Ip.path_entry inst (freedOf s l ch f v) at_ src dst tos =
      pmtu.Ip.path_entry inst s at_ src dst tos := fun _ _ _ _ => rfl
  have teo : ∀ c ipv6, receive.Ip.transport_error_of inst (freedOf s l ch f v) c ipv6 =
      receive.Ip.transport_error_of inst s c ipv6 := fun _ _ => rfl
  unfold pmtu.Ip.too_big4 pmtu.Ip.sent_named4 pmtu.Ip.path_index
  simp only [sent_named4_loop_with, path_index_loop_with, pe, teo, te, fromFreed_bind,
    fromFreed_ite]
  refine congrArg _ (funext fun bs => ?_)
  refine congrArg _ (funext fun q => ?_)
  refine congrArg _ (funext fun named => ?_)
  split
  · rfl
  · refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => rfl
    | some p =>
      simp only [hc, slot_charge_end bytes inst _ m1 rel1, free_slot_end bytes inst _ m1 rel1,
        hfree, fits_after_freed bytes inst s m rel cc le l ch f v hv, fromFreed_bind,
        fromFreed_ite, fromFreed_uncurry, fromFreed_ok, bind_ok, Bool.false_eq_true,
        ↓reduceIte]

/-- `icmp4` with a held row is `icmp4` from the freed engine with `END`, a
refusal leaving `s`. -/
theorem icmp4_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (c : engine.Control B) :
    receive.Ip.icmp4 inst s c release = fromFreed s (receive.Ip.icmp4 inst s1 c types.END) := by
  have ec := echo4_freed bytes inst s s1 m m1 rel rel1 release fr
  have em := emit_freeing_freed bytes inst s s1 m m1 rel rel1 release fr
  have tb := too_big4_freed bytes inst s s1 m m1 rel rel1 release fr
  have te := transport_error_freed bytes inst s s1 m m1 rel rel1 release fr
  have rd := redirect4_freed bytes inst s s1 m m1 rel rel1 release fr
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  unfold receive.Ip.icmp4
  simp only [fromFreed_bind]
  refine congrArg _ (funext fun bs => ?_)
  refine congrArg _ (funext fun kind => ?_)
  split <;> simp only [ec, em, tb, te, rd, ft, fromFreed_bind, fromFreed_ite]

/-- `dispatch4` with a held row is `dispatch4` from the freed engine with
`END`, a refusal leaving `s`. -/
theorem dispatch4_freed {Draft : Type} {Q S F H : Usize} (inst : buffer.Buffer B Draft)
    (s s1 : engine.Ip B Q S F H) (m m1 : IpSpec.Machine) (rel : Rel bytes s m)
    (rel1 : Rel bytes s1 m1) (release : Usize) (fr : FreedAt inst s release s1)
    (src dst : U32) (proto : U8) (header payload invoking : types.Held B) (rep fragmented : Bool) :
    receive.Ip.dispatch4 inst s src dst proto header payload invoking rep fragmented release =
      fromFreed s (receive.Ip.dispatch4 inst s1 src dst proto header payload invoking rep
        fragmented types.END) := by
  have ic := icmp4_freed bytes inst s s1 m m1 rel rel1 release fr
  have em := emit_freeing_freed bytes inst s s1 m m1 rel rel1 release fr
  have dl := deliver_freed bytes inst s s1 m m1 rel rel1 release fr
  have rp := report_freed bytes inst s s1 m m1 rel rel1 release fr
  have ft := free_true_freed bytes inst s s1 m1 rel1 release fr
  obtain ⟨cc, l, ch, f, v, hc, le, hfree, rfl, hv⟩ := fr
  have sd : receive.Ip.spec_dest4 inst (freedOf s l ch f v) dst =
      receive.Ip.spec_dest4 inst s dst := rfl
  have st : ∀ spec, receive.Ip.stamped4 inst (freedOf s l ch f v) header spec =
      receive.Ip.stamped4 inst s header spec := fun _ => rfl
  unfold receive.Ip.dispatch4
  simp only [sd, st, ic, em, dl, rp, ft, fromFreed_bind, fromFreed_ite]

end FreesIcmp

end IpRust

#print axioms IpRust.sent_named4_loop_with
#print axioms IpRust.path_index_loop_with
#print axioms IpRust.redirected_routes_loop_with
#print axioms IpRust.marks_loop_with
#print axioms IpRust.redirect_freeing_freed
#print axioms IpRust.redirect4_freed
#print axioms IpRust.too_big4_freed
#print axioms IpRust.icmp4_freed
#print axioms IpRust.dispatch4_freed
