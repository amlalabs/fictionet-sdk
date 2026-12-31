import FictionetLayerUdp
import Library

/-! # A bind reads no size

`IP`'s sizes in UDP's state bear on what is sent. A bind of a named port takes the same row whatever they are. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerTop

theorem bind_at_sized {X M P R AD : Type} {mem : memory.Memory X M P R AD} {u next : Udp X M P R AD} {row : Usize}
    {request : fictionet_interface_datagrams_with_ports.BindRequest}
    {outcome : fictionet_interface_datagrams_with_ports.BindOutcome} (four six : Usize) (named : request.port ≠ 0#u16)
    (run : Udp.bind_at mem u row request = ok (outcome, next)) :
    Udp.bind_at mem { u with size4_max := four, size6_max := six } row request =
      ok (outcome, { next with size4_max := four, size6_max := six }) := by
  have checks : Udp.bind_invalid mem { u with size4_max := four, size6_max := six } request =
    Udp.bind_invalid mem u request := rfl
  have overlaps : Udp.port_overlaps mem { u with size4_max := four, size6_max := six } request =
    Udp.port_overlaps mem u request := rfl
  unfold Udp.bind_at at run ⊢
  rw [checks]
  simp only [named, ite_false, overlaps] at run ⊢
  obtain ⟨invalid, was, run⟩ := Library.bind_ok_inv run
  rw [was, Std.bind_ok]
  cases invalid with
  | some _ => cases Library.ok_inj run; rfl
  | none =>
    obtain ⟨there, read, run⟩ := Library.bind_ok_inv run
    simp only [read, Std.bind_ok]
    cases there with
    | none => cases Library.ok_inj run; rfl
    | some _ =>
      dsimp only at run ⊢
      obtain ⟨free, unbound, run⟩ := Library.bind_ok_inv run
      simp only [unbound, Std.bind_ok]
      cases free with
      | false => cases Library.ok_inj run; rfl
      | true =>
        simp only [ite_true] at run ⊢
        obtain ⟨taken, found, run⟩ := Library.bind_ok_inv run
        simp only [found, Std.bind_ok]
        cases taken with
        | true => cases Library.ok_inj run; rfl
        | false =>
          simp only [Bool.false_eq_true, ite_false] at run ⊢
          unfold Udp.bind_row at run ⊢
          obtain ⟨⟨there, back⟩, write, run⟩ := Library.bind_ok_inv run
          simp only [write, Std.bind_ok, uncurry_apply_pair] at run ⊢
          cases there with
          | none => cases Library.ok_inj run; rfl
          | some _ =>
            obtain ⟨⟨_, _⟩, bound, run⟩ := Library.bind_ok_inv run
            obtain ⟨_, checked, run⟩ := Library.bind_ok_inv run
            cases Library.ok_inj run
            simp only [bound, Std.bind_ok, uncurry_apply_pair, checked]

#print axioms bind_at_sized

end UdpLayerTop
