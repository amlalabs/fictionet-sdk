import DhcpEngine.Effect.Returns.Layout
import FictionetEngineDhcp.Groups.setup_Settings_store

/-! # Each byte and each default code fits in the destination -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpReturns

structure CopyOut (T : Type) where
  value : T
  next : Usize
  bytes : Slice U8

def Copies {T : Type} (v : Slice U8) (endPos : Nat)
    (run : Result ((T × Usize) × Slice U8)) : Prop :=
  ∃ out : CopyOut T, run = ok ((out.value, out.next), out.bytes) ∧
    out.next.val = endPos ∧ out.bytes.val.length = v.val.length

theorem copies_ok {T : Type} {v : Slice U8} {a : Nat} {b : Usize} {w : Slice U8}
    {x : T} (next : b.val = a) (len : w.val.length = v.val.length) :
    Copies v a (ok ((x, b), w)) :=
  ⟨{ value := x, next := b, bytes := w }, rfl, next, len⟩

theorem index_next {T : Type} (xs : Slice T) (i : Usize) (h : i < xs.len) :
    ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  exact Library.ok_of_spec (Usize.add_spec (by scalar_tac))

private theorem copy_loop {T : Type} (xs : Slice T) (a : Usize)
    (byte : T → U8) (loop : Slice U8 → Usize → Result (Slice U8))
    (more : ∀ v i item k w j, i < xs.len → xs.index_usize i = ok item →
      a + i = ok k → v.update k (byte item) = ok w → i + 1#usize = ok j →
      loop v i = loop w j)
    (done : ∀ v i, ¬ i < xs.len → loop v i = ok v)
    (v : Slice U8) (i : Usize) (room : a.val + xs.val.length ≤ v.val.length) :
    ∃ w, loop v i = ok w ∧ w.val.length = v.val.length := by
  by_cases h : i < xs.len
  · obtain ⟨item, get, -⟩ := Library.ok_of_spec (Slice.index_usize_spec xs i (by scalar_tac))
    obtain ⟨k, pos, kv⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := i) (by scalar_tac))
    obtain ⟨w, put, rfl⟩ := Library.ok_of_spec (Slice.update_spec v k (byte item) (by scalar_tac))
    obtain ⟨j, inc, jv⟩ := index_next xs i h
    rw [more _ _ _ _ _ _ h get pos put inc]
    simpa using copy_loop xs a byte loop more done (v.set k (byte item)) j (by simpa)
  · exact ⟨v, done v i h, rfl⟩
termination_by xs.val.length - i.val
decreasing_by scalar_tac

theorem write_returns (x v : Slice U8) (a : Usize) (room : a.val + x.val.length ≤ v.val.length) :
    Copies v (a.val + x.val.length) (setup.write x v a) := by
  obtain ⟨w, run, len⟩ := copy_loop x a id (fun b i => setup.write_loop x b a i)
    (by
      intro b i item k w j h get pos put inc
      rw [setup.write_loop]
      simp only [h, ↓reduceIte, get, bind_ok, pos, id_eq] at *
      rw [put, bind_ok, inc, bind_ok])
    (by intro b i h; rw [setup.write_loop]; simp [h]) v 0#usize room
  obtain ⟨n, sum, nv⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := x.len) (by scalar_tac))
  simp only [setup.write, run, bind_ok, sum]
  exact copies_ok nv len

theorem codes_returns (x : Slice Parameter) (v : Slice U8) (a : Usize)
    (room : a.val + x.val.length ≤ v.val.length) :
    Copies v (a.val + x.val.length)
      (setup.write_codes Parameter.Insts.Fictionet_engine_dhcpSetupCoded x v a) := by
  let coded := Parameter.Insts.Fictionet_engine_dhcpSetupCoded
  obtain ⟨w, run, len⟩ := copy_loop x a Parameter.code
    (fun b i => setup.write_codes_loop coded x b a i)
    (by
      intro b i item k w j h get pos put inc
      rw [setup.write_codes_loop]
      have code : coded.code item = ok item.code := rfl
      simp only [h, ↓reduceIte, get, bind_ok, code, pos, put, inc])
    (by intro b i h; rw [setup.write_codes_loop]; simp [h]) v 0#usize room
  obtain ⟨n, sum, nv⟩ := Library.ok_of_spec (Usize.add_spec (x := a) (y := x.len) (by scalar_tac))
  dsimp only [coded] at run
  simp only [setup.write_codes, run, bind_ok, sum]
  exact copies_ok nv len

theorem maybe_returns (x : Option (Slice U8)) (v : Slice U8) (a : Usize)
    (room : a.val + listBytes x ≤ v.val.length) :
    Copies v (a.val + listBytes x) (setup.write_maybe x v a) := by
  cases x with
  | none => exact copies_ok rfl rfl
  | some x =>
    obtain ⟨out, run, size⟩ := write_returns x v a room
    simp only [setup.write_maybe, run, bind_ok, uncurry_apply_pair]
    exact copies_ok size.1 size.2

theorem identifier_returns (x : ClientId) (v : Slice U8) (room : idBytes x ≤ v.val.length) :
    Copies v (idBytes x) (setup.identifier x v) := by
  cases x with
  | Hardware | Absent => exact copies_ok rfl rfl
  | Octets x =>
    change x.val.length ≤ _ at room
    obtain ⟨out, run, next, len⟩ := write_returns x v 0#usize (by simpa)
    simp only [setup.identifier, run, bind_ok, uncurry_apply_pair]
    exact copies_ok (by simpa [idBytes] using next) len

end DhcpReturns
