import FictionetEngineSsh.Groups.engine_strict_of
import SshStrictKex
import ReceiveBufferProofs.Core

/-! The two forms of the strict exchange marker, read from the actual
algorithm lists. The caller supplies the byte view of each name. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (conv conv_inj)
open TableProofs (ok_of_spec)

namespace SshEngine

def bytes (s : Slice U8) : Ssh.Bytes := s.val.map conv

private theorem same (s t : Slice U8) :
    core.slice.cmp.PartialEqSlice.eq core.cmp.PartialEqU8 s t = ok (bytes s == bytes t) := by
  obtain ⟨b, hb, he⟩ := ok_of_spec (core.slice.cmp.PartialEqSlice.eq_homo_spec
    core.cmp.PartialEqU8 s t (by
      intro x y
      change ok (decide (¬ x = y)) ⦃ b => b ↔ ¬ (x = y) ⦄
      simp))
  rw [hb, Result.ok.injEq, Bool.eq_iff_iff, he, beq_iff_eq]
  constructor
  · exact fun h => congrArg bytes h
  · intro h
    apply Slice.ext
    exact (List.map_injective_iff (f := conv)).mpr (fun _ _ he => conv_inj he) (show s.val.map conv = t.val.map conv from h)

variable {B : Type} (r : core.convert.AsRef B (Slice U8)) (read : B → Slice U8)
  (hr : ∀ b, r.as_ref b = ok (read b))

include hr in
private theorem search (l : Slice B) (label : Slice U8) (i : Usize) :
    engine.contains_loop r l label i =
      ok (((l.val.drop i.val).map (bytes ∘ read)).contains (bytes label)) := by
  rw [engine.contains_loop]
  by_cases hi : i.val < l.val.length
  · have h : i < Slice.len l := by scalar_tac
    have ix : Slice.index_usize l i = ok l.val[i.val] := by
      simp only [Slice.index_usize, Slice.getElem?_Usize_eq, List.getElem?_eq_getElem hi]
      rfl
    rw [ite_eq_left h, ix, bind_ok, hr, bind_ok, same, bind_ok,
      List.drop_eq_getElem_cons hi, List.map_cons, List.contains_cons, Function.comp_apply]
    have flip (u v : Ssh.Bytes) : (u == v) = (v == u) := by
      rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
    rw [flip (bytes label)]
    split
    · rename_i he
      erw [he]
      rfl
    · rename_i he
      obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      rw [hj, bind_ok, search l label j, hjv]
      erw [Bool.eq_false_iff.mpr he]
      rfl
  · have h : ¬ i < Slice.len l := by scalar_tac
    rw [ite_eq_right h, List.drop_eq_nil_of_le (by omega)]
    rfl
termination_by l.val.length - i.val
decreasing_by scalar_tac

include hr in
theorem contains (l : Slice B) (label : Slice U8) :
    engine.contains r l label = ok ((l.val.map (bytes ∘ read)).contains (bytes label)) := by
  rw [engine.contains, search r read hr]
  rfl

theorem full {n : Usize} (a : Array U8 n) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice U8))
      a () = ok (Array.to_slice a) := rfl

theorem server_marker : bytes (Array.to_slice names.KEX_STRICT_S) = Ssh.strictServer := by
  rw [names.KEX_STRICT_S]
  rfl

theorem server_v00 : bytes (Array.to_slice names.KEX_STRICT_S_V00) = Ssh.strictServerV00 := by
  rw [names.KEX_STRICT_S_V00]
  rfl

theorem client_marker : bytes (Array.to_slice names.KEX_STRICT_C) = Ssh.strictClient := by
  rw [names.KEX_STRICT_C]
  rfl

theorem client_v00 : bytes (Array.to_slice names.KEX_STRICT_C_V00) = Ssh.strictClientV00 := by
  rw [names.KEX_STRICT_C_V00]
  rfl

def mode : Ssh.Strict → engine.Strict
  | .on => .On
  | .off => .Off

include hr in
theorem strict_of (client server : Slice B) :
    engine.strict_of r client server =
      ok (mode (Ssh.strictOf (client.val.map (bytes ∘ read)) (server.val.map (bytes ∘ read)))) := by
  rw [engine.strict_of]
  simp only [full, bind_ok, contains r read hr, server_marker, server_v00, client_marker, client_v00,
    Ssh.strictOf, Bool.and_eq_true]
  split_ifs <;> first | rfl | grind

end SshEngine
