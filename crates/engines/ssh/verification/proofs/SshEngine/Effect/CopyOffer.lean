import SshEngine.Effect.Sending
import FictionetEngineSsh.Groups.types_KexInit_Insts_CoreCloneClone_clone

/-! # The offer used in negotiation has the lists sent to the peer

The server keeps a copy. A successful clone need only preserve the octets
of a name, even when the caller uses different buffers for the two names. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh
open ReceiveBufferProofs (bind_ok_inv)

namespace SshEngine

variable {B : Type} (buf : world.Bytes B) (read : B → Slice U8)
    (copies : ∀ b copy, buf.corecloneCloneInst.clone b = ok copy → read copy = read b)

include copies in
private theorem names_copied {xs : List B} {ys : { l : List B // l.length = xs.length }}
    (h : List.clone buf.corecloneCloneInst.clone xs = ok ys) :
    ys.val.map (bytes ∘ read) = xs.map (bytes ∘ read) := by
  unfold List.clone at h
  induction xs with
  | nil =>
    rw [List.mapM_with_length] at h
    cases Result.ok.injEq.mp h
    rfl
  | cons x xs ih =>
    rw [List.mapM_with_length] at h
    obtain ⟨⟨tail, size⟩, ht, h⟩ := bind_ok_inv h
    obtain ⟨y, hy, h⟩ := bind_ok_inv h
    cases Result.ok.injEq.mp h
    rw [List.map_cons, List.map_cons]
    exact congrArg₂ List.cons (congrArg bytes (copies _ _ hy)) (ih ht)

include copies in
theorem copied_offer {sent kept : types.KexInit B}
    (h : types.KexInit.Insts.CoreCloneClone.clone buf.corecloneCloneInst sent = ok kept) :
    algorithms read kept = algorithms read sent := by
  unfold types.KexInit.Insts.CoreCloneClone.clone at h
  obtain ⟨_, -, h⟩ := bind_ok_inv h
  obtain ⟨names, hn, h⟩ := bind_ok_inv h
  have lists : kept.kex = names := by
    iterate 11 obtain ⟨_, -, h⟩ := bind_ok_inv h
    exact congrArg types.KexInit.kex (Result.ok.injEq.mp h).symm
  unfold algorithms
  rw [lists]
  unfold alloc.vec.CloneVec.clone at hn
  obtain ⟨sl, hs, hn⟩ := bind_ok_inv hn
  cases Result.ok.injEq.mp hn
  unfold Slice.clone at hs
  obtain ⟨ys, hy, hs⟩ := bind_ok_inv hs
  cases Result.ok.injEq.mp hs
  simpa [alloc.vec.Vec.deref, alloc.vec.Vec.val] using names_copied buf read copies hy

end SshEngine
