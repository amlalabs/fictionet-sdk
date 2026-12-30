import SshEngine.Top.Run

/-! # Strict exchange with a shared byte slice

Aeneas represents a shared reference to a byte slice by the slice itself.
Use its models of Clone for shared references, AsRef for references and
slices, and indexing by a half-open range. -/

open Aeneas Aeneas.Std Result fictionet_engine_ssh

set_option autoImplicit false

namespace SshEngine

/-- The buffer operations for a shared `&[u8]`. -/
def sharedBytes : world.Bytes (Slice U8) where
  corecloneCloneInst := { clone := core.clone.impls.CloneShared.clone }
  coreconvertAsRefSelfSliceU8Inst := core.convert.AsRefShared (Slice.Insts.CoreConvertAsRefSlice U8)
  empty := ok (.from [] (Nat.zero_le _))
  part b start stop := core.slice.index.SliceIndexRangeUsizeSlice.index ⟨start, stop⟩ b

/-- The view is total and a clone returns the same slice. -/
theorem shared_bytes (b : Slice U8) :
    sharedBytes.coreconvertAsRefSelfSliceU8Inst.as_ref b = ok b ∧
    sharedBytes.corecloneCloneInst.clone b = ok b :=
  ⟨rfl, rfl⟩

/-- The packet order theorem with both buffer premises discharged. -/
theorem strict_run_slice {W A N M : Type} (w : world.World W (Slice U8) N M)
    (a : world.Accounts A (Slice U8)) :
    ∀ chosen s ins outs, StrictRun.Calls sharedBytes w a chosen s ins outs →
    ∀ peer own, StrictRun.firstOffer ins = some peer →
    (StrictRun.firstOffer outs = some own ∨ chosen = some own) →
    Ssh.strictOf (algorithms id peer) (algorithms id own) = .on →
    StrictRun.initial outs := by
  apply strict_run sharedBytes w a id (fun b => (shared_bytes b).1)
  intro b copy cloned
  rw [(shared_bytes b).2] at cloned
  exact (Result.ok.injEq.mp cloned).symm

end SshEngine
