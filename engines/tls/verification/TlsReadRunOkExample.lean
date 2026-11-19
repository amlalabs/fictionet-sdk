import TlsReadRunOk
import TlsReceiveFramesExample

/-! # `Tls.ReadRunOk` on the early-data server run

`earlyRun` reads the ClientHello unprotected, the early data and
EndOfEarlyData under the client early key, and the client Finished under
the client handshake key (`earlyRun_frameKeys`). Under every labeling its
first seven steps' frames satisfy `Tls.ReadRunOk` with exactly those key
names (RFC 8446 section 5.3), under the run's read crypto. -/

namespace TlsEngine

namespace HandshakeExample

noncomputable section

/-- The key names `earlyRun` reads its four records with. -/
def earlyReadKeys : List Tls.TrafficKey := [.plaintext, .early, .early, .handshake]

theorem earlyRun_readRunOk (r : LabeledRun earlyCodec keyedCrypto earlyConfig)
    (hr : r.toRun = earlyRun) :
    Tls.ReadRunOk (r.readCrypto 7) (fun i => earlyReadKeys.getD i .plaintext) (r.reads 7) := by
  have input : ∀ m, r.inputs m = earlyInputs m := fun m => congrArg (fun x => x.inputs m) hr
  have states : ∀ m, r.states m = earlyStates m := fun m => congrArg (fun x => x.states m) hr
  have reading : r.Reading 7 := fun m _ =>
    ⟨by rw [states]; exact earlyStates_failed _, fun _ h =>
      ⟨by rw [states]; exact earlyStates_failed _,
        by rw [states]; rw [input] at h; exact earlyStates_readClosed h⟩⟩
  have keys := congrArg (List.map Prod.fst) (earlyRun_frameKeys r hr)
  simp only [List.map_map] at keys
  refine r.reads_readRunOk reading (Nat.le_refl 7) fun i x hx => ?_
  have hx' : ((r.reads 7).map fun y => y.ctx.readKey)[i]? = some x.ctx.readKey := by
    rw [List.getElem?_map, hx]; rfl
  unfold LabeledRun.reads at hx'
  rw [List.map_map] at hx'
  rw [show ((fun y : Tls.ReadRec => y.ctx.readKey) ∘ fun f : Tls.ReceiveFrame => f.record) =
    Prod.fst ∘ fun f : Tls.ReceiveFrame => (f.record.ctx.readKey, f.record.ctx.readSeq) from rfl,
    keys] at hx'
  simp only [List.map_cons, List.map_nil] at hx'
  simp only [earlyReadKeys, List.getD_eq_getElem?_getD, hx', Option.getD_some]

#print axioms earlyRun_readRunOk

end

end HandshakeExample

end TlsEngine
