import FictionetEngineDhcp.Groups.Client_release
import DhcpEngine.Effect.Result

/-! # `Client::release`, the one place proofs read it

Form: Run + iff (`ReleaseRun`, `release_effect`).

`release` gives the lease back (RFC 2131 §4.4.6): the lease is taken off
the client; with one, an 'xid' is picked (`Client.select_xid`), the
DHCPRELEASE of its address to its server queued with it
(`Client.emit_selected`), and the client stops, remembering what it
released and how many outputs were queued ahead of the release, with the
notice that the address is no longer used (`Client.notice`).

`release_effect` states a run as `ReleaseRun`. It is the only proof that
unfolds `Client.release`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A run of `Client::release`: one constructor per outcome. -/
inductive ReleaseRun (c : Client B M O Q V W S) (entropy : E) :
    Client B M O Q V W S → Prop
  /-- No lease: nothing to release. -/
  | none (lease : c.lease = none) : ReleaseRun c entropy { c with lease := none }
  /-- A lease released. -/
  | some {l : Lease B} {xid : U32} {ahead : Usize} {c₁ c₂ c₃ : Client B M O Q V W S}
      (lease : c.lease = some l)
      (select : Client.select_xid asRef cl inst EInst { c with lease := none } entropy =
        ok (xid, c₁))
      (emit : Client.emit_selected asRef cl inst c₁
        (Kind.Release l.configuration.address l.server) xid = ok c₂)
      (len : fictionet_core.queue.Ring.impl.len
        inst.coreconvertAsRefSelf_OutputsSliceOptionOutputInst
        inst.coreconvertAsMutSelf_OutputsSliceOptionOutputInst c₂.outputs = ok ahead)
      (notice : Client.notice asRef cl inst
        { c₂ with next_at := none, phase := Phase.Stopped, candidate := none,
                  remembered := none, releasing := some l, release_ahead := ahead }
        (Notice.StopAddress l.configuration.address) = ok c₃) :
      ReleaseRun c entropy c₃

/-- The effect lemma of `Client::release`. -/
theorem release_effect (c : Client B M O Q V W S) (entropy : E)
    (c' : Client B M O Q V W S) :
    Client.release asRef cl inst EInst c entropy = ok c' ↔
      ReleaseRun asRef cl inst EInst c entropy c' := by
  constructor
  · intro h
    unfold Client.release at h
    simp only [core.option.Option.take] at h
    cases hl : c.lease with
    | none =>
      simp only [hl] at h
      rw [← ok_inj h]
      exact .none hl
    | some l =>
      simp only [hl] at h
      obtain ⟨p, hs, h⟩ := bind_eq_ok.mp h
      obtain ⟨xid, c₁⟩ := p
      obtain ⟨c₂, he, h⟩ := bind_eq_ok.mp h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      exact .some hl hs he hi h
  · intro run
    unfold Client.release
    cases run with
    | none hl =>
      simp only [hl]
      rfl
    | some hl hs he hi hn =>
      simp only [hl]
      exact bind_eq_ok.mpr ⟨_, hs, bind_eq_ok.mpr ⟨_, he, bind_eq_ok.mpr ⟨_, hi, hn⟩⟩⟩

end DhcpEffect
