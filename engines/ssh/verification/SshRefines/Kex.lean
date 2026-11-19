import SshRefines.Ending

/-! # Starting a key exchange

`fresh_offer_spec`, `begin_exchange_spec`: the translated functions are
`SshSpec.freshOffer` and `SshSpec.beginExchange` on the view.
`rekey_refines`: the `rekey` input as a whole step. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem vec_clone_spec (bi : world.Bytes B) (cl : ∀ b, bi.corecloneCloneInst.clone b = ok b)
    (v : alloc.vec.Vec B) : alloc.vec.CloneVec.clone bi.corecloneCloneInst v = ok v := by
  obtain ⟨s', hs, hsv⟩ := ok_of_spec (Slice.clone_spec (clone := bi.corecloneCloneInst.clone)
    (s := v.slice) (fun x _ => cl x))
  simp [alloc.vec.CloneVec.clone, hs, ← hsv]

theorem kexinit_clone_spec (bi : world.Bytes B) (cl : ∀ b, bi.corecloneCloneInst.clone b = ok b)
    (k : types.KexInit B) :
    types.KexInit.Insts.CoreCloneClone.clone bi.corecloneCloneInst k = ok k := by
  simp [types.KexInit.Insts.CoreCloneClone.clone, cl, vec_clone_spec bi cl, lift,
    core.clone.impls.CloneBool.clone, core.clone.impls.CloneU32.clone]

theorem fresh_offer_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) :
    ∃ k, engine.Ssh.fresh_offer bi wi ai s = ok k ∧
      kex m k = SshSpec.freshOffer c (view m c s) := by
  obtain ⟨o, ho, hov⟩ := laws.offer s.send_epoch
  obtain ⟨t, ht, htv⟩ := laws.cookie s.random_index
  refine ⟨{ o with cookie := t, first_kex_follows := false, reserved := 0#u32 },
    by simp [engine.Ssh.fresh_offer, ho, ht], ?_⟩
  simp only [SshSpec.freshOffer, view]
  rw [← hov]
  simp only [kex, htv]
  rfl

/-- The draw counter stays below 2^64: one draw per key exchange and one per
X11 request sent (RFC 4254 section 6.3.1). The spec counts draws without
bound, so this is a named hypothesis of the steps that draw. -/
def DrawFits (a : SshSpec.State) : Prop := a.randomIndex + 1 < 2 ^ 64

/-- A new exchange, with room for its KEXINIT (`Rel.kexRoom`) and its draw. -/
theorem begin_exchange_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (laws : Laws bi wi ai m c s.world)
    (draw : DrawFits (view m c s))
    (room : (ringList s.transport_ready).length < s.transport_ready.slots.val.length) :
    ∃ s', engine.Ssh.begin_exchange bi wi ai s = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.beginExchange c (view m c s) := by
  obtain ⟨k, hk, hkv⟩ := fresh_offer_spec bi wi ai m c s laws
  obtain ⟨t, ht, htv⟩ := laws.empty
  obtain ⟨i, hi, hiv⟩ := ok_of_spec (U64.add_spec (x := s.random_index) (y := 1#u64)
    (by unfold DrawFits at draw; simp [view] at draw; scalar_tac))
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.transport_ready _ wf.transportReady
    (types.Msg.Kexinit k) room
  let x : engine.Exchange B N M :=
    { own := k, own_sent := false, peer := none, peer_payload := t, negotiated := none,
      skip_next := false, material := none, reply_sent := false, pending_dh := none,
      sent_newkeys := false, received_newkeys := false }
  refine ⟨{ s with random_index := i, transport_ready := r', exchange := some x },
    by simp [engine.Ssh.begin_exchange, hk, kexinit_clone_spec bi laws.cloneBytes, ht, hi, hpush, x],
    { wf with transportReady := ringWf_of_holds hheld,
              caps := wf.caps.keep rfl rfl rfl hlen rfl rfl rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
  have one : (1#u64).val = 1 := rfl
  simp [view, SshSpec.beginExchange, ringList_of_holds hheld, x, exchange, hkv, htv, msg, hiv,
    one]

theorem rekey_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (draw : DrawFits a) :
    StepRefines bi wi ai m c .Rekey .rekey s a := by

  have hv := r.view
  subst hv
  have wf := r.wf
  by_cases hc : s.closed
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_rekey, hc]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]
  by_cases hi : s.identification_sent
  · by_cases hx : s.exchange.isSome
    · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_rekey, hc, hi, hx,
        core.option.Option.is_some]) ?_
      rintro ⟨t, st⟩
      cases st
      simp_all [view]
    have idle0 : (view m c s).exchange = none := by simp [view]; simpa using hx
    obtain ⟨s', hb, wf', k, v⟩ := begin_exchange_spec bi wi ai m c s wf laws draw
      (r.kexRoom idle0)
    refine taken (s' := s') (obs := .None) r (by simp [step.Ssh.step, step.Ssh.on_rekey, hc, hi,
      hx, core.option.Option.is_some, hb]) wf' k.settings k.world ?_
    rw [v]
    have idle : (view m c s).exchange = none := by
      simp [view]; simpa using hx
    simpa [observation, SshSpec.observe] using SshSpec.Transition.step _ .rekey _ valid
      (SshSpec.EngineStep.rekey _ (live_of hc) (by simpa [view] using hi) idle)
  · refine not_taken (by simp [step.Ssh.step, step.Ssh.on_rekey, hc, hi]) ?_
    rintro ⟨t, st⟩
    cases st
    simp_all [view]

end SshRefines
