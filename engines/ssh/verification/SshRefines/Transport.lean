import SshRefines.Steps

/-! # Transport helpers: stamping, stopping and disconnecting

One theorem per translated function (`engine.Ssh.emit`, `engine.Ssh.stop`,
`engine.Ssh.disconnect`): for every state whose rings are well formed and
short enough to grow by the entries the function adds, it returns normally
and its result stands for the spec function (`SshSpec.emit`,
`SshSpec.stop`, `SshSpec.disconnect`) applied to the state it started from.
The length bound is the machine-integer bridge: a ring of `Usize.max`
entries cannot be allocated. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem u32_succ (x : Std.U32) : u32 (core.num.U32.wrapping_add x 1#u32) = u32 x + 1 := by
  unfold u32
  rw [core.num.U32.wrapping_add_bv_eq, UInt32.ofBitVec_add]
  rfl

/-- Ring and settings facts a helper keeps. -/
structure Keeps (s s' : engine.Ssh B W A N M) : Prop where
  settings : s'.settings = s.settings
  world : s'.world = s.world

theorem Keeps.refl (s : engine.Ssh B W A N M) : Keeps s s := ⟨rfl, rfl⟩

theorem Keeps.trans {s t u : engine.Ssh B W A N M} (a : Keeps s t) (b : Keeps t u) : Keeps s u :=
  ⟨b.settings.trans a.settings, b.world.trans a.world⟩

theorem material_copy_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi m c s.world) (x : Option M) :
    ∃ y, engine.Ssh.material_copy bi wi ai s x = ok y ∧ y.map m.material = x.map m.material := by
  unfold engine.Ssh.material_copy
  cases x with
  | none => exact ⟨none, rfl, rfl⟩
  | some x =>
    obtain ⟨y, hy, hyv⟩ := laws.cloneMaterial x
    exact ⟨some y, by simp [hy], by simp [hyv]⟩

theorem emit_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (hwf : Wf s) (laws : Laws bi wi m c s.world)
    (fits : (ringList s.output).length < Usize.max) (message : types.Msg B N) :
    ∃ s', engine.Ssh.emit bi wi ai s message = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.emit (view m c s) (msg m message) ∧
      s'.notices = s.notices ∧ s'.identification_sent = s.identification_sent ∧
      (ringList s'.output).length = (ringList s.output).length + 1 := by
  obtain ⟨o, ho, hov⟩ := material_copy_spec bi wi ai m c s laws s.send_material
  obtain ⟨r', hpush, hheld⟩ := push_spec s.output (ringList s.output) hwf.output
    (types.TransportOutput.Packet
      { message, sequence := s.send_sequence, epoch := s.send_epoch, material := o }) fits
  refine ⟨{ s with send_sequence := core.num.U32.wrapping_add s.send_sequence 1#u32, unaccounted := some s.send_epoch, output := r' }, ?_,
    { hwf with output := ringWf_of_holds hheld }, ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_⟩
  · simp [engine.Ssh.emit, ho, lift, hpush]
  · simp [view, SshSpec.emit, ringList_of_holds hheld, output, packet, hov, u32_succ]
  · simp [ringList_of_holds hheld]

theorem stop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (hwf : Wf s)
    (fitsOutput : (ringList s.output).length < Usize.max)
    (fitsNotices : (ringList s.notices).length < Usize.max) (reason : Std.U32) :
    ∃ s', engine.Ssh.stop bi wi ai s reason = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.stop (view m c s) (u32 reason) := by
  obtain ⟨r0, h0, h0w⟩ := clear_spec s.inbox _ hwf.inbox
  obtain ⟨r1, h1, h1w⟩ := clear_spec s.ready _ hwf.ready
  obtain ⟨r2, h2, h2w⟩ := clear_spec s.transport_ready _ hwf.transportReady
  obtain ⟨r3, h3, h3w⟩ := push_spec s.output _ hwf.output types.TransportOutput.Close fitsOutput
  obtain ⟨r4, h4, h4w⟩ := push_spec s.notices _ hwf.notices (types.Notice.Disconnected reason)
    fitsNotices
  refine ⟨{ s with closed := true, output := r3, ready := r1, transport_ready := r2, inbox := r0, notices := r4 }, by simp [engine.Ssh.stop, h0, h1, h2, h3, h4],
    { hwf with
      inbox := ringWf_of_holds h0w, ready := ringWf_of_holds h1w,
      transportReady := ringWf_of_holds h2w, output := ringWf_of_holds h3w,
      notices := ringWf_of_holds h4w }, ⟨rfl, rfl⟩, ?_⟩
  simp [view, SshSpec.stop, ringList_of_holds h0w, ringList_of_holds h1w,
    ringList_of_holds h2w, ringList_of_holds h3w, ringList_of_holds h4w, output, notice]

theorem disconnect_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (hwf : Wf s) (laws : Laws bi wi m c s.world)
    (fitsOutput : (ringList s.output).length + 1 < Usize.max)
    (fitsNotices : (ringList s.notices).length < Usize.max) (reason : Std.U32) :
    ∃ s', engine.Ssh.disconnect bi wi ai s reason = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.disconnect (view m c s) (u32 reason) := by
  unfold engine.Ssh.disconnect SshSpec.disconnect
  by_cases hi : s.identification_sent
  · obtain ⟨e, he, hev⟩ := laws.empty
    obtain ⟨s1, h1, w1, k1, v1, n1, _, o1⟩ := emit_spec bi wi ai m c s hwf laws (by omega)
      (types.Msg.Disconnect reason e e)
    obtain ⟨s2, h2, w2, k2, v2⟩ := stop_spec bi wi ai m c s1 w1 (by omega) (by rw [n1]; exact fitsNotices)
      reason
    refine ⟨s2, by simp only [hi, ↓reduceIte, he, bind_ok, h1, h2], w2, k1.trans k2, ?_⟩
    have sent : (view m c s).identificationSent = true := by simpa [view] using hi
    rw [v2, v1, sent]
    simp [msg, hev]
  · obtain ⟨s2, h2, w2, k2, v2⟩ := stop_spec bi wi ai m c s hwf (by omega) fitsNotices reason
    refine ⟨s2, by simp only [hi, Bool.false_eq_true, ↓reduceIte, bind_ok, h2], w2, k2, ?_⟩
    have sent : (view m c s).identificationSent = false := by simpa [view] using hi
    rw [v2, sent]
    rfl

end SshRefines
