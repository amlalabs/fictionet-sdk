import SshRefines.Bounds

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
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (x : Option M) :
    ∃ y, engine.Ssh.material_copy bi wi ai s x = ok y ∧ y.map m.material = x.map m.material := by
  unfold engine.Ssh.material_copy
  cases x with
  | none => exact ⟨none, rfl, rfl⟩
  | some x =>
    exact ⟨some x, by simp [laws.cloneMaterial x], rfl⟩

/-- RFC 4251 section 9.3.3: `keys_spent` is `SshSpec.keysSpent` of the view. -/
theorem keys_spent_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) :
    engine.Ssh.keys_spent bi wi ai s = ok (SshSpec.keysSpent (view m c s)) := by
  have pl : engine.PACKET_LIMIT.val = 4294967296 := by simp only [engine.PACKET_LIMIT]; rfl
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (U64.sub_spec (x := engine.PACKET_LIMIT) (y := 1#u64)
    (by rw [pl]; decide))
  have one : (1#u64).val = 1 := rfl
  rw [one, pl] at hdv
  unfold engine.Ssh.keys_spent SshSpec.keysSpent
  simp only [hd, bind_ok]
  have hd1 : d.val = 4294967295 := by rw [hdv.1]
  have : (s.sent_under_keys ≥ d) ↔ SshSpec.packetLimit ≤ s.sent_under_keys.val + 1 := by
    show d ≤ s.sent_under_keys ↔ _
    rw [UScalar.le_equiv, hd1]
    simp only [SshSpec.packetLimit]
    omega
  exact congrArg ok (decide_eq_decide.mpr this)

/-- While more than the last sequence number is left under the current keys,
the count is below the limit. -/
theorem count_of_fresh {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    (h : SshSpec.keysSpent (view m c s) = false) : s.sent_under_keys.val < SshSpec.packetLimit := by
  have h' : ¬ (SshSpec.packetLimit ≤ s.sent_under_keys.val + 1) := by
    intro le
    have spent : SshSpec.keysSpent (view m c s) = true := by
      unfold SshSpec.keysSpent; exact decide_eq_true le
    rw [h] at spent
    cases spent
  omega

/-- RFC 4251 section 9.3.3: a packet is stamped only while a sequence number
is left under the current keys (`count`), so the count stays below 2^64. -/
theorem emit_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (hwf : Wf s) (laws : Laws bi wi ai m c s.world)
    (fits : (ringList s.output).length < s.output.slots.val.length) (message : types.Msg B N)
    (count : s.sent_under_keys.val < SshSpec.packetLimit) :
    ∃ s', engine.Ssh.emit bi wi ai s message = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.emit (view m c s) (msg m message) ∧
      s'.notices = s.notices ∧ s'.identification_sent = s.identification_sent ∧
      (ringList s'.output).length = (ringList s.output).length + 1 ∧
      s'.output.slots.val.length = s.output.slots.val.length := by
  obtain ⟨o, ho, hov⟩ := material_copy_spec bi wi ai m c s laws s.send_material
  obtain ⟨k, hk, hkv⟩ := ok_of_spec (U64.add_spec (x := s.sent_under_keys) (y := 1#u64)
    (by simp only [SshSpec.packetLimit] at count; scalar_tac))
  have one : (1#u64).val = 1 := rfl
  rw [one] at hkv
  obtain ⟨r', hpush, hheld, hlen⟩ := push_spec s.output (ringList s.output) hwf.output
    (types.TransportOutput.Packet
      { message, sequence := s.send_sequence, epoch := s.send_epoch, material := o }) fits
  let s' : engine.Ssh B W A N M :=
    { s with send_sequence := core.num.U32.wrapping_add s.send_sequence 1#u32,
             sent_under_keys := k, unaccounted := some s.send_epoch, output := r' }
  refine ⟨s', ?_,
    { hwf with output := ringWf_of_holds hheld,
               caps := hwf.caps.keep rfl hlen rfl rfl rfl rfl rfl rfl },
    ⟨rfl, rfl⟩, ?_, rfl, rfl, ?_, hlen⟩
  · simp [s', engine.Ssh.emit, ho, lift, hk, hpush]
  · simp [s', view, SshSpec.emit, ringList_of_holds hheld, output, packet, hov, u32_succ, hkv]
  · simp [s', ringList_of_holds hheld]

theorem stop_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (hwf : Wf s)
    (fitsOutput : (ringList s.output).length < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length) (reason : Std.U32) :
    ∃ s', engine.Ssh.stop bi wi ai s reason = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.stop (view m c s) (u32 reason) := by
  obtain ⟨r0, h0, h0w, l0⟩ := clear_spec s.inbox _ hwf.inbox
  obtain ⟨r1, h1, h1w, l1⟩ := clear_spec s.ready _ hwf.ready
  obtain ⟨r2, h2, h2w, l2⟩ := clear_spec s.transport_ready _ hwf.transportReady
  obtain ⟨r3, h3, h3w, l3⟩ := push_spec s.output _ hwf.output types.TransportOutput.Close fitsOutput
  obtain ⟨r4, h4, h4w, l4⟩ := push_spec s.notices _ hwf.notices (types.Notice.Disconnected reason)
    fitsNotices
  refine ⟨{ s with closed := true, output := r3, ready := r1, transport_ready := r2, inbox := r0, notices := r4 }, by simp [engine.Ssh.stop, h0, h1, h2, h3, h4],
    { hwf with
      inbox := ringWf_of_holds h0w, ready := ringWf_of_holds h1w,
      transportReady := ringWf_of_holds h2w, output := ringWf_of_holds h3w,
      notices := ringWf_of_holds h4w,
      caps := hwf.caps.keep rfl l3 l4 l2 l1 l0 rfl rfl }, ⟨rfl, rfl⟩, ?_⟩
  simp [view, SshSpec.stop, ringList_of_holds h0w, ringList_of_holds h1w,
    ringList_of_holds h2w, ringList_of_holds h3w, ringList_of_holds h4w, output, notice]

/-- A disconnect from a state with room for a farewell and a close, and for
one notice. -/
theorem disconnect_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (hwf : Wf s) (laws : Laws bi wi ai m c s.world)
    (fitsOutput : (ringList s.output).length + 1 < s.output.slots.val.length)
    (fitsNotices : (ringList s.notices).length < s.notices.slots.val.length) (reason : Std.U32) :
    ∃ s', engine.Ssh.disconnect bi wi ai s reason = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.disconnect (view m c s) (u32 reason) := by
  have pl : engine.PACKET_LIMIT.val = SshSpec.packetLimit := by
    simp only [engine.PACKET_LIMIT, SshSpec.packetLimit]; rfl
  have left : (s.sent_under_keys < engine.PACKET_LIMIT) ↔
      (view m c s).sentUnderKeys < SshSpec.packetLimit := by
    rw [UScalar.lt_equiv, pl]; rfl
  unfold engine.Ssh.disconnect SshSpec.disconnect
  by_cases hi : s.identification_sent
  · have sent : (view m c s).identificationSent = true := by simpa [view] using hi
    by_cases hk : s.sent_under_keys < engine.PACKET_LIMIT
    · obtain ⟨e, he, hev⟩ := laws.empty
      obtain ⟨s1, h1, w1, k1, v1, n1, _, o1, l1⟩ := emit_spec bi wi ai m c s hwf laws (by omega)
        (types.Msg.Disconnect reason e e) (by rw [← pl]; exact (UScalar.lt_equiv _ _).mp hk)
      obtain ⟨s2, h2, w2, k2, v2⟩ := stop_spec bi wi ai m c s1 w1 (by omega)
        (by rw [n1]; exact fitsNotices) reason
      refine ⟨s2, by simp only [hi, hk, ↓reduceIte, he, bind_ok, h1, h2], w2, k1.trans k2, ?_⟩
      rw [v2, v1, sent, decide_eq_true (left.mp hk)]
      simp [msg, hev]
    · obtain ⟨s2, h2, w2, k2, v2⟩ := stop_spec bi wi ai m c s hwf (by omega) fitsNotices reason
      refine ⟨s2, by simp only [hi, hk, ↓reduceIte, bind_ok, h2], w2, k2, ?_⟩
      rw [v2, sent, decide_eq_false (fun h => hk (left.mpr h))]
      rfl
  · obtain ⟨s2, h2, w2, k2, v2⟩ := stop_spec bi wi ai m c s hwf (by omega) fitsNotices reason
    refine ⟨s2, by simp only [hi, Bool.false_eq_true, ↓reduceIte, bind_ok, h2], w2, k2, ?_⟩
    have sent : (view m c s).identificationSent = false := by simpa [view] using hi
    rw [v2, sent]
    rfl

/-- A disconnect from a live related state: the reachable bounds give the
room (`Rel.room`). -/
theorem disconnect_live {m : Model B N M A} {c : SshSpec.Config} {s : engine.Ssh B W A N M}
    {a : SshSpec.State} (bi : world.Bytes B) (wi : world.World W B N M) (ai : world.Accounts A B)
    (r : Rel m c s a) (live : s.closed = false) (laws : Laws bi wi ai m c s.world) (reason : Std.U32) :
    ∃ s', engine.Ssh.disconnect bi wi ai s reason = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.disconnect (view m c s) (u32 reason) :=
  have room := r.room live
  disconnect_spec bi wi ai m c s r.wf laws (by have := room.output; omega) room.notices reason

end SshRefines
