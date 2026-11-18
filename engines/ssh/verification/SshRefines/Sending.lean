import SshRefines.Names

/-! # What may be sent

`fits_spec`, `sendable_spec`: the translated tests are `Codec.sendFits` and
`Codec.messageSendValid` together with it, under the current sending keys.
`ready_room_spec`, `transport_room_spec`: the queue tests are
`SshSpec.readyRoom` and `SshSpec.transportRoom`. `get_spec`: reading the
k-th item of a ring. `success_waiting_spec`: whether a USERAUTH_SUCCESS
waits in the service queue. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View

variable {B N M A W : Type}

theorem fits_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (x : types.Msg B N) :
    step.Ssh.fits bi wi ai s x = ok (c.codec.sendFits (view m c s).sendMaterial (msg m x)) := by
  obtain ⟨n, hn, hnv⟩ := laws.encodedSize x
  obtain ⟨l, hl, hlv, hlt⟩ := laws.payloadLimit s.send_material
  simp only [step.Ssh.fits, hn, hl, bind_ok, SshSpec.Codec.sendFits, view]
  congr 1
  have e : (n ≤ l) ↔ n.val ≤ l.val := UScalar.le_equiv _ _
  rw [hnv, hlv] at e
  rw [hlv] at hlt
  apply decide_eq_decide.mpr
  rw [e]
  omega

theorem sendable_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (laws : Laws bi wi ai m c s.world) (x : types.Msg B N) :
    step.Ssh.sendable bi wi ai s x = ok (c.codec.messageSendValid (msg m x) &&
      c.codec.sendFits (view m c s).sendMaterial (msg m x)) := by
  simp only [step.Ssh.sendable, laws.sendValid, bind_ok]
  cases c.codec.messageSendValid (msg m x)
  · rfl
  · simp [fits_spec bi wi ai m c s laws x]

theorem ready_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (wf : Wf s) (ag : Agrees s.settings c) :
    step.Ssh.ready_room bi wi ai s = ok (decide ((ringList s.ready).length < c.readyLimit)) := by
  have hlen := wf.ready.1
  simp only [step.Ssh.ready_room, ring.Ring.impl.len, bind_ok, ag.readyLimit]
  congr 1
  simp only [decide_eq_decide, ← hlen]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

theorem transport_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (wf : Wf s) (ag : Agrees s.settings c) :
    step.Ssh.transport_room bi wi ai s =
      ok (decide ((ringList s.transport_ready).length < c.transportLimit)) := by
  have hlen := wf.transportReady.1
  simp only [step.Ssh.transport_room, ring.Ring.impl.len, bind_ok, ag.transportLimit]
  congr 1
  simp only [decide_eq_decide, ← hlen]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

theorem get_spec {T : Type} (r : ring.Ring T) (xs : List T) (h : Holds r xs) (k : Usize)
    (hk : k.val < xs.length) : ring.Ring.get r k = ok (some xs[k.val]) := by
  obtain ⟨hlen, hcap, hhead, _, hitems⟩ := h
  have hhead' : r.head.val < r.slots.val.length := by
    rcases hhead with h1 | ⟨h1, _⟩
    · exact h1
    · omega
  have nk : ¬ (k ≥ r.len) := by
    intro c; have := (UScalar.le_equiv _ _).mp c; omega
  have slot := hitems k.val hk
  have bound : r.slots.val.length ≤ Usize.max := r.slots.property
  obtain ⟨room, hroom, hroomv⟩ := ok_of_spec (Usize.sub_spec
    (x := alloc.vec.Vec.len r.slots) (y := r.head) (by show r.head.val ≤ r.slots.val.length; omega))
  have hrv : room.val = r.slots.val.length - r.head.val := hroomv.1
  by_cases hr : k < room
  · have hr' : k.val < room.val := hr
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.add_spec (x := r.head) (y := k) (by omega))
    have ppos : pos r.slots.val.length r.head.val k.val = p.val := by
      unfold pos; rw [ite_eq_left (by omega)]; omega
    rw [ppos] at slot
    simp [ring.Ring.get, nk, hroom, hr', hp, core.slice.Slice.get,
      alloc.vec.Vec.deref, slot]
  · have hr' : ¬ k.val < room.val := hr
    obtain ⟨p, hp, hpv⟩ := ok_of_spec (Usize.sub_spec (x := k) (y := room) (by omega))
    have ppos : pos r.slots.val.length r.head.val k.val = p.val := by
      unfold pos; rw [ite_eq_right (by omega)]; omega
    rw [ppos] at slot
    simp [ring.Ring.get, nk, hroom, hr', hp, core.slice.Slice.get,
      alloc.vec.Vec.deref, slot]

end SshRefines
