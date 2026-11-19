import SshRefines.RequestReply
import SshRefines.Close

/-! # The peer's CHANNEL_CLOSE (RFC 4254 sections 5.3, 6.10)

`receive_close_loop_spec`: the loop of `receive_close` turns the ready queue
once, dropping the data, extended data and requests addressed to the peer's
channel and keeping every other message in order (`owed`).

`receive_close_spec`: `receive_close` on the channel in slot `pos` is
`SshSpec.receiveClose` of the view: unsent application data and requests for
the channel are cancelled, the channel is marked closed by the peer with its
X11 grant dropped, and it is then closed (`close_channel_spec`): pending
requests fail in order and CLOSE is echoed once. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- The messages `receive_close` cancels: data, extended data and requests
to the peer's channel `peer`. -/
def owed : types.Msg B N → Std.U32 → Bool
  | .ChannelData r _, p => decide (r = p)
  | .ChannelExtendedData r _ _, p => decide (r = p)
  | .ChannelRequest r _ _, p => decide (r = p)
  | _, _ => false

theorem owed_to_spec (x : types.Msg B N) (peer : Std.U32) :
    connection.owed_to x peer = ok (owed x peer) := by
  cases x <;> rfl

/-- The loop of `receive_close` visits the first `left` messages once:
each one not owed goes to the back, so the queue ends as the rest followed
by the kept messages, in order. -/
theorem receive_close_loop_spec (peer : Std.U32) :
    ∀ (pre post : List (types.Msg B N)) (r : ring.Ring (types.Msg B N)) (left : Std.Usize),
      Holds r (pre ++ post) → left.val = pre.length →
      ∃ r', connection.Ssh.receive_close_loop r peer left = ok r' ∧
        Holds r' (post ++ pre.filter (fun x => !owed x peer)) ∧
        r'.slots.val.length = r.slots.val.length := by
  intro pre
  induction pre with
  | nil =>
    intro post r left hr hl
    have z : left = 0#usize := by simp at hl; scalar_tac
    refine ⟨r, ?_, by simpa using hr, rfl⟩
    rw [connection.Ssh.receive_close_loop]
    simp [z]
  | cons x pre ih =>
    intro post r left hr hl
    simp only [List.length_cons] at hl
    obtain ⟨r1, hpop, hr1, hl1⟩ := pop_spec r (x :: pre ++ post) hr
    simp only [List.cons_append, List.head?_cons, List.tail_cons] at hpop hr1
    have pos : left > 0#usize := by scalar_tac
    obtain ⟨l1, hsub, hl1v⟩ := ok_of_spec (Usize.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
    have l1len : l1.val = pre.length := by
      have : (1#usize : Std.Usize).val = 1 := rfl
      rw [hl1v.1, this]; omega
    have room : (pre ++ post).length < r1.slots.val.length := by
      have := hr.2.1
      simp only [List.length_append, List.length_cons] at this
      rw [hl1]; simp only [List.length_append]; omega
    cases ho : owed x peer
    · obtain ⟨r2, hpush, hr2, hl2⟩ := push_spec r1 _ hr1 x room
      obtain ⟨r', hloop, hr', hl'⟩ := ih (post ++ [x]) r2 l1 (by simpa using hr2) l1len
      refine ⟨r', ?_, by simpa [List.filter_cons, ho] using hr', by rw [hl', hl2, hl1]⟩
      rw [connection.Ssh.receive_close_loop]
      simp [pos, hpop, owed_to_spec, ho, hpush, hsub]
      exact hloop
    · obtain ⟨r', hloop, hr', hl'⟩ := ih post r1 l1 hr1 l1len
      refine ⟨r', ?_, by simpa [List.filter_cons, ho] using hr', by rw [hl', hl1]⟩
      rw [connection.Ssh.receive_close_loop]
      simp [pos, hpop, owed_to_spec, ho, hsub]
      exact hloop

/-- The spec's test of a ready message on the peer's CLOSE (`SshSpec.receiveClose`). -/
def closeKeeps (p : UInt32) : SshSpec.Message → Bool
  | .channelData r .. | .channelExtendedData r .. | .channelRequest r .. => r != p
  | _ => true

theorem closeKeeps_msg (m : Model B N M A) (peer : Std.U32) (x : types.Msg B N) :
    closeKeeps (u32 peer) (msg m x) = !owed x peer := by
  cases x <;> simp [closeKeeps, owed, msg, bne, u32_beq]

/-- The kept messages read as the spec's filter of the ready queue. -/
theorem kept_view (m : Model B N M A) (peer : Std.U32) (xs : List (types.Msg B N)) :
    (xs.filter (fun x => !owed x peer)).map (msg m) =
      (xs.map (msg m)).filter (closeKeeps (u32 peer)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.filter_cons, List.filter_cons, closeKeeps_msg]
    split <;> simp [ih]

/-- RFC 4254 sections 5.3, 6.10: `receive_close` is `SshSpec.receiveClose`
of the view. -/
theorem receive_close_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c)
    {pos : Usize} {ch : engine.Channel B} (held : s.channels.slots.val[pos.val]? = some (some ch))
    (room : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit) :
    ∃ s', connection.Ssh.receive_close bi wi ai s pos = ok s' ∧ Wf s' ∧ Keeps s s' ∧
      view m c s' = SshSpec.receiveClose (view m c s) (channel m ch) := by
  have hs : slotItem s.channels pos.val = some ch := by unfold slotItem; rw [held]
  have inside : pos.val < s.channels.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels pos
  rw [hs] at hget
  have hlen : s.ready.len.val = (ringList s.ready).length := wf.ready.1
  obtain ⟨r, hloop, hr, hrl⟩ := receive_close_loop_spec ch.peer (ringList s.ready) [] s.ready
    s.ready.len (by rw [List.append_nil]; exact wf.ready) hlen
  simp only [List.nil_append] at hr
  let ch1 : engine.Channel B := { ch with received_close := true, x11 := none }
  obtain ⟨bs, bo, bl⟩ := hback ch hs ch1
  have w : Written s.channels (back (some ch1)) pos.val ch1 := ⟨bs, bo, bl⟩
  let s1 : engine.Ssh B W A N M := { s with ready := r, channels := back (some ch1) }
  have wf0 : Wf { s with ready := r } :=
    { wf with ready := ringWf_of_holds hr, caps := wf.caps.keep rfl rfl rfl rfl hrl rfl rfl rfl }
  have wf1 : Wf s1 := Wf.written (s := { s with ready := r }) (ch' := ch1) wf0 held rfl rfl rfl rfl w
  have held1 : s1.channels.slots.val[pos.val]? = some (some ch1) := by
    change (back (some ch1)).slots.val[pos.val]? = _
    rw [bs, List.getElem?_set_self inside]
  have room1 : (ringList r).length + (c.requestLimit + 1) ≤ c.readyLimit := by
    rw [ringList_of_holds hr]
    have := List.length_filter_le (fun x => !owed x ch.peer) (ringList s.ready)
    omega
  obtain ⟨s2, h2, wf2, set2, world2, view2⟩ :=
    close_channel_spec bi wi ai m c s1 wf1 ag pos held1 (by change (ringList r).length + _ ≤ _; exact room1)
  refine ⟨s2, ?_, wf2, ⟨set2, world2⟩, ?_⟩
  · simp [connection.Ssh.receive_close, hget, ring.Ring.impl.len, hloop]
    exact h2
  · have put := put_channel_view (m := m) (c := c) (s := { s with ready := r }) (ch' := ch1) wf0
      held rfl rfl rfl w
    have e : view m c { s with ready := r } =
        { view m c s with ready := (ringList r).map (msg m) } := rfl
    rw [view2]
    change SshSpec.closeChannel (view m c { { s with ready := r } with channels := back (some ch1) })
      (channel m ch1) = _
    rw [put, e, ringList_of_holds hr, kept_view]
    rfl

end SshRefines

#print axioms SshRefines.receive_close_spec
