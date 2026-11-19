import SshRefines.Exit
import SshRefines.Start

/-! # Closing a channel

`close_channel_loop_spec`: the loop of `close_channel` pops every pending
request of the channel at `pos`, oldest first, and queues CHANNEL_FAILURE for
each one that wants a reply (`failures`), leaving the channel's request ring
empty in the same slots.

`close_channel_spec`: `close_channel` marks the channel closing, drops its
X11 forwarding, fails its pending requests in order and queues CHANNEL_CLOSE
unless it was already closing: `SshSpec.closeChannel` of the view.

`closeChannel_refines` and `closeAfterExit_refines` (RFC 4254 sections 5.3,
5.4, 6.10): the application closes a channel, or the engine closes one after
reporting its program's exit. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- RFC 4254 section 5.4: the failures owed for pending requests `qs`, one
per request that wants a reply, in order. -/
def failures (peer : Std.U32) : List (engine.PendingRequest B) → List (types.Msg B N)
  | [] => []
  | q :: qs => (if q.want_reply then [.ChannelFailure peer] else []) ++ failures peer qs

theorem failures_length (peer : Std.U32) (qs : List (engine.PendingRequest B)) :
    (failures (N := N) peer qs).length ≤ qs.length := by
  induction qs with
  | nil => simp [failures]
  | cons q qs ih => cases hq : q.want_reply <;> simp [failures, hq] <;> omega

/-- The failures read as the spec's replies. -/
theorem failures_view (m : Model B N M A) (peer : Std.U32) (qs : List (engine.PendingRequest B)) :
    (failures (N := N) peer qs).map (msg m) =
      ((qs.map (pendingRequest m)).map
        (fun r => SshSpec.requestReply (u32 peer) r.wantReply false)).flatten := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    simp only [failures, List.map_append, List.map_cons, List.flatten_cons, ih]
    cases hw : q.want_reply <;> simp [SshSpec.requestReply, pendingRequest, hw, msg]

/-- The loop of `close_channel` fails every pending request of the channel
at `pos` in order and leaves its request ring empty. -/
theorem close_channel_loop_spec (peer : Std.U32) (pos : Std.Usize) :
    ∀ (qs : List (engine.PendingRequest B)) (r : ring.Ring (types.Msg B N)) (xs : List (types.Msg B N))
      (o : ring.Slab (engine.Channel B)) (ch : engine.Channel B),
      Holds r xs → xs.length + qs.length ≤ r.slots.val.length →
      o.slots.val[pos.val]? = some (some ch) → Holds ch.requests_in qs →
      ∃ r' o' ri, connection.Ssh.close_channel_loop r o pos peer true = ok (r', o') ∧
        Holds r' (xs ++ failures peer qs) ∧ r'.slots.val.length = r.slots.val.length ∧
        Written o o' pos.val { ch with requests_in := ri } ∧ Holds ri [] ∧
        ri.slots.val.length = ch.requests_in.slots.val.length := by
  intro qs
  induction qs with
  | nil =>
    intro r xs o ch hr room held hq
    obtain ⟨ri, hpop, hri, hrl⟩ := pop_spec ch.requests_in [] hq
    obtain ⟨back, hget, hback⟩ := get_mut_spec o pos
    have item : slotItem o pos.val = some ch := by simp [slotItem, held]
    rw [item] at hget
    obtain ⟨bs, bo, bl⟩ := hback ch item { ch with requests_in := ri }
    refine ⟨r, back (some { ch with requests_in := ri }), ri, ?_, by simpa [failures] using hr, rfl,
      ⟨bs, bo, bl⟩, hri, hrl⟩
    rw [connection.Ssh.close_channel_loop]
    simp only [List.head?_nil] at hpop
    simp [hget, hpop]
    rw [connection.Ssh.close_channel_loop]
    simp
  | cons q qs ih =>
    intro r xs o ch hr room held hq
    obtain ⟨ri, hpop, hri, hrl⟩ := pop_spec ch.requests_in (q :: qs) hq
    simp only [List.head?_cons, List.tail_cons] at hpop hri
    obtain ⟨back, hget, hback⟩ := get_mut_spec o pos
    have item : slotItem o pos.val = some ch := by simp [slotItem, held]
    rw [item] at hget
    let ch2 : engine.Channel B := { ch with requests_in := ri }
    obtain ⟨bs, bo, bl⟩ := hback ch item ch2
    have inside : pos.val < o.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
    have held2 : (back (some ch2)).slots.val[pos.val]? = some (some ch2) := by
      rw [bs, List.getElem?_set_self inside]
    have compose : ∀ (o' : ring.Slab (engine.Channel B)) (ri' : ring.Ring (engine.PendingRequest B)),
        Written (back (some ch2)) o' pos.val { ch2 with requests_in := ri' } →
        Written o o' pos.val { ch with requests_in := ri' } := by
      intro o' ri' w
      exact ⟨by rw [w.slots, bs, List.set_set], by rw [w.order, bo], by rw [w.len, bl]⟩
    have hfl : (failures (N := N) peer qs).length ≤ qs.length := failures_length peer qs
    cases hw : q.want_reply
    · obtain ⟨r', o', ri', hloop, hr', hrl', w, hri', hril'⟩ :=
        ih r xs (back (some ch2)) ch2 hr (by simp at room; omega) held2 hri
      refine ⟨r', o', ri', ?_, by simpa [failures, hw] using hr', hrl', compose o' ri' w, hri',
        by rw [hril', hrl]⟩
      rw [connection.Ssh.close_channel_loop]
      simp [hget, hpop, hw, ch2] at hloop ⊢
      exact hloop
    · have fits : xs.length < r.slots.val.length := by simp at room; omega
      obtain ⟨r1, hpush, hheld, hlen⟩ := push_spec r xs hr (types.Msg.ChannelFailure peer) fits
      obtain ⟨r', o', ri', hloop, hr', hrl', w, hri', hril'⟩ :=
        ih r1 (xs ++ [types.Msg.ChannelFailure peer]) (back (some ch2)) ch2 hheld
          (by simp at room ⊢; omega) held2 hri
      refine ⟨r', o', ri', ?_, by simpa [failures, hw] using hr', by rw [hrl', hlen],
        compose o' ri' w, hri', by rw [hril', hrl]⟩
      rw [connection.Ssh.close_channel_loop]
      simp [hget, hpop, hw, ch2, connection.request_reply, hpush] at hloop ⊢
      exact hloop

/-- Writing back a channel with the same number, whose rings hold their lists
in storage of the setup sizes, keeps `Wf`. -/
theorem Wf.replaced {s : engine.Ssh B W A N M} (wf : Wf s) {key : Nat}
    {ch ch' : engine.Channel B} (held : s.channels.slots.val[key]? = some (some ch))
    (same : ch'.id = ch.id)
    (rings : RingWf ch'.buffered ∧ RingWf ch'.requests_in ∧ RingWf ch'.requests_out ∧
      ch'.buffered.slots.val.length = s.settings.buffer_limit.val ∧
      ch'.requests_in.slots.val.length = s.settings.request_limit.val)
    {o' : ring.Slab (engine.Channel B)} (w : Written s.channels o' key ch') :
    Wf { s with channels := o' } := by
  obtain ⟨ks, h⟩ := wf.channels
  obtain ⟨k, hk, hk', at_, ex, h'⟩ := written_holds h held w
  have list : slabList o' = (slabList s.channels).set k ch' := slabList_of_holds h'
  refine { wf with
    channels := slabWf_of_holds h'
    channelSlots := by rw [w.slots, List.length_set]; exact wf.channelSlots
    channelKeys := written_keys wf.channelKeys held same w
    disjoint := by rw [list]; exact disjoint_set wf.disjoint hk (by rw [ex]; exact same)
    caps := wf.caps.keep rfl rfl rfl rfl rfl rfl rfl rfl
    channelRings := fun x mem => ?_ }
  rw [list] at mem
  rcases List.mem_or_eq_of_mem_set mem with old | new
  · exact wf.channelRings x old
  · subst new
    exact rings

/-- `ready_batch_room` is `SshSpec.readyBatchRoom`: room for every reply a
close can owe. -/
theorem ready_batch_room_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (c : SshSpec.Config) (s : engine.Ssh B W A N M)
    (wf : Wf s) (ag : Agrees s.settings c)
    (lt : s.settings.request_limit.val < s.settings.ready_limit.val) :
    step.Ssh.ready_batch_room bi wi ai s =
      ok (decide ((ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit)) := by
  have hlen := wf.ready.1
  obtain ⟨d, hd, hdv⟩ := ok_of_spec (Usize.sub_spec (x := s.settings.ready_limit)
    (y := s.settings.request_limit) (by omega))
  have dv : d.val = s.settings.ready_limit.val - s.settings.request_limit.val := hdv.1
  simp only [step.Ssh.ready_batch_room, ring.Ring.impl.len, bind_ok, hd, ag.readyLimit,
    ag.requestLimit]
  congr 1
  simp only [decide_eq_decide, ← hlen]
  exact ⟨fun h => by scalar_tac, fun h => by scalar_tac⟩

/-- RFC 4254 sections 5.3-5.4: `close_channel` at the slot of `ch` is the
spec's `closeChannel` of its view, when the service queue has room for every
reply a close can owe. -/
theorem close_channel_spec (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config)
    (s : engine.Ssh B W A N M) (wf : Wf s) (ag : Agrees s.settings c) {ch : engine.Channel B}
    (pos : Std.Usize) (held : s.channels.slots.val[pos.val]? = some (some ch))
    (room : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit) :
    ∃ s', connection.Ssh.close_channel bi wi ai s pos = ok s' ∧ Wf s' ∧
      s'.settings = s.settings ∧ s'.world = s.world ∧
      view m c s' = SshSpec.closeChannel (view m c s) (channel m ch) := by
  have item : slotItem s.channels pos.val = some ch := by simp [slotItem, held]
  obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels pos
  rw [item] at hget
  let chc : engine.Channel B := { ch with closing := true, x11 := none }
  obtain ⟨bs, bo, bl⟩ := hback ch item chc
  have inside : pos.val < s.channels.slots.val.length := (List.getElem?_eq_some_iff.mp held).1
  have held0 : (back (some chc)).slots.val[pos.val]? = some (some chc) := by
    rw [bs, List.getElem?_set_self inside]
  obtain ⟨ks, hks⟩ := wf.channels
  have mem : ch ∈ slabList s.channels := by
    obtain ⟨k, hk, hk', e, x⟩ := slotItem_some hks item
    rw [slabList_of_holds hks]
    exact x ▸ List.getElem_mem hk
  obtain ⟨rb, rin, rout, lb, lin⟩ := wf.channelRings ch mem
  have qlen : (ringList ch.requests_in).length ≤ c.requestLimit := by
    rw [ag.requestLimit, ← lin]; exact rin.2.1
  have rlen : s.ready.slots.val.length = c.readyLimit := by rw [wf.caps.ready, ag.readyLimit]
  obtain ⟨r, s1, ri, hloop, hr, hrl, w1, hri, hril⟩ :=
    close_channel_loop_spec (N := N) ch.peer pos (ringList ch.requests_in) s.ready (ringList s.ready)
      (back (some chc)) chc wf.ready (by omega) held0 rin
  let chf : engine.Channel B := { chc with requests_in := ri }
  have w : Written s.channels s1 pos.val chf :=
    ⟨by rw [w1.slots, bs, List.set_set], by rw [w1.order, bo], by rw [w1.len, bl]⟩
  have wfc := Wf.replaced (ch' := chf) wf held rfl ⟨rb, ringWf_of_holds hri, rout, lb, by rw [hril]; exact lin⟩ w
  have put := put_channel_view_requests (m := m) (c := c) (ch' := chf) wf held rfl w
  have key : ch.id.val = pos.val := wf.channelKeys _ _ held
  have reqIn : (view m c s).requestsIn (u32 ch.id) =
      (ringList ch.requests_in).map (pendingRequest m) := by
    have := requestsIn_slot (m := m) hks wf.channelKeys ch.id
    rw [key, item] at this
    exact this
  have reqOut : (view m c s).requestsOut (u32 ch.id) =
      (ringList ch.requests_out).map (pendingRequest m) := by
    have := requestsOut_slot (m := m) hks wf.channelKeys ch.id
    rw [key, item] at this
    exact this
  have outEq : (fun id => if id = u32 ch.id then
      (ringList chf.requests_out).map (pendingRequest m) else (view m c s).requestsOut id) =
      (view m c s).requestsOut := by
    funext id
    by_cases e : id = u32 ch.id
    · simp only [e, ↓reduceIte, reqOut]; rfl
    · simp only [e, ↓reduceIte]
  have flen := failures_length (N := N) ch.peer (ringList ch.requests_in)
  have chv : channel m chf = { channel m ch with closing := true, x11 := none } := rfl
  have replies := failures_view m ch.peer (ringList ch.requests_in)
  cases hcl : ch.closing
  · have fits : (ringList s.ready ++ failures ch.peer (ringList ch.requests_in)).length <
        r.slots.val.length := by
      rw [List.length_append, hrl]; omega
    obtain ⟨r1, hpush, hheld, hlen⟩ := push_spec r _ hr (types.Msg.ChannelClose ch.peer) fits
    refine ⟨{ s with ready := r1, channels := s1 },
      by simp [connection.Ssh.close_channel, hget, hloop, hcl, hpush, chc],
      { wfc with ready := ringWf_of_holds hheld,
                 caps := wf.caps.keep rfl rfl rfl rfl (by rw [hlen, hrl]) rfl rfl rfl },
      rfl, rfl, ?_⟩
    have e : view m c { s with ready := r1, channels := s1 } =
        { view m c { s with channels := s1 } with ready := (ringList r1).map (msg m) } := rfl
    have cl : (channel m ch).closing = false := hcl
    rw [e, put, ringList_of_holds hheld, ringList_of_holds hri, outEq, chv]
    unfold SshSpec.closeChannel
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_nil, replies, cl,
      Bool.false_eq_true, ↓reduceIte]
    rw [show (channel m ch).localId = u32 ch.id from rfl, reqIn]
    rfl
  · refine ⟨{ s with ready := r, channels := s1 },
      by simp [connection.Ssh.close_channel, hget, hloop, hcl, chc],
      { wfc with ready := ringWf_of_holds hr,
                 caps := wf.caps.keep rfl rfl rfl rfl hrl rfl rfl rfl },
      rfl, rfl, ?_⟩
    have e : view m c { s with ready := r, channels := s1 } =
        { view m c { s with channels := s1 } with ready := (ringList r).map (msg m) } := rfl
    have cl : (channel m ch).closing = true := hcl
    rw [e, put, ringList_of_holds hr, ringList_of_holds hri, outEq, chv]
    unfold SshSpec.closeChannel
    simp only [List.map_append, List.map_nil, replies, cl, ↓reduceIte, List.append_nil]
    rw [show (channel m ch).localId = u32 ch.id from rfl, reqIn]
    rfl

/-- RFC 4254 sections 5.3-5.4: the application closes a channel that is not
closing yet; its pending requests are failed in order. -/
theorem closeChannel_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (id : Std.U32) :
    StepRefines bi wi ai m c (.CloseChannel id) (.closeChannel (u32 id)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have lt := (settingsValid_of_valid ag valid).2.2.2.2.1
  have chv := channel_view (m := m) (c := c) wf id
  have no : (s.closed = true ∨
      ¬ (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch → ch.closing = true) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.closeChannel (u32 id)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.closeChannel (u32 id) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case closeChannel ch live room known notClosing =>
      simp only [SshSpec.Input.closeChannel.injEq] at hi
      rw [← hi, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyBatchRoom, view, List.length_map] at room
      simp only [channel] at notClosing
      rcases h with h | h | h
      · simp_all
      · exact h room
      · simp_all
  have room_eq := ready_batch_room_spec bi wi ai c s wf ag lt
  have opn := open_channel_spec bi wi ai s id
  by_cases hc : s.closed
  · exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_close_channel, hc]) rfl
      (no (Or.inl hc))
  by_cases room : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit
  case neg =>
    exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_close_channel, hc, room_eq, room]) rfl
      (no (Or.inr (Or.inl room)))
  generalize hs : slotItem s.channels id.val = item at opn no chv
  cases item with
  | none =>
    simp only at opn
    exact refused valid r
      (by simp [step.Ssh.step, step.Ssh.on_close_channel, hc, room_eq, room, opn])
      rfl (no (Or.inr (Or.inr fun _ e => by cases e)))
  | some ch =>
    simp only at opn
    cases hclosing : ch.closing
    case true =>
      simp only [hclosing, ↓reduceIte] at opn
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_close_channel, hc, room_eq, room, opn])
        rfl (no (Or.inr (Or.inr fun ch' e => by cases e; exact hclosing)))
    simp only [hclosing, Bool.false_eq_true, ↓reduceIte] at opn
    have held : s.channels.slots.val[(UScalar.cast .Usize id : Std.Usize).val]? = some (some ch) := by
      rw [cast_usize_val]; unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨s', hclose, wf', settings, world, after⟩ :=
      close_channel_spec bi wi ai m c s wf ag _ held room
    refine taken (s' := s') (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_close_channel, hc, room_eq, room, opn, hclose])
      wf' settings world ?_
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      rw [cast_usize_val] at key
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    have st := SshSpec.Transition.step _ (.closeChannel (channel m ch).localId) _ valid
      (SshSpec.EngineStep.closeChannel (view m c s) (channel m ch) (by simpa [view] using hc)
        (by simpa [SshSpec.readyBatchRoom, view] using room) known hclosing)
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

/-- RFC 4254 section 6.10: after reporting a program's exit, the engine closes
its channel. -/
theorem closeAfterExit_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a) (id : Std.U32) :
    StepRefines bi wi ai m c (.CloseAfterExit id) (.closeAfterExit (u32 id)) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have lt := (settingsValid_of_valid ag valid).2.2.2.2.1
  have chv := channel_view (m := m) (c := c) wf id
  have no : (s.closed = true ∨
      ¬ (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch → ch.closing = true ∨ ch.exit_reported = false) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.closeAfterExit (u32 id)) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.closeAfterExit (u32 id) = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case closeAfterExit ch live room known owed notClosing =>
      simp only [SshSpec.Input.closeAfterExit.injEq] at hi
      rw [← hi, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [view] at live
      simp only [SshSpec.readyBatchRoom, view, List.length_map] at room
      simp only [channel] at notClosing owed
      rcases h with h | h | h
      · simp_all
      · exact h room
      · rcases h ch0 held with h | h <;> simp_all
  have room_eq := ready_batch_room_spec bi wi ai c s wf ag lt
  have opn := open_channel_spec bi wi ai s id
  by_cases hc : s.closed
  · exact not_taken (by simp [step.Ssh.step, step.Ssh.on_close_after_exit, hc]) (no (Or.inl hc))
  by_cases room : (ringList s.ready).length + (c.requestLimit + 1) ≤ c.readyLimit
  case neg =>
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_close_after_exit, hc, room_eq, room])
      (no (Or.inr (Or.inl room)))
  generalize hs : slotItem s.channels id.val = item at opn no chv
  cases item with
  | none =>
    simp only at opn
    exact not_taken (by simp [step.Ssh.step, step.Ssh.on_close_after_exit, hc, room_eq, room, opn])
      (no (Or.inr (Or.inr fun _ e => by cases e)))
  | some ch =>
    simp only at opn
    cases hclosing : ch.closing
    case true =>
      simp only [hclosing, ↓reduceIte] at opn
      exact not_taken
        (by simp [step.Ssh.step, step.Ssh.on_close_after_exit, hc, room_eq, room, opn])
        (no (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inl hclosing)))
    simp only [hclosing, Bool.false_eq_true, ↓reduceIte] at opn
    have get := SlabProofs.get_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at get
    cases hrep : ch.exit_reported
    case false =>
      exact not_taken
        (by simp [step.Ssh.step, step.Ssh.on_close_after_exit, hc, room_eq, room, opn,
          connection.Ssh.exit_reported_at, get, hrep])
        (no (Or.inr (Or.inr fun ch' e => by cases e; exact Or.inr hrep)))
    have held : s.channels.slots.val[(UScalar.cast .Usize id : Std.Usize).val]? = some (some ch) := by
      rw [cast_usize_val]; unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨s', hclose, wf', settings, world, after⟩ :=
      close_channel_spec bi wi ai m c s wf ag _ held room
    refine taken (s' := s') (obs := .None) r
      (by simp [step.Ssh.step, step.Ssh.on_close_after_exit, hc, room_eq, room, opn,
        connection.Ssh.exit_reported_at, get, hrep, hclose])
      wf' settings world ?_
    have chId : (channel m ch).localId = u32 id := by
      have key := wf.channelKeys _ _ held
      rw [cast_usize_val] at key
      apply UInt32.toNat_inj.mp
      simp only [channel, u32_toNat', key]
    have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
      rw [chId, chv]; rfl
    have st := SshSpec.Transition.step _ (.closeAfterExit (channel m ch).localId) _ valid
      (SshSpec.EngineStep.closeAfterExit (view m c s) (channel m ch) (by simpa [view] using hc)
        (by simpa [SshSpec.readyBatchRoom, view] using room) known hrep hclosing)
    rw [after]
    simp only [SshSpec.observe] at st
    exact chId ▸ st

end SshRefines

#print axioms SshRefines.close_channel_spec
#print axioms SshRefines.closeChannel_refines
#print axioms SshRefines.closeAfterExit_refines
