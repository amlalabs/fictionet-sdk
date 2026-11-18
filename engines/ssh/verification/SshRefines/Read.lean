import SshRefines.Data
import SshRefines.RingFront

/-! # Reading a channel's buffered data

`read_refines` (RFC 4254 sections 5.2-5.3): the application reads a prefix
of the oldest buffered segment. The whole segment leaves the buffer; a
shorter prefix leaves the rest of the segment at the front with its
extended-data code. Either way the prefix is noticed with that code. The
command is refused without notice room, without the channel, with an empty
buffer, and for a length of zero or past the segment.

`Wf.rewritten`: writing back a channel whose buffer changed but still holds
its list in slots of the same number keeps `Wf`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_ssh

namespace SshRefines

open RingProofs View SlabProofs

variable {B N M A W : Type}

/-- Writing back a channel with the same number and request rings, and a
buffer that holds its list in as many slots, keeps `Wf`. -/
theorem Wf.rewritten {s : engine.Ssh B W A N M} (wf : Wf s) {key : Nat}
    {ch ch' : engine.Channel B} (held : s.channels.slots.val[key]? = some (some ch))
    (same : ch'.id = ch.id) (buffered : RingWf ch'.buffered)
    (slots : ch'.buffered.slots.val.length = ch.buffered.slots.val.length)
    (rin : ch'.requests_in = ch.requests_in) (rout : ch'.requests_out = ch.requests_out)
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
    obtain ⟨_, r1, r2, l1, l2⟩ := wf.channelRings ch (ex ▸ List.getElem_mem hk)
    rw [rin, rout, slots]
    exact ⟨buffered, r1, r2, l1, l2⟩

/-- RFC 4254 sections 5.2-5.3: `read` takes a prefix of the oldest buffered
segment and notices it with the segment's code. -/
theorem read_refines (bi : world.Bytes B) (wi : world.World W B N M)
    (ai : world.Accounts A B) (m : Model B N M A) (c : SshSpec.Config) (valid : c.Valid)
    (s : engine.Ssh B W A N M) (a : SshSpec.State) (r : Rel m c s a)
    (laws : Laws bi wi ai m c s.world) (id : Std.U32) (n : Std.Usize) :
    StepRefines bi wi ai m c (.Read id n) (.read (u32 id) n.val) s a := by
  have hv := r.view
  subst hv
  have wf := r.wf
  have ag := r.agrees
  have chv := channel_view (m := m) (c := c) wf id
  have no : (¬ (ringList s.notices).length < c.noticeLimit ∨
      ∀ ch, slotItem s.channels id.val = some ch → ∀ g tl, ringList ch.buffered = g :: tl →
        ¬ (0 < n.val ∧ n.val ≤ (m.bytes g.bytes).length)) →
      ¬ ∃ t, SshSpec.EngineStep c (view m c s) (.read (u32 id) n.val) t := by
    rintro h ⟨t, st⟩
    generalize hi : SshSpec.Input.read (u32 id) n.val = i at st
    cases st <;> try (exfalso; simp at hi; done)
    case read ch k kind bytes tail room known head length =>
      simp only [SshSpec.Input.read.injEq] at hi
      obtain ⟨hid, hk⟩ := hi
      subst hk
      rw [← hid, chv] at known
      obtain ⟨ch0, held, rfl⟩ := Option.map_eq_some_iff.mp known
      simp only [SshSpec.noticeRoom, view, List.length_map] at room
      simp only [channel] at head
      obtain ⟨g, tl, hg, hgs, htl⟩ := List.map_eq_cons_iff.mp head
      simp only [segment, Prod.mk.injEq] at hgs
      rcases h with h | h
      · exact h room
      · exact h ch0 held g tl hg (by rw [hgs.2]; exact length)
  have room_eq := notice_room_spec bi wi ai c s wf ag
  have find := find_channel_eq bi wi ai s id
  by_cases room : (ringList s.notices).length < c.noticeLimit
  case neg =>
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room]) rfl
      (no (Or.inl room))
  generalize hs : slotItem s.channels id.val = item at find no chv
  cases item with
  | none =>
    simp only at find
    exact refused valid r (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room, find])
      rfl (no (Or.inr fun _ e => by cases e))
  | some ch =>
    simp only at find
    have held : s.channels.slots.val[id.val]? = some (some ch) := by
      unfold slotItem at hs; split at hs <;> simp_all
    obtain ⟨back, hget, hback⟩ := get_mut_spec s.channels (UScalar.cast .Usize id)
    rw [cast_usize_val, hs] at hget
    have backAt := fun y => hback ch (by rw [cast_usize_val]; exact hs) y
    have same : back (some ch) = s.channels := by
      obtain ⟨bslots, border, blen⟩ := backAt ch
      rw [cast_usize_val] at bslots
      exact written_same held ⟨bslots, border, blen⟩
    have rings := wf.channelRings ch (by
      obtain ⟨ks, h⟩ := wf.channels
      obtain ⟨k, hk, hk', e, x⟩ := slotItem_some h hs
      rw [slabList_of_holds h]
      exact x ▸ List.getElem_mem hk)
    have bufWf : Holds ch.buffered (ringList ch.buffered) := rings.1
    have front := front_spec ch.buffered (ringList ch.buffered) bufWf
    generalize hb : ringList ch.buffered = buf at front bufWf
    cases buf with
    | nil =>
      exact refused valid r
        (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room, find, hget, front, same])
        rfl (no (Or.inr fun ch' e g tl h => by cases e; simp [hb] at h))
    | cons g tl =>
      simp only [List.head?_cons] at front
      obtain ⟨sl, hsl, hslv⟩ := laws.asRef g.bytes
      have hlen : (Slice.len sl).val = (m.bytes g.bytes).length := by
        rw [Slice.len_val, ← hslv, List.length_map]
      have hl2 : sl.val.length = (m.bytes g.bytes).length := by rw [← hslv, List.length_map]
      by_cases bad : ¬ (0 < n.val ∧ n.val ≤ (m.bytes g.bytes).length)
      · have noStep := no (Or.inr fun ch' e g' tl' h => by
          cases e; rw [hb] at h; cases h; exact bad)
        by_cases zero : n = 0#usize
        · exact refused valid r
            (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room, find, hget, front, hsl, zero,
              same]) rfl noStep
        · have over : sl.val.length < n.val := by
            have : n.val ≠ 0 := fun e => zero (by scalar_tac)
            omega
          exact refused valid r
            (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room, find, hget, front, hsl, zero,
              over, same]) rfl noStep
      simp only [not_not] at bad
      obtain ⟨pos, within⟩ := bad
      have zero : ¬ n = 0#usize := fun e => by rw [e] at pos; simp at pos
      have over : ¬ sl.val.length < n.val := by
        omega
      have lenZero : ¬ Slice.len sl = 0#usize := fun e => by
        have : (Slice.len sl).val = 0 := by rw [e]; rfl
        omega
      have chId : (channel m ch).localId = u32 id := by
        have key := wf.channelKeys _ _ held
        apply UInt32.toNat_inj.mp
        simp only [channel, u32_toNat', key]
      have known : SshSpec.channel (view m c s) (channel m ch).localId = some (channel m ch) := by
        rw [chId, chv]; rfl
      have headView : (channel m ch).buffered = segment m g :: tl.map (segment m) := by
        simp only [channel, hb, List.map_cons]
      have fits : (ringList s.notices).length < s.notices.slots.val.length := by
        have := wf.caps.notices; rw [← ag.noticeLimit] at this; omega
      have st := SshSpec.Transition.step _ (.read (channel m ch).localId n.val) _ valid
        (SshSpec.EngineStep.read (view m c s) (channel m ch) n.val (g.code.map u32)
          (m.bytes g.bytes) (tl.map (segment m))
          (by simpa [SshSpec.noticeRoom, view] using room) known headView ⟨pos, within⟩)
      simp only [SshSpec.observe, SshSpec.readData, headView] at st
      by_cases whole : n.val = (m.bytes g.bytes).length
      · -- The whole segment leaves the buffer.
        have eq : n = Slice.len sl := by scalar_tac
        obtain ⟨r1, hpop, hheld1, hlen1⟩ := pop_spec ch.buffered (g :: tl) bufWf
        simp only [List.head?_cons, List.tail_cons] at hpop hheld1
        let ch' : engine.Channel B := { ch with buffered := r1 }
        obtain ⟨bslots, border, blen⟩ := backAt ch'
        rw [cast_usize_val] at bslots
        have w : Written s.channels (back (some ch')) id.val ch' := ⟨bslots, border, blen⟩
        obtain ⟨r', hpush, hheld, hlen'⟩ := push_spec s.notices (ringList s.notices) wf.notices
          (types.Notice.Data id g.code g.bytes) fits
        have wfw := Wf.rewritten (ch' := ch') wf held rfl (ringWf_of_holds hheld1) hlen1 rfl rfl w
        refine taken (s' := { s with notices := r', channels := back (some ch') }) (obs := .None) r
          (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room, find, hget, front, hsl,
            lenZero, eq, hpop, hpush, ch'])
          { wfw with notices := ringWf_of_holds hheld,
                     caps := wf.caps.keep rfl rfl hlen' rfl rfl rfl rfl rfl } rfl rfl ?_
        have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
        have after : view m c { s with notices := r', channels := back (some ch') } =
            { SshSpec.putChannel (view m c s)
                { channel m ch with buffered := tl.map (segment m) } with
              notices := (view m c s).notices ++
                [.data (channel m ch).localId (g.code.map u32) ((m.bytes g.bytes).take n.val)] } := by
          have e : view m c { s with notices := r', channels := back (some ch') } =
              { view m c { s with channels := back (some ch') } with
                notices := (ringList r').map (notice m c) } := rfl
          rw [e, put, ringList_of_holds hheld, chId, whole, List.take_length]
          have cw : channel m ch' = { channel m ch with buffered := tl.map (segment m) } := by
            simp only [channel, ch', ringList_of_holds hheld1]
          rw [cw]
          simp only [List.map_append, List.map_cons, List.map_nil]
          rfl
        rw [after]
        simp only [eq_true (show n.val = (segment m g).2.length from whole), ↓reduceIte] at st
        exact chId ▸ st
      · -- A prefix leaves; the rest stays at the front with its code.
        have neq : ¬ n = Slice.len sl := fun e => whole (by rw [e, hlen])
        obtain ⟨first, hfirst, hfirstv⟩ := laws.part g.bytes 0#usize n (by simp)
          (by simpa using within)
        obtain ⟨t, ht, htv⟩ := laws.part g.bytes n (Slice.len sl) (by rw [hlen]; exact within)
          (by rw [hlen])
        obtain ⟨back2, hfm, hback2⟩ := front_mut_spec ch.buffered g tl bufWf
        let g' : engine.Segment B := { g with bytes := t }
        obtain ⟨hheld1, hlen1⟩ := hback2 g'
        let ch' : engine.Channel B := { ch with buffered := back2 (some g') }
        obtain ⟨bslots, border, blen⟩ := backAt ch'
        rw [cast_usize_val] at bslots
        have w : Written s.channels (back (some ch')) id.val ch' := ⟨bslots, border, blen⟩
        obtain ⟨r', hpush, hheld, hlen'⟩ := push_spec s.notices (ringList s.notices) wf.notices
          (types.Notice.Data id g.code first) fits
        have wfw := Wf.rewritten (ch' := ch') wf held rfl (ringWf_of_holds hheld1) hlen1 rfl rfl w
        refine taken (s' := { s with notices := r', channels := back (some ch') }) (obs := .None) r
          (by simp [step.Ssh.step, step.Ssh.on_read, room_eq, room, find, hget, front, hsl, zero,
            over, neq, hfm, hfirst, ht, hpush, ch', g'])
          { wfw with notices := ringWf_of_holds hheld,
                     caps := wf.caps.keep rfl rfl hlen' rfl rfl rfl rfl rfl } rfl rfl ?_
        have put := put_channel_view (m := m) (c := c) (ch' := ch') wf held rfl rfl rfl w
        have rest : m.bytes t = (m.bytes g.bytes).drop n.val := by
          rw [htv, hlen, List.take_of_length_le (by simp)]
        have pre : m.bytes first = (m.bytes g.bytes).take n.val := by
          rw [hfirstv]; simp
        have after : view m c { s with notices := r', channels := back (some ch') } =
            { SshSpec.putChannel (view m c s)
                { channel m ch with buffered :=
                    (g.code.map u32, (m.bytes g.bytes).drop n.val) :: tl.map (segment m) } with
              notices := (view m c s).notices ++
                [.data (channel m ch).localId (g.code.map u32) ((m.bytes g.bytes).take n.val)] } := by
          have e : view m c { s with notices := r', channels := back (some ch') } =
              { view m c { s with channels := back (some ch') } with
                notices := (ringList r').map (notice m c) } := rfl
          rw [e, put, ringList_of_holds hheld, chId]
          have cw : channel m ch' = { channel m ch with buffered :=
              (g.code.map u32, (m.bytes g.bytes).drop n.val) :: tl.map (segment m) } := by
            simp only [channel, ch', ringList_of_holds hheld1, List.map_cons, segment, g', rest]
          rw [cw]
          simp only [List.map_append, List.map_cons, List.map_nil, notice, pre]
          rfl
        rw [after]
        simp only [eq_false (show ¬ n.val = (segment m g).2.length from whole), ↓reduceIte] at st
        exact chId ▸ st

end SshRefines

#print axioms SshRefines.read_refines
