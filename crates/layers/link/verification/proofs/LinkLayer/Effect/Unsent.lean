import LinkLayer.Effect.Advance
import LinkLayer.Inv.State.Memory
import LinkLayer.Lemmas.StationSend

/-! # `Link::unsent`: a frame that was prepared and did not go

An address test that is due is tried again later. Any other frame is dropped: `Link::drop_unsent` prepares it once
more and writes it into a buffer that goes nowhere. -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkLayerState

set_option autoImplicit false

namespace LinkEffect

variable {lm : _root_.Link.Calls.LinkMemory} {s s' : lm.State} {now : U64}

/-- The part of the buffer a frame of `n` octets is written into. -/
private theorem scratch_slice_ok (n : Usize) (hle : n.val ≤ 96) :
    ∃ (s1 : Slice U8) (back : Slice U8 → Std.Array U8 96#usize),
      core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8))
        (Array.repeat 96#usize 0#u8) { «end» := n } = ok (s1, back) ∧
      s1.length = n.val := by
  unfold core.array.Array.index_mut
  have hlen : n.val ≤ (Array.repeat 96#usize 0#u8).to_slice.length := by
    simp [Slice.length, Array.val_to_slice, Array.repeat_val]; exact hle
  obtain ⟨⟨s1, b⟩, hs1, -, hs1_len, -⟩ := LinkStationSend.ok_of_spec (show
      core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
        (Array.repeat 96#usize 0#u8).to_slice { «end» := n } ⦃ p =>
        p.1.val = (Array.repeat 96#usize 0#u8).to_slice.val.slice 0 n.val ∧ p.1.length = n.val ∧
        ∀ s', (p.2 s').val = (Array.repeat 96#usize 0#u8).to_slice.val.setSlice! 0 s'.val ⦄ by
    step as ⟨p, h1, h2, h3⟩; exact ⟨h1, h2, h3⟩)
  exact ⟨s1, fun o => (Array.repeat 96#usize 0#u8).from_slice (b o), by simp [core.ops.index.IndexMutSlice, hs1], hs1_len⟩

/-- What `Link::drop_unsent` does at `now`. -/
inductive DropUnsent (s : lm.State) (now : U64) (s' : lm.State) : Prop
  /-- Nothing is offered, or a frame longer than the buffer. -/
  | kept {offered : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
      (prepared : lm.layer.prepare s now = ok (offered, s')) (long : ∀ header ∈ offered, 96 < header.len.val) :
      DropUnsent s now s'
  | written {header : fictionet_core.layer.Header fictionet_interface_frames.Device} {ready : lm.State} {out out' : Slice U8}
      (prepared : lm.layer.prepare s now = ok (some header, ready)) (size : out.length = header.len.val)
      (emitted : lm.layer.emit ready now out = ok (s', out')) : DropUnsent s now s'

/-- A frame that fits is prepared again and written into the buffer, the same whatever the link. -/
theorem drop_unsent_writes {header : fictionet_core.layer.Header fictionet_interface_frames.Device} (fits : header.len.val ≤ 96) :
    ∃ scratch : Slice U8, scratch.length = header.len.val ∧
      ∀ {s ready : lm.State} {now : U64}, lm.layer.prepare s now = ok (some header, ready) →
        Link.drop_unsent lm.mem s now = (do let (next, _) ← lm.layer.emit ready now scratch; ok next) := by
  obtain ⟨scratch, back, part, size⟩ := scratch_slice_ok header.len fits
  refine ⟨scratch, size, fun {s _ now} prepared => ?_⟩
  have room : header.len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
    change header.len.val ≤ (Slice.len _).val
    simpa [Slice.len, Array.val_to_slice, Array.repeat_val] using fits
  unfold Link.drop_unsent
  rw [show Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now = _ from prepared]
  simp only [Std.bind_ok, Std.uncurry_apply_pair, lift, ite_eq_left room, part]

/-- What is prepared and does not fit the buffer, or nothing, leaves the link as prepared. -/
theorem drop_unsent_keeps {offered : Option (fictionet_core.layer.Header fictionet_interface_frames.Device)}
    (prepared : lm.layer.prepare s now = ok (offered, s')) (long : ∀ header ∈ offered, 96 < header.len.val) :
    Link.drop_unsent lm.mem s now = ok s' := by
  unfold Link.drop_unsent
  rw [show Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare lm.mem s now = _ from prepared]
  cases offered with
  | none => simp only [Std.bind_ok, Std.uncurry_apply_pair]
  | some header =>
    have tight : ¬ header.len ≤ Slice.len (Array.repeat 96#usize 0#u8).to_slice := by
      change ¬ header.len.val ≤ (Slice.len _).val
      simpa [Slice.len, Array.val_to_slice, Array.repeat_val] using long header rfl
    simp only [Std.uncurry_apply_pair, lift, Std.bind_ok, ite_eq_right tight]

theorem drop_unsent_prepares (run : Link.drop_unsent lm.mem s now = ok s') :
    ∃ offered ready, lm.layer.prepare s now = ok (offered, ready) := by
  obtain ⟨⟨_, _⟩, prepared, -⟩ := Library.bind_ok_inv (show (lm.layer.prepare s now >>= _) = _ from run)
  exact ⟨_, _, prepared⟩

theorem drop_unsent_run (run : Link.drop_unsent lm.mem s now = ok s') : DropUnsent s now s' := by
  obtain ⟨offered, ready, prepared⟩ := drop_unsent_prepares run
  by_cases long : ∀ header ∈ offered, 96 < header.len.val
  · obtain rfl := Library.ok_inj ((drop_unsent_keeps prepared long).symm.trans run)
    exact .kept prepared long
  · push Not at long
    obtain ⟨header, rfl, fits⟩ := long
    obtain ⟨scratch, size, is⟩ := drop_unsent_writes (lm := lm) fits
    rw [is prepared] at run
    obtain ⟨⟨_, _⟩, emitted, run⟩ := Library.bind_ok_inv run
    cases Library.ok_inj run
    exact .written prepared size emitted

/-- What `Link::unsent` does at the link's clock. -/
inductive UnsentRun (s : lm.State) (s' : lm.State) : Prop
  | tested {at_ : Usize} (due : s.now ≥ s.due) (ready : discovery.Link.ready_dad lm.mem s s.now = ok at_)
      (inside : at_ < s.nd.own_len) (run : discovery.Link.dad_refused lm.mem s s.now at_ = ok s') : UnsentRun s s'
  | dropped (none_ : s.now ≥ s.due → ∃ at_, discovery.Link.ready_dad lm.mem s s.now = ok at_ ∧ ¬ at_ < s.nd.own_len)
      (run : Link.drop_unsent lm.mem s s.now = ok s') : UnsentRun s s'

theorem unsent_effect {why : fictionet_interface_datagrams.SendRefusal} :
    lm.layer.unsent s now why = ok s' ↔ UnsentRun (advancedLink s now) s' := by
  change Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent lm.mem s now why = ok s' ↔ _
  unfold Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unsent
  rw [advance_eq, Std.bind_ok]
  generalize advancedLink s now = s
  constructor
  · intro run
    split at run
    · next due =>
      obtain ⟨_, ready, run⟩ := Library.bind_ok_inv run
      split at run
      · exact .tested due ready ‹_› run
      · exact .dropped (fun _ => ⟨_, ready, ‹_›⟩) run
    · next early => exact .dropped (absurd · early) run
  · intro run
    cases run with
    | tested due ready inside run => rw [ite_eq_left due, ready, Std.bind_ok, ite_eq_left inside, run]
    | dropped none_ run =>
      split
      · next due =>
        obtain ⟨_, ready, outside⟩ := none_ due
        rw [ready, Std.bind_ok, ite_eq_right outside, run]
      · exact run

end LinkEffect
