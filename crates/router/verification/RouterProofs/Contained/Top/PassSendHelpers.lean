import RouterProofs.Contained.Top.Pass
import RouterProofs.Contained.Top.SendFrom
import RouterProofs.Contained.Top.PollSteps
import CoreProofs.Lemmas.Loop.Admissible

/-! # Send-path helpers, link-header contract, and packet-readiness lemmas

Sits strictly below `PassComposed.lean` and provides:
- `FragNoOverflow`: the minimal 13-bit IPv4 fragment-offset non-overflow premise;
- `Whole`, `View.Leaves`, and `PollSlotsBaseReady` preservation lemmas;
- `SendLinkInv` and `linkHeaderContract_of_contained` unconditionally from
  `Link.LinkContainedContract`;
- `PortsLimitEq` preservation across `table.one_waits`, `drop_for`, `make_room`,
  `send_from_loop`, `send_from`, and `send_waiting`;
- `SendAtHandLoopPost` and `send_at_hand_loop_moves` for unqueued `at_hand` sending. -/

open Aeneas Aeneas.Std Result fictionet_router fictionet_router.rules RouterAccept
open RouterProofs.Contained.Packets
open RouterProofs.Effect.Places (PLink placesMem)

set_option autoImplicit false

namespace RouterProofs.Contained.Top

/-! ## Pure arithmetic, `Whole`, and `View.Leaves` readiness helpers -/

private theorem usize_ge_iff_ps (a b : Usize) : (a >= b) ↔ b.val ≤ a.val := by scalar_tac
private theorem usize_max_ge_u32 : 2 ^ 32 - 1 ≤ Usize.max := by
  have h2 : 2 ^ 32 ≤ 2 ^ UScalarTy.Usize.numBits := by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
  have hd : Usize.max = 2 ^ UScalarTy.Usize.numBits - 1 := by simp [Usize.max, Usize.numBits]
  omega
private theorem ok_triple_inj_ps {α β γ : Type _} {a1 a2 : α} {b1 b2 : β} {c1 c2 : γ} (h : (ok (a1, b1, c1) : Result (α × β × γ)) = ok (a2, b2, c2)) : a1 = a2 ∧ b1 = b2 ∧ c1 = c2 :=
  let ⟨ha, hbc⟩ := Library.ok_pair_inj h; ⟨ha, Prod.mk.inj hbc⟩
private theorem looks_nodup_ps {R : Type} {v : View R} {a : Nat × Octets} {lookups' : List Lookup} (hnd : (v.lookups.map Lookup.hop).Nodup) (hl : v.Looks a lookups') : (lookups'.map Lookup.hop).Nodup := by
  cases hl with
  | joins => exact hnd
  | begins hnone _ => rw [List.map_append, List.map_singleton]; refine List.nodup_append.mpr ⟨hnd, List.nodup_singleton _, fun x hx y hy => ?_⟩; obtain rfl := List.mem_singleton.mp hy; obtain ⟨l, hlmem, rfl⟩ := List.mem_map.mp hx; exact hnone l hlmem
private theorem portViewEq_looks_ne_ps {R : Type} {v : View R} {p q : Nat} {a : Octets} {lookups' : List Lookup} (hne : q ≠ p) (hl : v.Looks (q, a) lookups') : Link.PortViewEq p v { v with lookups := lookups' } := by
  cases hl with
  | joins => exact Link.portViewEq_refl p v
  | begins _ _ => exact ⟨rfl, rfl, rfl, rfl, (by dsimp only; rw [List.filter_append, List.filter_singleton, decide_eq_false hne]; exact (List.append_nil _).symm), rfl, rfl, rfl, rfl, rfl, fun _ h => Or.inl h⟩

theorem wrapping_add_one_mod {id : U16} {n : Nat} (hid : id.val = n % 65536) : (core.num.U16.wrapping_add id 1#u16).val = (n + 1) % 65536 := by
  rw [core.num.U16.wrapping_add_val_eq, show UScalar.size .U16 = 65536 by simp only [UScalar.size, UScalarTy.U16_numBits_eq]; decide, hid]; change (n % 65536 + 1) % 65536 = (n + 1) % 65536; omega
theorem pair_lt_65536 (b : Octets) (i : Nat) : pair b i < 65536 := by unfold pair byte; have := Wire.val_lt (b.getD i 0#u8); have := Wire.val_lt (b.getD (i + 1) 0#u8); omega
theorem source_len_of_whole {p : Octets} (hw : Whole p) : (source p).length = if IsV4 p then 4 else 16 := by
  unfold Whole at hw; unfold source part; by_cases hv4 : IsV4 p <;> simp only [hv4, ↓reduceIte, List.length_take, List.length_drop] at hw ⊢ <;> omega
theorem whole_of_packet4 {R : Type} {v : View R} {tos : Nat} {me dest msg out : Octets}
    (hp : v.Packet4 tos me dest msg out) (hme : me.length = 4) (hdest : dest.length = 4) (hlt : out.length < 65536) : Whole out := by
  obtain ⟨sum, _, hsum, _, rfl, rfl⟩ := hp
  have hbe : Wire.beBytes 2 (20 + msg.length) = [Wire.byte ((20 + msg.length) / 256), Wire.byte (20 + msg.length)] := by simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  set p := ([0x45#u8, Wire.byte tos] ++ Wire.beBytes 2 (20 + msg.length) ++ Wire.beBytes 2 (v.numbered + 1) ++ [0#u8, 0#u8, 64#u8, 1#u8] ++ sum ++ me ++ dest) ++ msg
  have hlen : p.length = 20 + msg.length := by simp only [p, List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes, hsum, hme, hdest]
  have hp_eq : p = 0x45#u8 :: Wire.byte tos :: Wire.byte ((20 + msg.length) / 256) :: Wire.byte (20 + msg.length) :: (Wire.beBytes 2 (v.numbered + 1) ++ [0#u8, 0#u8, 64#u8, 1#u8] ++ sum ++ me ++ dest ++ msg) := by simp only [p, hbe, List.append_assoc, List.cons_append, List.nil_append]
  have hb0 : byte p 0 = 0x45 := by rw [hp_eq]; rfl
  have hp2 : pair p 2 = 20 + msg.length := by rw [hp_eq]; change (Wire.byte ((20 + msg.length) / 256)).val * 256 + (Wire.byte (20 + msg.length)).val = 20 + msg.length; rw [Wire.byte_val, Wire.byte_val]; omega
  have hv4 : IsV4 p := by unfold IsV4; rw [hb0]
  unfold Whole headerLength; rw [ite_eq_left hv4, ite_eq_left hv4, hb0, hp2, hlen]; omega
theorem whole_of_header6 {tos hops : Nat} {me dest msg out : Octets}
    (hout : out = header6 tos msg.length hops me dest ++ msg) (hme : me.length = 16) (hdest : dest.length = 16) (htos : tos < 256) (hlt : msg.length < 65536) : Whole out := by
  subst hout; unfold header6
  have hbe0 : Wire.beBytes 2 (0x6000 + tos * 16) = [Wire.byte ((0x6000 + tos * 16) / 256), Wire.byte (0x6000 + tos * 16)] := by simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  have hbe4 : Wire.beBytes 2 msg.length = [Wire.byte (msg.length / 256), Wire.byte msg.length] := by simp only [Wire.beBytes, Nat.pow_one, Nat.pow_zero, Nat.div_one]
  set p := (Wire.beBytes 2 (0x6000 + tos * 16) ++ [0#u8, 0#u8] ++ Wire.beBytes 2 msg.length ++ [58#u8, Wire.byte hops] ++ me ++ dest) ++ msg
  have hlen : p.length = 40 + msg.length := by simp only [p, List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes, hme, hdest]
  have hp_eq : p = Wire.byte ((0x6000 + tos * 16) / 256) :: Wire.byte (0x6000 + tos * 16) :: 0#u8 :: 0#u8 :: Wire.byte (msg.length / 256) :: Wire.byte msg.length :: ([58#u8, Wire.byte hops] ++ me ++ dest ++ msg) := by simp only [p, hbe0, hbe4, List.append_assoc, List.cons_append, List.nil_append]
  have hb0 : byte p 0 / 16 = 6 := by rw [hp_eq]; change (Wire.byte ((0x6000 + tos * 16) / 256)).val / 16 = 6; rw [Wire.byte_val]; omega
  have hp4 : pair p 4 = msg.length := by rw [hp_eq]; change (Wire.byte (msg.length / 256)).val * 256 + (Wire.byte msg.length).val = msg.length; rw [Wire.byte_val, Wire.byte_val]; omega
  have hnv4 : ¬ IsV4 p := by unfold IsV4; omega
  unfold Whole; rw [ite_eq_right hnv4, hb0, hp4, hlen]; omega
theorem whole_of_tellsError {R : Type} {v : View R} {k : Kept} {out : Octets} (hw : Whole k.octets) (h : v.TellsError k out) : Whole out := by
  obtain ⟨_, _, _, _, _, msg, hown, _, hbody⟩ := h; have hsrc := source_len_of_whole hw
  by_cases hv4 : IsV4 k.octets
  · simp only [hv4, ↓reduceIte] at hbody hsrc; exact whole_of_packet4 hbody.2.2.2 (hown.1.trans hsrc) hsrc (by have := hbody.2.2.1; omega)
  · simp only [hv4, ↓reduceIte] at hbody hsrc; have hle := hbody.2.2.1; rw [hbody.2.2.2, List.length_append] at hle; exact whole_of_header6 hbody.2.2.2 (hown.1.trans hsrc) hsrc (by decide) (by omega)
theorem whole_of_tellsRedirect {R : Type} {v : View R} {k : Kept} {hop : rules.Hop} {out : Octets} (hw : Whole k.octets) (h : v.TellsRedirect k hop out) : Whole out := by
  obtain ⟨_, _, _, _, _, msg, hown, _, _, _, _, hbody⟩ := h; have hsrc := source_len_of_whole hw
  by_cases hv4 : IsV4 k.octets
  · simp only [hv4, ↓reduceIte] at hbody hsrc; exact whole_of_packet4 hbody.2.2 (hown.1.trans hsrc) hsrc (by have := hbody.2.1; omega)
  · simp only [hv4, ↓reduceIte] at hbody hsrc; have hle := hbody.2.2.2.1; rw [hbody.2.2.2.2, List.length_append] at hle; exact whole_of_header6 hbody.2.2.2.2 (hown.1.trans hsrc) hsrc (by decide) (by omega)
theorem whole_of_replies {R : Type} {v : View R} {k : Kept} {out : Octets} (hw : Whole k.octets) (h : v.Replies k out) (hlen : out.length = k.octets.length) : Whole out := by
  obtain ⟨me, msg, _, hme, hbody⟩ := h; have hsrc := source_len_of_whole hw; have hw' := hw; unfold Whole at hw'
  by_cases hv4 : IsV4 k.octets
  · simp only [hv4, ↓reduceIte] at hbody hsrc hw'; exact whole_of_packet4 hbody.2.2.2.2 (hme.trans hsrc) hsrc (by rw [hlen, ← hw'.2.2]; exact pair_lt_65536 _ 2)
  · simp only [hv4, ↓reduceIte] at hbody hsrc hw'
    have h6len : (header6 (pair k.octets 0 / 16 % 256) msg.length 64 me (source k.octets)).length = 40 := by unfold header6; simp only [List.length_append, List.length_cons, List.length_nil, Wire.length_beBytes, hme.trans hsrc, hsrc]
    have heq := hlen; rw [hbody.2.2.2, List.length_append, h6len] at heq; have hp4 := pair_lt_65536 k.octets 4; have hw4 := hw'.2.2
    exact whole_of_header6 hbody.2.2.2 (hme.trans hsrc) hsrc (Nat.mod_lt _ (by decide)) (by omega)
theorem at_hand_mut_full {Slots : Type} {MTU : Usize} {slotsIn : Slots → List (memory.Slot MTU)} {slotRoom : room.Room Slots (memory.Slot MTU)} (hSlots : Keeps slotRoom slotsIn)
    (q : queue.Queue Slots) (read : Option Usize) {w f : List Nat} {sil : Nat → Prop} {held : List Kept} (hr : QueueViewRel slotsIn q read w f sil held) :
    ∃ back : memory.Slot MTU → queue.Queue Slots, queue.Queue.at_hand_mut slotRoom q = ok ((slotsIn q.slots)[q.at_hand.val]'hr.valid.at_hand_lt, back) ∧
      ∀ sl', (back sl').at_hand = q.at_hand ∧ ∃ hq' : QueueViewRel slotsIn (back sl') read w f sil held, (slotsIn (back sl').slots)[(back sl').at_hand.val]'hq'.valid.at_hand_lt = sl' := by
  obtain ⟨back, hrun, hback⟩ := queueViewRel_at_hand_mut hSlots q read hr; obtain ⟨back0, hrun0, hback0⟩ := Queue.at_hand_mut_spec hSlots q hr.valid.at_hand_lt
  obtain ⟨_, rfl⟩ := Library.ok_pair_inj (hrun.symm.trans hrun0); refine ⟨back, hrun, fun sl' => ?_⟩; obtain ⟨hslots, hq'⟩ := hback sl'; obtain ⟨_, _, _, _, hah⟩ := hback0 sl'
  exact ⟨hah, hq', by simp only [hslots, hah, List.getElem_set_self (by simpa only [List.length_set] using hr.valid.at_hand_lt)]⟩
theorem slotKept_waits_eq {MTU : Usize} {sl : memory.Slot MTU} {k : Kept} {stop : fictionet_core.addresses.Address} {found hop : rules.Hop}
    (hah : AtHandRel sl k) (hstage : k.stage = .waits (Packets.addrOctets stop) found hop 0 false) (hheld : sl.held = { is_made := k.made, stop, found, hop, sent := 0#usize, is_asked := false }) : slotKept sl k.silent = k := by
  unfold slotKept; rw [hah.origin, hah.time, hah.octets, hheld]; cases k; simp only at hstage; subst hstage; rfl
theorem array_slice_range_to_ok (a : Std.Array U8 1280#usize) (len : Usize) (hlen : len.val ≤ 1280) :
    ∃ s, core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeToUsizeSlice U8)) a { «end» := len } = ok s ∧ s.val = a.val.take len.val ∧ s.length = len.val := by
  have hl : len.val ≤ a.to_slice.length := by simp [a.property]; omega
  simp only [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index, hl, ↓reduceIte, ok.injEq, exists_eq_left']
  exact ⟨by simp [Array.to_slice, List.slice], by simp [Array.to_slice, List.slice, a.property, Nat.min_eq_left hlen]⟩
theorem hop_v4_of_family {k : Kept} {ip : fictionet_core.addresses.Address} (hwhole : Whole k.octets) (hv4 : IsV4 k.octets) (hfam : (octetsOf ip).length = (source k.octets).length) : ∃ addr : Array U8 4#usize, ip = .V4 addr := by
  have hsrc_v4 : (source k.octets).length = 4 := by have h := source_len_of_whole hwhole; rw [ite_eq_left hv4] at h; exact h
  cases ip with
  | V4 a => exact ⟨a, rfl⟩
  | V6 a =>
    have : (octetsOf (.V6 a)).length = 16 := by simp [octetsOf]
    omega
theorem view_leaves_congr {R : Type} {v1 v2 : View R} {k : Kept} {hop : rules.Hop} {out : Octets} (h : v1.Leaves k hop out) (hp : v1.ports = v2.ports) (hn : v1.now = v2.now) : v2.Leaves k hop out := by
  have hw : v1.writer k = v2.writer k := by unfold View.writer View.Mine View.Has View.At View.clock View.ms; simp only [hp, hn]
  unfold View.Leaves at h ⊢; rwa [← hw]

private theorem writeSlot_isOption {o new : Octets} {n : Nat} (ho : IsOption o) (hf : HasSlot o n) (hn : new.length = n) : IsOption (writeSlot o new) ∧ (writeSlot o new).length = o.length := by
  obtain ⟨ho2, hb1, hb0⟩ := ho; obtain ⟨h4, hfit⟩ := hf
  have hlen : (writeSlot o new).length = o.length := by unfold writeSlot part; simp only [List.length_append, List.length_take, List.length_drop, List.length_cons, List.length_nil, hn]; omega
  have htake2 : (writeSlot o new).take 2 = o.take 2 := by unfold writeSlot; simp only [List.append_assoc]; rw [List.take_append_of_le_length (by rw [List.length_take]; omega), List.take_take, Nat.min_self]
  have hb_eq : ∀ i < 2, byte (writeSlot o new) i = byte o i := fun i hi => by have h0 := congrArg (fun l => l[i]?) htake2; rw [List.getElem?_take_of_lt hi, List.getElem?_take_of_lt hi] at h0; simp only [byte, List.getD_eq_getElem?_getD, h0]
  exact ⟨⟨by omega, by rw [hb_eq 1 (by decide), hlen, hb1], by rw [hb_eq 0 (by decide)]; exact hb0⟩, hlen⟩
private theorem wrote_isOption {w : Writer} (hw_me : ∀ me, w.me me → me.length = 4) (hw_clk : w.clock.length = 4) {o o' : Octets} (ho : IsOption o) (h : Wrote (some w) o o') : IsOption o' ∧ o'.length = o.length := by
  cases h with
  | stays => exact ⟨ho, rfl⟩
  | recorded _ hfree hown => exact writeSlot_isOption ho hfree (hw_me _ hown)
  | timed _ _ hfree => exact writeSlot_isOption ho hfree hw_clk
  | registered _ _ hfree hown => exact writeSlot_isOption ho hfree (by simp [List.length_append, hw_me _ hown, hw_clk])
  | named _ hfree _ => exact writeSlot_isOption ho hfree (by unfold slot part; simp only [List.length_append, List.length_take, List.length_drop, hw_clk]; have := hfree.1; have := hfree.2; omega)
  | overflowed _ _ _ =>
    have hlen : (o.set 3 (Wire.byte (byte o 3 + 16))).length = o.length := List.length_set
    have hb_eq : ∀ i < 2, byte (o.set 3 (Wire.byte (byte o 3 + 16))) i = byte o i := fun i hi => by simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_set_ne (by omega : 3 ≠ i)]
    exact ⟨⟨by rw [hlen]; exact ho.1, by rw [hb_eq 1 (by decide), hlen, ho.2.1], by rw [hb_eq 0 (by decide)]; exact ho.2.2⟩, hlen⟩
private theorem follows_isOption {w : Writer} (hw_me : ∀ me, w.me me → me.length = 4) {ow : Option Writer} {dest o last o' : Octets} (h : Follows ow dest o last o') (hopt : ow = some w) (ho : IsOption o) : IsOption o' ∧ o'.length = o.length := by
  induction h with
  | ends _ => exact ⟨ho, rfl⟩
  | step _ hfree hown _ ih => obtain rfl := Option.some.inj hopt; obtain ⟨ho1, hlen1⟩ := writeSlot_isOption ho hfree (hw_me _ hown); obtain ⟨ho2, hlen2⟩ := ih rfl ho1; exact ⟨ho2, hlen2.trans hlen1⟩
private theorem optionsFramedFrom_append_isOption {hdr o' rest' : Octets} {j : Nat} (ho' : IsOption o') (hdrop : hdr.drop j = o' ++ rest') (hrest : hdr.drop (j + o'.length) = rest' → Cuts.OptionsFramedFrom hdr (j + o'.length)) : Cuts.OptionsFramedFrom hdr j := by
  unfold Cuts.OptionsFramedFrom
  have hlen : hdr.length - j = o'.length + rest'.length := by have := congrArg List.length hdrop; simp only [List.length_drop, List.length_append] at this; exact this
  have hj : j < hdr.length := by have := ho'.1; omega
  have hj1 : j + 1 < hdr.length := by have := ho'.1; omega
  have hget : ∀ k < 2, byte hdr (j + k) = byte o' k := fun k hk => by have h0 := congrArg (fun l => l[k]?) hdrop; rw [List.getElem?_drop, List.getElem?_append_left (by have := ho'.1; omega)] at h0; simp only [byte, List.getD_eq_getElem?_getD, h0]
  have hb0 : byte hdr j = byte o' 0 := by simpa only [Nat.add_zero] using hget 0 (by decide)
  have hb1 : byte hdr (j + 1) = o'.length := (hget 1 (by decide)).trans ho'.2.1
  simp only [hj, ↓reduceDIte]; rw [ite_eq_right (show byte hdr j ≠ 0 by rw [hb0]; have := ho'.2.2; omega), ite_eq_right (show byte hdr j ≠ 1 by rw [hb0]; have := ho'.2.2; omega)]
  exact ⟨hj1, by rw [hb1]; exact ho'.1, by rw [hb1]; omega, fun _ => by rw [hb1]; exact hrest (by rw [← List.drop_drop, hdrop, List.drop_left])⟩
private theorem options_framedFrom_of_options {w : Writer} (hw_me : ∀ me, w.me me → me.length = 4) (hw_clk : w.clock.length = 4) {dest before last after : Octets} (hopt : Options (some w) false dest before last after) :
    ∀ (hdr : Octets) (j : Nat), hdr.drop j = after → Cuts.OptionsFramedFrom hdr j := by
  induction hopt with
  | none _ => intro hdr j hdrop; unfold Cuts.OptionsFramedFrom; have hge : ¬ j < hdr.length := fun _ => by have := congrArg List.length hdrop; simp only [List.length_drop, List.length_nil] at this; omega
              simp only [hge, ↓reduceDIte]
  | ended _ _ =>
    intro hdr j hdrop; unfold Cuts.OptionsFramedFrom
    have hj : j < hdr.length := by have := congrArg List.length hdrop; simp only [List.length_drop, List.length_cons] at this; omega
    have hb : byte hdr j = 0 := by have h0 := congrArg (fun l => l[0]?) hdrop; rw [List.getElem?_drop, Nat.add_zero] at h0; simp only [byte, List.getD_eq_getElem?_getD, h0, List.getElem?_cons_zero, Option.getD_some]; rfl
    simp only [hj, ↓reduceDIte, hb, ↓reduceIte]
  | blank _ ih =>
    intro hdr j hdrop; unfold Cuts.OptionsFramedFrom
    have hj : j < hdr.length := by have := congrArg List.length hdrop; simp only [List.length_drop, List.length_cons] at this; omega
    have hb : byte hdr j = 1 := by have h0 := congrArg (fun l => l[0]?) hdrop; rw [List.getElem?_drop, Nat.add_zero] at h0; simp only [byte, List.getD_eq_getElem?_getD, h0, List.getElem?_cons_zero, Option.getD_some]; rfl
    simp only [hj, ↓reduceDIte, hb, Nat.one_ne_zero, ↓reduceIte]; exact ih hdr (j + 1) (by rw [← List.drop_drop, hdrop]; rfl)
  | dropped _ hnc _ _ => exact (Bool.false_ne_true hnc.1).elim
  | wrote ho _ _ hwr _ ih => intro hdr j hdrop; exact optionsFramedFrom_append_isOption (wrote_isOption hw_me hw_clk ho hwr).1 hdrop (ih hdr _)
  | route ho _ hfol _ ih => intro hdr j hdrop; exact optionsFramedFrom_append_isOption (follows_isOption hw_me hfol rfl ho).1 hdrop (ih hdr _)

theorem optionsFramed_of_optionsOk {p : Octets} (hwhole : Whole p) (hv4 : IsV4 p) (hopt_ok : ∀ hdr : Slice U8, hdr.val = p.take (headerLength p) → Effect.Options.OptionsOk hdr) : Cuts.OptionsFramed (p.take (headerLength p)) := by
  have hw4 := hwhole; unfold Whole at hw4; rw [ite_eq_left hv4] at hw4; have hhl60 : headerLength p ≤ 60 := by unfold headerLength; rw [ite_eq_left hv4]; omega
  have hmax := usize_max_ge_u32; let hdr : Slice U8 := Slice.from (p.take (headerLength p)) (by rw [List.length_take]; omega)
  have hval : hdr.val = p.take (headerLength p) := Slice.from_val _ _; exact hval ▸ Cuts.optionsOk_to_framed hdr (hopt_ok hdr hval)

/-- `View.Leaves` preserves `Whole`, IP family, length, IPv4 fragment flags, and `Cuts.OptionsFramed`. -/
theorem leaves_preserves_base_ready {R : Type} {v : View R} {k : Kept} {hop : rules.Hop} {out : Octets}
    (hwhole : Whole k.octets) (hleaves : v.Leaves k hop out) (hopt_ok : IsV4 k.octets → ∀ hdr : Slice U8, hdr.val = k.octets.take (headerLength k.octets) → Effect.Options.OptionsOk hdr) :
    Whole out ∧ (IsV4 out ↔ IsV4 k.octets) ∧ out.length = k.octets.length ∧ (IsV4 k.octets → pair out 6 = pair k.octets 6 ∧ headerLength out = headerLength k.octets) ∧ (IsV4 out → Cuts.OptionsFramed (out.take (headerLength out))) := by
  unfold View.Leaves at hleaves
  by_cases hcond : k.Passes ∧ hop ≠ .Host
  · rw [ite_eq_left hcond] at hleaves; obtain ⟨_, _, hhl⟩ := hleaves
    cases hhl with
    | v6 hnv4 _ _ =>
      have hlen : (k.octets.set 7 (Wire.byte (byte k.octets 7 - 1))).length = k.octets.length := List.length_set
      have hb_ne : ∀ i ≠ 7, byte (k.octets.set 7 (Wire.byte (byte k.octets 7 - 1))) i = byte k.octets i := fun i hi => by simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_set_ne hi.symm]
      have hnv4_out : ¬ IsV4 (k.octets.set 7 (Wire.byte (byte k.octets 7 - 1))) := by unfold IsV4; rw [hb_ne 0 (by decide)]; exact hnv4
      have hwhole_out : Whole (k.octets.set 7 (Wire.byte (byte k.octets 7 - 1))) := by
        have hw6 := hwhole; unfold Whole at hw6 ⊢; rw [ite_eq_right hnv4] at hw6; rw [ite_eq_right hnv4_out]
        exact ⟨by rw [hb_ne 0 (by decide)]; exact hw6.1, by rw [hlen]; exact hw6.2.1, by unfold pair; rw [hb_ne 4 (by decide), hb_ne 5 (by decide), hlen]; exact hw6.2.2⟩
      exact ⟨hwhole_out, ⟨fun h => (hnv4_out h).elim, fun h => (hnv4 h).elim⟩, hlen, fun h => (hnv4 h).elim, fun h => (hnv4_out h).elim⟩
    | @v4 header hv4 _ hlen_hdr hsame _ _ _ hopts =>
      have hw4 := hwhole; unfold Whole at hw4; rw [ite_eq_left hv4] at hw4
      have hlen_out : (header ++ body k.octets).length = k.octets.length := by unfold body; rw [List.length_append, List.length_drop, hlen_hdr]; omega
      have hb_hdr : ∀ i < 16, byte (header ++ body k.octets) i = byte header i := fun i hi => by simp only [byte, List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : i < header.length)]
      have hb0 : byte (header ++ body k.octets) 0 = byte k.octets 0 := (hb_hdr 0 (by decide)).trans (hsame 0 (by decide) (by decide) (by decide) (by decide))
      have hv4_out : IsV4 (header ++ body k.octets) := by unfold IsV4; rw [hb0]; exact hv4
      have hhl_out : headerLength (header ++ body k.octets) = headerLength k.octets := by unfold headerLength; rw [ite_eq_left hv4_out, ite_eq_left hv4, hb0]
      have hp2 : pair (header ++ body k.octets) 2 = pair k.octets 2 := by unfold pair; rw [hb_hdr 2 (by decide), hb_hdr 3 (by decide), hsame 2 (by decide) (by decide) (by decide) (by decide), hsame 3 (by decide) (by decide) (by decide) (by decide)]
      have hp6 : pair (header ++ body k.octets) 6 = pair k.octets 6 := by unfold pair; rw [hb_hdr 6 (by decide), hb_hdr 7 (by decide), hsame 6 (by decide) (by decide) (by decide) (by decide), hsame 7 (by decide) (by decide) (by decide) (by decide)]
      have hwhole_out : Whole (header ++ body k.octets) := by unfold Whole; rw [ite_eq_left hv4_out, hhl_out, hp2, hlen_out]; exact hw4
      have htake_hdr : (header ++ body k.octets).take (headerLength (header ++ body k.octets)) = header := by rw [hhl_out, ← hlen_hdr, List.take_left]
      have hhl60 : header.length ≤ 60 := by rw [hlen_hdr]; unfold headerLength; rw [ite_eq_left hv4]; omega
      exact ⟨hwhole_out, ⟨fun _ => hv4, fun _ => hv4_out⟩, hlen_out, fun _ => ⟨hp6, hhl_out⟩, fun _ => by rw [htake_hdr]; exact ⟨by omega, hhl60, options_framedFrom_of_options (w := v.writer k) (fun _ hm => hm.1) (by simp only [View.writer, View.clock, Wire.length_beBytes]) hopts header 20 rfl⟩⟩
  · rw [ite_eq_right hcond] at hleaves; subst hleaves; exact ⟨hwhole, Iff.rfl, rfl, fun _ => ⟨rfl, rfl⟩, fun hv4 => optionsFramed_of_optionsOk hwhole hv4 (hopt_ok hv4)⟩

theorem pollSlotsBaseReady_of_subset {R : Type} {v v' : View R} (h : PollSlotsBaseReady v) (hp : v.ports = v'.ports) (hr : v.routes = v'.routes) (hn : v.now = v'.now) (hsub : ∀ k ∈ v'.held, k ∈ v.held) : PollSlotsBaseReady v' :=
  fun k hk s f hop g a hst => keptWaitBaseReady_congr hp hr (fun _ _ => by rw [hn]) (h k (hsub k hk) s f hop g a hst)
theorem pollSlotsBaseReady_of_extra {R : Type} {v v' : View R} (h : PollSlotsBaseReady v) (hp : v.ports = v'.ports) (hr : v.routes = v'.routes) (hn : v.now = v'.now) (hmem : ∀ k ∈ v'.held, k ∈ v.held ∨ ∀ s f hop g a, k.stage ≠ .waits s f hop g a) : PollSlotsBaseReady v' :=
  fun k hk s f hop g a hst => (hmem k hk).elim (fun hm => keptWaitBaseReady_congr hp hr (fun _ _ => by rw [hn]) (h k hm s f hop g a hst)) (fun hne => (hne s f hop g a hst).elim)
theorem keptWaitBaseReady_of_leaves {R : Type} {v v' : View R} {k : Kept} {held : memory.Held} {out : Octets}
    (hwhole : Whole k.octets) (hleaves : v.Leaves k held.hop out) (hopt_ok : IsV4 k.octets → ∀ hdr : Slice U8, hdr.val = k.octets.take (headerLength k.octets) → Effect.Options.OptionsOk hdr)
    (hway : v'.Way k.source k.made (Packets.addrOctets held.stop) held.found) (hp : v.ports = v'.ports)
    (hport : ∀ port ip, held.hop = .Port port ip → (∃ mtu, v.GoesBy k port.val mtu ∧ (k.octets.length ≤ mtu ∨ (IsV4 k.octets ∧ pair k.octets 6 / 0x4000 % 2 = 0 ∧ Packets.CutsHaveOffsets k.octets mtu))) ∧ (octetsOf ip).length = (source k.octets).length) :
    KeptWaitBaseReady v' { k with octets := out, stage := .waits (Packets.addrOctets held.stop) held.found held.hop 0 false } (Packets.addrOctets held.stop) held.found held.hop 0 := by
  obtain ⟨hwo, hiv4, hlen, hp6, hfr⟩ := leaves_preserves_base_ready hwhole hleaves hopt_ok
  refine ⟨hwo, hway, hfr, fun port ip hhop => ?_, ?_, (fun h0 => by cases h0), fun port ip set dm hhop hat hdm => ?_, fun port ip hhop => ?_⟩
  · have hsrc := source_len_of_whole hwhole; have hfam := (hport port ip hhop).2; rw [hiv4]
    by_cases h4 : IsV4 k.octets <;> simp only [h4, ↓reduceIte] at hsrc
    · exact ⟨(fun _ => by omega), fun _ => h4⟩
    · exact ⟨fun h => (h4 h).elim, (fun _ => by omega)⟩
  · dsimp only; have hw := hwo; unfold Whole at hw; by_cases h4 : IsV4 out <;> simp only [h4, ↓reduceIte] at hw ⊢ <;> omega
  · obtain ⟨mtu, hgb, hcut⟩ := (hport port ip hhop).1; obtain ⟨_, _, _, _, set0, dm0, _, _, hat0, hdm0, hdmv0⟩ := hgb
    have hset : set0 = set := Option.some.inj (Option.some.inj (hat0.symm.trans (by unfold View.At at hat; rw [hp]; exact hat)))
    subst hset; obtain rfl := Library.ok_inj (hdm0.symm.trans hdm); dsimp only
    refine ⟨fun h4 => ⟨fun hlt => ?_, Or.inl rfl⟩, fun hn4 => ⟨rfl, ?_⟩⟩
    · have h4k : IsV4 k.octets := hiv4.mp h4
      exact hcut.elim (fun hle => by omega) (fun ⟨_, hdf, hcho⟩ =>
        ⟨by rw [(hp6 h4k).1]; exact hdf, fun h68 => by
          have := hcho (by rw [← hdmv0]; exact h68)
          dsimp only at this ⊢; rw [(hp6 h4k).1, (hp6 h4k).2, hlen, hdmv0]; exact this⟩)
    · exact hcut.elim (fun hle => by omega) (fun ⟨h4k, _⟩ => (hn4 (hiv4.mpr h4k)).elim)
  · obtain ⟨_, hgb, _⟩ := (hport port ip hhop).1; obtain ⟨_, _, _, _, set0, _, _, _, hat0, _, _⟩ := hgb
    exact ⟨set0, by unfold View.At at hat0 ⊢; rw [← hp]; exact hat0⟩

/-! ## `LinkHeaderContract`, `PortsLimitEq`, and `send_at_hand_loop_moves` -/

section SendHelpers

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  {portRoom : room.Room Ports (interface.Port (Recorded D))}
  {routeRoom : room.Room Routes RouteBy} {slotRoom : room.Room Slots (memory.Slot MTU)}
  {rule : rules.Rule R} {driver : fictionet_stack.device.Device D}
  {portsIn : Ports → List (interface.Port (Recorded D))}
  {routesIn : Routes → List RouteBy} {slotsIn : Slots → List (memory.Slot MTU)}
  {LinkInv : RouterLinkInv}

/-- Port-list link invariant bundled for `SendFrom.lean`, specialized to `port`. -/
def SendLinkInv (LinkInv : RouterLinkInv) (opts : RouterLinkOpts) (port : Usize)
    (ps : List (interface.Port (Recorded D))) (v : View R) : Prop :=
  Link.PortsLinkRel LinkInv (fun u => u.link) ps v ∧ (v.lookups.map Lookup.hop).Nodup ∧
  CorePortsRel PollOwnRel ps v.ports ∧
  ∀ u, (ps[port.val]?).bind (·.used) = some u → opts.sendGuard port.val v.ms u.link

private theorem portsLinkRel_of_portWriteAt {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract placesMem LinkInv opts)
    {ps ps' : List (interface.Port (Recorded D))} {v v' : View R} {port : Usize}
    {used used' : interface.Used (Recorded D)} {l' : PLink}
    (hlinks : Link.PortsLinkRel LinkInv (fun u => u.link) ps v) (hpw : PortWriteAt ps ps' port used used' l')
    (hports_eq : v'.ports = v.ports) (hat_port : ∀ set, v'.At port.val set → LinkInv port.val set v' l')
    (hother : ∀ j, j ≠ port.val → Link.PortViewEq j v v') : Link.PortsLinkRel LinkInv (fun u => u.link) ps' v' := by
  intro j u' set hu' hat'; by_cases hj : j = port.val
  · subst hj; rw [hpw.2.2.1, Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'; dsimp only; rw [hpw.2.2.2.1]; exact hat_port set hat'
  · rw [hpw.2.1 j hj] at hu'; exact hc.frame (hlinks j u' set hu' (by unfold View.At at hat' ⊢; rw [← hports_eq]; exact hat')) (hother j hj)
private theorem corePortsRel_of_portWriteAt {ps ps' : List (interface.Port (Recorded D))} {vports : List (Option PortSet)}
    {port : Usize} {used used' : interface.Used (Recorded D)} {l' : PLink}
    (hcore : CorePortsRel PollOwnRel ps vports) (hu : (ps[port.val]?).bind (·.used) = some used)
    (hpw : PortWriteAt ps ps' port used used' l') : CorePortsRel PollOwnRel ps' vports :=
  corePortsRel_of_sameOwn hcore (portsRel_of_write (fun _ => ⟨rfl, rfl⟩) (port_getElem?_of_bind_some hu) hpw.1 hpw.2.1 hpw.2.2.1 ⟨hpw.2.2.2.2.1, hpw.2.2.2.2.2⟩)
private theorem used_at_port_set {ps : List (interface.Port (Recorded D))} {v : View R} {port : Usize}
    {used : interface.Used (Recorded D)} (hcore : CorePortsRel PollOwnRel ps v.ports)
    (hu : (ps[port.val]?).bind (fun pt => pt.used) = some used) : ∃ set, v.At port.val set :=
  let ⟨set, hat, _⟩ := Ways.portsAddrsRel_at_of_used (corePortsRel_to_portsAddrsRel hcore) hu; ⟨set, hat⟩
private theorem view_at_uniq {v : View R} {p : Nat} {s1 s2 : PortSet} (h1 : v.At p s1) (h2 : v.At p s2) : s1 = s2 :=
  Option.some.inj (Option.some.inj (h1.symm.trans h2))

/-- Construct `SendFromFrames.LinkHeaderContract` unconditionally from `Link.LinkContainedContract`. -/
theorem linkHeaderContract_of_contained {opts : RouterLinkOpts}
    (hc : Link.LinkContainedContract placesMem LinkInv opts) (port : Usize) :
    LinkHeaderContract (D := D) (R := R) (SendLinkInv LinkInv opts port) port where
  nodup := fun h => h.2.1
  of_meta_and_held := fun {ps ps' v held'} ⟨hlinks, hnd, hcore, hsg⟩ hleq hsub => by
    refine ⟨?_, hnd, corePortsRel_of_sameOwn hcore (portsRel_mono (fun _ _ h => h.2) hleq), fun u' hu' => ?_⟩
    · intro j u' set hu' hat'; have hm := hleq.2 j
      cases h1 : ps[j]? with
      | none => cases h2 : ps'[j]? with | none => rw [h2] at hu'; cases hu' | some _ => simp only [h1, h2] at hm; cases hm
      | some pt1 =>
        cases h2 : ps'[j]? with
        | none => simp only [h1, h2] at hm; cases hm
        | some pt2 =>
          simp only [h1, h2] at hm; rw [h2, Option.bind_some] at hu'
          cases hu1 : pt1.used with
          | none => simp only [hu1, hu'] at hm; cases hm
          | some u1 => simp only [hu1, hu'] at hm; dsimp only; rw [hm.1]; exact hc.frame (hlinks j u1 set (by rw [h1, Option.bind_some, hu1]) hat') (Link.portViewEq_with_held_sublist j v hsub)
    · have hm := hleq.2 port.val
      cases h1 : ps[port.val]? with
      | none => cases h2 : ps'[port.val]? with | none => rw [h2] at hu'; cases hu' | some _ => simp only [h1, h2] at hm; cases hm
      | some pt1 =>
        cases h2 : ps'[port.val]? with
        | none => simp only [h1, h2] at hm; cases hm
        | some pt2 =>
          simp only [h1, h2] at hm; rw [h2, Option.bind_some] at hu'
          cases hu1 : pt1.used with
          | none => simp only [hu1, hu'] at hm; cases hm
          | some u1 => simp only [hu1, hu'] at hm; rw [hm.1]; exact hsg u1 (by rw [h1, Option.bind_some, hu1])
  mtu := fun {ps v used next_hop mtu} ⟨hlinks, _, hcore, _⟩ hu hmtu => by
    obtain ⟨set, hat⟩ := used_at_port_set hcore hu; obtain ⟨m, hm, dm, hdm, hdmv, h68⟩ := hc.mtu_for next_hop (hlinks port.val used set hu hat)
    unfold interface.Used.mtu at hmtu; rw [Link.mtu_for_inst_eq _ placesMem] at hmtu; obtain rfl := Library.ok_inj (hmtu.symm.trans hm); exact ⟨set, dm, hat, hdm, hdmv, h68⟩
  hopBacked_adv_hdr := fun {ps v used ms next_hop bytes s l l1} ⟨hlinks, _, hcore, _⟩ hms hu hadv hhdr hop hb => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    have h0 := hlinks port.val used set0 hu hat0
    obtain ⟨l', hadv', hinv_l, _⟩ := hc.advance ms h0 hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', hinv_l1, _, _⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr')
    exact hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb)
  now_len_bound := fun {ps v used ms next_hop bytes l l1 link} ⟨hlinks, _, hcore, _⟩ hms hu hadv hhdr hfit => by
    obtain ⟨set, hat⟩ := used_at_port_set hcore hu
    obtain ⟨l', hadv', hinv_l, _⟩ := hc.advance ms (hlinks port.val used set hu hat) hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', _, _, hspec⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr')
    have hlen_le : link.len.val ≤ 14 := by rw [hspec.1]; split <;> omega
    omega
  now_deferred := fun {ps ps' v used used' ms next_hop bytes l l1 l2 link} ⟨hlinks, hnd, hcore, hsg⟩ hms hu hadv hhdr hdef hpw => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    have h0 := hlinks port.val used set0 hu hat0
    obtain ⟨l', hadv', hinv_l, hsg_l⟩ := hc.advance ms h0 hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', hinv_l1, hsg_l1, _⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr')
    obtain ⟨l2', hdef', hinv_l2, hsg_l2⟩ := hc.deferred ms hinv_l1 hms; obtain rfl := Library.ok_inj (hdef.symm.trans hdef')
    refine ⟨⟨portsLinkRel_of_portWriteAt hc hlinks hpw rfl (fun set hat => by rw [view_at_uniq hat hat0]; exact hinv_l2) (fun j _ => Link.portViewEq_refl j v), hnd, corePortsRel_of_portWriteAt hcore hu hpw, fun u' hu' => ?_⟩,
      fun hop hb => hc.hopBacked_deferred hinv_l1 hinv_l2 hdef hop (hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb))⟩
    rw [hpw.2.2.1, Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'; rw [hpw.2.2.2.1]
    exact hsg_l2 (hsg_l1 (hsg_l (hsg used hu)))
  now_wrap := fun {ps ps' v used used' ms next_hop bytes l l1 l2 link out out1 end_ len before others k stop found gone asked left}
      ⟨hlinks, hnd, hcore, hsg⟩ hms hu hadv hhdr hend hlen hle_out hwrap hpw hv_held hk_st => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    have h0 := hlinks port.val used set0 hu hat0
    obtain ⟨l', hadv', hinv_l, hsg_l⟩ := hc.advance ms h0 hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', hinv_l1, hsg_l1, hspec⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr'); obtain ⟨_, _, hwrap_fn⟩ := hspec
    obtain ⟨l2', out1', hwrap', hout1_len, hinv_l2, hsg_l2, hframes⟩ := hwrap_fn ms out (hsg_l1 (hsg_l (hsg used hu))) hms (by rw [← hend, ← hlen]; exact hle_out)
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hwrap.symm.trans hwrap')
    have hwrap_held : ∀ q a, (∃ x ∈ before ++ (left.toList.map fun g => { k with stage := .waits stop found (.Port port next_hop) g asked }) ++ others, x.Asked (q, a)) →
        ∃ x ∈ v.held, x.Asked (q, a) := by
      intro q a ⟨x, hx, hxa⟩
      simp only [List.mem_append, List.mem_map] at hx
      rcases hx with (hm | ⟨g, _, rfl⟩) | hm
      · exact ⟨x, by rw [hv_held]; exact List.mem_append_left _ hm, hxa⟩
      · rcases hxa with ⟨s', f', h', g', hst, hnb⟩; cases hst
        exact ⟨k, by rw [hv_held]; simp, ⟨stop, found, .Port port next_hop, gone, hk_st, hnb⟩⟩
      · exact ⟨x, by rw [hv_held]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), hxa⟩
    refine ⟨hout1_len, fun payload hplen hfam => ?_, ⟨?_, (List.filter_sublist.map Lookup.hop).nodup hnd, corePortsRel_of_portWriteAt hcore hu hpw, fun u' hu' => ?_⟩,
      fun hop hb => hc.hopBacked_wrap hinv_l1 hinv_l2 hwrap hop (hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb))⟩
    · have hf := hframes payload hplen hfam; unfold Link.assembleFrame at hf
      have htake_len : (out1.val.take link.len.val).length = link.len.val := by rw [List.length_take, Nat.min_eq_left (by show link.len.val ≤ out1.length; omega)]
      have hpad : link.least.val - ((out1.val.take link.len.val).length + payload.length) = len.val - end_.val := by rw [htake_len, hplen]; omega
      rwa [hpad] at hf
    · exact portsLinkRel_of_portWriteAt hc hlinks hpw rfl (fun set hat => by rw [view_at_uniq hat hat0]; exact hc.frame hinv_l2 (Link.portViewEq_with_held port.val _ _ fun a h => Or.inl (hwrap_held port.val a h)))
        (fun j hj => Link.portViewEq_trans (Link.portViewEq_went_ne v (octetsOf next_hop) (Ne.symm hj)) (Link.portViewEq_with_held j _ _ fun a h => Or.inl (hwrap_held j a h)))
    · rw [hpw.2.2.1, Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'; rw [hpw.2.2.2.1]; exact hsg_l2
  wrap_v4_no_later := fun {ps v used ms a bytes bytes' l l1 l2 l3 l4 link out out1} ⟨hlinks, _, hcore, _⟩ hms hu hadv hhdr hwrap hadv1 hhdr2 => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    obtain ⟨l', hadv', hinv_l, _⟩ := hc.advance ms (hlinks port.val used set0 hu hat0) hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    exact hc.wrap_v4_no_later hinv_l hadv hhdr hwrap hadv1 hhdr2
  later_no_want := fun {ps ps' v used used' ms next_hop bytes l l1} ⟨hlinks, hnd, hcore, hsg⟩ hms hu hadv hhdr hpw => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    have h0 := hlinks port.val used set0 hu hat0
    obtain ⟨l', hadv', hinv_l, hsg_l⟩ := hc.advance ms h0 hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', hinv_l1, hsg_l1, _⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr')
    exact ⟨⟨portsLinkRel_of_portWriteAt hc hlinks hpw rfl (fun set hat => by rw [view_at_uniq hat hat0]; exact hinv_l1) (fun j _ => Link.portViewEq_refl j v), hnd, corePortsRel_of_portWriteAt hcore hu hpw,
      fun u' hu' => by rw [hpw.2.2.1, Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'; rw [hpw.2.2.2.1]; exact hsg_l1 (hsg_l (hsg used hu))⟩,
      fun hop hb => hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb)⟩
  later_want := fun {ps ps' v used used' ms b1 next_hop bytes l l1 l2 before others k stop found gone}
      ⟨hlinks, hnd, hcore, hsg⟩ hms hu hadv hhdr hpre hwant hres hpw hv_held _ => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    have h0 := hlinks port.val used set0 hu hat0
    obtain ⟨l', hadv', hinv_l, hsg_l⟩ := hc.advance ms h0 hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', hinv_l1, hsg_l1, hlater⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr')
    have hcore' := corePortsRel_of_portWriteAt hcore hu hpw
    have hsg1 : opts.sendGuard port.val v.ms l1 := hsg_l1 (hsg_l (hsg used hu))
    obtain ⟨l2', hwant', hsg2, b1', hres', htrue, hfalse⟩ := hc.want ms { next_hop, bytes, tos := 0#u8 } hinv_l1 hsg1 hms hlater hpre
    obtain rfl := Library.ok_inj (hwant.symm.trans hwant'); obtain rfl := Library.ok_inj (hres.symm.trans hres')
    have hsg_ps' : ∀ u', (ps'[port.val]?).bind (·.used) = some u' → opts.sendGuard port.val v.ms u'.link := fun u' hu' => by
      rw [hpw.2.2.1, Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'; rw [hpw.2.2.2.1]; exact hsg2
    refine ⟨fun hb1 => ?_, fun hbf => ?_⟩
    · obtain ⟨lookupsMid, lookups', hsh, hlooks, hinv_l2⟩ := htrue hb1
      let dummyRule : rules.Rule R :=
        { received := fun r p => ok (.Err .Drop, r, p), routed := fun r p h => ok (.Err .Drop, r, p, h) }
      obtain ⟨_, hpve_sh, hnd_mid⟩ := moves_of_unawaitedLookupShrink dummyRule hnd hsh
      have hlk_ex : ∃ lk ∈ lookups', lk.hop = (port.val, octetsOf next_hop) := by
        cases hlooks with
        | joins h1 h2 _ => exact ⟨_, h1, h2⟩
        | begins _ _ => exact ⟨_, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl⟩
      have hheld_p : ∀ a, (∃ x ∈ before ++ [{ k with stage := .waits stop found (.Port port next_hop) gone true }] ++ others, x.Asked (port.val, a)) →
          (∃ x ∈ v.held, x.Asked (port.val, a)) ∨ (∃ lk ∈ lookups', lk.hop = (port.val, a)) := by
        intro a ⟨x, hx, hxa⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hm | rfl) | hm
        · exact Or.inl ⟨x, by rw [hv_held]; exact List.mem_append_left _ hm, hxa⟩
        · rcases hxa with ⟨_, _, _, _, hst, hnb⟩; cases hst
          simp only [neighbor, List.mem_singleton] at hnb
          rw [hnb]; exact Or.inr hlk_ex
        · exact Or.inl ⟨x, by rw [hv_held]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), hxa⟩
      have hheld_ne : ∀ j, j ≠ port.val → ∀ a,
          (∃ x ∈ before ++ [{ k with stage := .waits stop found (.Port port next_hop) gone true }] ++ others, x.Asked (j, a)) →
          (∃ x ∈ v.held, x.Asked (j, a)) ∨ (∃ lk ∈ lookups', lk.hop = (j, a)) := by
        intro j hj a ⟨x, hx, hxa⟩
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hm | rfl) | hm
        · exact Or.inl ⟨x, by rw [hv_held]; exact List.mem_append_left _ hm, hxa⟩
        · rcases hxa with ⟨_, _, _, _, hst, hnb⟩; cases hst
          simp only [neighbor, List.mem_singleton] at hnb
          exact absurd (congrArg Prod.fst hnb) hj
        · exact Or.inl ⟨x, by rw [hv_held]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hm), hxa⟩
      exact ⟨lookupsMid, lookups', hsh, hlooks,
        ⟨portsLinkRel_of_portWriteAt hc hlinks hpw rfl (fun set hat => by rw [view_at_uniq hat hat0]; exact hc.frame hinv_l2 (Link.portViewEq_with_held port.val _ _ hheld_p))
          (fun j hj => Link.portViewEq_trans (Link.portViewEq_trans (hpve_sh j hj) (portViewEq_looks_ne_ps (Ne.symm hj) hlooks)) (Link.portViewEq_with_held j _ _ (hheld_ne j hj))),
         looks_nodup_ps hnd_mid hlooks, hcore', hsg_ps'⟩,
        fun hop hb => hc.hopBacked_want hinv_l1 hinv_l2 hms hwant hop (hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb))⟩
    · have hinv_l2 := hfalse hbf
      exact ⟨⟨portsLinkRel_of_portWriteAt hc hlinks hpw rfl (fun set hat => by rw [view_at_uniq hat hat0]; exact hinv_l2) (fun j _ => Link.portViewEq_refl j v), hnd, hcore', hsg_ps'⟩,
        fun hop hb => hc.hopBacked_want hinv_l1 hinv_l2 hms hwant hop (hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb))⟩
  never := fun {ps ps' v used used' ms err next_hop bytes l l1} ⟨hlinks, hnd, hcore, hsg⟩ hms hu hadv hhdr hpw => by
    obtain ⟨set0, hat0⟩ := used_at_port_set hcore hu
    have h0 := hlinks port.val used set0 hu hat0
    obtain ⟨l', hadv', hinv_l, hsg_l⟩ := hc.advance ms h0 hms; obtain rfl := Library.ok_inj (hadv.symm.trans hadv')
    obtain ⟨_, l1', hhdr', hinv_l1, hsg_l1, _⟩ := hc.header { next_hop, bytes, tos := 0#u8 } hinv_l; obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hhdr.symm.trans hhdr')
    exact ⟨⟨portsLinkRel_of_portWriteAt hc hlinks hpw rfl (fun set hat => by rw [view_at_uniq hat hat0]; exact hinv_l1) (fun j _ => Link.portViewEq_refl j v), hnd, corePortsRel_of_portWriteAt hcore hu hpw,
      fun u' hu' => by rw [hpw.2.2.1, Option.bind_some] at hu'; obtain rfl := Option.some.inj hu'; rw [hpw.2.2.2.1]; exact hsg_l1 (hsg_l (hsg used hu))⟩,
      fun hop hb => hc.hopBacked_header hinv_l hinv_l1 hhdr hop (hc.hopBacked_advance h0 hinv_l hadv hop hb)⟩

theorem turn_false_eq_later {s : router.Router Ports Routes Slots R} {port : Usize} {t : router.Turn}
    (h : router.Router.turn portRoom routeRoom slotRoom rule (recording driver) s port false = ok t) : t = .Later := by
  unfold router.Router.turn at h; obtain ⟨o, _, h1⟩ := Library.bind_ok_inv h
  cases o with | none => exact (Library.ok_inj h1).symm | some _ => simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at h1; exact (Library.ok_inj h1).symm

theorem turn_ne_later_owed_up_zero (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} {port : Usize} {at_once : Bool} {t : router.Turn}
    (h : router.Router.turn portRoom routeRoom slotRoom rule (recording driver) s port at_once = ok t)
    (hne : t ≠ .Later) :
    ∀ u, ((portsIn s.table.ports)[port.val]?).bind (·.used) = some u → u.link.owed_up_len = 0#usize := by
  intro u hu
  unfold router.Router.turn at h
  obtain ⟨ps, _, hps_val, hport_eq⟩ := Table.port_spec hPorts routeRoom s.table port
  rw [hport_eq, Effect.Interface.at_ok, hps_val, bind_ok, hu] at h; dsimp only at h
  by_cases hcond : ((at_once && ¬ u.is_blocked) && decide (u.link.owed_up_len = 0#usize)) = true
  · exact of_decide_eq_true (Bool.and_eq_true _ _ |>.mp hcond).2
  · rw [ite_eq_right hcond] at h; exact absurd (Library.ok_inj h).symm hne

private theorem portsLimitEq_of_portMut (hPorts : Keeps portRoom portsIn) (routeRoom : room.Room Routes RouteBy) (t : table.Table Ports Routes) (port : Usize) :
    ∃ (all_back : Slice (interface.Port (Recorded D)) → Ports) (o : Option (interface.Used (Recorded D)))
      (at_back : Option (interface.Used (Recorded D)) → Slice (interface.Port (Recorded D))),
      table.Table.port_mut portRoom routeRoom t port = ok (o, fun o' => { t with ports := all_back (at_back o') }) ∧
      (∀ o', (∀ u u', o = some u → o' = some u' → u'.limit = u.limit) → PortsLimitEq (portsIn t.ports) (portsIn (all_back (at_back o')))) := by
  obtain ⟨_, all_back, o, at_back, _, _, _, ho, hpm, hback⟩ := Table.port_mut_frame hPorts routeRoom t port (fun ps => interface_at_mut_frame ps port)
  exact ⟨all_back, o, at_back, hpm, fun o' hlim => let ⟨_, _, hne, heq⟩ := hback o'; portsLimitEq_of_write ho hne heq hlim⟩

theorem table_one_waits_portsLimitEq (hPorts : Keeps portRoom portsIn) (t : table.Table Ports Routes) (from_ : rules.Origin)
    {t' : table.Table Ports Routes} (hrun : table.Table.one_waits portRoom routeRoom t from_ = ok t') : PortsLimitEq (portsIn t.ports) (portsIn t'.ports) := by
  unfold table.Table.one_waits at hrun; obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; simp only [lift, bind_ok] at h1; unfold table.Table.set_waiting at h1
  cases from_ with
  | Host => obtain rfl := Library.ok_inj h1; exact portsLimitEq_refl _
  | Port port =>
    obtain ⟨_, o, _, hpm, hlim⟩ := portsLimitEq_of_portMut hPorts routeRoom t port; simp only [hpm, bind_ok, uncurry_apply_pair] at h1
    cases o with | none => obtain rfl := Library.ok_inj h1; exact hlim none (fun _ _ h => by cases h) | some _ => obtain rfl := Library.ok_inj h1; exact hlim (some _) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; rfl)
theorem drop_for_portsLimitEq (hPorts : Keeps portRoom portsIn) {s after : router.Router Ports Routes Slots R} {place : queue.Place} {end_ : table.End}
    {next' : Option queue.Place} (hrun : router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver) s place end_ = ok (next', after)) : PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.drop_for at hrun; obtain ⟨sl, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨t1, ht1, hdp⟩ := Library.bind_ok_inv h1
  have hlim1 : PortsLimitEq (portsIn s.table.ports) (portsIn t1.ports) := by
    cases hmade : sl.held.is_made with | true => rw [hmade, ite_eq_left rfl] at ht1; obtain rfl := Library.ok_inj ht1; exact portsLimitEq_refl _ | false => rw [hmade, ite_eq_right (by decide)] at ht1; exact table_count_portsLimitEq hPorts routeRoom s.table sl.origin end_ ht1
  unfold router.Router.drop_packet at hdp; obtain ⟨_, _, hd1⟩ := Library.bind_ok_inv hdp; obtain ⟨t2, hgoes, hd2⟩ := Library.bind_ok_inv hd1
  obtain ⟨⟨_, _⟩, _, hd3⟩ := Library.bind_ok_inv hd2; simp only [uncurry_apply_pair] at hd3; obtain ⟨_, _, hd4⟩ := Library.bind_ok_inv hd3
  obtain ⟨_, heq⟩ := Library.ok_pair_inj hd4; rw [← heq]; exact portsLimitEq_trans hlim1 (table_one_goes_portsLimitEq hPorts routeRoom t1 _ hgoes)
private theorem make_room_loop_portsLimitEq (hPorts : Keeps portRoom portsIn) (n : Usize) :
    ∀ (k : Nat) (next : Option queue.Place) (t : table.Table Ports Routes) (q : queue.Queue Slots) (r : R) (b : Bool) (o : Option Usize) (busiest : rules.Origin) (steps : Usize)
      {o' : Option Usize} {t' : table.Table Ports Routes} {q' : queue.Queue Slots} {r' : R} {b' : Bool} {o2 : Option Usize},
    queue.Queue.len slotRoom q = ok n → n.val - steps.val = k → router.Router.make_room_loop portRoom routeRoom slotRoom rule (recording driver) next t q r b o busiest steps = ok (o', t', q', r', b', o2) → PortsLimitEq (portsIn t.ports) (portsIn t'.ports) := by
  intro k; induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro next t q r b o busiest steps o' t' q' r' b' o2 hn hk hrun; rw [router.Router.make_room_loop.eq_def] at hrun
    cases next with
    | none => have h6 := Library.ok_inj hrun; simp only [Prod.mk.injEq] at h6; rw [h6.2.1]; exact portsLimitEq_refl _
    | some _ =>
      dsimp only at hrun; rw [hn, bind_ok] at hrun
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt] at hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv hrun; obtain ⟨b1, _, h3⟩ := Library.bind_ok_inv h2
        cases b1 with
        | true => simp only [↓reduceIte] at h3; obtain ⟨⟨_, _⟩, hdf, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4; obtain ⟨⟨_, _⟩, _, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5; have h6 := Library.ok_inj h5; simp only [Prod.mk.injEq] at h6; rw [← h6.2.1]; exact drop_for_portsLimitEq hPorts hdf
        | false => simp only [Bool.false_eq_true, ↓reduceIte] at h3; obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨steps1, hst1, h5⟩ := Library.bind_ok_inv h4; obtain ⟨s1', hs1', _⟩ := Loop.loopIndex_next steps n hlt; obtain rfl := Library.ok_inj (hst1.symm.trans hs1'); exact ih (n.val - steps1.val) (by scalar_tac) next1 t q r b o busiest steps1 hn rfl h5
      · rw [ite_eq_right hlt] at hrun; have h6 := Library.ok_inj hrun; simp only [Prod.mk.injEq] at h6; rw [h6.2.1]; exact portsLimitEq_refl _
theorem make_room_portsLimitEq (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn) {s after : router.Router Ports Routes Slots R} {from_ : rules.Origin} {o : Option Usize}
    (hrun : router.Router.make_room portRoom routeRoom slotRoom rule (recording driver) s from_ = ok (o, after)) : PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  unfold router.Router.make_room at hrun; obtain ⟨⟨o0, q0⟩, _, h1⟩ := Library.bind_ok_inv hrun; simp only [uncurry_apply_pair] at h1
  cases o0 with
  | some _ => obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact portsLimitEq_refl _
  | none => dsimp only at h1; obtain ⟨bus, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨nxt, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨⟨_, _, _, _, _, _⟩, hloop, h4⟩ := Library.bind_ok_inv h3; simp only [uncurry_apply_pair] at h4; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h4; obtain ⟨n, hn, _⟩ := Queue.len_spec hSlots q0; exact make_room_loop_portsLimitEq hPorts n _ nxt s.table q0 s.rule s.is_lent s.read_by_net bus 0#usize hn rfl hloop
theorem send_from_loop_portsLimitEq (hPorts : Keeps portRoom portsIn) (at_ : Usize) (b allowFresh : Bool) (now : Instant) (ms : U64) (port : Usize) (next_hop : fictionet_core.addresses.Address) :
    ∀ (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize) (out : router.Sent × table.Table Ports Routes × queue.Queue Slots),
      router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver) t q at_ b allowFresh now ms port next_hop sent = ok out → PortsLimitEq (portsIn t.ports) (portsIn out.2.1.ports) := by
  apply router.Router.send_from_loop.fixpoint_induct (motive := fun f => ∀ t q sent out, f t q sent = ok out → PortsLimitEq (portsIn t.ports) (portsIn out.2.1.ports))
  · exact Loop.answers_admissible3 _
  · intro _ ih t q sent out hrun
    obtain ⟨_, _, h1⟩ := Library.bind_ok_inv hrun; obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨all_back, o, at_back, hpm, hlim⟩ := portsLimitEq_of_portMut hPorts routeRoom t port; rw [hpm, bind_ok] at h2; simp only [uncurry_apply_pair] at h2
    cases o with
    | none => obtain rfl := Library.ok_inj h2; exact hlim none (fun _ _ h => by cases h)
    | some used =>
      have hstep : ∀ u' : interface.Used (Recorded D), u'.limit = used.limit → PortsLimitEq (portsIn t.ports) (portsIn (all_back (at_back (some u')))) := fun u' hu => hlim (some u') (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; exact hu)
      dsimp only at h2; obtain ⟨_, _, h3⟩ := Library.bind_ok_inv h2; obtain ⟨piece, _, h4⟩ := Library.bind_ok_inv h3; obtain ⟨_, _, h5⟩ := Library.bind_ok_inv h4; simp only [lift, bind_ok] at h5
      obtain ⟨_, _, h6⟩ := Library.bind_ok_inv h5; obtain ⟨⟨s1, _⟩, _, h7⟩ := Library.bind_ok_inv h6; simp only [uncurry_apply_pair] at h7
      cases s1 with
      | Now _ =>
        dsimp only at h7; obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8; obtain ⟨⟨o1, _⟩, _, h10⟩ := Library.bind_ok_inv h9; simp only [uncurry_apply_pair] at h10
        cases o1 with
        | none => dsimp only at h10; obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11; exact hstep _ rfl
        | some _ =>
          dsimp only at h10; split at h10
          · obtain ⟨⟨l2, _⟩, _, h11⟩ := Library.bind_ok_inv h10; simp only [uncurry_apply_pair] at h11; obtain ⟨⟨_, _⟩, _, h12⟩ := Library.bind_ok_inv h11; simp only [uncurry_apply_pair] at h12
            obtain ⟨_, _, h13⟩ := Library.bind_ok_inv h12; obtain ⟨⟨_, _⟩, _, h14⟩ := Library.bind_ok_inv h13; simp only [uncurry_apply_pair] at h14
            obtain ⟨_, _, h15⟩ := Library.bind_ok_inv h14; obtain ⟨t2, _, h16⟩ := Library.bind_ok_inv h15
            cases hm : piece.more with
            | true => simp only [hm, ↓reduceIte] at h16; obtain ⟨_, _, h17⟩ := Library.bind_ok_inv h16; obtain ⟨_, _, h18⟩ := Library.bind_ok_inv h17; exact portsLimitEq_trans (hstep { used with device := t2, link := l2 } rfl) (ih _ _ _ out h18)
            | false => simp only [hm, Bool.false_eq_true, ↓reduceIte] at h16; obtain rfl := Library.ok_inj h16; exact hstep { used with device := t2, link := l2 } rfl
          · obtain ⟨_, _, h11⟩ := Library.bind_ok_inv h10; obtain rfl := Library.ok_inj h11; exact hstep _ rfl
      | Later =>
        dsimp only at h7
        have hwant_tail : ∀ {l0 : PLink} {i2 : U32},
            (do
              let l2 ← linkWant l0 ms { next_hop, bytes := i2, tos := 0#u8 }
              let b1 ← linkResolving l2 next_hop
              if b1 = true then do let q1 ← queue.Queue.is_asked slotRoom q at_; ok (.Waits, { t with ports := all_back (at_back (some { used with link := l2 })) }, q1)
              else ok (.Ended .Full, { t with ports := all_back (at_back (some { used with link := l2 })) }, q)) = ok out →
            PortsLimitEq (portsIn t.ports) (portsIn out.2.1.ports) := by
          intro l0 i2 htail; obtain ⟨l2, _, h8⟩ := Library.bind_ok_inv htail; obtain ⟨b1, _, h9⟩ := Library.bind_ok_inv h8
          cases b1 with
          | true => simp only [↓reduceIte] at h9; obtain ⟨_, _, h10⟩ := Library.bind_ok_inv h9; obtain rfl := Library.ok_inj h10; exact hstep _ rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h9; obtain rfl := Library.ok_inj h9; exact hstep _ rfl
        cases b with
        | true =>
          simp only [↓reduceIte] at h7; obtain ⟨b1, _, h8⟩ := Library.bind_ok_inv h7
          cases b1 with
          | true => simp only [↓reduceIte] at h8; obtain ⟨_, _, h9⟩ := Library.bind_ok_inv h8; obtain rfl := Library.ok_inj h9; exact hstep _ rfl
          | false => simp only [Bool.false_eq_true, ↓reduceIte] at h8; obtain rfl := Library.ok_inj h8; exact hstep _ rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7
          cases allowFresh with
          | true => simp only [↓reduceIte] at h7; exact hwant_tail h7
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h7
            by_cases hsent0 : sent = 0#usize
            · rw [ite_eq_left hsent0] at h7; obtain ⟨b0, _, h8⟩ := Library.bind_ok_inv h7
              cases b0 with
              | true => simp only [↓reduceIte] at h8; exact hwant_tail h8
              | false => simp only [Bool.false_eq_true, ↓reduceIte] at h8; obtain rfl := Library.ok_inj h8; exact hstep _ rfl
            · rw [ite_eq_right hsent0] at h7; exact hwant_tail h7
      | Never _ =>
        dsimp only at h7
        cases b with
        | true => simp only [↓reduceIte] at h7; obtain rfl := Library.ok_inj h7; exact hstep _ rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h7
          obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7; obtain ⟨i4, _, h9⟩ := Library.bind_ok_inv h8
          by_cases hlt : ms < core.num.U64.saturating_add i4 1000#u64
          · rw [ite_eq_left hlt] at h9; obtain ⟨b1, _, h10⟩ := Library.bind_ok_inv h9
            cases b1 with
            | true => simp only [↓reduceIte] at h10; obtain rfl := Library.ok_inj h10; exact hstep _ rfl
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h10; obtain rfl := Library.ok_inj h10; exact hstep _ rfl
          · rw [ite_eq_right hlt] at h9; obtain rfl := Library.ok_inj h9; exact hstep _ rfl
theorem send_from_portsLimitEq (hPorts : Keeps portRoom portsIn) {s s1 : router.Router Ports Routes Slots R} {at_ : Usize} {held : memory.Held} {allowFresh : Bool} {res : router.Sent}
    (hrun : router.Router.send_from portRoom routeRoom slotRoom rule (recording driver) s at_ held allowFresh = ok (res, s1)) : PortsLimitEq (portsIn s.table.ports) (portsIn s1.table.ports) := by
  unfold router.Router.send_from at hrun; obtain ⟨ms, _, h1⟩ := Library.bind_ok_inv hrun
  cases hhop : held.hop with | Host => rw [hhop] at h1; obtain ⟨_, rfl⟩ := Library.ok_pair_inj h1; exact portsLimitEq_refl _ | Port port next_hop => rw [hhop] at h1; obtain ⟨⟨_, _, _⟩, hloop, hok⟩ := Library.bind_ok_inv h1; simp only [uncurry_apply_pair] at hok; obtain ⟨_, rfl⟩ := Library.ok_pair_inj hok; exact send_from_loop_portsLimitEq hPorts at_ held.is_asked allowFresh s.table.now ms port next_hop s.table s.queue held.sent _ hloop
theorem send_waiting_for_portsLimitEq (hPorts : Keeps portRoom portsIn) {s after : router.Router Ports Routes Slots R} {port : Usize} {asked bOut : Bool}
    (hrun : router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) s port asked = ok (bOut, after)) : PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  have hloop : ∀ (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize) (out : Bool × router.Router Ports Routes Slots R),
      router.Router.send_waiting_for_loop portRoom routeRoom slotRoom rule (recording driver) next self port asked steps = ok out → PortsLimitEq (portsIn self.table.ports) (portsIn out.2.table.ports) := by
    apply router.Router.send_waiting_for_loop.fixpoint_induct (motive := fun f => ∀ next self steps out, f next self steps = ok out → PortsLimitEq (portsIn self.table.ports) (portsIn out.2.table.ports))
    · exact Loop.answers_admissible3 _
    · intro _ ih next self steps out h
      cases next with
      | none => obtain rfl := Library.ok_inj h; exact portsLimitEq_refl _
      | some _ =>
        dsimp only at h; obtain ⟨i, _, h1⟩ := Library.bind_ok_inv h
        by_cases hlt : steps < i
        · rw [ite_eq_left hlt] at h1; obtain ⟨steps1, _, h2⟩ := Library.bind_ok_inv h1; obtain ⟨sl, _, h3⟩ := Library.bind_ok_inv h2
          by_cases hneq : (sl.held.is_asked != asked) = true
          · rw [ite_eq_left hneq] at h3; obtain ⟨next1, _, h4⟩ := Library.bind_ok_inv h3; exact ih next1 self steps1 out h4
          · rw [ite_eq_right hneq] at h3; obtain ⟨b, _, h4⟩ := Library.bind_ok_inv h3
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; obtain ⟨next1, _, h5⟩ := Library.bind_ok_inv h4; exact ih next1 self steps1 out h5
            | true =>
              simp only [↓reduceIte] at h4; obtain ⟨⟨s1, self1⟩, hsf, h5⟩ := Library.bind_ok_inv h4; simp only [uncurry_apply_pair] at h5; have hlim1 := send_from_portsLimitEq hPorts hsf
              cases s1 with
              | Blocked => obtain rfl := Library.ok_inj h5; exact hlim1
              | Waits | Ask => obtain ⟨next1, _, h6⟩ := Library.bind_ok_inv h5; exact portsLimitEq_trans hlim1 (ih next1 self1 steps1 out h6)
              | Ended _ => obtain ⟨⟨next1, self2⟩, hdf, h6⟩ := Library.bind_ok_inv h5; simp only [uncurry_apply_pair] at h6; exact portsLimitEq_trans (portsLimitEq_trans hlim1 (drop_for_portsLimitEq hPorts hdf)) (ih next1 self2 steps1 out h6)
        · rw [ite_eq_right hlt] at h1; obtain rfl := Library.ok_inj h1; exact portsLimitEq_refl _
  unfold router.Router.send_waiting_for at hrun; obtain ⟨first, _, h1⟩ := Library.bind_ok_inv hrun; exact hloop first s 0#usize (bOut, after) h1
theorem send_waiting_portsLimitEq (hPorts : Keeps portRoom portsIn) {s after : router.Router Ports Routes Slots R} {port : Usize}
    (hrun : router.Router.send_waiting portRoom routeRoom slotRoom rule (recording driver) s port = ok after) : PortsLimitEq (portsIn s.table.ports) (portsIn after.table.ports) := by
  have htwo : ∀ (t0 : table.Table Ports Routes),
      (do
        let (b, s1) ← router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) { s with table := t0 } port true
        if b then do let (_, s2) ← router.Router.send_waiting_for portRoom routeRoom slotRoom rule (recording driver) s1 port false; ok s2
        else ok s1) = ok after → PortsLimitEq (portsIn t0.ports) (portsIn after.table.ports) := by
    intro t0 h; obtain ⟨⟨b1, s1⟩, hswf1, hrest⟩ := Library.bind_ok_inv h; simp only [uncurry_apply_pair] at hrest
    have hlim1 := send_waiting_for_portsLimitEq hPorts hswf1
    cases b1 with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at hrest; obtain rfl := Library.ok_inj hrest; exact hlim1
    | true => simp only [↓reduceIte] at hrest; obtain ⟨⟨_, s2⟩, hswf2, hok⟩ := Library.bind_ok_inv hrest; simp only [uncurry_apply_pair] at hok; obtain rfl := Library.ok_inj hok; exact portsLimitEq_trans hlim1 (send_waiting_for_portsLimitEq hPorts hswf2)
  unfold router.Router.send_waiting at hrun; obtain ⟨_, o, _, hpm, hlim⟩ := portsLimitEq_of_portMut hPorts routeRoom s.table port; rw [hpm, bind_ok] at hrun; simp only [uncurry_apply_pair] at hrun
  cases o with
  | none => dsimp only at hrun; rw [bind_ok] at hrun; exact portsLimitEq_trans (hlim none (fun _ _ h => by cases h)) (htwo _ hrun)
  | some used => dsimp only at hrun; rw [bind_ok] at hrun; exact portsLimitEq_trans (hlim (some { used with wake := core.num.U64.MAX, is_blocked := false }) (fun _ _ h1 h2 => by obtain rfl := Option.some.inj h1; obtain rfl := Option.some.inj h2; rfl)) (htwo _ hrun)

/-- Postcondition bundle for `send_from_loop` running directly on the unqueued `at_hand` slot. -/
def SendAtHandLoopPost (portsIn : Ports → List (interface.Port (Recorded D))) (slotsIn : Slots → List (memory.Slot MTU))
    (rule : rules.Rule R) (LinkInv : RouterLinkInv) (opts : RouterLinkOpts) (port : Usize) (allowFresh : Bool)
    (t t' : table.Table Ports Routes) (q q' : queue.Queue Slots) (sent : Usize)
    (res : router.Sent) (v : View R) (read : Option Usize) (waiting free : List Nat) (silents : Nat → Prop) (held_q extra : List Kept) (S : Prop) : Prop :=
  ∃ (sentOut : List Sent) (v' : View R),
    SendTableFrame portsIn t t' ∧ SendRecordDelta (portsIn t.ports) (portsIn t'.ports) sentOut ∧
    SendViewFrame v v' ∧ handedOver sentOut = [] ∧ Moves rule v sentOut v' ∧ SendLinkInv LinkInv opts port (portsIn t'.ports) v' ∧ q'.at_hand = q.at_hand ∧
    (allowFresh = true ∨ sent ≠ 0#usize → res ≠ .Ask) ∧
    ∃ hq' : QueueViewRel slotsIn q' read waiting free silents held_q,
      let sl' := (slotsIn q'.slots)[q'.at_hand.val]'hq'.valid.at_hand_lt
      sl'.len.val ≤ MTU.val ∧ (S → sl'.is_silent = true) ∧
      v'.held = (if res = .Ended .Forwarded then held_q ++ extra else held_q ++ slotKept sl' S :: extra) ∧ SlotSendReady v' sl' ∧
      (∀ hat : q.at_hand.val < (slotsIn q.slots).length, res = .Ask → sl'.held = ((slotsIn q.slots)[q.at_hand.val]'hat).held)

theorem send_at_hand_loop_moves {opts : RouterLinkOpts} (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    (port : Usize) (hlink : LinkHeaderContract (D := D) (R := R) (SendLinkInv LinkInv opts port) port)
    (t' : table.Table Ports Routes) (q' : queue.Queue Slots)
    (allowFresh : Bool) (now : Instant) (ms : U64) (next_hop : fictionet_core.addresses.Address)
    (res : router.Sent) {read : Option Usize} {waiting free : List Nat} {silents : Nat → Prop} {held_q extra : List Kept} {S : Prop}
    (_k : Nat) (t : table.Table Ports Routes) (q : queue.Queue Slots) (sent : Usize) (v : View R)
    (hinv : SendLinkInv LinkInv opts port (portsIn t.ports) v) (hms : ms.val = v.ms) (hq : QueueViewRel slotsIn q read waiting free silents held_q)
    (hheld : v.held = held_q ++ slotKept ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt) S :: extra)
    (hlen_ah : ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt).len.val ≤ MTU.val)
    (hsil_ah : S → ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt).is_silent = true)
    (hready : SlotSendReady v ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt))
    (hhop : ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt).held.hop = .Port port next_hop)
    (hsent : ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt).held.sent = sent)
    (hasked : ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt).held.is_asked = false)
    (hallow : allowFresh = true →
      HopBackedAt (portsIn t.ports) port next_hop ∨ ∀ x ∈ v.held, ¬ x.Asked (port.val, octetsOf next_hop))
    (hnoLater : allowFresh = false → sent ≠ 0#usize →
      ∀ u, ((portsIn t.ports)[port.val]?).bind (·.used) = some u →
      ∀ l l1 bytes, linkAdvance u.link ms = ok l →
      linkHeader l { next_hop, bytes, tos := 0#u8 } ≠ ok (.Later, l1))
    (hrun : router.Router.send_from_loop portRoom routeRoom slotRoom (recording driver) t q q.at_hand false allowFresh now ms port next_hop sent = ok (res, t', q'))
    (_hk : (slotOctets ((slotsIn q.slots)[q.at_hand.val]'hq.valid.at_hand_lt)).length - sent.val = _k) :
    SendAtHandLoopPost portsIn slotsIn rule LinkInv opts port allowFresh t t' q q' sent res v read waiting free silents held_q extra S := by
  obtain ⟨sentOut, v', htf, hrd, _, hvf, hnh, hmv, hinv', hqf, hq', h1, hlen', hsil', hv'_held, hready', _, _, hna, _, _, hask_eq⟩ :=
    send_from_loop_core driver portRoom routeRoom slotRoom hPorts hSlots rule t t' q q' q.at_hand false allowFresh now ms
      port next_hop sent res v hlink
      (fun q0 => QueueViewRel slotsIn q0 read waiting free silents held_q ∧ q0.at_hand = q.at_hand)
      (fun q1 q2 s1 ⟨hq1, hah1⟩ hat1 hhs1 => by
        obtain ⟨q2', h2', _, hr2'⟩ := queueViewRel_has_sent hSlots q1 read hq1 q.at_hand s1 hat1
        obtain rfl := Library.ok_inj (hhs1.symm.trans h2')
        obtain ⟨q2'', h2'', hslots, _, _, _, hah2⟩ := Queue.has_sent_spec hSlots q1 q.at_hand s1 hat1
        obtain rfl := Library.ok_inj (hhs1.symm.trans h2'')
        exact ⟨(by rw [hslots, heldOfChain_set_of_not_mem (hah1 ▸ hq1.valid.at_hand_not_wait), hq1.held_eq] : heldOfChain (slotsIn q2.slots) silents waiting = held_q) ▸ hr2', hah2.trans hah1⟩)
      (fun q1 q2 ⟨hq1, hah1⟩ hat1 hia1 => by
        obtain ⟨q2', h2', _, hr2'⟩ := queueViewRel_is_asked hSlots q1 read hq1 q.at_hand hat1
        obtain rfl := Library.ok_inj (hia1.symm.trans h2')
        obtain ⟨q2'', h2'', hslots, _, _, _, hah2⟩ := Queue.is_asked_spec hSlots q1 q.at_hand hat1
        obtain rfl := Library.ok_inj (hia1.symm.trans h2'')
        exact ⟨(by rw [hslots, heldOfChain_set_of_not_mem (hah1 ▸ hq1.valid.at_hand_not_wait), hq1.held_eq] : heldOfChain (slotsIn q2.slots) silents waiting = held_q) ▸ hr2', hah2.trans hah1⟩)
      hinv hms ⟨hq, rfl⟩ hq.valid.at_hand_lt hlen_ah hheld hready hhop hsent hasked
      (fun _ => hallow) (fun _ => hnoLater) hrun
  refine ⟨sentOut, v', htf, hrd, hvf, hnh, hmv, hinv', hqf.at_hand, fun h => hna (Or.inr h), hq'.1, ?_⟩
  have hslot_eq : (slotsIn q'.slots)[q'.at_hand.val]'hq'.1.valid.at_hand_lt = (slotsIn q'.slots)[q.at_hand.val]'h1 := by
    simp only [hq'.2]
  rw [hslot_eq]
  exact ⟨hlen' ▸ hlen_ah, fun hs => hsil' ▸ hsil_ah hs, hv'_held, hready', fun _ => hask_eq⟩

end SendHelpers

private def KeptReady {R : Type} (v : View R) (k : Kept) : Prop :=
  (∀ stop found hop, k.stage = .goes stop found hop → v.Way k.source k.made stop found) ∧
  (∀ stop found hop gone asked, k.stage = .waits stop found hop gone asked →
    (hop = .Host → gone = 0) ∧ v.Way k.source k.made stop found)

/-- Every `.goes` packet has a valid `View.Way`, and every `.waits` packet satisfies `PollWaitingReady`. -/
def GoesAndWaitsReady {R : Type} (v : View R) : Prop := ∀ k ∈ v.held, KeptReady v k

private theorem keptReady_congr {R : Type} {v1 v2 : View R} {k : Kept} (h : KeptReady v1 k) (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes) (hn : v1.now = v2.now) : KeptReady v2 k :=
  ⟨fun s f hop h1 => view_way_congr hp hr hn (h.1 s f hop h1), fun s f hop g a h1 => let ⟨h0, hwy⟩ := h.2 s f hop g a h1; ⟨h0, view_way_congr hp hr hn hwy⟩⟩

private theorem keptReady_other {R : Type} {v : View R} {k : Kept} (h : k.stage = .came ∨ k.stage = .seen ∨ k.stage = .rejected) : KeptReady v k :=
  ⟨(fun _ _ _ h1 => by rcases h with h2 | h2 | h2 <;> rw [h2] at h1 <;> cases h1), (fun _ _ _ _ _ h1 => by rcases h with h2 | h2 | h2 <;> rw [h2] at h1 <;> cases h1)⟩

theorem goesAndWaitsReady_congr {R : Type} {v1 v2 : View R} (h : GoesAndWaitsReady v1) (hp : v1.ports = v2.ports) (hr : v1.routes = v2.routes) (hn : v1.now = v2.now) (hsub : ∀ k ∈ v2.held, k ∈ v1.held) : GoesAndWaitsReady v2 :=
  fun k hk => keptReady_congr (h k (hsub k hk)) hp hr hn

theorem goesAndWaitsReady_append_came {R : Type} {v v' : View R} (h : GoesAndWaitsReady v) {k : Kept} (hp : v.ports = v'.ports) (hr : v.routes = v'.routes) (hn : v.now = v'.now) (hheld : v'.held = v.held ++ [k]) (hst : k.stage = .came) : GoesAndWaitsReady v' := fun x hx => by
  rw [hheld, List.mem_append, List.mem_singleton] at hx
  exact hx.elim (fun hx => keptReady_congr (h x hx) hp hr hn) (fun hx => hx ▸ keptReady_other (Or.inl hst))

private theorem step_static {R : Type} {rule : rules.Rule R} {v after : View R} {k : Kept} {out : List Sent} {new : List Kept} (hs : Step rule v k out new after) : after.ports = v.ports ∧ after.routes = v.routes ∧ after.now = v.now := by
  cases hs <;> exact ⟨rfl, rfl, rfl⟩

private theorem keptReady_refused {R : Type} {v : View R} {k x : Kept} {why : rules.Refusal} (hx : x ∈ k.refused why) : KeptReady v x := by
  cases why with | Drop => cases hx | Reject => obtain rfl := List.mem_singleton.mp hx; exact keptReady_other (Or.inr (Or.inr rfl))

private theorem move_preserves_goesAndWaitsReady {R : Type} {rule : rules.Rule R} {v v' : View R} {out : List Sent}
    (hm : Move rule v out v') (h : GoesAndWaitsReady v) : GoesAndWaitsReady v' := by
  cases hm with
  | reads _ _ _ =>
    intro x hx; rcases List.mem_append.mp hx with hx | hx
    · exact keptReady_congr (h x hx) rfl rfl rfl
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx; exact keptReady_other (Or.inl rfl)
  | asks _ hmay _ _ => cases hmay <;> exact fun x hx => keptReady_congr (h x hx) rfl rfl rfl
  | ends _ _ | tests _ _ _ | answers _ _ _ => exact fun x hx => keptReady_congr (h x hx) rfl rfl rfl
  | packet hheld step =>
    obtain ⟨hp, hr, hn⟩ := step_static step; intro x hx
    rcases List.mem_append.mp hx with hx | ho
    · rcases List.mem_append.mp hx with hb | hnew
      · exact keptReady_congr (h x (by rw [hheld]; simp [hb])) hp.symm hr.symm hn.symm
      · cases step with
        | received _ _ _ _ => obtain rfl := List.mem_singleton.mp hnew; exact keptReady_other (Or.inr (Or.inl rfl))
        | routed _ _ _ hway _ _ => obtain rfl := List.mem_singleton.mp hnew; exact ⟨(fun _ _ _ h1 => by cases h1; refine view_way_congr (v1 := v) ?_ ?_ ?_ hway <;> rfl), (fun _ _ _ _ _ h1 => by cases h1)⟩
        | notReceived _ _ _ | notRouted _ _ _ _ _ => exact keptReady_refused hnew
        | drops | hands _ _ | cantReceive _ _ _ _ | cantRoute _ _ _ _ _ _ => cases hnew
        | tells _ _ | replies _ _ _ => obtain rfl := List.mem_singleton.mp hnew; exact keptReady_other (Or.inl rfl)
        | waits hst _ _ =>
          rcases List.mem_cons.mp hnew with rfl | htail
          · have hwy := (h _ (by rw [hheld]; simp)).1 _ _ _ hst
            exact ⟨(fun _ _ _ h1 => by cases h1), (fun _ _ _ _ _ h1 => by cases h1; refine ⟨fun _ => rfl, ?_⟩; refine view_way_congr (v1 := v) ?_ ?_ ?_ hwy <;> rfl)⟩
          · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htail; exact keptReady_other (Or.inl rfl)
        | looks hst _ _ =>
          obtain rfl := List.mem_singleton.mp hnew; have ⟨h0, hwy⟩ := (h _ (by rw [hheld]; simp)).2 _ _ _ _ _ hst
          exact ⟨(fun _ _ _ h1 => by cases h1), (fun _ _ _ _ _ h1 => by cases h1; refine ⟨h0, ?_⟩; refine view_way_congr (v1 := v) ?_ ?_ ?_ hwy <;> rfl)⟩
        | sends _ hway _ _ _ _ =>
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hnew
          exact ⟨(fun _ _ _ h1 => by cases h1), (fun _ _ _ _ _ h1 => by cases h1; refine ⟨(fun hh => by cases hh), ?_⟩; refine view_way_congr (v1 := v) ?_ ?_ ?_ hway <;> rfl)⟩
    · exact keptReady_congr (h x (by rw [hheld]; simp [ho])) hp.symm hr.symm hn.symm

theorem moves_preserves_goesAndWaitsReady {R : Type} {rule : rules.Rule R} {v v' : View R} {out : List Sent}
    (hm : Moves rule v out v') (h : GoesAndWaitsReady v) : GoesAndWaitsReady v' := by
  induction hm with | none _ => exact h | next m _ ih => exact ih (move_preserves_goesAndWaitsReady m h)

end RouterProofs.Contained.Top
