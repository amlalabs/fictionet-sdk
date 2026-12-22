module
public import LayerJoin.ChainIngress
import all FictionetCore.Groups.layer_Chain_Insts_Fictionet_coreLayerLayer_emit
import all FictionetCore.Groups.layer_emit_through
import CoreProofs.Lemmas.Counted
public section

/-! # Effect of a chain's `emit`

The lower layer's own output, or the upper layer's unit behind the lower
layer's header with zeros after it. The only proofs that unfold it and
`emit_through`. -/

open Aeneas Aeneas.Std Result
open fictionet_core

namespace Machines
namespace Calls

variable {L U Rq Rq' Rd N : Type}
  {lower : layer.Layer L Rq Rd N} {upper : layer.Layer U Rq' Rq N}

/-- The lower layer writes its own output; the upper layer hears of it. -/
theorem emit_through_lower {l l' : L} {u u' : U} {now : U64} {out out' : Slice U8}
    (sent : lower.emit l now out = ok (l', out')) (told : upper.lower_progress u = ok u') :
    layer.emit_through lower upper l u .Lower now out = ok (l', u', .Nothing, out') := by
  simp [layer.emit_through, sent, told]

/-- The upper layer's unit, as the two layers' writes with every slice named
by its bytes. -/
private theorem emit_upper_eq {l : L} {u : U} {header stop : Usize} {request : Rq} {now : U64}
    {out : Slice U8} (ordered : header.val ≤ stop.val) (fits : stop.val ≤ out.length) :
    ∃ (room : Slice U8) (assembled : Slice U8 → Slice U8) (written : Slice U8 → Slice U8 → Slice U8),
      room.val = out.val.slice header.val stop.val ∧
      (∀ payload : Slice U8, payload.length = room.length →
        (assembled payload).val = out.val.take header.val ++ payload.val) ∧
      (∀ payload frame : Slice U8, payload.length = room.length → frame.length = stop.val →
        (written payload frame).val = frame.val ++ List.replicate (out.length - stop.val) 0#u8) ∧
      layer.emit_through lower upper l u (.Upper header request stop) now out = (do
        let (u', payload) ← upper.emit u now room
        let (l', frame) ← lower.wrap l now request (assembled payload)
        ok (l', u', .Nothing, written payload frame)) := by
  obtain ⟨room, put, ranged, roomIs, putIs⟩ := index_range_mut out header stop ⟨ordered, fits⟩
  have putLen : ∀ payload, (put payload).val.length = out.val.length := fun payload => by
    rw [putIs, List.length_setSlice!]
  have fits' : stop.val ≤ out.val.length := fits
  choose assembled close closes assembledIs closeIs using fun payload =>
    index_to_mut (put payload) stop (by simp only [Slice.length, putLen]; exact fits')
  have closeLen : ∀ payload frame, (close payload frame).val.length = out.val.length :=
    fun payload frame => by rw [closeIs, List.length_setSlice!, putLen]
  have roomLen : room.val.length = stop.val - header.val := by
    rw [roomIs, List.slice_length]; omega
  have putBytes : ∀ payload : Slice U8, payload.length = room.length →
      (put payload).val = out.val.take header.val ++ payload.val ++ out.val.drop stop.val := by
    intro payload same_
    have same_ : payload.val.length = room.val.length := same_
    rw [putIs, setSlice_eq (by omega)]
    congr 2; omega
  have headLen : (out.val.take header.val).length = header.val := by
    rw [List.length_take]; omega
  have tail : ∀ payload frame, ∃ written : Slice U8,
      (payload.length = room.length → frame.length = stop.val →
        written.val = frame.val ++ List.replicate (out.length - stop.val) 0#u8) ∧
      ∀ (l' : L) (u' : U), (if stop < Slice.len (close payload frame)
        then do
          let (rest, back) ← core.slice.index.Slice.index_mut
            (core.slice.index.SliceIndexRangeFromUsizeSlice U8) (close payload frame) { start := stop }
          let zeros ← core.slice.Slice.fill core.clone.CloneU8 rest 0#u8
          ok (l', u', (layer.Pending.Nothing : layer.Pending Rq), back zeros)
        else ok (l', u', layer.Pending.Nothing, close payload frame)) = ok (l', u', .Nothing, written) := by
    intro payload frame
    have closed : payload.length = room.length → frame.length = stop.val →
        (close payload frame).val = frame.val ++ out.val.drop stop.val := by
      intro same_ whole
      have whole : frame.val.length = stop.val := whole
      have same' : payload.val.length = room.val.length := same_
      rw [closeIs, setSlice_eq (by rw [putLen]; omega), putBytes payload same_]
      simp only [List.take_zero, List.nil_append, Nat.zero_add, whole]
      rw [List.drop_left' (by rw [List.length_append, headLen]; omega)]
    by_cases short : stop < Slice.len (close payload frame)
    · obtain ⟨back, ranged3, backIs⟩ := index_from (close payload frame) stop
        (by simp only [Slice.length, closeLen]; exact fits')
      obtain ⟨zeros, filled, zerosIs⟩ := fill_zero ((close payload frame).drop stop)
      have zerosLen : zeros.val = List.replicate (out.val.length - stop.val) 0#u8 := by
        rw [zerosIs]
        simp only [Slice.length, Slice.getElem!_val_drop, List.length_drop, closeLen]
      refine ⟨back zeros, fun same_ whole => ?_, fun l' u' => ?_⟩
      · have whole' : frame.val.length = stop.val := whole
        rw [backIs, setSlice_eq (by rw [closeLen, zerosLen, List.length_replicate]; omega),
          closed same_ whole, List.take_left' whole', zerosLen,
          List.drop_eq_nil_of_le (by simp only [List.length_append, List.length_drop, List.length_replicate]; omega),
          List.append_nil]
      · rw [ite_eq_left short]
        change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8)
          (close payload frame) { start := stop } = ok _ at ranged3
        rw [ranged3]
        simp only [bind_ok, uncurry_apply_pair, filled]
    · refine ⟨close payload frame, fun same_ whole => ?_, fun l' u' => by rw [ite_eq_right short]⟩
      have full : ¬ stop.val < (close payload frame).val.length := short
      rw [closeLen] at full
      have none_ : out.length - stop.val = 0 := by simp only [Slice.length]; omega
      rw [closed same_ whole, none_, List.drop_eq_nil_of_le (by omega), List.replicate_zero]
  choose written writtenIs ends using tail
  refine ⟨room, assembled, written, roomIs, fun payload same_ => ?_, writtenIs, ?_⟩
  · have same' : payload.val.length = room.val.length := same_
    rw [assembledIs, List.slice_zero_j, putBytes payload same_,
      List.take_left' (by rw [List.length_append, headLen]; omega)]
  · unfold layer.emit_through
    change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U8) out
      { start := header, «end» := stop } = ok (room, put) at ranged
    simp only [ranged, bind_ok, uncurry_apply_pair]
    congr 1; funext sent; obtain ⟨u', payload⟩ := sent
    have closes := closes payload
    change core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice U8)
      (put payload) { «end» := stop } = ok (assembled payload, close payload) at closes
    simp only [closes, bind_ok, uncurry_apply_pair]
    congr 1; funext wrote; obtain ⟨l', frame⟩ := wrote
    exact ends payload frame l' u'

/-- The upper layer's unit goes out: it writes its payload in the room the
header leaves, the lower layer wraps header and payload, and zeros follow. -/
theorem emit_through_upper {l : L} {u : U} {header stop : Usize} {request : Rq} {now : U64}
    {out : Slice U8} (ordered : header.val ≤ stop.val) (fits : stop.val ≤ out.length) :
    ∃ room : Slice U8, room.val = out.val.slice header.val stop.val ∧
      ∀ u' payload, upper.emit u now room = ok (u', payload) → payload.length = room.length →
      ∃ assembled : Slice U8, assembled.val = out.val.take header.val ++ payload.val ∧
        ∀ l' frame, lower.wrap l now request assembled = ok (l', frame) → frame.length = stop.val →
        ∃ out' : Slice U8, out'.val = frame.val ++ List.replicate (out.length - stop.val) 0#u8 ∧
          layer.emit_through lower upper l u (.Upper header request stop) now out =
            ok (l', u', .Nothing, out') := by
  obtain ⟨room, assembled, written, roomIs, assembledIs, writtenIs, run⟩ :=
    emit_upper_eq (lower := lower) (upper := upper) (l := l) (u := u) (request := request) (now := now) ordered fits
  refine ⟨room, roomIs, fun u' payload sent same_ =>
    ⟨assembled payload, assembledIs payload same_, fun l' frame wrapped whole =>
      ⟨written payload frame, writtenIs payload frame same_ whole, ?_⟩⟩⟩
  rw [run, sent]
  simp only [bind_ok, uncurry_apply_pair, wrapped]

/-- What the two layers wrote when the upper layer's unit went out. -/
theorem emit_through_upper_ran {l l' : L} {u u' : U} {header stop : Usize} {request : Rq} {now : U64}
    {p : layer.Pending Rq} {out out' : Slice U8} (ordered : header.val ≤ stop.val) (fits : stop.val ≤ out.length)
    (emitLength : ∀ {room payload state}, room.length = stop.val - header.val →
      upper.emit u now room = ok (state, payload) → payload.length = room.length)
    (wrapLength : ∀ {assembled frame state}, assembled.length = stop.val →
      lower.wrap l now request assembled = ok (state, frame) → frame.length = assembled.length)
    (ran : layer.emit_through lower upper l u (.Upper header request stop) now out = ok (l', u', p, out')) :
    ∃ room payload assembled frame : Slice U8,
      room.val = out.val.slice header.val stop.val ∧ upper.emit u now room = ok (u', payload) ∧
      payload.length = room.length ∧ assembled.val = out.val.take header.val ++ payload.val ∧
      lower.wrap l now request assembled = ok (l', frame) ∧ frame.length = stop.val ∧
      out'.val = frame.val ++ List.replicate (out.length - stop.val) 0#u8 := by
  obtain ⟨room, assembled, written, roomIs, assembledIs, writtenIs, run⟩ :=
    emit_upper_eq (lower := lower) (upper := upper) (l := l) (u := u) (request := request) (now := now) ordered fits
  have fits' : stop.val ≤ out.val.length := fits
  have roomLen : room.length = stop.val - header.val := by
    simp only [Slice.length, roomIs, List.slice_length]; omega
  rw [run] at ran
  obtain ⟨⟨u₁, payload⟩, sent, ran⟩ := Counted.bind_ok_inv ran
  simp only [uncurry_apply_pair] at ran
  obtain ⟨⟨l₁, frame⟩, wrapped, ran⟩ := Counted.bind_ok_inv ran
  cases Result.ok_injective ran
  have same_ := emitLength roomLen sent
  have bytes := assembledIs payload same_
  have assembledLen : (assembled payload).length = stop.val := by
    have : payload.val.length = stop.val - header.val := same_.trans roomLen
    simp only [Slice.length, bytes, List.length_append, List.length_take]; omega
  have whole := (wrapLength assembledLen wrapped).trans assembledLen
  exact ⟨room, payload, assembled payload, frame, roomIs, sent, same_, bytes, wrapped, whole,
    writtenIs payload frame same_ whole⟩

variable {Bl Ab Ab' Rf Ur Ur' KL KU Lesson : Type}
  {up : layer.Takes U Ab Ab' Ur Ur' Rq' Rq N KU} {lo : layer.Takes L Bl Ab Rf Ur Rq Rd N KL}
  {tells : layer.Told L Lesson} {learns : layer.Learns U Lesson}

/-- A chain's `emit` is its two layers'. -/
theorem chain_emit_of_through {s : layer.Chain L U Rq' Rq N} {now : U64} {out out' : Slice U8}
    {l : L} {u : U} {p : layer.Pending Rq}
    (ran : layer.emit_through lo.LayerInst up.LayerInst s.lower s.upper s.pending now out = ok (l, u, p, out')) :
    (layer.Chain.Insts.Fictionet_coreLayerTakes up up.LayerInst lo tells learns).LayerInst.emit s now out =
      ok ({ lower := l, upper := u, pending := p }, out') := by
  simp [layer.Chain.Insts.Fictionet_coreLayerLayer.emit, ran]

end Calls
end Machines
