import UdpLayer.Lemmas.Sim.Small
import UdpLayer.Lemmas.Rfc.SendQueue
import UdpLayer.Lemmas.Rfc.RangeMut
import UdpLayer.Record.Build.Delivered
import UdpLayer.Record.Build.Held
import UdpLayer.Record.Build.IpAddrs
import UdpLayer.Record.Build.ReceivePort
import UdpLayer.Effect.MetaOptions
import UdpLayer.Effect.QueueFront
import UdpLayer.Effect.SocketReceivePort

/-! # Effect of `Socket::receive`

Nothing held (`receive_empty`), a buffer too short for the oldest datagram
(`receive_short`), and the oldest datagram copied out (`receive_spec`). The only
proofs that unfold `receive`. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {M P : Type}
  (refM : core.convert.AsRef M (Slice Meta)) (mutM : core.convert.AsMut M (Slice Meta)) (refP : core.convert.AsRef P (Slice U8)) (mutP : core.convert.AsMut P (Slice U8))

/-- What `index_mut` of the prefix `..e` of `s` gives: the window `w` and its
write-back `wb`. -/
structure RangeToMut {α : Type} (e : Usize) (s w : Slice α) (wb : Slice α → Slice α) : Prop where
  /-- The window holds the prefix. -/
  val : w.val = s.val.slice 0 e
  /-- Its length is `e`. -/
  length : w.length = e
  /-- Writing a window back sets the prefix of `s`. -/
  write : ∀ s', (wb s').val = s.val.setSlice! 0 s'.val

/-- Aeneas's `index_mut` spec for a `RangeTo` of a slice, read as `RangeToMut`. -/
theorem range_to_mut_spec {α : Type} (e : Usize) (s : Slice α) (h : e ≤ s.length) :
    ∃ w wb, core.slice.index.SliceIndexRangeToUsizeSlice.index_mut ({ «end» := e } : core.ops.range.RangeTo Usize) s =
      ok (w, wb) ∧ RangeToMut e s w wb := by
  obtain ⟨⟨w, wb⟩, hw, hval, hlen, hwb⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec ({ «end» := e } : core.ops.range.RangeTo Usize) s h)
  exact ⟨w, wb, hw, { val := hval, length := hlen, write := hwb }⟩

/-- The data then the options, copied to the front of a buffer at least as
long, read back. -/
theorem copy_out (A X Y : List U8) (h : X.length + Y.length ≤ A.length) :
    ((A.setSlice! 0 X).setSlice! X.length Y).take X.length = X ∧
      (((A.setSlice! 0 X).setSlice! X.length Y).drop X.length).take Y.length = Y := by
  have e := setSlice_append A X Y 0 (by omega)
  simp only [Nat.zero_add] at e
  rw [e, setSlice_eq A (X ++ Y) 0 (by simp; omega)]
  simp

/-- With nothing held, a receive answers so and changes nothing. -/
theorem receive_empty {s : Socket M P} {hd : Usize} {out : Slice U8}
    (front : Queue.front refM mutM refP mutP s.rx = ok none) :
    Socket.receive refM mutM refP mutP s hd out = ok (some (.Received hd none), s, out) := by
  unfold Socket.receive
  rw [front, bind_ok]

/-- Into a buffer shorter than the oldest datagram, a receive answers the
length it needs and changes nothing. -/
theorem receive_short {s : Socket M P} {hd : Usize} {out : Slice U8} {m : Meta}
    (front : Queue.front refM mutM refP mutP s.rx = ok (some m)) (short : out.length < m.len.val) :
    Socket.receive refM mutM refP mutP s hd out = ok (some (.ReceiveTooSmall hd m.len), s, out) := by
  have longer : m.len > Slice.len out := by
    change (Slice.len out).val < m.len.val
    rw [slice_len_val]; exact short
  unfold Socket.receive
  rw [front, bind_ok]
  simp only [longer, ↓reduceIte]

/-- A receive writes the receive queue alone: it takes the oldest datagram, or leaves the queue. -/
theorem receive_writes {s s' : Socket M P} {hd : Usize} {out out' : Slice U8} {answer}
    (run : Socket.receive refM mutM refP mutP s hd out = ok (answer, s', out')) :
    ∃ rx, (rx = s.rx ∨ Queue.pop refM mutM refP mutP s.rx = ok rx) ∧ s' = { s with rx } := by
  have writes {rx answer' out₁} (popped : rx = s.rx ∨ Queue.pop refM mutM refP mutP s.rx = ok rx)
      (run : ok (answer', { s with rx }, out₁) = ok (answer, s', out')) :
      ∃ rx, (rx = s.rx ∨ Queue.pop refM mutM refP mutP s.rx = ok rx) ∧ s' = { s with rx } :=
    ⟨rx, popped, (Prod.mk.inj (Library.ok_pair_inj run).2).1.symm⟩
  unfold Socket.receive at run
  obtain ⟨oldest, _, run⟩ := Library.bind_ok_inv run
  cases oldest with
  | none => exact writes (.inl rfl) run
  | some m =>
    dsimp only at run
    split at run
    · exact writes (.inl rfl) run
    iterate 3 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    split at run
    · exact writes (.inl rfl) run
    iterate 7 obtain ⟨_, _, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, pop, run⟩ := Library.bind_ok_inv run
    exact writes (.inr pop) run

/-- What the record of the datagram `m`, whose run is in `pay`, says of it. -/
structure HeldTells (hl : fictionet_interface_datagrams_with_ports.Held Usize) (pay : List U8) (m : Meta) : Prop where
  src : hl.datagram.addrs.src = m.remote
  dst : hl.datagram.addrs.dst = m.local
  /-- The port the sender gave, or none for 0. -/
  port : hl.datagram.src_port.getD 0#u16 = m.port
  data : hl.datagram.data.val = ((octetsOf pay m).drop (optionsOf m).val).length

/-- A receive of the oldest datagram `m` from socket `s` into `out`: it answers
with record `hl`, the queue `q'` and the buffer `out2`; `q'` holds the rest;
and the record read with `out2` is the datagram `m` held. -/
structure ReceiveOut (s : Socket M P) (hd : Usize) (out : Slice U8) (m : Meta) (rest : List Meta)
    (met : Slice Meta) (pay : Slice U8)
    (hl : fictionet_interface_datagrams_with_ports.Held Usize) (q' : Queue M P) (out2 : Slice U8) :
    Prop where
  /-- What the receive returns. -/
  receive : Socket.receive refM mutM refP mutP s hd out =
    ok (some (.Received hd (some hl)), { s with rx := q' }, out2)
  /-- The queue after holds the rest. -/
  view : View refM refP q' rest met pay
  /-- The record read with the buffer is the datagram held. -/
  held : heldOf hl out2.val = heldOfEntry s pay.val m
  tells : HeldTells hl pay.val m

/-- A receive operation on a socket whose oldest datagram fits the buffer:
the datagram's record and its data then options copied out, and the queue
without it. -/
theorem receive_spec
    (s : Socket M P) (hd : Usize) (out : Slice U8)
    {m : Meta} {rest : List Meta} {met : Slice Meta} {pay : Slice U8}
    (v : View refM refP s.rx (m :: rest) met pay)
    (hdg : ∃ sp ch k, DatagramAt m sp ch k)
    (hout : m.len.val ≤ out.length) :
    ∃ hl q' out2, ReceiveOut refM mutM refP mutP s hd out m rest met pay hl q' out2 := by
  obtain ⟨sp, ch, k, hdk⟩ := hdg
  have hent := hdk.entry
  have hk := hdk.options_le
  have hfront := front_view refM mutM refP mutP v
  obtain ⟨run, hrun, hrunv⟩ := front_run_view refM mutM refP mutP v
  obtain ⟨q', hpop, hv'⟩ := pop_view refM mutM refP mutP v
  have hb : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds v.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have hrl : run.length = m.len.val := by
    show run.val.length = _
    rw [hrunv, octetsOf, List.length_take, List.length_drop]
    simp only [Slice.length] at hb
    omega
  have hopt : Meta.options m = ok k := by simp [UdpQueue.options_eq, UdpQueue.optionsOf, hent]
  obtain ⟨i, hi, hiv, -⟩ := ok_of_spec (Usize.sub_spec (x := m.len) (y := k) hk)
  -- The record the answer carries.
  set hl : fictionet_interface_datagrams_with_ports.Held Usize :=
    (UdpBuild.held (UdpBuild.receivePort s.port (address := s.address) (remote := s.remote)) (UdpBuild.delivered (if m.port = 0#u16 then none else some m.port) s.port i (UdpBuild.ipAddrs m.remote m.local) (match ch with | .Checked => true | .Absent => false) sp) k) with hhl
  have hcopied : Socket.copied refM mutM refP mutP s hd m =
      ok (.Received hd (some hl)) := by
    unfold Socket.copied
    rcases ch <;> by_cases hp : m.port = 0#u16 <;>
      simp [UdpEffect.socket_receive_port_eq, hent, hi, hp, hhl]
  -- The two copies.
  have hdl : i.val ≤ out.length := by rw [hiv]; omega
  obtain ⟨s0, back0, hs0, hrm0⟩ := range_to_mut_spec i out hdl
  have hs0v := hrm0.val
  have hs0l := hrm0.length
  have hback0 := hrm0.write
  obtain ⟨s1, hs1, hs1v, hs1l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec
      ({ start := k } : core.ops.range.RangeFrom Usize) run (by show k.val ≤ run.length; omega))
  obtain ⟨s2, hs2, hs2e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s0 s1 (by rw [hs0l, hs1l, hrl, hiv]))
  have hout1 : (back0 s2).length = out.length := by
    show (back0 s2).val.length = out.val.length
    rw [hback0]; simp
  obtain ⟨s3, back1, hs3, hrm3⟩ := range_mut_spec
      ({ start := i, «end» := Slice.len run } : core.ops.range.Range Usize) (back0 s2)
      (by show i.val ≤ (Slice.len run).val; rw [slice_len_val]; omega)
      (by show (Slice.len run).val ≤ _; rw [slice_len_val, hout1]; omega)
  have hs3v := hrm3.val
  have hs3l := hrm3.length
  have hback1 := hrm3.write
  obtain ⟨s4, hs4, hs4v, hs4l⟩ := ok_of_spec
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec
      ({ «end» := k } : core.ops.range.RangeTo Usize) run (by show k.val ≤ run.length; omega))
  obtain ⟨s5, hs5, hs5e⟩ := ok_of_spec (core.slice.Slice.copy_from_slice.step_spec
    core.marker.CopyU8 s3 s4 (by
      rw [hs3l, hs4l]; show (Slice.len run).val - i.val = k.val; rw [slice_len_val, hrl, hiv]; omega))
  have hnf : ¬ (m.len > Slice.len out) := by
    simp only [gt_iff_lt, not_lt]; show m.len.val ≤ (Slice.len out).val; rw [slice_len_val]; exact hout
  have hno : ¬ (k > Slice.len run) := by
    simp only [gt_iff_lt, not_lt]; show k.val ≤ (Slice.len run).val; rw [slice_len_val]; omega
  refine ⟨hl, q', back1 s5, { receive := ?_, view := hv', held := ?_, tells := ?_ }⟩
  · unfold Socket.receive
    rw [hfront]
    simp only [bind_ok, hnf, ↓reduceIte, hcopied, hrun, hopt, hno]
    have hsub : Slice.len run - k = ok i := by
      rw [show Slice.len run = m.len from UScalar.eq_of_val_eq (by rw [slice_len_val, hrl])]
      exact hi
    simp [hsub, Slice.index_mut_SliceIndexRangeToUsizeSliceInst, hs0,
      Slice.index_SliceIndexRangeFromUsizeSliceInst, hs1, hs2,
      Slice.index_mut_SliceIndexRangeUsizeSliceInst, hs3,
      Slice.index_SliceIndexRangeToUsizeSliceInst, hs4, hs5, hpop]
  · -- The record read with the buffer is the held datagram.
    have hX : (run.val.drop k.val).length = i.val := by
      rw [List.length_drop, hiv]; show run.length - k.val = _; omega
    have hY : (run.val.take k.val).length = k.val := by
      rw [List.length_take]; show min k.val run.length = k.val; omega
    have hval : (back1 s5).val =
        ((out.val.setSlice! 0 (run.val.drop k.val)).setSlice! (run.val.drop k.val).length
          (run.val.take k.val)) := by
      rw [hback1, Slice.setSlice!_val, hs5e, hs4v, hX]
      have hb0 : (back0 s2).val = out.val.setSlice! 0 (run.val.drop k.val) := by
        rw [hback0, hs2e, hs1v]
      rw [hb0]
      simp [List.slice]
    obtain ⟨c1, c2⟩ := copy_out out.val (run.val.drop k.val) (run.val.take k.val) (by
      rw [hX, hY]; show _ ≤ out.val.length; simp only [Slice.length] at hout; omega)
    rw [hX] at hval c1 c2
    rw [hY] at c2
    simp only [heldOf, heldOfEntry, hhl, optionsOf, hent, portOfRec, portOfSock]
    rw [hval, c1, c2, hrunv]
    congr 1
    congr 1
    · by_cases hp : m.port = 0#u16
      · simp [hp]
      · have : m.port.val ≠ 0 := fun e => hp (UScalar.eq_of_val_eq e)
        simp [hp, this]
    · rcases ch <;> simp
  · refine ⟨rfl, rfl, ?_, ?_⟩
    · change (if m.port = 0#u16 then none else some m.port).getD 0#u16 = m.port
      split <;> simp_all
    · simp only [optionsOf, hent, ← hrunv, List.length_drop]
      change i.val = run.length - k.val
      omega

end UdpLayerSim
