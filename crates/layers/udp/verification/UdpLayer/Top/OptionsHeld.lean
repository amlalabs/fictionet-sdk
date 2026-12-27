import FictionetLayerUdp.Groups.Queue_options
import UdpLayer.Inv.Sim
import UdpLayer.Effect.MetaOptions
import UdpLayer.Top.SendQueue

/-! # The IP options that a receive queue holds with a datagram

RFC 1122 4.1.3.2: "UDP MUST pass any IP option that it receives from the IP layer transparently to the application
layer." They are stored in front of the data, and `Queue.options` lends them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

/-- The IP options stored with the datagram `m`. -/
def optionsHeld (pay : List U8) (m : Meta) : List U8 := (octetsOf pay m).take (optLen m)

/-- They are the same for two entries that stand for the same datagram. -/
theorem optionsHeld_same {pay pay' : List U8} {m m' : Meta} (same : waitingOf pay' m' = waitingOf pay m) :
    optionsHeld pay' m' = optionsHeld pay m := by
  obtain ⟨-, -, -, -, entry, octets⟩ := Waiting.mk.inj same
  simp only [optionsHeld, optLen, entry, octets]

/-- `Queue.options` of the oldest datagram lends its IP options. -/
theorem options_lent {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8} (held : View refM refP q (m :: rest) met pay)
    (kind : ∃ source sum k, DatagramAt m source sum k) :
    ∃ lent, Queue.options refM mutM refP mutP q m = ok lent ∧ lent.val = optionsHeld pay.val m := by
  obtain ⟨_, _, k, datagram⟩ := kind
  have inside : m.offset.val + m.len.val ≤ pay.length :=
    UdpRing.layout_bounds held.layout (UdpQueue.run m) (List.mem_map.2 ⟨m, List.mem_cons_self, rfl⟩)
  have options : Meta.options m = ok k := by simp [UdpQueue.options_eq, UdpQueue.optionsOf, datagram.entry]
  have fits := datagram.options_le
  have size : pay.length ≤ Usize.max := pay.property
  obtain ⟨last, lastEq, lastVal⟩ := Library.ok_of_spec (Usize.add_spec (x := m.offset) (y := k) (by scalar_tac))
  obtain ⟨lent, read, value, -⟩ := Library.ok_of_spec
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
      ({ start := m.offset, «end» := last } : core.ops.range.Range Usize) pay
      (by change m.offset.val ≤ last.val; omega) (by change last.val ≤ pay.length; omega))
  refine ⟨lent, ?_, ?_⟩
  · unfold Queue.options
    have none_ : ¬ k > m.len := by change ¬ m.len.val < k.val; omega
    simp only [options, Std.bind_ok, none_, ↓reduceIte, held.hpay, lastEq]
    exact read
  · rw [value, List.slice, lastVal]
    simp only [optionsHeld, optLen, datagram.entry, octetsOf, List.take_take]
    congr 1
    omega

#print axioms options_lent

end UdpLayerTop
