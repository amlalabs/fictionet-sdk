import UdpLayer.Lemmas.QueueAt
import UdpLayer.Inv.Sim
import UdpLayer.Top.SendQueue

/-! # The IP options that a receive queue holds with a datagram

RFC 1122 4.1.3.2: "UDP MUST pass any IP option that it receives from the IP layer transparently to the application
layer." They are stored in front of the data, and `Queue.options` lends them. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_layer_udp
open UdpLayerSim UdpQueue

set_option autoImplicit false

namespace UdpLayerTop

/-- The IP options stored with the datagram `m`. -/
def optionsHeld (pay : List U8) (m : Meta) : List U8 := (octetsOf pay m).take (optionsOf m).val

/-- They are the same for two entries that stand for the same datagram. -/
theorem optionsHeld_same {pay pay' : List U8} {m m' : Meta} (same : waitingOf pay' m' = waitingOf pay m) :
    optionsHeld pay' m' = optionsHeld pay m := by
  obtain ⟨-, -, -, -, entry, octets⟩ := Waiting.mk.inj same
  simp only [optionsHeld, optionsOf, entry, octets]

/-- `Queue.options` of the oldest datagram lends its IP options. -/
theorem options_lent {M P : Type} {refM : core.convert.AsRef M (Slice Meta)} {mutM : core.convert.AsMut M (Slice Meta)}
    {refP : core.convert.AsRef P (Slice U8)} {mutP : core.convert.AsMut P (Slice U8)} {q : Queue M P} {m : Meta}
    {rest : List Meta} {met : Slice Meta} {pay : Slice U8} (held : View refM refP q (m :: rest) met pay)
    (kind : ∃ source sum k, DatagramAt m source sum k) :
    ∃ lent, Queue.options refM mutM refP mutP q m = ok lent ∧ lent.val = optionsHeld pay.val m := by
  obtain ⟨_, _, _, datagram⟩ := kind
  obtain ⟨lent, _, ran, -, value, -⟩ := data_view refM mutM refP mutP held List.mem_cons_self
    (by rw [optionsOf, datagram.entry]; exact datagram.options_le)
  exact ⟨lent, ran, value⟩

#print axioms options_lent

end UdpLayerTop
