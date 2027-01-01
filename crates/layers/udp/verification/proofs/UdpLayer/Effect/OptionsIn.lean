import DatagramsInterface.Lemmas.Read
import FictionetInterfaceDatagrams.Groups.DatagramSharedASliceU8_datagram_options
import CodecMeaning.Pull
import RfcFormUdpReading

/-! # `options_in`, the one place proofs read it

`options_in d` lends the IP options that stand in the packet of `d`. -/

open Aeneas Aeneas.Std Result
open fictionet_interface_datagrams

set_option autoImplicit false

namespace UdpEffect

/-- The carrier's projection of the option bytes accompanying this datagram. -/
abbrev options_in := DatagramSharedASliceU8.datagram_options

/-- It always answers, with octets of the packet. -/
theorem options_in_eq (d : Datagram (Slice U8)) :
    options_in d = ok (DatagramsEffect.withinSlice d.packet (UScalar.cast .Usize d.options_start)
      (core.num.Usize.saturating_sub (UScalar.cast .Usize d.start) (UScalar.cast .Usize d.options_apart))) := by
  unfold options_in DatagramSharedASliceU8.datagram_options
  simp only [lift, bind_ok]
  exact DatagramsEffect.within_eq ..

end UdpEffect
