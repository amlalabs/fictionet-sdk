import RfcFormIpHost.State
import StackProofs.Acceptance.Wire

/-! # The IP options of a UDP socket

"An application MUST be able to specify IP options to be sent in its UDP datagrams" (RFC 1122 4.1.3.2). A program makes
them with `Ipv4Options::new`, which takes only what a datagram may carry. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open fictionet_layer_ip.options4 (SendOptions OptionsError)

set_option autoImplicit false

namespace StackAccept

def bytes (octets : List U8) : List UInt8 := octets.map fun b => ⟨b.bv⟩

/-- The octets of IPv4 options, with their padding. -/
def ipOptionOctets (options : SendOptions) : List U8 := options.options.octets.val.take options.options.len.val

/-- "The internet header padding is used to ensure that the internet header ends on a 32 bit boundary. The padding is
zero" (RFC 791 3.1). -/
def padded (options : List U8) : List U8 :=
  options ++ List.replicate ((options.length + 3) / 4 * 4 - options.length) 0#u8

/-- What `Ipv4Options::new` answers for `octets`: options with these octets when a datagram may carry them, or else why not. -/
def NewIpOptions (octets : List U8) : core.result.Result SendOptions OptionsError → Prop
  | .Ok options => ipOptionOctets options = padded octets ∧
      FictionetSpec.Ip.Host.Whole.OptionsSendable (bytes (padded octets))
  | .Err .TooLong => 40 < octets.length
  | .Err .Invalid => octets.length ≤ 40 ∧ ¬ FictionetSpec.Ip.Host.Whole.OptionsSendable (bytes (padded octets))
  | .Err .NoRoomForTime => octets.length ≤ 40 ∧ ¬ FictionetSpec.Ip.Host.Whole.OptionsSendable (bytes (padded octets)) ∧
      FictionetSpec.Ip.Host.Whole.TimeWithoutRoom (bytes (padded octets))

end StackAccept
