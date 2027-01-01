import IpLayer.Inv.Six
import IpLayer.Lemmas.Host.OnLink6

/-! # The network of a configured IPv6 address, before the test of the address ends

Runs of `Configured6::on_link` for one address the link has said nothing of, beside what `rfc/ip`
says (`Hosts.now`). A rule that reads only the networks of the addresses the host holds, or a
prefix one bit longer or shorter, says otherwise. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_ip FictionetSpec.Ip FictionetSpec.Ip.Host
open IpLayerHost IpLayerSend

set_option autoImplicit false

namespace IpLayerAcceptance.Runs

/-- 2001:db8:0:2::5 with the prefix `length`, configured and not reported on. -/
def untested (length : U8) : Configured6 where
  addresses := Array.make 8#usize
    (⟨0x20010db8000000020000000000000005#u128, length⟩ :: List.replicate 7 ⟨0#u128, 0#u8⟩)
  len := 1#usize
  assigned := Array.make 8#usize (List.replicate 8 false)
  deprecated := Array.make 8#usize (List.replicate 8 false)
  refused := Array.make 8#usize (List.replicate 8 false)
  duplicate := Array.make 8#usize (List.replicate 8 false)
  gateway := 0#u128
  router := 0#u128
  changes := 0#u64

/-- 2001:db8:0:2::, the first address of the network with a prefix of 64. -/
def first : U128 := 0x20010db8000000020000000000000000#u128

/-- The last address of that network. -/
def last : U128 := 0x20010db800000002ffffffffffffffff#u128

/-- The address before that network. -/
def before : U128 := 0x20010db800000001ffffffffffffffff#u128

/-- The address after that network. -/
def after : U128 := 0x20010db8000000030000000000000000#u128

/-- The code: with a prefix of 64 the two ends of the network are on the link and the addresses next
to them are not; with 128 only the address itself is; with 0 every address is. -/
example :
    Configured6.on_link (untested 64#u8) first = ok true ∧
    Configured6.on_link (untested 64#u8) last = ok true ∧
    Configured6.on_link (untested 64#u8) before = ok false ∧
    Configured6.on_link (untested 64#u8) after = ok false ∧
    Configured6.on_link (untested 128#u8) 0x20010db8000000020000000000000005#u128 = ok true ∧
    Configured6.on_link (untested 128#u8) 0x20010db8000000020000000000000004#u128 = ok false ∧
    Configured6.on_link (untested 0#u8) 0#u128 = ok true := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact (on_link_run _ _).trans (congrArg ok (by decide +kernel))

/-- The same as `rfc/ip` reads it, in every host with that address configured, whatever addresses it
holds, that has no other network on the link. -/
theorem untested_network (hosts : Whole.Hosts) (q : Whole.State)
    (none : ∀ held router4 router6 loopback timeout a, (hosts.hostAt held router6 router4
      loopback timeout).onLink6 a = false)
    (configured : q.six.configured = configuredOf (untested 64#u8)) :
    (hosts.now q).onLink6 (natBytes 16 first.val) = true ∧
    (hosts.now q).onLink6 (natBytes 16 last.val) = true ∧
    (hosts.now q).onLink6 (natBytes 16 before.val) = false ∧
    (hosts.now q).onLink6 (natBytes 16 after.val) = false := by
  simp only [Whole.Hosts.now, none, configured, Bool.false_or]
  decide +kernel

/-- The rule of the held addresses alone says the first and the last address of the network are not on
the link: the host holds no address. -/
example (gateway4 : U32) (gateway6 : U128) (hop : U8) (mtu : Usize) (timeout : U64) (loopback : Bool)
    (a : List UInt8) :
    (RfcFormIpReading.ipHostOf gateway4 gateway6 hop mtu timeout loopback [] [] [] []).onLink6 a = false := rfl

/-- A prefix one bit shorter takes in the address after the network or the one before it, and one bit
longer leaves out its last address. -/
example :
    (Whole.onPrefix6 (natBytes 16 after.val) (natBytes 16 first.val, 63) = true ∨
      Whole.onPrefix6 (natBytes 16 before.val) (natBytes 16 first.val, 63) = true) ∧
    Whole.onPrefix6 (natBytes 16 last.val) (natBytes 16 first.val, 65) = false := by
  decide +kernel

end IpLayerAcceptance.Runs
