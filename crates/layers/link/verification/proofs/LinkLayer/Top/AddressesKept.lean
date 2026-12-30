import LinkLayer.Effect.Entry.Deferred
import LinkLayer.Effect.Learn
import LinkLayer.Effect.Refused
import LinkLayer.Effect.SetReceiveLimit
import LinkLayer.Lemmas.Arp.Clock
import LinkLayer.Lemmas.Arp.Hint.Header
import LinkLayer.Top.Address4
import LinkLayer.Top.Called
import LinkLayer.Top.Hardware
import LinkLayer.Top.WantRetry

/-! # Only `Link::address4` changes the IPv4 addresses

Each other call the stack makes of a link leaves the list of its IPv4 addresses as it is, in its order
(`addressParts`). -/

open Aeneas Aeneas.Std Result fictionet_layer_link
open LinkEffect LinkLayerState LinkLayerArp

set_option autoImplicit false

namespace LinkLayerTop.AddressesKept

variable {lm : _root_.Link.Calls.LinkMemory}

variable {a b : lm.State} {now : U64} {out out' : Slice U8}

/-- So the list is the same. -/
theorem held4_eq (same : addressParts b = addressParts a) : LinkAddress4.held4 b = LinkAddress4.held4 a :=
  congrArg (fun parts => parts.1.val.take parts.2.val) same

private theorem of_keeper
    (kept : ∀ {P : lm.State → Prop}, Keeper P (moved := False) → P a → P b) : addressParts b = addressParts a :=
  kept (addressKeeper fun same old => same.trans old) rfl

theorem advance (ran : Link.advance lm.mem a now = ok b) : addressParts b = addressParts a :=
  of_keeper fun K held => K.advanced held ran

theorem arrive {below answer} (ran : lm.takes.arrive a now below = ok (answer, b)) : addressParts b = addressParts a :=
  of_keeper fun K held => arrive_preserves K held ran

theorem refused {why} (ran : lm.takes.refused a now why = ok b) : addressParts b = addressParts a := by
  rw [← Library.ok_inj ((refused_eq lm.mem a now why).symm.trans ran)]

theorem pull {answer} (ran : lm.takes.pull a now = ok (answer, b)) : addressParts b = addressParts a :=
  of_keeper fun K held => pull_preserves K held ran

theorem prepare {answer} (ran : lm.layer.prepare a now = ok (answer, b)) : addressParts b = addressParts a :=
  of_keeper fun K held => prepare_preserves K.sending held ran

theorem emit (ran : lm.layer.emit a now out = ok (b, out')) : addressParts b = addressParts a :=
  of_keeper fun K held => emit_preserves K.sending held ran

theorem unsent {why} (ran : lm.layer.unsent a now why = ok b) : addressParts b = addressParts a :=
  of_keeper fun K held => unsent_preserves (why := why) K.sending held ran

theorem deferred (ran : lm.layer.deferred a now = ok b) : addressParts b = addressParts a :=
  of_keeper fun K held => deferred_preserves K held ran

theorem unblocked (ran : lm.layer.unblocked a = ok b) : addressParts b = addressParts a :=
  of_keeper fun K held => unblocked_preserves K held ran

theorem want {request} (ran : lm.layer.want a now request = ok b) : addressParts b = addressParts a :=
  of_keeper fun K held => want_preserves K.sending held ran

theorem want_retry {request answer} (ran : lm.layer.want_retry a now request = ok (answer, b)) :
    addressParts b = addressParts a :=
  want (want_of_want_retry lm.mem ran)

theorem header {request answer} (ran : lm.layer.header a request = ok (answer, b)) :
    addressParts b = addressParts a := by
  rw [header_frame lm.mem ran]; rfl

theorem send_to {request answer} (ran : Link.send_to lm.mem a request = ok (answer, b)) :
    addressParts b = addressParts a :=
  header (header_of_send_to lm.mem _ _ _ _ ran).choose_spec

theorem wrap {request} (ran : lm.layer.wrap a now request out = ok (b, out')) : addressParts b = addressParts a :=
  of_keeper fun K held => wrap_preserves K.sending held ran

theorem wrap_resolved {request mac} (ran : Link.wrap_resolved lm.mem a now request mac out = ok (b, out')) :
    addressParts b = addressParts a :=
  of_keeper fun K held => wrap_resolved_preserves K.sending held ran

theorem learn {address mac insert announced merged}
    (ran : Link.learn lm.mem a address mac now insert announced = ok (merged, b)) : addressParts b = addressParts a :=
  addresses_of_clockParts (merge_clockParts (merge_of_learn ran))

theorem request {request} (ran : discovery.Link.request lm.mem a now request = ok b) : addressParts b = addressParts a :=
  of_keeper fun K held => K.step held (request_step_kept ran)

theorem set_ipv4_broadcasts {broadcasts} (ran : Link.set_ipv4_broadcasts lm.mem a broadcasts = ok b) :
    addressParts b = addressParts a := by
  rw [set_ipv4_broadcasts_frame ran]; rfl

theorem set_hardware_addr {address taken} (ran : Link.set_hardware_addr lm.mem a address = ok (taken, b)) :
    addressParts b = addressParts a := by
  rw [LinkHardware.set_hardware_addr_spec, ok.injEq] at ran
  split at ran
  · split at ran <;> cases ran <;> rfl
  all_goals cases ran; rfl

theorem set_receive_limit {limit} (ran : Link.set_receive_limit lm.mem a limit = ok b) :
    addressParts b = addressParts a := by
  have keep := set_receive_limit_keeps_parts lm.mem ran
  rw [addressParts, keep.addresses, keep.addresses_len, addressParts]

end LinkLayerTop.AddressesKept
