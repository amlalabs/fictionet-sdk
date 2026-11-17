import FictionetProtoLink
import Library
import LinkNdAddressFacts

open Aeneas Aeneas.Std Result
open fictionet_proto_link

namespace LinkNdValidate

def bodyView : ndp.Header → Link.Nd.Body
  | .RouterSolicitation => .rs
  | .RouterAdvertisement hop managed other lifetime reachable retrans =>
    .ra (if hop.val = 0 then none else some hop.val) managed other lifetime.val
      (if reachable.val = 0 then none else some reachable.val)
      (if retrans.val = 0 then none else some retrans.val)
  | .NeighborSolicitation target => .ns (LinkWire.ip6 target.val)
  | .NeighborAdvertisement router solicited overrides target =>
    .na router solicited overrides (LinkWire.ip6 target.val)
  | .Redirect target destination => .redirect (LinkWire.ip6 target.val) (LinkWire.ip6 destination.val)

def addressResult (header : ndp.Header) (envelope : ndp.Envelope) :
    core.result.Result Unit ndp.Error :=
  match header with
  | .RouterSolicitation => .Ok ()
  | .RouterAdvertisement .. =>
    if envelope.source.val / 2 ^ 118 = 1018 then .Ok () else .Err .Source
  | .NeighborSolicitation target =>
    if target.val / 2 ^ 120 = 255 then .Err .Target
    else if envelope.source.val = 0 ∧
        envelope.destination.val / 2 ^ 24 ≠ 20203800411157048776491156898303
      then .Err .Destination else .Ok ()
  | .NeighborAdvertisement _ solicited _ target =>
    if target.val / 2 ^ 120 = 255 then .Err .Target
    else if solicited = true ∧ envelope.destination.val / 2 ^ 120 = 255
      then .Err .SolicitedToMulticast else .Ok ()
  | .Redirect target destination =>
    if envelope.source.val / 2 ^ 118 ≠ 1018 then .Err .Source
    else if destination.val / 2 ^ 120 = 255 then .Err .Destination
    else if target.val / 2 ^ 118 ≠ 1018 ∧ target.val ≠ destination.val
      then .Err .Target else .Ok ()

theorem validate_header_total (header : ndp.Header) (envelope : ndp.Envelope) :
    ndp.validate_header header envelope = ok (addressResult header envelope) := by
  have h : ndp.validate_header header envelope ⦃ r => r = addressResult header envelope ⦄ := by
    cases header <;> unfold ndp.validate_header addressResult
    · simp
    all_goals
      step*
    all_goals simp_all [UScalar.eq_equiv, Nat.shiftRight_eq_div_pow]
  obtain ⟨r, hr, hv⟩ := Library.ok_of_spec h
  exact hv ▸ hr

#print axioms validate_header_total

theorem validate_header_accepts (header : ndp.Header) (envelope : ndp.Envelope) :
    ndp.validate_header header envelope = ok (.Ok ()) ↔
      LinkNdAddressFacts.AddressValid (bodyView header)
        (LinkWire.ip6 envelope.source.val) (LinkWire.ip6 envelope.destination.val) := by
  rw [validate_header_total]
  have bounded (x : U128) : x.val < 2 ^ 128 := by scalar_tac
  cases header <;>
    simp only [addressResult, bodyView, LinkNdAddressFacts.AddressValid,
      LinkNdAddressFacts.multicast _ (bounded _), LinkNdAddressFacts.linkLocal _ (bounded _),
      LinkNdAddressFacts.unspecified _ (bounded _), LinkNdAddressFacts.solicited _ (bounded _),
      LinkWire.ip6_injective (bounded _) (bounded _)] <;>
    split_ifs <;> simp_all
  all_goals tauto

#print axioms validate_header_accepts

theorem validate_header_complete (header : ndp.Header) (envelope : ndp.Envelope)
    (kind : Link.Nd.Kind) (ip : Link.Nd.IpFields) (data : Link.Bytes)
    (hbody : bodyView header = Link.Nd.bodyOf kind data)
    (hsource : ip.src = LinkWire.ip6 envelope.source.val)
    (hdestination : ip.dst = LinkWire.ip6 envelope.destination.val)
    (hfull : kind.fixedLen ≤ data.length) (hvalid : Link.Nd.commonBroken kind ip data = []) :
    ndp.validate_header header envelope = ok (.Ok ()) := by
  apply (validate_header_accepts header envelope).mpr
  rw [hbody, ← hsource, ← hdestination]
  exact LinkNdAddressFacts.commonBroken_address_valid kind ip data hfull hvalid

#print axioms validate_header_complete

end LinkNdValidate
