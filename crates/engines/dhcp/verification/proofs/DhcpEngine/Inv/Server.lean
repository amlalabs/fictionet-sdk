import DhcpEngine.Lemmas.Server.CfgOk

/-! # What the server keeps true between calls

`Inv inst config s`, of the state `s` of a server on `config`: a sound
configuration, a clock no later than `LIMIT`, table lengths within
their arenas, binding rows the server writes (on a pool, a key it can hold,
parameters inside their octets and of configuration codes only, an expiry whose seconds left fit the
32-bit lease time field, an option 43 value encapsulated when the configuration says option 43
holds several items), at most one binding per scoped client key, at
most one held offer and one declined row per address, no declined row
marked after the clock, a joined-value arena of at least `JOINED_BYTES`
octets, and a declined arena of one row per pool address and
`declined_outside_max` more, no more of whose rows in use than that hold
addresses outside every pool. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView
open DhcpAddress (num)

namespace DhcpServerInv

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- The binding rows in use. -/
def rowsOf (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    List server.Binding :=
  (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).take
    s.bindings_len.val

/-- The held offers in use. -/
def offersOf (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    List server.Offer :=
  (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).take s.offers_len.val

/-- The declined rows in use. -/
def declinedOf (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    List server.Declined :=
  (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).take
    s.declined_len.val

/-- The places arena slice. -/
def placesOf (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) :
    List server.places.Place :=
  viewOf inst.coreconvertAsRefSelf_PlacesSlicePlaceInst s.places

/-- Row `i` is a pool address row or one of the two list heads of a pool. -/
def inPlaces (sum heads n i : Nat) : Prop :=
  i < sum ∨ (heads ≤ i ∧ i < heads + 2 * n)

/-- Every pool row and list head links only to pool rows and list heads. -/
def LinkedIn (sum heads n : Nat) (pl : List server.places.Place) : Prop :=
  ∀ i (hi : i < pl.length), inPlaces sum heads n i →
    inPlaces sum heads n (pl[i]'hi).prev.val ∧ inPlaces sum heads n (pl[i]'hi).next.val

/-- Whether a binding row is a live lease at second `now`. -/
def rowActive (b : server.Binding) (now : Nat) : Bool :=
  match b.state with
  | .Released => false
  | .Live => match b.expires_s with
    | none => true
    | some t => decide (now < t.val)

/-- The places arena holds a row for every pool address before the heads, two
list heads per pool after them, and every pool row and list head links only to
pool rows and list heads. -/
structure PlacesGeom (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) :
    Prop where
  sum : poolSum config.pools.val ≤ s.heads.val
  len : s.heads.val + 2 * config.pools.val.length ≤ (placesOf inst s).length
  links : LinkedIn (poolSum config.pools.val) s.heads.val config.pools.val.length
    (placesOf inst s)

/-- Each pool address's recorded and live counters in the places arena are
bounded by the corresponding counts of binding rows in `rowsOf`. -/
structure PlacesCounts (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) :
    Prop where
  recorded : ∀ (a : U32) (f : server.places.Found),
    server.places.find config.pools a = ok (some f) →
    ∀ (hr : f.row.val < (placesOf inst s).length),
      ((placesOf inst s)[f.row.val]'hr).recorded.val ≤
        (rowsOf inst s).countP (fun b => decide (num b.address = a))
  live : ∀ (a : U32) (f : server.places.Found),
    server.places.find config.pools a = ok (some f) →
    ∀ (hr : f.row.val < (placesOf inst s).length),
      ((placesOf inst s)[f.row.val]'hr).live.val ≤
        (rowsOf inst s).countP (fun b => decide (num b.address = a) && rowActive b (nowOf s))

/-- An option 43 value encoded as "Encapsulated vendor-specific options"
(RFC 2132 §8.4), the reading `Dhcp.VendorEncapsulationShould` asks for:
it scans as an options field with no option running past its end, and does
not begin with the magic cookie. -/
def VendorEnc (v : Dhcp.Bytes) : Prop :=
  (Dhcp.scan v).stop ≠ .overrun ∧ v.take 4 ≠ Dhcp.cookie

/-- A binding row the server writes, at clock `now` (seconds). -/
structure RowOk (config : server.config.Config) (now : Nat) (b : server.Binding) : Prop where
  pool : b.pool.val < config.pools.val.length
  key : b.key.length.val ≤ 255
  hardware : b.hardware.length.val ≤ 16
  count : b.params.count.val ≤ 154
  entries : ∀ e ∈ b.params.entries.val.take b.params.count.val,
    e.start.val + e.length.val ≤ 308
  codes : ∀ e ∈ b.params.entries.val.take b.params.count.val,
    Dhcp.isConfigParam (oct e.code) = true
  expiry : ∀ t, b.expires_s = some t → t.val < now + 4294967295
  /-- With several items in option 43, a stored option 43 value is
  encapsulated (RFC 2132 §8.4). -/
  vendor : config.rules.several_vendor_items = true → ∀ v, paramsOf b.params 43 = some v → VendorEnc
      v

/-- An offer row the server writes: on a pool, a key it can hold, the
parameters of the offer inside their octets and of configuration codes
only, and a lease of at least a second the wire carries as itself. -/
structure OfferOk (config : server.config.Config) (o : server.Offer) : Prop where
  pool : o.pool.val < config.pools.val.length
  key : o.key.length.val ≤ 255
  hardware : o.hardware.length.val ≤ 16
  count : o.params.count.val ≤ 154
  entries : ∀ e ∈ o.params.entries.val.take o.params.count.val,
    e.start.val + e.length.val ≤ 308
  codes : ∀ e ∈ o.params.entries.val.take o.params.count.val,
    Dhcp.isConfigParam (oct e.code) = true
  lease : DhcpServerReplyCfg.LeaseOk (leaseOf o.lease_s)

/-- The invariant. -/
structure Inv (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) : Prop where
  sound : DhcpServerReplyCfg.CfgOk config
  now : s.now_ms.val ≤ 2 ^ 62
  blen : s.bindings_len.val ≤
    (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.bindings).length
  olen : s.offers_len.val ≤
    (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers).length
  dlen : s.declined_len.val ≤
    (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length
  rows : ∀ b ∈ rowsOf inst s, RowOk config (nowOf s) b
  offers : ∀ o ∈ offersOf inst s, OfferOk config o
  keys : (rowsOf inst s).Pairwise
    (fun a b => scopedOf config.pools.val a.pool a.key ≠ scopedOf config.pools.val b.pool b.key)
  offerAddrs : (offersOf inst s).Pairwise (fun a b => a.address ≠ b.address)
  declAddrs : (declinedOf inst s).Pairwise (fun a b => a.address ≠ b.address)
  /-- No address is marked not available after the clock: `State::restore`
  refuses a restored row in the future, `mark_declined` writes the clock,
  and the clock never goes back (`table::probation_over` computes
  `now_s - d.at_s` before it tests `d.at_s <= now_s`). -/
  declTimes : ∀ d ∈ declinedOf inst s, d.at_s.val ≤ nowOf s
  joined : 196521 ≤ (viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst s.joined).length
  outsideMax : s.declined_outside_max.val + poolCount config.pools.val =
    (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.declined).length
  outsideRows : (declinedOf inst s).countP (fun d => outside config.pools.val
    (ip (num d.address))) ≤
    s.declined_outside_max.val
  placesGeom : PlacesGeom inst s config
  placesCounts : PlacesCounts inst s config

end DhcpServerInv
