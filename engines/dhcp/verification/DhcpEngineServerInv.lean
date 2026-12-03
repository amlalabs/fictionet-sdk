import DhcpEngineServerView

/-! # What the server keeps true between calls

`Inv inst config s`: the state `s` holds the configuration its constructor
took and found sound, a clock no later than `LIMIT`, table lengths within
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

namespace DhcpServerInv

/-- The binding rows in use. -/
def rowsOf {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    List server.Binding :=
  (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).take
    s.bindings_len.val

/-- The held offers in use. -/
def offersOf {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    List server.Offer :=
  (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).take s.offers_len.val

/-- The declined rows in use. -/
def declinedOf {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (s : server.Server M B O D Pl J) :
    List server.Declined :=
  (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).take
    s.declined_len.val

/-! The equation lemmas of `rowsOf`, `offersOf` and `declinedOf` are made
here, where the definitions are, so two modules that each unfold one can be
imported together (a lemma made in both is a clash on import). -/

theorem rowsOf_def {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) :
    rowsOf inst s = (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst
      s.arenas.bindings).take s.bindings_len.val :=
  rowsOf.eq_1 inst s

theorem offersOf_def {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) :
    offersOf inst s = (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.arenas.offers).take s.offers_len.val :=
  offersOf.eq_1 inst s

theorem declinedOf_def {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)
    (s : server.Server M B O D Pl J) :
    declinedOf inst s = (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst
      s.arenas.declined).take s.declined_len.val :=
  declinedOf.eq_1 inst s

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
  count : b.params.count.val ≤ 154
  entries : ∀ e ∈ b.params.entries.val.take b.params.count.val,
    e.start.val + e.length.val ≤ 308
  codes : ∀ e ∈ b.params.entries.val.take b.params.count.val,
    Dhcp.isConfigParam (oct e.code) = true
  expiry : ∀ t, b.expires_s = some t → t.val < now + 4294967295
  /-- With several items in option 43, a stored option 43 value is
  encapsulated (RFC 2132 §8.4). -/
  vendor : config.vendor_items = .Several → ∀ v, paramsOf b.params 43 = some v → VendorEnc v

/-- An offer row the server writes: on a pool, a key it can hold, the
parameters of the offer inside their octets and of configuration codes
only, and a lease of at least a second the wire carries as itself. -/
structure OfferOk (config : server.config.Config) (o : server.Offer) : Prop where
  pool : o.pool.val < config.pools.val.length
  key : o.key.length.val ≤ 255
  count : o.params.count.val ≤ 154
  entries : ∀ e ∈ o.params.entries.val.take o.params.count.val,
    e.start.val + e.length.val ≤ 308
  codes : ∀ e ∈ o.params.entries.val.take o.params.count.val,
    Dhcp.isConfigParam (oct e.code) = true
  leaseZero : o.lease ≠ .Seconds 0#u32
  leaseMax : o.lease ≠ .Seconds 4294967295#u32

/-- The invariant. -/
structure Inv {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J) (config : server.config.Config)
    (s : server.Server M B O D Pl J) : Prop where
  cfg : s.config = config
  sound : server.config.sound config = ok true
  now : s.now_ms.val ≤ 2 ^ 62
  blen : s.bindings_len.val ≤
    (viewOf inst.coreconvertAsRefSelf_BindingsSliceBindingInst s.arenas.bindings).length
  olen : s.offers_len.val ≤
    (viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.arenas.offers).length
  dlen : s.declined_len.val ≤
    (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).length
  rows : ∀ b ∈ rowsOf inst s, RowOk config (nowOf s) b
  offers : ∀ o ∈ offersOf inst s, OfferOk config o
  keys : (rowsOf inst s).Pairwise
    (fun a b => scopedOf config.pools.val a.pool a.key ≠ scopedOf config.pools.val b.pool b.key)
  offerAddrs : (offersOf inst s).Pairwise (fun a b => a.address ≠ b.address)
  declAddrs : (declinedOf inst s).Pairwise (fun a b => a.address ≠ b.address)
  /-- No address is marked not available after the clock: `Server::new`
  refuses a restored row in the future, `mark_declined` writes the clock,
  and the clock never goes back (`table::probation_over` computes
  `now_s - d.at_s` before it tests `d.at_s <= now_s`). -/
  declTimes : ∀ d ∈ declinedOf inst s, d.at_s.val ≤ nowOf s
  joined : 196521 ≤ (viewOf inst.coreconvertAsRefSelf_JoinedSliceU8Inst s.arenas.joined).length
  outsideMax : s.declined_outside_max.val + poolCount config.pools.val =
    (viewOf inst.coreconvertAsRefSelf_DeclinedSliceDeclinedInst s.arenas.declined).length
  outsideRows : (declinedOf inst s).countP (fun d => outside config.pools.val (ip d.address)) ≤
    s.declined_outside_max.val

end DhcpServerInv
