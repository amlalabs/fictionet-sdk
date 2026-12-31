import DhcpEngine.Lemmas.Server.Lib

/-! # `notice::State::offered_to`, the one place proofs read it

`offered_to request interface address`: `false` when the request's network
(`receive::net_of`) is on no pool (`config::pool_of`), its client identifier
is longer than a key keeps (`KEY_BYTES_MAX`), or no offer of `address` is on
record (`table::offer_of`); else whether the first offer of it is on the
client's pool row to the client's key (`table::same_key`, `Request::key`).

Form: branching (four outcomes). `OfferedRun` has one constructor per
outcome and `offered_to_effect` is the iff; `offered_to_none`,
`offered_to_long`, `offered_to_no_offer` and `offered_to_offer` build a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerNotice

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `offered_to`, one constructor per outcome. -/
inductive OfferedRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface a : U32) : Bool → Prop
  /-- The network is on no pool. -/
  | no_pool {x : U32} (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok none) :
      OfferedRun inst s config r iface a false
  /-- The client identifier is longer than a key keeps. -/
  | long {x : U32} {p : Usize} (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok (some p))
      (tooLong : r.client_id.length > server.KEY_BYTES_MAX) :
      OfferedRun inst s config r iface a false
  /-- No offer of the address is on record. -/
  | no_offer {x : U32} {p : Usize} {sj : Slice U8} {k : server.Key} {so : Slice server.Offer}
      (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok (some p))
      (fits : ¬ r.client_id.length > server.KEY_BYTES_MAX)
      (joined : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        s.joined = ok sj)
      (key : server.request.Request.key r sj = ok k)
      (offers : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
        s.offers = ok so)
      (none_ : server.table.offer_of so s.offers_len a = ok none) :
      OfferedRun inst s config r iface a false
  /-- The first offer of the address is row `i`: whether it is on pool row
  `p` to key `k`. -/
  | offer {x : U32} {p i : Usize} {sj : Slice U8} {k : server.Key} {so : Slice server.Offer}
      {o : server.Offer} {b : Bool}
      (net : server.receive.net_of r iface = ok x)
      (pool : server.config.pool_of config.pools x = ok (some p))
      (fits : ¬ r.client_id.length > server.KEY_BYTES_MAX)
      (joined : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
        s.joined = ok sj)
      (key : server.request.Request.key r sj = ok k)
      (offers : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
        s.offers = ok so)
      (first : server.table.offer_of so s.offers_len a = ok (some i))
      (read : Slice.index_usize so i = ok o) (same : server.table.same_key o.key k = ok b) :
      OfferedRun inst s config r iface a (decide (o.pool = p) && b)

/-- The effect lemma of `notice::State::offered_to`. -/
theorem offered_to_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface a : U32) (v : Bool) :
    server.notice.State.offered_to inst s config r iface a = ok v ↔ OfferedRun inst s config r iface
        a v := by
  unfold server.notice.State.offered_to
  constructor
  · intro h
    obtain ⟨x, hx, h⟩ := bind_ok_iff.1 h
    obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
    cases o with
    | none => cases ok_inj h; exact .no_pool hx ho
    | some p =>
      simp only at h
      by_cases hl : r.client_id.length > server.KEY_BYTES_MAX
      · simp only [hl, ↓reduceIte] at h
        cases ok_inj h; exact .long hx ho hl
      · simp only [hl, ↓reduceIte] at h
        obtain ⟨sj, hj, h⟩ := bind_ok_iff.1 h
        obtain ⟨k, hk, h⟩ := bind_ok_iff.1 h
        obtain ⟨so, hs, h⟩ := bind_ok_iff.1 h
        obtain ⟨f, hf, h⟩ := bind_ok_iff.1 h
        cases f with
        | none => cases ok_inj h; exact .no_offer hx ho hl hj hk hs hf
        | some i =>
          simp only at h
          obtain ⟨o2, hi, h⟩ := bind_ok_iff.1 h
          obtain ⟨b, hb, h⟩ := bind_ok_iff.1 h
          cases ok_inj h; exact .offer hx ho hl hj hk hs hf hi hb
  · intro hr
    cases hr with
    | no_pool hx ho => rw [hx, bind_ok, ho, bind_ok]
    | long hx ho hl =>
      rw [hx, bind_ok, ho, bind_ok]
      simp only [hl, ↓reduceIte]
    | no_offer hx ho hl hj hk hs hf =>
      rw [hx, bind_ok, ho, bind_ok]
      simp only [hl, ↓reduceIte, hj, bind_ok, hk, hs, hf]
    | offer hx ho hl hj hk hs hf hi hb =>
      rw [hx, bind_ok, ho, bind_ok]
      simp only [hl, ↓reduceIte, hj, bind_ok, hk, hs, hf, hi, hb]

/-- `offered_to` of a network on no pool. -/
theorem offered_to_none (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface a : U32) {x : U32}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok none) :
    server.notice.State.offered_to inst s config r iface a = ok false :=
  (offered_to_effect inst s config r iface a false).mpr (.no_pool hx ho)

/-- `offered_to` of a client identifier longer than a key keeps. -/
theorem offered_to_long (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface a : U32) {x : U32} {p : Usize}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok (some p))
    (hl : r.client_id.length > server.KEY_BYTES_MAX) :
    server.notice.State.offered_to inst s config r iface a = ok false :=
  (offered_to_effect inst s config r iface a false).mpr (.long hx ho hl)

/-- `offered_to` of an address with no offer on record. -/
theorem offered_to_no_offer (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface a : U32) {x : U32} {p : Usize} {sj : Slice U8}
    {k : server.Key} {so : Slice server.Offer}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok (some p))
    (hl : ¬ r.client_id.length > server.KEY_BYTES_MAX)
    (hj : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      s.joined = ok sj)
    (hk : server.request.Request.key r sj = ok k)
    (hs : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.offers = ok so)
    (hf : server.table.offer_of so s.offers_len a = ok none) :
    server.notice.State.offered_to inst s config r iface a = ok false :=
  (offered_to_effect inst s config r iface a false).mpr (.no_offer hx ho hl hj hk hs hf)

/-- `offered_to` of an address whose first offer on record is row `i`:
whether that offer is on pool row `p` to key `k`. -/
theorem offered_to_offer (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (r : server.request.Request) (iface a : U32) {x : U32} {p i : Usize} {sj : Slice U8}
    {k : server.Key} {so : Slice server.Offer} {o : server.Offer} {b : Bool}
    (hx : server.receive.net_of r iface = ok x)
    (ho : server.config.pool_of config.pools x = ok (some p))
    (hl : ¬ r.client_id.length > server.KEY_BYTES_MAX)
    (hj : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_JoinedSliceU8Inst
      s.joined = ok sj)
    (hk : server.request.Request.key r sj = ok k)
    (hs : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.offers = ok so)
    (hf : server.table.offer_of so s.offers_len a = ok (some i))
    (hi : Slice.index_usize so i = ok o) (hb : server.table.same_key o.key k = ok b) :
    server.notice.State.offered_to inst s config r iface a = ok (decide (o.pool = p) && b) :=
  (offered_to_effect inst s config r iface a _).mpr (.offer hx ho hl hj hk hs hf hi hb)

end DhcpServerNotice
