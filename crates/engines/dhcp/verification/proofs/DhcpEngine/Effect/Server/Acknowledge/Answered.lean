import DhcpEngine.Lemmas.Server.Lib

/-! # `acknowledge::State::answered`, the one place proofs read it

`answered pool key kind`: for a DHCPREQUEST in SELECTING state, the
offer row of the client (`offer_row`) for the requested address,
none for the other forms.

Form: branching (three outcomes). `AnsweredRun` has one constructor per
outcome and `answered_effect` is the iff; `answered_other`,
`answered_none` and `answered_some` build a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- A run of `answered`, one constructor per outcome. -/
inductive AnsweredRun (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) : server.receive.RequestKind →
    Option server.Offer → Prop
  /-- Not in SELECTING state: none. -/
  | other {kind : server.receive.RequestKind}
      (notSelecting : ∀ q a, kind ≠ .Selecting q a) :
      AnsweredRun inst s pool key kind none
  /-- In SELECTING state, `offer_row` finds no row: none. -/
  | none_row {q a : U32} {rows : Slice server.Offer}
      (view : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
        s.offers = ok rows)
      (row : server.table.offer_row rows s.offers_len pool key a = ok none) :
      AnsweredRun inst s pool key (.Selecting q a) none
  /-- In SELECTING state, `offer_row` finds row `j`: that offer. -/
  | found {q a : U32} {rows : Slice server.Offer} {j : Usize} {o : server.Offer}
      (view : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
        s.offers = ok rows)
      (row : server.table.offer_row rows s.offers_len pool key a = ok (some j))
      (read : Slice.index_usize rows j = ok o) :
      AnsweredRun inst s pool key (.Selecting q a) (some o)

/-- The effect lemma of `acknowledge::State::answered`. -/
theorem answered_effect (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (kind : server.receive.RequestKind)
    (r : Option server.Offer) :
    server.acknowledge.State.answered inst s pool key kind = ok r ↔
      AnsweredRun inst s pool key kind r := by
  unfold server.acknowledge.State.answered
  constructor
  · intro h
    cases kind <;> try simp only at h
    case Selecting q a =>
      obtain ⟨rows, hv, h⟩ := bind_ok_iff.1 h
      obtain ⟨o, ho, h⟩ := bind_ok_iff.1 h
      cases o with
      | none => cases ok_inj h; exact .none_row hv ho
      | some j =>
        obtain ⟨o1, hi, h⟩ := bind_ok_iff.1 h
        cases ok_inj h; exact .found hv ho hi
    all_goals cases ok_inj h; exact .other (by intro q a h; cases h)
  · intro hr
    cases hr with
    | other hk =>
      cases kind with
      | Selecting q a => exact absurd rfl (hk q a)
      | _ => rfl
    | none_row hv ho => simp only [hv, bind_ok, ho]
    | found hv ho hi => simp only [hv, bind_ok, ho, hi]

/-- `answered` of a request not in SELECTING state: none. -/
theorem answered_other (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (kind : server.receive.RequestKind)
    (h : ∀ q a, kind ≠ .Selecting q a) :
    server.acknowledge.State.answered inst s pool key kind = ok none :=
  (answered_effect inst s pool key kind none).mpr (.other h)

/-- `answered` in SELECTING state when `offer_row` finds no row: none. -/
theorem answered_none (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (q a : U32) (rows : Slice server.Offer)
    (href : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.offers = ok rows)
    (hr : server.table.offer_row rows s.offers_len pool key a = ok none) :
    server.acknowledge.State.answered inst s pool key (.Selecting q a) = ok none :=
  (answered_effect inst s pool key _ none).mpr (.none_row href hr)

/-- `answered` in SELECTING state when `offer_row` finds row `j`: that offer. -/
theorem answered_some (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (pool : Usize) (key : server.Key) (q a : U32) (rows : Slice server.Offer) (j : Usize)
    (href : core.convert.AsRef.as_ref inst.coreconvertAsRefSelf_OffersSliceOfferInst
      s.offers = ok rows)
    (hr : server.table.offer_row rows s.offers_len pool key a = ok (some j))
    (hj : j.val < rows.val.length) :
    server.acknowledge.State.answered inst s pool key (.Selecting q a) =
      ok (some rows.val[j.val]) :=
  (answered_effect inst s pool key _ _).mpr (.found href hr (index_ok rows j hj))

end DhcpServerAck
