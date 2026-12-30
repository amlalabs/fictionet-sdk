import DhcpEngine.Record.Address
import FictionetEngineDhcp.Groups.Client_choose
import DhcpEngine.Effect.Result

/-! # `Client::choose`, the one place proofs read it

Form: Run + iff (`ChooseRun`, `choose_effect`).

`choose` selects the offer in row 0 (RFC 2131 §4.4.1, SELECTING): a copy
of it (`OfferCopy`), REQUESTING with its 'xid', one try, the request timed
from now, the collection window closed; then the DHCPREQUEST selecting it
queued (`Client.emit`) and the first retransmission timed
(`Client.schedule_retry`). `choose_effect` states a run as `ChooseRun`. It is
the only proof that unfolds `Client.choose`. With no readable rows, the client
stays in selection and schedules a retry. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

variable {B M O Q V W S E : Type _}
  (asRef : core.convert.AsRef B (Slice U8)) (cl : core.clone.Clone B)
  (inst : Memory M B O Q V W S) (EInst : Entropy E)

/-- A copy of a row of the offer table (`Offer::clone` of a held offer). -/
inductive OfferCopy : Option (Offer B) → Option (Offer B) → Prop
  | none : OfferCopy none none
  | some {o o' : Offer B} (clone : Offer.Insts.CoreCloneClone.clone cl o = ok o') :
      OfferCopy (some o) (some o')

/-- The 'xid' a choice requests with: the offer's, or the client's with none. -/
def chooseXid (c : Client B M O Q V W S) (offer : Option (Offer B)) : U32 :=
  match offer with
  | none => c.xid
  | some o => o.message.reading.header.xid

/-- The server a choice selects: the offer's, `0.0.0.0` with none. -/
def chooseServer (offer : Option (Offer B)) : core.net.ip_addr.Ipv4Addr :=
  match offer with
  | none => DhcpAddress.unspecified
  | some o => o.server

/-- The address a choice requests: the offer's 'yiaddr', `0.0.0.0` with none. -/
def chooseAddress (offer : Option (Offer B)) : core.net.ip_addr.Ipv4Addr :=
  match offer with
  | none => DhcpAddress.unspecified
  | some o => DhcpAddress.addr o.message.reading.header.yiaddr

/-- A run of `Client::choose`. -/
inductive ChooseRun (c : Client B M O Q V W S) (entropy : E) :
    Client B M O Q V W S → Prop
  | empty {rows : Slice (Option (Offer B))} {next : Client B M O Q V W S}
      (view : inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst.as_ref c.offers = ok rows)
      (zero : rows.val.length = 0)
      (retry : Client.schedule_retry asRef cl inst EInst
        { c with choose_at := none, phase := .Selecting, offer_count := 0#usize } entropy = ok next) :
      ChooseRun c entropy next
  | run {rows : Slice (Option (Offer B))} {o offer : Option (Offer B)}
      {c₁ c₂ : Client B M O Q V W S}
      (view : inst.coreconvertAsRefSelf_OffersSliceOptionOfferInst.as_ref c.offers = ok rows)
      (index : Slice.index_usize rows 0#usize = ok o)
      (copy : OfferCopy cl o offer)
      (emit : Client.emit asRef cl inst
        { c with choose_at := none, phase := Phase.Requesting, xid := chooseXid c offer,
                 tries := 1#u64, request_at := c.now, chosen := offer }
        (Kind.Select (chooseXid c offer) (chooseServer offer) (chooseAddress offer)) = ok c₁)
      (retry : Client.schedule_retry asRef cl inst EInst c₁ entropy = ok c₂) :
      ChooseRun c entropy c₂

/-- The effect lemma of `Client::choose`. -/
theorem choose_effect (c : Client B M O Q V W S) (entropy : E)
    (c' : Client B M O Q V W S) :
    Client.choose asRef cl inst EInst c entropy = ok c' ↔
      ChooseRun asRef cl inst EInst c entropy c' := by
  unfold Client.choose
  simp only [DhcpAddress.unspecified_eq, DhcpAddress.from_bits_eq, bind_ok]
  constructor
  · intro h
    obtain ⟨rows, view, h⟩ := bind_eq_ok.mp h
    simp only [core.slice.Slice.is_empty, Slice.length, bind_ok, decide_eq_true_eq] at h
    split at h
    · exact .empty view (by assumption) h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    obtain ⟨offer, hoff, h⟩ := bind_eq_ok.mp h
    have hc : OfferCopy cl o offer := by
      cases o with
      | none => rw [← ok_inj hoff]; exact .none
      | some o1 =>
        obtain ⟨o2, h2, hoff⟩ := bind_eq_ok.mp hoff
        rw [← ok_inj hoff]
        exact .some h2
    obtain ⟨p, hp, h⟩ := bind_eq_ok.mp h
    have hp' : p = (offer, chooseXid c offer, chooseServer offer, chooseAddress offer) := by
      cases offer <;> exact (ok_inj hp).symm
    subst hp'
    obtain ⟨c₁, he, h⟩ := bind_eq_ok.mp h
    exact .run view ho hc he h
  · intro run
    cases run with
    | empty view zero retry =>
      simpa only [view, bind_ok, core.slice.Slice.is_empty, Slice.length, zero,
        decide_true, ↓reduceIte] using retry
    | @run rows o offer c₁ c₂ view ho hc he h =>
      have nonempty : rows.val.length ≠ 0 := by
        intro empty
        simp [Slice.index_usize, List.eq_nil_of_length_eq_zero empty] at ho
      simp only [view, bind_ok, core.slice.Slice.is_empty, Slice.length, decide_eq_true_eq,
        nonempty, ↓reduceIte]
      refine bind_eq_ok.mpr ⟨o, ho, bind_eq_ok.mpr ⟨offer, ?_, bind_eq_ok.mpr
        ⟨(offer, chooseXid c offer, chooseServer offer, chooseAddress offer), ?_,
          bind_eq_ok.mpr ⟨c₁, he, h⟩⟩⟩⟩
      · cases hc with
        | none => rfl
        | some h2 => exact bind_eq_ok.mpr ⟨_, h2, rfl⟩
      · cases offer <;> rfl

end DhcpEffect
