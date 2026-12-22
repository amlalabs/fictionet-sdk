import FictionetEngineDhcp.Groups.server_quota_other_offer
import CoreProofs.Lemmas.Loop.For
import FictionetEngineDhcp.Groups.server_quota_other_offers_loop

/-! # `quota::other_offers`, the one place proofs read it

`other_offers rows len now_ms pool key hw`: counts the rows below `len` that
satisfy `other_offer`.

Form: fold loop (`Loop.LoopFold` over `OtherOffersStep`). `other_offers_effect`
is the only proof that unfolds `server.quota.other_offers` or
`server.quota.other_offers_loop`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerQuota

/-- One round of `quota::other_offers` at row `i`. -/
inductive OtherOffersStep (rows : Slice server.Offer) (now_ms : U64) (pool : Usize)
    (key : server.Key) (hw : server.Hardware) : Usize → Usize → Usize → Prop
  | hit {i cnt cnt' : Usize} {o : server.Offer}
      (read : Slice.index_usize rows i = ok o)
      (matched : server.quota.other_offer o now_ms pool key hw = ok true)
      (inc : cnt + 1#usize = ok cnt') :
      OtherOffersStep rows now_ms pool key hw i cnt cnt'
  | miss {i cnt : Usize} {o : server.Offer}
      (read : Slice.index_usize rows i = ok o)
      (skipped : server.quota.other_offer o now_ms pool key hw = ok false) :
      OtherOffersStep rows now_ms pool key hw i cnt cnt

theorem OtherOffersStep.det {rows : Slice server.Offer} {now_ms : U64} {pool : Usize}
    {key : server.Key} {hw : server.Hardware} {i cnt a b : Usize}
    (ha : OtherOffersStep rows now_ms pool key hw i cnt a)
    (hb : OtherOffersStep rows now_ms pool key hw i cnt b) : a = b := by
  match ha, hb with
  | .hit (read := r1) (matched := m1) (inc := inc1) ..,
    .hit (read := r2) (matched := m2) (inc := inc2) .. =>
    exact Library.ok_inj (inc1.symm.trans inc2)
  | .hit (read := r1) (matched := m1) .., .miss (read := r2) (skipped := m2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (m1.symm.trans m2)
  | .miss (read := r1) (skipped := m1) .., .hit (read := r2) (matched := m2) .. =>
    cases Library.ok_inj (r1.symm.trans r2)
    cases Library.ok_inj (m1.symm.trans m2)
  | .miss .., .miss .. => rfl

private theorem other_offers_loop_effect (rows : Slice server.Offer) (len : Usize)
    (now_ms : U64) (pool : Usize) (key : server.Key) (hw : server.Hardware) :
    ∀ i cnt r,
      server.quota.other_offers_loop rows len now_ms pool key hw cnt i = ok r ↔
        Loop.LoopFold len (OtherOffersStep rows now_ms pool key hw) i cnt r := by
  apply Loop.loopFold_iff
    (fun cnt i => server.quota.other_offers_loop rows len now_ms pool key hw cnt i)
    len (OtherOffersStep rows now_ms pool key hw)
  · intro cnt i r hge
    rw [server.quota.other_offers_loop]
    have hnot : ¬ (i < len) := fun h => hge ((UScalar.lt_equiv _ _).1 h)
    simp only [hnot, ↓reduceIte, ok.injEq, eq_comm]
  · intro cnt i i1 r hlt hi1
    have hlt' : i < len := (UScalar.lt_equiv _ _).2 hlt
    rw [server.quota.other_offers_loop]
    simp only [hlt', ↓reduceIte]
    constructor
    · intro h
      obtain ⟨o, ho, h⟩ := Library.bind_eq_ok.1 h
      obtain ⟨b, hb, h⟩ := Library.bind_eq_ok.1 h
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        obtain ⟨cnt', hcnt', h⟩ := Library.bind_eq_ok.1 h
        rw [hi1, bind_ok] at h
        exact ⟨cnt', .hit ho hb hcnt', h⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, hi1, bind_ok] at h
        exact ⟨cnt, .miss ho hb, h⟩
    · rintro ⟨cnt', hst, hrest⟩
      match hst with
      | .hit (read := ho) (matched := hb) (inc := hcnt') .. =>
        rw [ho, bind_ok, hb, bind_ok]
        simp only [↓reduceIte, hcnt', bind_ok, hi1, hrest]
      | .miss (read := ho) (skipped := hb) .. =>
        rw [ho, bind_ok, hb, bind_ok]
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hi1, hrest]

/-- The effect lemma of `quota::other_offers`. -/
theorem other_offers_effect (rows : Slice server.Offer) (len : Usize)
    (now_ms : U64) (pool : Usize) (key : server.Key) (hw : server.Hardware) (r : Usize) :
    server.quota.other_offers rows len now_ms pool key hw = ok r ↔
      Loop.LoopFold len (OtherOffersStep rows now_ms pool key hw) 0#usize 0#usize r :=
  other_offers_loop_effect rows len now_ms pool key hw 0#usize 0#usize r

end DhcpServerQuota
