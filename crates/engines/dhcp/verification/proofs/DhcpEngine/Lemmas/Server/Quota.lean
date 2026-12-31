import DhcpEngine.Effect.Server.Quota.OtherOffer
import DhcpEngine.Effect.Server.Quota.OtherOffers
import DhcpEngine.Effect.Server.Quota.OtherLease
import DhcpEngine.Effect.Server.Quota.OtherLeases
import DhcpEngine.Effect.Server.Quota.OffersRoom
import DhcpEngine.Effect.Server.Quota.LeasesRoom
import DhcpEngine.Effect.Server.Acknowledge.LeaseWithinQuota
import DhcpEngine.Effect.Server.Request.Hardware
import DhcpEngine.Effect.Server.Receive.Row
import DhcpEngine.Effect.Server.Receive.NowS
import DhcpEngine.Effect.Server.Table.Active

/-! # Exact counts and totality for server quota checks

Derives the exact `List.countP` specifications and totality lemmas for
`other_offers`, `other_leases`, `offers_room`, `leases_room`,
`lease_within_quota`, and `Request::hardware` purely from their effect lemmas. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerQuota DhcpServerAck DhcpServerReq

set_option autoImplicit false

namespace DhcpServerQuotaLemmas

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- Exact `countP` of `otherOffer` over the slice `rows.val.take len.val`. -/
def otherOffersCount (rows : Slice server.Offer) (len : Usize) (now_ms : U64)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) : Nat :=
  (rows.val.take len.val).countP (fun o => otherOffer o now_ms pool key hw)

/-- `other_offers` returns the exact count of matching offers in the first `len` rows. -/
theorem other_offers_eq (rows : Slice server.Offer) (len : Usize)
    (now_ms : U64) (pool : Usize) (key : server.Key) (hw : server.Hardware)
    (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    server.quota.other_offers rows len now_ms pool key hw =
      ok (UScalar.ofNatCore (otherOffersCount rows len now_ms pool key hw) (by
        have hle := List.countP_le_length
          (l := rows.val.take len.val) (p := fun o => otherOffer o now_ms pool key hw)
        have hmax := rows.property
        simp only [otherOffersCount, List.length_take] at hle ⊢
        scalar_tac)) := by
  let p := fun o => otherOffer o now_ms pool key hw
  obtain ⟨r, hr, hrv⟩ := Loop.LoopFold.exists_of_invariant
    (n := len) (Step := OtherOffersStep rows now_ms pool key hw)
    (Inv := fun j cnt => j.val ≤ len.val ∧ cnt.val = (rows.val.take j.val).countP p)
    (Post := fun cnt => cnt.val = (rows.val.take len.val).countP p)
    (i := 0#usize) (s := 0#usize)
    ⟨by simp, by simp⟩
    (fun j j1 cnt hlt hj1 hinv => by
      have hib : j.val < rows.val.length := by omega
      have hmax := rows.property
      have hj1v : j1.val = j.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next j len hlt
        rw [hz] at hj1; cases Library.ok_inj hj1; exact hzv
      have hi_take : j.val < (rows.val.take len.val).length := by simp [List.length_take]; omega
      have hget : (rows.val.take len.val)[j.val]'hi_take = rows.val[j.val]'hib := by simp
      have hok : (rows.val[j.val]'hib).key.length.val ≤ 255 := by
        rw [← hget]; exact hrows _ (List.getElem_mem hi_take)
      have htake : rows.val.take j1.val = rows.val.take j.val ++ [rows.val[j.val]'hib] := by
        rw [hj1v, List.take_succ_eq_append_getElem hib]
      have hread : Slice.index_usize rows j = ok (rows.val[j.val]'hib) := index_ok rows j hib
      have ho := other_offer_eq (rows.val[j.val]'hib) now_ms pool key hw hok hk
      cases hb : otherOffer (rows.val[j.val]'hib) now_ms pool key hw with
      | true =>
        rw [hb] at ho
        have hcnt_le : cnt.val ≤ j.val := by
          rw [hinv.2]
          exact (List.countP_le_length (l := rows.val.take j.val) (p := p)).trans
            (by simp [List.length_take])
        obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
        refine ⟨c1, .hit hread ho hc1, by omega, ?_⟩
        rw [htake, List.countP_append, List.countP_singleton, show p (rows.val[j.val]'hib) = true
            from hb]
        simp only [↓reduceIte]
        have hc1v' : c1.val = cnt.val + 1 := by simpa using hc1v
        omega
      | false =>
        rw [hb] at ho
        refine ⟨cnt, .miss hread ho, by omega, ?_⟩
        rw [htake, List.countP_append, List.countP_singleton, show p (rows.val[j.val]'hib) = false
            from hb]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hinv.2)
    (fun j cnt hge hinv => by
      have hjeq : j.val = len.val := by omega
      rw [← hjeq]; exact hinv.2)
  have hcall := (other_offers_effect rows len now_ms pool key hw r).2 hr
  rw [hcall]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  simpa [otherOffersCount, p] using hrv

/-- Exact `countP` of `otherLease` over the slice `rows.val.take len.val`. -/
def otherLeasesCount (rows : Slice server.Binding) (len : Usize) (now_s : U64)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) : Nat :=
  (rows.val.take len.val).countP (fun b => otherLease b now_s pool key hw)

/-- `other_leases` returns the exact count of matching live leases in the first `len` rows. -/
theorem other_leases_eq (rows : Slice server.Binding) (len : Usize)
    (now_s : U64) (pool : Usize) (key : server.Key) (hw : server.Hardware)
    (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    server.quota.other_leases rows len now_s pool key hw =
      ok (UScalar.ofNatCore (otherLeasesCount rows len now_s pool key hw) (by
        have hle := List.countP_le_length
          (l := rows.val.take len.val) (p := fun b => otherLease b now_s pool key hw)
        have hmax := rows.property
        simp only [otherLeasesCount, List.length_take] at hle ⊢
        scalar_tac)) := by
  let p := fun b => otherLease b now_s pool key hw
  obtain ⟨r, hr, hrv⟩ := Loop.LoopFold.exists_of_invariant
    (n := len) (Step := OtherLeasesStep rows now_s pool key hw)
    (Inv := fun j cnt => j.val ≤ len.val ∧ cnt.val = (rows.val.take j.val).countP p)
    (Post := fun cnt => cnt.val = (rows.val.take len.val).countP p)
    (i := 0#usize) (s := 0#usize)
    ⟨by simp, by simp⟩
    (fun j j1 cnt hlt hj1 hinv => by
      have hib : j.val < rows.val.length := by omega
      have hmax := rows.property
      have hj1v : j1.val = j.val + 1 := by
        obtain ⟨z, hz, hzv⟩ := Loop.loopIndex_next j len hlt
        rw [hz] at hj1; cases Library.ok_inj hj1; exact hzv
      have hi_take : j.val < (rows.val.take len.val).length := by simp [List.length_take]; omega
      have hget : (rows.val.take len.val)[j.val]'hi_take = rows.val[j.val]'hib := by simp
      have hbk : (rows.val[j.val]'hib).key.length.val ≤ 255 := by
        rw [← hget]; exact hrows _ (List.getElem_mem hi_take)
      have htake : rows.val.take j1.val = rows.val.take j.val ++ [rows.val[j.val]'hib] := by
        rw [hj1v, List.take_succ_eq_append_getElem hib]
      have hread : Slice.index_usize rows j = ok (rows.val[j.val]'hib) := index_ok rows j hib
      have hb0 := other_lease_eq (rows.val[j.val]'hib) now_s pool key hw hbk hk
      cases hb : otherLease (rows.val[j.val]'hib) now_s pool key hw with
      | true =>
        rw [hb] at hb0
        have hcnt_le : cnt.val ≤ j.val := by
          rw [hinv.2]
          exact (List.countP_le_length (l := rows.val.take j.val) (p := p)).trans
            (by simp [List.length_take])
        obtain ⟨c1, hc1, hc1v⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := cnt) (y := 1#usize) (by scalar_tac))
        refine ⟨c1, .hit hread hb0 hc1, by omega, ?_⟩
        rw [htake, List.countP_append, List.countP_singleton, show p (rows.val[j.val]'hib) = true
            from hb]
        simp only [↓reduceIte]
        have hc1v' : c1.val = cnt.val + 1 := by simpa using hc1v
        omega
      | false =>
        rw [hb] at hb0
        refine ⟨cnt, .miss hread hb0, by omega, ?_⟩
        rw [htake, List.countP_append, List.countP_singleton, show p (rows.val[j.val]'hib) = false
            from hb]
        simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact hinv.2)
    (fun j cnt hge hinv => by
      have hjeq : j.val = len.val := by omega
      rw [← hjeq]; exact hinv.2)
  have hcall := (other_leases_effect rows len now_s pool key hw r).2 hr
  rw [hcall]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [UScalar.ofNatCore_val_eq]
  simpa [otherLeasesCount, p] using hrv

/-- `offers_room` returns `decide (otherOffersCount < hardware_clients_max)`. -/
theorem offers_room_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) (rows : Slice server.Offer)
    (hv : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok rows)
    (hlen : s.offers_len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take s.offers_len.val, o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    server.quota.State.offers_room inst s config pool key hw =
      ok (decide (otherOffersCount rows s.offers_len s.now_ms pool key hw <
        config.rules.clients_per_hardware.val)) := by
  have hc := other_offers_eq rows s.offers_len s.now_ms pool key hw hlen hrows hk
  have hres := (offers_room_effect inst s config pool key hw _).2 (.checked hv hc)
  rw [hres]
  congr 1

/-- `leases_room` returns `decide (otherLeasesCount < hardware_clients_max)`. -/
theorem leases_room_eq (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) (rows : Slice server.Binding)
    (now_s : U64)
    (hv : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.bindings = ok rows)
    (hns : server.receive.State.now_s inst s = ok now_s)
    (hlen : s.bindings_len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take s.bindings_len.val, b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    server.quota.State.leases_room inst s config pool key hw =
      ok (decide (otherLeasesCount rows s.bindings_len now_s pool key hw <
        config.rules.clients_per_hardware.val)) := by
  have hc := other_leases_eq rows s.bindings_len now_s pool key hw hlen hrows hk
  have hres := (leases_room_effect inst s config pool key hw _).2 (.checked hv hns hc)
  rw [hres]
  congr 1

end DhcpServerQuotaLemmas

namespace DhcpServerQuota

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `offers_room` returns whenever the offers slice has valid rows and `key` has at most 255 octets.
    -/
theorem offers_room_total (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (pool : Usize) (key : server.Key) (hw : server.Hardware) (rows : Slice server.Offer)
    (hv : inst.coreconvertAsRefSelf_OffersSliceOfferInst.as_ref s.offers = ok rows)
    (hlen : s.offers_len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take s.offers_len.val,
      o.hardware.length.val ≤ 16 ∧ o.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.quota.State.offers_room inst s config pool key hw = ok r :=
  ⟨_, DhcpServerQuotaLemmas.offers_room_eq inst s config pool key hw rows hv hlen
    (fun o ho => (hrows o ho).2) hk⟩

end DhcpServerQuota

namespace DhcpServerAck

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}

/-- `lease_within_quota` returns whenever the bindings slice has valid rows, `row` is in bounds,
and `key` has at most 255 octets. -/
theorem lease_within_quota_total (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config) (pool : Usize)
        (key : server.Key)
    (row : Option Usize) (hw : server.Hardware) (rows : Slice server.Binding)
    (hv : inst.coreconvertAsRefSelf_BindingsSliceBindingInst.as_ref s.bindings = ok rows)
    (hlen : s.bindings_len.val ≤ rows.val.length)
    (hrowl : ∀ j, row = some j → j.val < s.bindings_len.val)
    (hrows : ∀ b ∈ rows.val.take s.bindings_len.val,
      b.hardware.length.val ≤ 16 ∧ b.key.length.val ≤ 255)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.acknowledge.State.lease_within_quota inst s config pool key row hw = ok r := by
  obtain ⟨ns, hns, -⟩ := Library.ok_of_spec (U64.div_spec s.now_ms (y := 1000#u64) (by simp))
  have hns' : server.receive.State.now_s inst s = ok ns := by
    rw [DhcpServerRecv.now_s_eq]; exact hns
  have hrm := DhcpServerQuotaLemmas.leases_room_eq inst s config pool key hw rows ns hv hns' hlen
    (fun b hb => (hrows b hb).2) hk
  cases row with
  | none => exact ⟨_, (lease_within_quota_effect inst s config pool key none hw _).2
      (.no_row rfl hrm)⟩
  | some j =>
    have hjb : j.val < rows.val.length := by have := hrowl j rfl; omega
    have hbr : server.receive.State.row inst s j = ok (rows.val[j.val]'hjb) := by
      rw [DhcpServerRecv.row_eq inst s j rows hv, index_ok rows j hjb]
    have hact := active_eq (rows.val[j.val]'hjb) ns
    cases ha : activeAt (rows.val[j.val]'hjb) ns.val with
    | true =>
      rw [ha] at hact
      exact ⟨true, (lease_within_quota_effect inst s config pool key (some j) hw true).2
        (.live rfl hbr hns' hact)⟩
    | false =>
      rw [ha] at hact
      exact ⟨_, (lease_within_quota_effect inst s config pool key (some j) hw _).2
        (.inactive rfl hbr hns' hact hrm)⟩

end DhcpServerAck

namespace DhcpServerReq

/-- `Request::hardware` returns `hardwareOf r`, with `length ≤ 16`. -/
theorem hardware_spec (r : server.request.Request) :
    ∃ hw : server.Hardware, server.request.Request.hardware r = ok hw ∧
      hw.length.val ≤ 16 :=
  ⟨hardwareOf r, hardware_eq r, hardwareOf_length_le r⟩

end DhcpServerReq
