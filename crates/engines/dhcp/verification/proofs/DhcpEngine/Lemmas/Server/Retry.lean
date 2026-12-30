import DhcpEngine.Effect.Server.Acknowledge.RetryOk
import DhcpEngine.Lemmas.Server.Answered
import DhcpEngine.Lemmas.Server.Owns
import DhcpEngine.Lemmas.Server.Request.B

/-! # A selecting retry after the offer leaves the table -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerTable DhcpServerTableR
  DhcpServerRequestA DhcpServerRequestB

set_option autoImplicit false

namespace DhcpServerRetry

variable {M B O D Pl J : Type} (inst : server.Memory M B O D Pl J)

/-- The scoped key and address used by the offer scan are the ones in
the database. Failure to find the pair rules out a recorded offer. -/
theorem no_offer (s : server.Server M B O D Pl J) (inv : Inv inst s.config s)
    (pool : Usize) (hp : pool.val < s.config.pools.val.length)
    (key : server.Key) (hk : key.length.val ≤ 255) (q a : U32)
    (h : server.acknowledge.Server.answered inst s pool key (.Selecting q a) = ok none) :
    (dbOf inst s).offered (ip a) ≠ some (scopedOf s.config.pools.val pool key) := by
  cases (DhcpServerAck.answered_effect inst s pool key _ _).mp h with
  | other hn => exact absurd rfl (hn q a)
  | @none_row _ _ rows href hrow =>
    have hv : offersOf inst s = rows.val.take s.offers_len.val := by
      unfold offersOf
      rw [view_of _ _ _ href]
    have hlen := inv.olen
    rw [view_of _ _ _ href] at hlen
    have hf := (DhcpServerEffect.offer_row_effect rows s.offers_len pool key a hlen
      (fun o ho => (inv.offers o (by rw [hv]; exact ho)).key) hk none).mp hrow
    have miss : (offersOf inst s).find? (DhcpServerEffect.offerAt pool key a) = none := by
      rw [hv, ← hf.find]
      rfl
    intro hit
    change ((offersOf inst s).find? (fun o => ip o.address == ip a)).map
      (fun o => scopedOf s.config.pools.val o.pool o.key) = some _ at hit
    obtain ⟨o, ho, hscope⟩ := Option.map_eq_some_iff.mp hit
    have hm := List.mem_of_find?_eq_some ho
    have ha : o.address = a := (ip_inj _ _).mp (by simpa using List.find?_some ho)
    rw [scopedOf_row key hp] at hscope
    obtain ⟨hpool, hkey⟩ :=
      (DhcpServerOwns.scopedOf_offer_iff inv.sound (inv.offers o hm).pool hp key).mp hscope
    have hn := List.find?_eq_none.mp miss o hm
    simp [DhcpServerEffect.offerAt, hpool, ha, hkey] at hn

/-- The binding used to answer a retry and the configuration it protects. -/
structure Retry (s : server.Server M B O D Pl J) (row : Option Usize) (a : U32)
    (params : server.Params) where
  index : Usize
  binding : server.Binding
  found : row = some index
  read : (viewB inst s)[index.val]? = some binding
  holds : live binding (nowOf s) = true ∧ binding.address = a
  agrees : ∀ c x y, paramsOf params c = some x → (bindingOf binding).param c = some y → x = y

/-- The check returns in every request form. A successful selecting
retry has the live row for the address and no configuration conflict. -/
theorem retry_spec (laws : Laws inst) (s : server.Server M B O D Pl J) (inv : Inv inst s.config s)
    (kind : server.receive.RequestKind) (row : Option Usize)
    (hlen : ∀ j, row = some j → j.val < s.bindings_len.val)
    (params : server.Params) (hc : params.count.val ≤ 154)
    (he : ∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308) :
    ∃ v, server.acknowledge.Server.retry_ok inst s kind row params = ok v ∧
      ∀ q a, kind = .Selecting q a → v = true →
        Nonempty (Retry inst s row a params) := by
  rw [DhcpServerAck.retry_ok_eq]
  cases kind with
  | Selecting q a =>
    obtain ⟨r, hr, hs, -⟩ := live_binding_spec inst laws s inv row hlen a
    simp only [hr, bind_ok]
    cases r with
    | none => exact ⟨false, rfl, fun _ _ _ h => by cases h⟩
    | some b =>
      obtain ⟨j, hj, hb, hba⟩ := hs b rfl
      have valid := inv.rows b (mem_take_of _ _ _ _ (hlen j hj) hb)
      obtain ⟨cf, hcf, hsame⟩ := DhcpServerAnswered.conflicts_spec b.params params false
        valid.count valid.entries hc he
      simp only [hcf, bind_ok]
      refine ⟨_, rfl, ?_⟩
      rintro _ _ h ht
      cases h
      refine ⟨{ index := j, binding := b, found := hj, read := hb, holds := hba, agrees := ?_ }⟩
      intro c x y hx hy
      unfold Dhcp.Binding.param at hy
      split at hy
      · cases hy
      next hn =>
        exact (hsame (by simpa using ht) c y x (fun h => (hn h).elim) hy hx).symm
  | Rebooting _ | Extending _ => exact ⟨true, rfl, fun _ _ h => by cases h⟩

end DhcpServerRetry
