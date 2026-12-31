import DhcpEngine.Effect.Server.Acknowledge.Acknowledge
import DhcpEngine.Effect.Server.Acknowledge.RetryOk
import DhcpEngine.Effect.Server.Select.RetryParameters
import DhcpEngine.Lemmas.Server.Inform.Reply
import DhcpEngine.Lemmas.Server.Answered
import DhcpEngine.Lemmas.Server.Owns
import DhcpEngine.Lemmas.Server.Request.B

/-! # A selecting retry after the offer leaves the table -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerTable DhcpServerTableR
  DhcpServerRequestA DhcpServerRequestB
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerRetry

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

/-- The scoped key and address used by the offer scan are the ones in
the database. Failure to find the pair rules out a recorded offer. -/
theorem no_offer (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (config : server.config.Config)
    (inv : Inv inst config s)
    (pool : Usize) (hp : pool.val < config.pools.val.length)
    (key : server.Key) (hk : key.length.val ≤ 255) (q a : U32)
    (h : server.acknowledge.State.answered inst s pool key (.Selecting q a) = ok none) :
    (dbOf inst s config).offered (ip a) ≠ some (scopedOf config.pools.val pool key) := by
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
    change ((offersOf inst s).find? (fun o => ip (num o.address) == ip a)).map
      (fun o => scopedOf config.pools.val o.pool o.key) = some _ at hit
    obtain ⟨o, ho, hscope⟩ := Option.map_eq_some_iff.mp hit
    have hm := List.mem_of_find?_eq_some ho
    have ha : num o.address = a := (ip_inj _ _).mp (by simpa using List.find?_some ho)
    rw [scopedOf_row key hp] at hscope
    obtain ⟨hpool, hkey⟩ :=
      (DhcpServerOwns.scopedOf_offer_iff inv.sound (inv.offers o hm).pool hp key).mp hscope
    have hn := List.find?_eq_none.mp miss o hm
    simp [DhcpServerEffect.offerAt, hpool, ha, hkey] at hn

/-- The binding used to answer a retry and the configuration it protects. -/
structure Retry (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (row : Option Usize) (a : U32)
    (params : server.Params) where
  index : Usize
  binding : server.Binding
  found : row = some index
  read : (viewB inst s)[index.val]? = some binding
  holds : live binding (nowOf s) = true ∧ num binding.address = a
  agrees : ∀ c x y, paramsOf params c = some x → (bindingOf binding).param c = some y → x = y

/-- The check returns in every request form. A successful selecting
retry has the live row for the address and no configuration conflict. -/
theorem retry_spec (laws : Laws inst) (s : server.State M B O D Pl J Po Va Pa Cl Cs Su)
    (config : server.config.Config) (inv : Inv inst config s)
    (kind : server.receive.RequestKind) (row : Option Usize)
    (hlen : ∀ j, row = some j → j.val < s.bindings_len.val)
    (prm : server.Params) {p k r j m rx out}
    (hp : DhcpServerStep.ReplyPremises config p k r j m rx out)
    (params : server.Params) (hc : params.count.val ≤ 154)
    (he : ∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308) :
    ∃ v, server.acknowledge.State.retry_ok inst s kind row
        (DhcpServerAck.ackContext config p k r j prm) params = ok v ∧
      ∀ q a, kind = .Selecting q a → v = true →
        Nonempty (Retry inst s row a params) ∧
        ∀ e ∈ params.entries.val.take params.count.val,
          DhcpServerSelect.independent config m (Dhcp.netOf m rx) params e = true := by
  rw [DhcpServerAck.retry_ok_eq]
  cases kind with
  | Selecting q a =>
    obtain ⟨r, hr, hs, -⟩ := live_binding_spec inst laws s config inv row hlen a
    simp only [hr, bind_ok]
    cases r with
    | none => exact ⟨false, rfl, fun _ _ _ h => by cases h⟩
    | some b =>
      obtain ⟨j, hj, hb, hba⟩ := hs b rfl
      have valid := inv.rows b (mem_take_of _ _ _ _ (hlen j hj) hb)
      obtain ⟨cf, hcf, hsame⟩ := DhcpServerAnswered.conflicts_spec b.params params false
        valid.count valid.entries hc he
      simp only [hcf, bind_ok]
      cases cf with
      | true => exact ⟨false, rfl, fun _ _ _ h => by cases h⟩
      | false =>
        rw [ite_eq_right Bool.false_ne_true, DhcpServerSelect.retry_parameters_eq _
          (DhcpServerInformReply.sel_of_premises hp) params hc he]
        refine ⟨_, rfl, ?_⟩
        rintro _ _ h ht
        cases h
        refine ⟨?_, List.all_eq_true.mp ht⟩
        refine ⟨{ index := j, binding := b, found := hj, read := hb, holds := hba, agrees := ?_ }⟩
        intro c x y hx hy
        unfold Dhcp.Binding.param at hy
        split at hy
        · cases hy
        next hn =>
          exact (hsame rfl c y x (fun h => (hn h).elim) hy hx).symm
  | Rebooting _ | Extending _ => exact ⟨true, rfl, fun _ _ h => by cases h⟩

/-- Read the check on the recorded parameters back on the actual reply. -/
theorem class_retry {c : server.config.Config} {params : server.Params}
    {m ack : Dhcp.Message} {rx : Dhcp.IPv4}
    (checked : ∀ e ∈ params.entries.val.take params.count.val,
      DhcpServerSelect.independent c m (Dhcp.netOf m rx) params e = true)
    (sent : ∀ code v, Dhcp.isConfigParam code = true →
      ack.opts code = some v → paramsOf params code = some v) :
    Dhcp.ClassRetry (specCfg c) m rx ack := by
  rintro code v hc h58 h59 hv ⟨cls, value, hclass⟩
  obtain ⟨e, he, hval⟩ := Option.map_eq_some_iff.mp (sent code v hc hv)
  have hcode : oct e.code = code := by simpa using List.find?_some he
  subst code
  subst v
  obtain ⟨row, hr, -⟩ := Option.map_eq_some_iff.mp hclass
  have same : row.code = e.code := by
    apply DhcpServerTable.oct_inj.mp
    have test := List.find?_some hr
    simp only [Bool.and_eq_true, beq_iff_eq] at test
    exact test.2
  have found : (c.classes.val.any fun r => decide (r.code = e.code)) = true :=
    List.any_eq_true.mpr ⟨row, List.mem_of_find?_eq_some hr, decide_eq_true same⟩
  have nt : ¬ (e.code = 58#u8 ∨ e.code = 59#u8) := by
    rintro (h | h)
    · apply h58
      rw [h]
      rfl
    · apply h59
      rw [h]
      rfl
  have ok := checked e (List.mem_of_find?_eq_some he)
  simp only [DhcpServerSelect.independent, nt, found, ↓reduceIte, decide_eq_true_eq] at ok
  have choice := DhcpServerChoice.wantOf_choices c none (Dhcp.netOf m rx) m (oct e.code)
  rw [ok] at choice
  exact choice

end DhcpServerRetry
