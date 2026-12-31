import DhcpEngine.Lemmas.Server.Discover.Helpers
import DhcpEngine.Effect.Server.Receive.Available
import DhcpEngine.Effect.Server.Receive.ServerAvailable
import DhcpEngine.Effect.Server.Acknowledge.Slot
import DhcpEngine.Lemmas.Server.Total.Grant
import DhcpEngine.Effect.Server.Table.OfferedElsewhere
import DhcpEngine.Lemmas.Server.Places.Upkeep

/-! # A DHCPDISCOVER never panics

`discover_total`: from every invariant state, on every request `read`
accepts, `Server::discover` returns. Its parts here: `available_total`,
`own_offer_total` and `slot_total`; the reply is `grant_total`'s. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerView DhcpServerInv DhcpServerRun DhcpServerStep DhcpServerPoolsD DhcpServerTableD
  DhcpServerDiscover DhcpServerTotalGrant

namespace DhcpServerTotalDiscover

variable {M B O D Pl J Po Va Pa Cl Cs Su : Type}
    (inst : server.Memory M B O D Pl J Po Va Pa Cl Cs Su)

/-- What the tables of an invariant state give the scans: every key fits. -/
structure TablesOk (t : server.receive.Tables) : Prop where
  bindings : ∀ b ∈ t.bindings.val, b.key.length.val ≤ 255
  offers : ∀ o ∈ t.offers.val, o.key.length.val ≤ 255

theorem tables_ok (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) :
    ∃ t, server.receive.State.tables inst s = ok t ∧ TablesOk t := by
  obtain ⟨rt⟩ := tables_spec inst config s laws inv
  refine ⟨rt.tables, rt.result, ⟨fun b hb => (inv.rows b (by rw [← rt.bindings]; exact hb)).key,
    fun o ho => (inv.offers o (by rw [← rt.offers]; exact ho)).key⟩⟩

theorem available_tables_total (t : server.receive.Tables) (ht : TablesOk t) (p : Usize)
    (key : server.Key) (hk : key.length.val ≤ 255) (a : U32) :
    ∃ b, server.receive.available t p key a = ok b := by
  have eff := DhcpServerRecv.available_effect t p key a
  obtain ⟨v, hv, -⟩ := may_give_tables_spec t p key hk ht.bindings a
  cases v with
  | false => exact ⟨_, (eff _).2 (.refused hv)⟩
  | true =>
    exact ⟨_, (eff _).2 (.open_ hv (DhcpServerEffect.offered_elsewhere_eq t.offers
      (Slice.len t.offers) t.now_ms p key a (by simp) (by simpa using ht.offers) hk))⟩

theorem available_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
        (key : server.Key)
    (hk : key.length.val ≤ 255) (a : U32) :
    ∃ b, server.receive.State.available inst s p key a = ok b := by
  obtain ⟨t, ht, hto⟩ := tables_ok inst laws config s inv
  obtain ⟨b, hb⟩ := available_tables_total t hto p key hk a
  exact ⟨b, by rw [DhcpServerRecv.server_available_eq inst s p key a t ht, hb]⟩

theorem own_offer_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (p : Usize)
        (key : server.Key)
    (hk : key.length.val ≤ 255) :
    ∃ r, server.upkeep.State.own_offer inst s p key = ok r := by
  obtain ⟨so, _, hso, -, -⟩ := laws.offers s.offers
  have hvo : viewOf inst.coreconvertAsRefSelf_OffersSliceOfferInst s.offers = so.val := by
    simp [viewOf, hso]
  exact DhcpServerUpkeep.own_offer_total inst s p key so hso (by rw [← hvo]; exact inv.olen)
    (fun o ho => (inv.offers o (by simpa [offersOf, hvo] using ho)).key) hk

theorem slot_total (laws : Laws inst) (config : server.config.Config)
    (s : server.State M B O D Pl J Po Va Pa Cl Cs Su) (inv : Inv inst config s) (row : Option Usize)
        :
    ∃ x, server.acknowledge.State.slot inst s row = ok x := by
  cases row with
  | some j => exact ⟨_, DhcpServerAck.slot_own inst s j⟩
  | none =>
    obtain ⟨sb, back, href, ⟨-, -⟩⟩ := laws.bindings s.bindings
    by_cases hge : s.bindings_len < Slice.len sb
    · exact ⟨_, DhcpServerAck.slot_next inst s sb href hge⟩
    · obtain ⟨t, htt, -⟩ := DhcpServerRequestA.now_s_spec inst s
      rw [DhcpServerAck.slot_inactive inst s sb t href hge htt]
      obtain ⟨r, hr, -⟩ := DhcpServerTableR.inactive_row_spec sb s.bindings_len t (by
        have := inv.blen; simpa [viewOf, href] using this)
      exact ⟨_, hr⟩

end DhcpServerTotalDiscover
