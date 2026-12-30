import DhcpEngine.Effect.Server.Select.ClassParameter
import DhcpEngine.Effect.Server.Select.ConfigParam
import DhcpEngine.Effect.Server.Select.PickIs
import DhcpEngine.Lemmas.Server.Choice
import DhcpEngine.Lemmas.Server.Pools
import DhcpEngine.Lemmas.Server.Stored

/-! # Rechecking class options after a hold ends

A retry's class-dependent values must be selected even if the server
forgets the binding. Lease timers are computed for the remaining lease. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect DhcpServerChoice DhcpServerView DhcpServerPicks

set_option autoImplicit false

namespace DhcpServerSelect

def independent (c : server.config.Config) (m : Dhcp.Message) (net : Dhcp.IPv4)
    (params : server.Params) (e : server.Stored) : Bool :=
  if e.code = 58#u8 ∨ e.code = 59#u8 then true
  else if c.classes.val.any (fun row => decide (row.code = e.code)) then
    decide (wantOf c none net m (oct e.code) = some (octs (storedOctets params e)))
  else true

private abbrev scan (ctx : server.select.Context) (recorded : server.Params) :=
  server.select.retry_parameters_loop ctx.config.pools ctx.config.values
    ctx.config.explicit ctx.config.clients ctx.config.classes
    ctx.config.subnets ctx.config.recognized ctx.config.host
    ctx.config.default_lease ctx.config.maximum_lease ctx.config.lease_requests
    ctx.config.offer_hold_ms ctx.config.decline_probation_s ctx.config.unicast
    ctx.config.boot_server ctx.config.server_name ctx.config.boot_file
    ctx.config.client_id_bytes_max ctx.config.vendor_items
    ctx.config.hardware_clients_max recorded ctx.config.pools ctx.config.values
    ctx.config.explicit ctx.config.clients ctx.config.classes
    ctx.config.subnets ctx.config.recognized ctx.config.host
    ctx.config.default_lease ctx.config.maximum_lease ctx.config.lease_requests
    ctx.config.offer_hold_ms ctx.config.decline_probation_s ctx.config.unicast
    ctx.config.boot_server ctx.config.server_name ctx.config.boot_file
    ctx.config.client_id_bytes_max ctx.config.vendor_items
    ctx.config.hardware_clients_max ctx.pool ctx.key ctx.request ctx.joined
    server.Params.EMPTY

theorem retry_parameters_eq (ctx : server.select.Context) {m net}
    (hs : CtxSel { ctx with binding := server.Params.EMPTY } m net none)
    (params : server.Params) (hc : params.count.val ≤ 154)
    (he : ∀ e ∈ params.entries.val.take params.count.val, e.start.val + e.length.val ≤ 308) :
    server.select.retry_parameters ctx params =
      ok ((params.entries.val.take params.count.val).all (independent ctx.config m net params)) := by
  have hl : (params.entries.val.take params.count.val).length = params.count.val := by
    rw [List.length_take, stored_entries_len]
    omega
  refine all_loop_eq (params.entries.val.take params.count.val)
    (by have := usize_ge_2_32; scalar_tac) (independent ctx.config m net params)
    (scan ctx params) ?_ ?_ 0#usize
  · intro i z hi hz
    have hic : i.val < params.count.val := by omega
    let e := params.entries.val[i.val]'(by rw [stored_entries_len]; omega)
    have heq : params.entries.val[i.val]'(by rw [stored_entries_len]; omega) = e := rfl
    have hget : (params.entries.val.take params.count.val)[i.val] = e := by simp [e]
    have mem : e ∈ params.entries.val.take params.count.val := hget ▸ List.getElem_mem hi
    unfold scan
    rw [server.select.retry_parameters_loop]
    simp only [(UScalar.lt_equiv i params.count).2 hic, ↓reduceIte,
      stored_index params i (by omega), bind_ok, heq, hget, DhcpServerRecorded.timer_code_eq,
      independent, Bool.or_eq_true, decide_eq_true_eq, hz]
    by_cases ht : e.code = 58#u8 ∨ e.code = 59#u8
    · simp only [ht, ↓reduceIte]
    rw [ite_eq_right ht, ite_eq_right ht]
    erw [class_parameter_eq ctx.config e.code, bind_ok]
    by_cases hclass : (ctx.config.classes.val.any fun row => decide (row.code = e.code)) = true
    · obtain ⟨en, hen, henv, hcs⟩ := stored_end e
      obtain ⟨v, hv, hvv⟩ := stored_value_exists params e en henv hcs (he _ mem)
      obtain ⟨pk, hpk, hok, hbytes⟩ := choice_spec hs e.code
      simp only [hclass, ↓reduceIte, lift, hen, bind_ok, hv]
      erw [hpk, bind_ok, pick_is_spec _ _ hok, bind_ok]
      dsimp only at hbytes
      rw [hvv, ← hbytes]
      cases pickBytes ctx.config server.Params.EMPTY pk <;>
        simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq,
          decide_eq_true_eq, DhcpServerTable.octs_inj]
    · simp only [hclass, Bool.false_eq_true, ↓reduceIte]
  · intro i hi
    have hn : ¬ i < params.count := fun h => by
      have := (UScalar.lt_equiv i params.count).1 h
      omega
    unfold scan
    rw [server.select.retry_parameters_loop]
    simp only [hn, ↓reduceIte]

end DhcpServerSelect
