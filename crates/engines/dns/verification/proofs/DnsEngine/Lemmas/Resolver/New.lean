import DnsEngine.Inv.Resolver.LogDef
import DnsEngine.Effect.Dns.New
import DnsEngine.Effect.Constants.HighPorts
import DnsEngine.Effect.Slots.New

/-! # The state `Dns::new` starts from: no lookup, no output, no connection -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

namespace DnsResolverLog

open DnsResolverInv DnsEngineCancel

variable {L S A C Q P X : Usize}

structure NewParts (cfg : Config P X) (s0 : Dns L S A C Q P X) : Prop where
  max_lookups_lt : L.val < 2 ^ 16
  output_empty : QueueProofs.Holds s0.output []
  count_zero : s0.lookups.count.val = 0
  slots_new : ∃ e, slots.Slots.new L (Pending.Insts.CoreMarkerCopy S A) e = ok s0.lookups
  udp_min_pos : 0 < cfg.udp_minimum.val
  tcp_wait_pos : 0 < cfg.tcp_wait.val
  conns_empty : connsOf s0 = []

theorem new_parts (cfg : Config P X) (s0 : Dns L S A C Q P X)
    (hnew : Dns.new L S A C Q cfg = ok (some s0)) :
    NewParts cfg s0 := by
  match (DnsEffect.Lib.dns_new_effect cfg (some s0)).mp hnew with
  | .built (q := q) (p := p) (sl := sl) (checks := checks) (queue := queue) (rows := rows)
      (fields := fields) .. =>
  obtain ⟨q0, hq0, hh⟩ := QueueProofs.new_spec Queued Q
  rw [hq0, ok_eq_ok] at queue
  subst queue
  obtain ⟨sl', hsl', fresh⟩ := DnsEffect.Slots.new_spec L (Pending.Insts.CoreMarkerCopy S A) p
  rw [rows, ok.injEq] at hsl'
  subst hsl'
  have hL : L.val < 2 ^ 16 := by
    have := checks.rows_ports
    rw [DnsEffect.Lib.high_ports_val] at this
    omega
  refine {
    max_lookups_lt := hL
    output_empty := by rw [fields.output]; exact hh
    count_zero := by rw [fields.lookups, fresh.count]; rfl
    slots_new := ⟨p, by rw [fields.lookups]; exact rows⟩
    udp_min_pos := by have := checks.udp_minimum_lo; omega
    tcp_wait_pos := checks.tcp_wait_pos
    conns_empty := by simp [connsOf, fields.connection_count] }

/-- `Slots::new`: no entries, and the order names each slot once. -/
theorem slots_new_ok {T : Type} {N : Usize} (inst : core.marker.Copy T) (e : T)
    (sl : slots.Slots T N) (hN : N.val < 2 ^ 16) (h : slots.Slots.new N inst e = ok sl) :
    SlotsOk sl ∧ sl.count.val = 0 := by
  obtain ⟨sl', hsl', fresh⟩ := DnsEffect.Slots.new_spec N inst e
  rw [h, ok.injEq] at hsl'
  subst hsl'
  have hlen : sl.order.val.length = N.val := sl.order.property
  have hspec : ∀ j (hj : j < sl.order.val.length), (sl.order.val[j]'hj).val = j := fun j hj => by
    rw [fresh.order j hj]; exact Nat.mod_eq_of_lt (by omega)
  have hmap : sl.order.val.map (·.val) = List.range N.val := by
    apply List.ext_getElem
    · simp [hlen]
    · intro j h1 h2
      simp only [List.getElem_map, List.getElem_range]
      exact hspec j (by simpa using h1)
  have hc : sl.count.val = 0 := by rw [fresh.count]; rfl
  refine ⟨{
    count_le := by omega
    nodup := by rw [hmap]; exact List.nodup_range
    bound := fun o ho => ?_ }, hc⟩
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ho
  rw [hspec j hj]; rw [hlen] at hj; exact hj

end DnsResolverLog
