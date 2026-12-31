import UdpLayer.Inv.Sim
import UdpLayer.Step.New

/-! # The layer's state when its copy of the host's addresses changes

`Sim` reads the addresses from UDP's own copy. It stays when that copy
changes and no source the old copy allowed is lost (`Sim.with_addresses`). So
it stays when `any_ip` is turned on (`Sim.any_ip_on`), and a layer `Udp.new`
built reaches a state with `any_ip` on (`new_then_any_ip_on`), though the
constructor itself refuses it. A change that takes an address away needs the
sources of the queued datagrams checked again. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue

set_option autoImplicit false

namespace UdpLayerSim

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- The configuration with other host addresses in UDP's copy. -/
abbrev Cfg.withAddresses (c : Cfg) (a : UdpEffect.AddressLists) : Cfg := { c with addrs := a }

/-- The addresses with `any_ip` on. -/
abbrev anyIpOn (a : UdpEffect.AddressLists) : UdpEffect.AddressLists := { a with any_ip := true }

/-- A queued send stands for the same request when no source it could use is lost. -/
theorem SendOf.with_addresses {c : Cfg} {a : UdpEffect.AddressLists}
    (keeps : ∀ l r, OtherAddr c.addrs l r → OtherAddr a l r) {pay : List U8} {m : Meta} {p : Udp.Host.Taken}
    (h : SendOf c pay m p) : SendOf (c.withAddresses a) pay m p := by
  obtain ⟨o, ho⟩ := h.outbound
  refine { h with outbound := ⟨o, { ho with source := ?_ }⟩, source := h.source }
  rcases ho.source with hc | hb | hr
  · exact Or.inl { hc with held := hc.held.imp_right fun ⟨hoth, ck⟩ => ⟨keeps _ _ hoth, ck⟩ }
  · exact Or.inr (Or.inl { hb with })
  · exact Or.inr (Or.inr { revoked := hr.revoked, boot := { hr.boot with } })

/-- UDP's copy of the host's addresses changes to one that allows every source
the old one did: the state stands for the same `rfc/udp` state. -/
theorem Sim.with_addresses {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (h : Sim mem c s q ups n) {ad : AD} {a : UdpEffect.AddressLists}
    (reads : UdpEffect.ReadsAs mem.AddressListInst ad a) (ok : CfgOk (c.withAddresses a))
    (keeps : ∀ l r, OtherAddr c.addrs l r → OtherAddr a l r) :
    Sim mem (c.withAddresses a) { s with addresses := ad } q ups n := by
  obtain ⟨g, rows, empty, perm⟩ := h.rows
  refine { h with
    config := { h.config with addresses := reads, cfg_ok := ok }
    rows := ⟨g, fun i s' below row => ?_, empty, perm⟩
    boot := ?_ }
  · have old := rows i s' below row
    obtain ⟨es, met, pay, rx⟩ := old.rx
    obtain ⟨es', met', pay', tx⟩ := old.tx
    exact { handle := old.handle, slot := old.slot, rx := ⟨es, met, pay, { rx with }⟩,
            tx := ⟨es', met', pay', { tx with sends := tx.sends.imp fun _ _ => SendOf.with_addresses keeps }⟩ }
  · exact { h.boot with
      ports := fun p => (h.boot.ports p).trans
        ⟨fun ⟨i, s', hb, e⟩ => ⟨i, s', { hb with }, e⟩, fun ⟨i, s', hb, e⟩ => ⟨i, s', { hb with }, e⟩⟩ }

/-- Turning `any_ip` on in a configuration keeps it valid. -/
theorem CfgOk.any_ip_on {c : Cfg} (h : CfgOk c) : CfgOk (c.withAddresses (anyIpOn c.addrs)) := { h with }

/-- Turning `any_ip` on in UDP's copy keeps the state: every source allowed
before is allowed after. -/
theorem Sim.any_ip_on {c : Cfg} {s : Udp X M P R AD} {q : Udp.Host.Run} {ups : List Up'} {n : Usize}
    (h : Sim mem c s q ups n) {ad : AD}
    (reads : UdpEffect.ReadsAs mem.AddressListInst ad (anyIpOn c.addrs)) :
    Sim mem (c.withAddresses (anyIpOn c.addrs)) { s with addresses := ad } q ups n := by
  refine h.with_addresses reads h.config.cfg_ok.any_ip_on fun l r other => ?_
  cases l <;> cases r <;> simp only [OtherAddr] at other ⊢
  all_goals exact ⟨other.1, other.2.1, .inr (by trivial)⟩

/-- A state with `any_ip` on that stands for `rfc/udp`'s host: a layer the
native constructor built, with `any_ip` then turned on in its copy. -/
theorem new_then_any_ip_on (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst)
    (config : memory.Config) (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD)
    (s₀ : Udp X M P R AD) {b : Bootstrap} (boots : mem.BOOTSTRAP = ok b)
    (made : Udp.new mem config host arenas = ok (some s₀)) {ad : AD}
    (turned : ∀ a, UdpEffect.ReadsAs mem.AddressListInst arenas.addresses a →
      UdpEffect.ReadsAs mem.AddressListInst ad (anyIpOn a)) :
    ∃ c n, c.addrs.any_ip = true ∧
      Sim mem c { s₀ with addresses := ad } { host := { ports := [] }, sockets := UdpLayerTop.socketsMade mem arenas.rows } [] n := by
  obtain ⟨n, _, sim, reads⟩ := new_sim mem hRows config host arenas s₀ boots made
  exact ⟨_, n, rfl, sim.any_ip_on (turned _ reads)⟩

#print axioms Sim.with_addresses
#print axioms Sim.any_ip_on
#print axioms new_then_any_ip_on

end UdpLayerSim
