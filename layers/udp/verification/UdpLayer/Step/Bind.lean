import UdpLayer.Step.BindAt

/-! # The bind call keeps `Sim`

`bind_sim`: a bind call is `rfc/udp`'s bind rule and keeps `Sim`. The call
binds the first free row (`bind_at_sim_from_rows`), or is refused with
`TableFull` when every row is bound. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp UdpLayerRfc UdpQueue
open Machines Machines.Calls

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace UdpLayerSim

variable {X M P R AD : Type} (mem : memory.Memory X M P R AD)

/-- Any bind call (`admits := True`) is `rfc/udp`'s bind rule (`Step` on
`.bind`): `TableFull` when every socket row is already bound, otherwise the
bind on the first free row (`bind_at_sim_from_rows`). -/
theorem bind_sim_from_rows
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    {g : Nat → List Udp.Host.Taken}
    (rowView : RowsWithSends mem c s q ups n g)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n ∧ BindQueues mem c s s'
          { q with host := host',
                   ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                     (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
          (ups ++ [.answer (x, out)]) n g) := by
  dsimp only
  have hR : ∀ i, ∃ o, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row s.rows i = ok o := fun i => by
    obtain ⟨o, _, hrowAt⟩ := hRows.law.agree s.rows i; exact ⟨o, hrowAt.row⟩
  obtain ⟨found, loop, read⟩ := find_free_row_loop_spec (X := X) mem s.rows n hR
    n.val 0#usize (by simp) (by simp)
  have scan : Udp.find_free_row mem s = ok found := by
    unfold Udp.find_free_row; simp [hs.count, loop]
  have hcall : ∀ x s', BindRun mem s req x s' →
      Udp.call mem s now (.Bind req) out = ok (some x, s', out) := by
    intro x s' run
    simp [Udp.call, (bind_effect mem _ _ _ _).mpr run]
  rcases found with _ | F
  · refine ⟨_, s, { returns := hcall _ _ (.full scan)
                    after := ⟨.refused .tableFull, q.host,
                      { step := ⟨⟨c.slotCount, rfl,
                          no_free_row_slotCount_le hs (fun j hj => read j (by simp) hj)⟩, rfl⟩,
                        answer := rfl, sim := ?_ }, Or.inl rfl⟩ }⟩
    exact sim_ups hs (fun j => by rw [handlePort_append])
  · obtain ⟨outcome, s', bound⟩ := bind_at_sim_from_rows mem hM hRows hcfg hs rowView read.2.2 req out
    exact ⟨_, s', { returns := hcall _ _ (.first scan bound.returns), after := bound.after }⟩

theorem bind_sim
    (hM : Lawful mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsMutSelf_MetaSliceMetaInst) (hRows : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) {c : Cfg} (hcfg : CfgOk c) {s : Udp X M P R AD} {q : Udp.Host.Run}
    {ups : List Up'} {n : Usize} (hs : Sim mem c s q ups n) (now : U64)
    (req : fictionet_interface_datagrams_with_ports.BindRequest) (out : Slice U8) :
    let d := ephemeralDrawOf c.ephemeralKey q.ephemeralBinds q.host.ports (bindOf req)
    ∃ x s', Returns (Udp.call mem s now (.Bind req) out) (x, s', out)
      (∃ r host', HostAnswer mem c q.host
        (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) host'
        (x, out) s'
        { q with host := host',
                 ephemeralBinds := Udp.Host.nextEphemeralBinds (Message := Msg) q.ephemeralBinds
                   (.bind (hostAddressesOf c) ephemeralFacts d (bindOf req) (some c.slotCount)) (.bind r) }
        ups n) := by
  obtain ⟨g, view⟩ := hs.rows
  obtain ⟨x, next, result⟩ := bind_sim_from_rows mem hM hRows hcfg hs now view req out
  obtain ⟨r, host, effect, _⟩ := result.after
  exact ⟨x, next, result.returns, r, host, effect⟩

end UdpLayerSim
