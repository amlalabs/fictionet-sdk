import UdpLayer.Lemmas.Sim.New

/-! # When `Udp::new` makes a host

`Udp::new` always answers: a host exactly when the configuration, the source addresses, the
host's addresses and the row count suit it and the queues have the sizes `config` says.
The host tells that configuration. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- What `Udp::new` asks of its configuration, its host and its row count. The least receive buffer is 1452
octets. The entries of all queues together, and their octets, are below `usize::MAX`. -/
structure Takes (config : memory.Config) (host : memory.HostConfig) (lists : UdpEffect.AddressLists)
    (count : Usize) : Prop where
  entries : config.entries.val ≠ 0
  payload : 1452 ≤ config.payload_bytes.val
  entries_total : 2 * config.sockets.val * config.entries.val < Usize.max
  payload_total : 2 * config.sockets.val * config.payload_bytes.val < Usize.max
  source4 : host.source4 = 0#u32 ∨ UdpEffect.isGroup4 host.source4 = false
  source6 : host.source6 = 0#u128 ∨ UdpEffect.isGroup6 host.source6 = false
  no_group : UdpEffect.anyGroupOf lists = false
  no_any_ip : lists.any_ip = false
  rows : config.sockets.val ≤ count.val

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- `Udp::new`, on rows whose queues can be read, always answers. It makes a host exactly when `Takes` holds,
every place below the row count holds a socket, and every socket's queues have the entries and octets of `config`,
no fewer and no more, and at most half of `usize`. The host has the rows given. -/
theorem udp_new_answers (rowsOk : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (config : memory.Config)
    (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD) {boot : Bootstrap} {count : Usize}
    {lists : UdpEffect.AddressLists} (booted : mem.BOOTSTRAP = ok boot)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok count)
    (reads : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses lists)
    (slices : ∀ (i : Usize) (sock : Socket M P), i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
      ∃ rxm rxp txm txp, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.rx.meta = ok rxm ∧
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.rx.payload = ok rxp ∧
        mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.tx.meta = ok txm ∧
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.tx.payload = ok txp) :
    ∃ made, Udp.new mem config host arenas = ok made ∧
      (made.isSome ↔ Takes config host lists count ∧
        (∀ (i : Usize), i.val < count.val →
          ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock)) ∧
        ∀ (i : Usize) sock, i.val < count.val →
          mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
          ∃ o, QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
            sock config.entries.val config.payload_bytes.val (Usize.max / 2) o) ∧
      ∀ s, made = some s → mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count := by
  obtain ⟨made, run⟩ := new_returns mem host rowsOk reads counted slices booted
  refine ⟨made, run, ⟨fun is => ?_, fun ⟨takes, populated, queues⟩ => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨_, ad, _, given, _⟩ := new_start mem run
    obtain rfl := Library.ok_inj (counted.symm.trans given.count)
    obtain rfl : ad = lists := by
      obtain ⟨four, six, any⟩ := given.addresses
      obtain ⟨four', six', any'⟩ := reads
      cases ad; cases lists
      simp_all
    refine ⟨⟨fun zero => given.entries (UScalar.eq_of_val_eq zero), given.payload, given.entries_total,
      given.payload_total, ?_, ?_, given.no_group, given.any_ip, given.sockets⟩, given.populated, given.queues⟩
    · refine or_iff_not_imp_left.mpr fun some_ => ?_
      exact Library.ok_inj ((UdpEffect.group4_eq host.source4).symm.trans (given.source4 some_))
    · refine or_iff_not_imp_left.mpr fun some_ => ?_
      exact Library.ok_inj ((UdpEffect.group6_eq host.source6).symm.trans (given.source6 some_))
  · obtain ⟨s, again⟩ := new_answers mem (b := boot) rowsOk
      { entries := fun zero => takes.entries (by rw [zero]; rfl)
        payload := takes.payload, entries_total := takes.entries_total, payload_total := takes.payload_total
        source4 := fun some_ => (UdpEffect.group4_eq _).trans (congrArg ok (takes.source4.resolve_left some_))
        source6 := fun some_ => (UdpEffect.group6_eq _).trans (congrArg ok (takes.source6.resolve_left some_))
        addresses := reads, no_group := takes.no_group, any_ip := takes.no_any_ip, count := counted
        sockets := takes.rows, populated := populated, queues := queues, mode := booted }
    rw [← Library.ok_inj (again.symm.trans run)]
    rfl
  · rintro s rfl
    obtain ⟨_, _, _, given, state⟩ := new_start mem run
    obtain rfl := Library.ok_inj (counted.symm.trans given.count)
    exact (state.rows rowsOk).count

/-- The host that `Udp::new` makes tells the configuration it was given. -/
theorem udp_new_tells_config {config : memory.Config} {host : memory.HostConfig} {arenas : memory.Arenas X M P R AD}
    {s : Udp X M P R AD} (made : Udp.new mem config host arenas = ok (some s)) : Udp.impl.config mem s = ok config := by
  obtain ⟨_, _, _, _, state⟩ := new_start mem made
  unfold Udp.impl.config
  rw [state.fields]

/-- Every place below the row count holds a socket when `Udp::new` succeeds. -/
theorem udp_new_rows_populated {config : memory.Config} {host : memory.HostConfig}
    {arenas : memory.Arenas X M P R AD} {s : Udp X M P R AD} {n : Usize}
    (made : Udp.new mem config host arenas = ok (some s))
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n) :
    ∀ i : Usize, i.val < n.val →
      ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) := by
  obtain ⟨_, _, _, given, _⟩ := new_start mem made
  obtain rfl := Library.ok_inj (counted.symm.trans given.count)
  exact given.populated

#print axioms udp_new_answers
#print axioms udp_new_tells_config
#print axioms udp_new_rows_populated

end UdpLayerSim
