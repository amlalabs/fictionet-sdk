import UdpLayer.Lemmas.Sim.New

/-! # When `Udp::new` makes a host

`Udp::new` always answers: a host exactly when the source addresses, the host's addresses and
the row count suit it and the two queues of each socket have one size that it can have. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- What `Udp::new` asks of its configuration, its host and its row count. -/
structure Takes (config : memory.Config) (host : memory.HostConfig) (lists : UdpEffect.AddressLists)
    (count : Usize) : Prop where
  source4 : host.source4 = 0#u32 ∨ UdpEffect.isGroup4 host.source4 = false
  source6 : host.source6 = 0#u128 ∨ UdpEffect.isGroup6 host.source6 = false
  no_group : UdpEffect.anyGroupOf lists = false
  no_any_ip : lists.any_ip = false
  rows : config.sockets.val ≤ count.val

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- `Udp::new`, on rows whose queues can be read, always answers. It makes a host exactly when `Takes` holds,
every place below the row count holds a socket, and each socket's two queues have the same entries and octets, a size
that fits (`SizeFits`) and at most half of `usize`. The host has the rows given. -/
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
          ∃ entries octets o, SizeFits entries octets ∧
            QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
              sock entries octets (Usize.max / 2) o) ∧
      ∀ s, made = some s → mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count := by
  obtain ⟨made, run, all⟩ := new_answers mem config host rowsOk reads counted (fun i sock inside read =>
    have ⟨_, _, _, _, rxm, rxp, txm, txp⟩ := slices i sock inside read; ⟨⟨_, _, _, _⟩, rxm, rxp, txm, txp⟩) booted
  refine ⟨made, run, ⟨fun is => ?_, fun ⟨takes, populated, queues⟩ => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨_, ad, _, given, _⟩ := new_start mem run
    obtain rfl := Library.ok_inj (counted.symm.trans given.count)
    obtain rfl : ad = lists := by
      obtain ⟨four, six, any⟩ := given.addresses
      obtain ⟨four', six', any'⟩ := reads
      cases ad; cases lists
      simp_all
    refine ⟨⟨?_, ?_, given.no_group, given.any_ip, given.sockets⟩, fun i inside => ?_, fun i sock inside read => ?_⟩
    · refine or_iff_not_imp_left.mpr fun some_ => ?_
      exact Library.ok_inj ((UdpEffect.group4_eq host.source4).symm.trans (given.source4 some_))
    · refine or_iff_not_imp_left.mpr fun some_ => ?_
      exact Library.ok_inj ((UdpEffect.group6_eq host.source6).symm.trans (given.source6 some_))
    · obtain ⟨sock, _, read, _⟩ := given.queues i inside
      exact ⟨sock, read⟩
    · obtain ⟨_, o, read', reads, fit⟩ := given.queues i inside
      obtain rfl := Option.some.inj (Library.ok_inj (read'.symm.trans read))
      exact ⟨_, _, o, fit.size, .of_fit reads fit⟩
  · exact all
      { source4 := fun some_ => (UdpEffect.group4_eq _).trans (congrArg ok (takes.source4.resolve_left some_))
        source6 := fun some_ => (UdpEffect.group6_eq _).trans (congrArg ok (takes.source6.resolve_left some_))
        addresses := reads, no_group := takes.no_group, any_ip := takes.no_any_ip, count := counted
        sockets := takes.rows, mode := booted
        queues := fun i inside =>
          have ⟨sock, read⟩ := populated i inside
          have ⟨_, _, o, size, fit⟩ := queues i sock inside read
          ⟨sock, o, read, fit.fit size⟩ }
  · rintro s rfl
    obtain ⟨_, _, _, given, state⟩ := new_start mem run
    obtain rfl := Library.ok_inj (counted.symm.trans given.count)
    exact (state.rows rowsOk).count

/-- Every place below the row count holds a socket when `Udp::new` succeeds. -/
theorem udp_new_rows_populated {config : memory.Config} {host : memory.HostConfig}
    {arenas : memory.Arenas X M P R AD} {s : Udp X M P R AD} {n : Usize}
    (made : Udp.new mem config host arenas = ok (some s))
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok n) :
    ∀ i : Usize, i.val < n.val →
      ∃ sock, mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) := by
  obtain ⟨_, _, _, given, _⟩ := new_start mem made
  obtain rfl := Library.ok_inj (counted.symm.trans given.count)
  exact fun i inside => have ⟨sock, _, read, _⟩ := given.queues i inside; ⟨sock, read⟩

#print axioms udp_new_answers
#print axioms udp_new_rows_populated

end UdpLayerSim
