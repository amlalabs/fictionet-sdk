import UdpLayer.Lemmas.Sim.New

/-! # When `Udp::new` makes a host

On rows whose queues have the sizes `config` asks for, `Udp::new` always
answers: a host exactly when the configuration, the source addresses, the
host's addresses and the row count suit it. -/

open Aeneas Aeneas.Std Result fictionet_layer_udp

set_option autoImplicit false

namespace UdpLayerSim

/-- What `Udp::new` asks of its configuration, its host and its row count. The least receive buffer is 1452
octets. -/
structure Takes (config : memory.Config) (host : memory.HostConfig) (lists : UdpEffect.AddressLists)
    (count : Usize) : Prop where
  entries : config.entries.val ≠ 0
  payload : 1452 ≤ config.payload_bytes.val
  source4 : host.source4 = 0#u32 ∨ UdpEffect.isGroup4 host.source4 = false
  source6 : host.source6 = 0#u128 ∨ UdpEffect.isGroup6 host.source6 = false
  no_group : UdpEffect.anyGroupOf lists = false
  no_any_ip : lists.any_ip = false
  rows : config.sockets.val ≤ count.val

/-- A slice of at least `least` places, and of at most half of `usize`. -/
def Roomy {T : Type} (least : Usize) (s : Slice T) : Prop := least.val ≤ s.length ∧ s.length ≤ Usize.max / 2

variable {X M P R AD : Type} {mem : memory.Memory X M P R AD}

/-- `Udp::new`, on rows that each hold the queues `config` asks for, always answers; it makes a host exactly
when `Takes` holds, and the host has the rows given. -/
theorem udp_new_answers (rowsOk : RowsOk mem.fictionet_corelayerRowsSelf_RowsSocketInst) (config : memory.Config)
    (host : memory.HostConfig) (arenas : memory.Arenas X M P R AD) {boot : Bootstrap} {count : Usize}
    {lists : UdpEffect.AddressLists} (booted : mem.BOOTSTRAP = ok boot)
    (counted : mem.fictionet_corelayerRowsSelf_RowsSocketInst.count arenas.rows = ok count)
    (reads : UdpEffect.ReadsAs mem.AddressListInst arenas.addresses lists)
    (metas : 2 * config.sockets.val * config.entries.val ≤ Usize.max)
    (bytes : 2 * config.sockets.val * config.payload_bytes.val ≤ Usize.max)
    (roomy : ∀ (i : Usize) (sock : Socket M P), i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
      ∃ rxm rxp txm txp, mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.rx.meta = ok rxm ∧
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.rx.payload = ok rxp ∧
        mem.coreconvertAsRefSelf_MetaSliceMetaInst.as_ref sock.tx.meta = ok txm ∧
        mem.coreconvertAsRefSelf_PayloadSliceU8Inst.as_ref sock.tx.payload = ok txp ∧
        Roomy config.entries rxm ∧ Roomy config.payload_bytes rxp ∧
        Roomy config.entries txm ∧ Roomy config.payload_bytes txp) :
    ∃ made, Udp.new mem config host arenas = ok made ∧ (made.isSome ↔ Takes config host lists count) ∧
      ∀ s, made = some s → mem.fictionet_corelayerRowsSelf_RowsSocketInst.count s.rows = ok count := by
  have queues : ∀ (i : Usize) sock, i.val < count.val →
      mem.fictionet_corelayerRowsSelf_RowsSocketInst.row arenas.rows i = ok (some sock) →
      ∃ o, QueuesFit mem.coreconvertAsRefSelf_MetaSliceMetaInst mem.coreconvertAsRefSelf_PayloadSliceU8Inst
        sock config.entries.val config.payload_bytes.val (Usize.max / 2) o := fun i sock inside read =>
    let ⟨rxm, rxp, txm, txp, rm, rp, tm, tp, frm, frp, ftm, ftp⟩ := roomy i sock inside read
    ⟨⟨rxm, rxp, txm, txp⟩, { rx_meta := rm, rx_payload := rp, tx_meta := tm, tx_payload := tp
                             rx_entries := frm.1, rx_meta_half := frm.2, tx_entries := ftm.1, tx_meta_half := ftm.2
                             rx_bytes := frp.1, rx_payload_half := frp.2, tx_bytes := ftp.1, tx_payload_half := ftp.2 }⟩
  obtain ⟨made, run⟩ := new_returns mem host rowsOk metas bytes reads counted queues booted
  refine ⟨made, run, ⟨fun is => ?_, fun takes => ?_⟩, ?_⟩
  · obtain ⟨s, rfl⟩ := Option.isSome_iff_exists.mp is
    obtain ⟨_, ad, _, given, _⟩ := new_start mem run
    obtain rfl := Library.ok_inj (counted.symm.trans given.count)
    obtain rfl : ad = lists := by
      obtain ⟨four, six, any⟩ := given.addresses
      obtain ⟨four', six', any'⟩ := reads
      cases ad; cases lists
      simp_all
    refine ⟨fun zero => given.entries (UScalar.eq_of_val_eq zero), given.payload, ?_, ?_, given.no_group, given.any_ip,
      given.sockets⟩
    · refine or_iff_not_imp_left.mpr fun some_ => ?_
      exact Library.ok_inj ((UdpEffect.group4_eq host.source4).symm.trans (given.source4 some_))
    · refine or_iff_not_imp_left.mpr fun some_ => ?_
      exact Library.ok_inj ((UdpEffect.group6_eq host.source6).symm.trans (given.source6 some_))
  · obtain ⟨s, again⟩ := new_answers mem (b := boot) rowsOk
      { entries := fun zero => takes.entries (by rw [zero]; rfl)
        payload := takes.payload, entries_total := metas, payload_total := bytes
        source4 := fun some_ => (UdpEffect.group4_eq _).trans (congrArg ok (takes.source4.resolve_left some_))
        source6 := fun some_ => (UdpEffect.group6_eq _).trans (congrArg ok (takes.source6.resolve_left some_))
        addresses := reads, no_group := takes.no_group, any_ip := takes.no_any_ip, count := counted
        sockets := takes.rows, queues := queues, mode := booted }
    rw [← Library.ok_inj (again.symm.trans run)]
    rfl
  · rintro s rfl
    obtain ⟨_, _, _, given, state⟩ := new_start mem run
    obtain rfl := Library.ok_inj (counted.symm.trans given.count)
    exact (state.rows rowsOk).count

end UdpLayerSim
