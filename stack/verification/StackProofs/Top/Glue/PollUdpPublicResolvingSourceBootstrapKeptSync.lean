import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptDrops
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptBind
import StackProofs.Top.Glue.PollUdpPublicResolvingSourceBootstrapKeptRooms
import StackProofs.Top.Glue.PollNetTraceUdpSendRoomsKept
import StackProofs.Top.Glue.PollPublicUdpCheckedBindStandingRooms
import StackProofs.Top.Glue.PollEntrySocketSyncReplay

/-! # The whole slow sync

Native code writes the host's addresses, pulls the owed errors, sets the sizes, pulls
again, checks every source and clears the deferrals. Datagrams leave the front of their
rows in between, and nothing else happens to a record. The standing places stay as they
are. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack fictionet_layer_udp
open UdpLayerSim UdpLayerTop UdpLayerRfc UdpQueue Machines Machines.Calls Machines.Storage
open StackEffect.StorageSliceVec UdpEffect

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {mem : memory.Memory UM U P Rows Addr} {n : Usize} {entries : List BootstrapUdpTracked}

private abbrev uRowsKs (mem : memory.Memory UM U P Rows Addr) :=
  mem.fictionet_corelayerRowsSelf_RowsSocketInst

/-- The addresses stay, and so does each row that holds the permission. -/
structure UdpHoldersKept (mem : memory.Memory UM U P Rows Addr) (u u' : Udp UM U P Rows Addr) : Prop where
  addresses : u'.addresses = u.addresses
  row : ∀ i row, (uRowsKs mem).row u.rows i = ok (some row) → row.bootstrap = .Acquiring →
    ∃ new, (uRowsKs mem).row u'.rows i = ok (some new) ∧ new.bootstrap = .Acquiring

variable {u v w : Udp UM U P Rows Addr}

theorem UdpHoldersKept.refl : UdpHoldersKept mem u u := ⟨rfl, fun _ row h held => ⟨row, h, held⟩⟩

theorem UdpHoldersKept.trans (first : UdpHoldersKept mem u v) (second : UdpHoldersKept mem v w) :
    UdpHoldersKept mem u w :=
  ⟨second.addresses.trans first.addresses, fun i row h held =>
    let ⟨mid, h', held'⟩ := first.row i row h held
    second.row i mid h' held'⟩

/-- One row was written and kept its permission. -/
private theorem holders_write (laws : RowsLawful (uRowsKs mem)) {i : Usize} {row new : Socket U P}
    {back : Option (Socket U P) → Rows} (access : (uRowsKs mem).row_mut u.rows i = ok (some row, back))
    (same_ : new.bootstrap = row.bootstrap) : UdpHoldersKept mem u { u with rows := back (some new) } := by
  refine ⟨rfl, fun j old h held => ?_⟩
  have each := (laws.2.1 _ _ row back access new).2 j
  by_cases here : j = i
  · subst here
    obtain ⟨_, _, read, access'⟩ := laws.1 u.rows j
    obtain ⟨rfl, _⟩ := Library.ok_pair_inj (access.symm.trans access')
    obtain rfl := Option.some.inj (Library.ok_inj (read.symm.trans h))
    exact ⟨new, each.trans (ite_eq_left rfl), same_.trans held⟩
  · exact ⟨old, (each.trans (ite_eq_right here)).trans h, held⟩

private theorem holders_refuse (laws : RowsLawful (uRowsKs mem)) {i : Usize} (run : Udp.refuse mem u i = ok v) :
    UdpHoldersKept mem u v := by
  unfold Udp.refuse at run
  obtain ⟨⟨o, back⟩, access, run⟩ := Library.bind_ok_inv run
  cases o with
  | none =>
    obtain rfl := Library.ok_inj run
    rw [laws.2.2.2 _ _ _ access]; exact .refl
  | some row =>
    obtain ⟨q, _, run⟩ := Library.bind_ok_inv run
    obtain rfl := Library.ok_inj run
    exact holders_write laws access rfl

private theorem holders_drop (laws : RowsLawful (uRowsKs mem)) (run : Udp.drop_unfit mem u = ok v) :
    UdpHoldersKept mem u v := by
  rcases udp_drop_unfit_case mem run with rfl | ⟨i, dropped, limit, refuse, rfl⟩
  · exact .refl
  · have kept := holders_refuse laws refuse
    exact ⟨kept.addresses, kept.row⟩

private theorem holders_failed (laws : RowsLawful (uRowsKs mem)) (count : (uRowsKs mem).count u.rows = ok n)
    (run : Udp.queue_failed_v6 mem u = ok v) : UdpHoldersKept mem u v := by
  cases (queue_failed_resolution_readback mem u v n count run).1 with
  | unchanged => exact .refl
  | queued _ _ _ _ refuse =>
    have kept := holders_refuse laws refuse
    exact ⟨kept.addresses, kept.row⟩

private theorem holders_sizes (laws : RowsLawful (uRowsKs mem)) {size4 size6 : Usize}
    (run : Udp.set_sizes mem u size4 size6 = ok v) : UdpHoldersKept mem u v := by
  unfold Udp.set_sizes at run
  dsimp only at run
  split at run
  · have kept := holders_drop laws run
    exact ⟨kept.addresses, kept.row⟩
  · obtain rfl := Library.ok_inj run
    exact ⟨rfl, UdpHoldersKept.refl.row⟩

private theorem holders_pull (storage : UdpStorageLaws mem) (table : BootstrapUdpTable mem n u entries)
    (plain : UdpTxPlain mem u) {why : fictionet_interface_datagrams.SendRefusal} (owed : u.send_error = some why)
    {now : U64} {p} (run : udpPull mem u now = ok (p, v)) : UdpHoldersKept mem u v := by
  have laws := storage.rows
  by_cases unfit : u.send_error_at = UNFIT
  · obtain ⟨_, mid, drop, _, failed, _⟩ := pull_unfit_exact mem owed unfit table.count run
    have first := holders_drop laws drop
    obtain ⟨table₁, plain₁⟩ := bootstrapUdp_same laws table plain (u' := { u with send_error := none }) rfl rfl
    obtain ⟨_, table₂, _, _⟩ := bootstrapUdp_drop_unfit storage table₁ plain₁ drop
    exact UdpHoldersKept.trans ⟨first.addresses, first.row⟩ (holders_failed laws table₂.count failed)
  · have ran := (pull_ip_refusal_effect mem u now owed unfit).symm.trans run
    obtain ⟨_, failed, ran⟩ := Library.bind_ok_inv ran
    obtain ⟨_, rfl⟩ := Library.ok_pair_inj ran
    have kept := holders_failed (u := { u with send_error := none }) laws table.count failed
    exact ⟨kept.addresses, kept.row⟩

theorem bootstrapUdpGone_append (first second : List Usize) (entries : List BootstrapUdpTracked) :
    bootstrapUdpGone (first ++ second) entries = bootstrapUdpGone second (bootstrapUdpGone first entries) :=
  List.foldl_append ..

/-- The pulls until no error is owed. -/
theorem bootstrapUdp_drain (storage : UdpStorageLaws mem) {now : U64} (drain : UdpSendErrorDrain mem now u v) :
    ∀ {entries}, BootstrapUdpTable mem n u entries → UdpTxPlain mem u → ∃ gone : List Usize,
      BootstrapUdpTable mem n v (bootstrapUdpGone gone entries) ∧ UdpTxPlain mem v ∧ UdpHoldersKept mem u v := by
  induction drain with
  | done _ => intro entries table plain; exact ⟨[], table, plain, .refl⟩
  | step owed pull _ ih =>
    intro entries table plain
    obtain ⟨p, ran⟩ : ∃ p, (udpLayerTakes mem).pull _ _ = ok (p, _) := ⟨_, pull⟩
    have kept := holders_pull storage table plain owed ran
    obtain ⟨_, gone, _, table₁, plain₁, _⟩ := bootstrapUdp_pull_owed storage table plain owed ran
    obtain ⟨rest, table₂, plain₂, kept₂⟩ := ih table₁ plain₁
    exact ⟨gone ++ rest, by rw [bootstrapUdpGone_append]; exact table₂, plain₂, kept.trans kept₂⟩

/-- The whole slow sync: some first datagrams leave, in the order `gone`, and the other
records, the queues and the standing places stay. -/
theorem bootstrapUdp_sync_slow {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst)
    (entriesLaw : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst) {s : iface.InterfaceOf R MB}
    {ss ss' : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} (kept : UdpBootstrapKept udp n entries ss.udp)
    (reads : ∀ written, udp.set_addresses ss.udp.udp.addresses s.stack.addresses = ok written →
      ∃ a, ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst written a)
    (run : iface.InterfaceOf.sync_sockets_slow tcp udp s ss = ok ss') :
    ∃ gone : List Usize, UdpBootstrapKept udp n (bootstrapUdpGone gone entries) ss'.udp := by
  have laws := storage.rows
  obtain ⟨addrs, uPre, uSized, uDrained, uChecked, tMtu, steps⟩ := sync_sockets_slow_factor run
  obtain ⟨a, reads⟩ := reads addrs steps.setAddresses
  obtain ⟨table₀, plain₀⟩ := bootstrapUdp_same laws kept.records kept.plain
    (u' := { ss.udp.udp with source4 := s.stack.sources.1, source6 := s.stack.sources.2, addresses := addrs }) rfl rfl
  obtain ⟨gone₁, table₁, plain₁, held₁⟩ := bootstrapUdp_drain storage steps.preDrain table₀ plain₀
  obtain ⟨gone₂, _, table₂, plain₂, _⟩ := bootstrapUdp_set_sizes storage table₁ plain₁ steps.setSizes
  obtain ⟨gone₃, table₃, plain₃, held₃⟩ := bootstrapUdp_drain storage steps.postDrain table₂ plain₂
  have addresses : uDrained.addresses = addrs := ((held₁.trans (holders_sizes laws steps.setSizes)).trans held₃).addresses
  have reads₃ : ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst uDrained.addresses a := by
    rw [addresses]; exact reads
  obtain ⟨table₄, plain₄, _⟩ := bootstrapUdp_check_sources storage table₃ plain₃ reads₃ steps.checkSources
  have last := steps.unblocked s.stack.turn s.stack.turn
  change (do
    let t ← (tcpLayer tcp.fictionet_layer_tcpmemoryMemoryInst).unblocked tMtu
    let u ← (udpLayer udp.fictionet_layer_udpmemoryMemoryInst).unblocked uChecked
    ok (⟨t, fictionet_layer_tcp.PROTOCOL, u, fictionet_layer_udp.PROTOCOL,
      s.stack.turn, s.stack.turn⟩ : TransportPair TM UM B G C O U P Rows Addr)) = _ at last
  obtain ⟨_, _, last⟩ := Library.bind_ok_inv last
  obtain ⟨uLast, clear, last⟩ := Library.bind_ok_inv last
  have is_ : uLast = ss'.udp.udp := by
    simpa only [layer.Pair.mk.injEq] using congrArg layer.Pair.second (Library.ok_inj last)
  subst is_
  obtain ⟨table₅, plain₅⟩ := bootstrapUdp_unblocked storage table₄ plain₄ clear
  refine ⟨gone₁ ++ gone₂ ++ gone₃, ?_, plain₅, kept.rooms.aged entriesLaw (udpSyncSlow_aged storage entriesLaw run)⟩
  rw [bootstrapUdpGone_append, bootstrapUdpGone_append]
  exact table₅

/-- Bind keeps the standing places: it writes a free row and no entry. -/
theorem bootstrapUdp_bind_kept {udp : sockets.UdpMemory UM UE U P Rows Addr}
    (storage : UdpStorageLaws udp.fictionet_layer_udpmemoryMemoryInst) {before after : sockets.udp.UdpSockets UM UE U P Rows Addr}
    (kept : UdpBootstrapKept udp n entries before) {a : AddressLists}
    (reads : ReadsAs udp.fictionet_layer_udpmemoryMemoryInst.AddressListInst before.udp.addresses a) {handle : sockets.UdpHandle}
    {endpoint : sockets.ListenEndpoint} {answer : core.result.Result Unit sockets.udp.BindError}
    (run : sockets.udp_calls.UdpSockets.bind udp before handle endpoint = ok (answer, after)) :
    UdpBootstrapKept udp n entries after := by
  obtain ⟨records, plain⟩ := bootstrapUdp_bind storage kept.records kept.plain reads run
  exact ⟨records, plain, kept.rooms.steady_same (udpSockets_bind_steady storage run)
    (public_udp_checked_bind_keeps_bound_rows (udpRowsOkOfLawful storage.rows) run).1⟩

end StackGlue.Poll
