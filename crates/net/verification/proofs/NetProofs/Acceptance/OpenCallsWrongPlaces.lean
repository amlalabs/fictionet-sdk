import NetProofs.Acceptance.OpenCallsWrong
import NetProofs.Acceptance.WakeTimeStart
import StackProofs.Top.Glue.PollBareIpLoopbackDevice

/-! # Opens that take another row than the smallest that is enough do not meet the statement

* `anyTcpRow`: `connect` takes a row whose buffers are large enough, and another has fewer bytes or comes first.
* `anyUdpRow`: `bind_udp` does so.
* `fewerRuns`: `connect` takes a row whose buffers are large enough, and it holds fewer runs of early data than asked.

The first two are refused on a network with two free rows of one size, where the first is the one to take, and the third on one
whose rows hold eight runs, by a program that asks for nine. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open StackGlue.Poll StackGlue.Poll.TcpLoopback NetCalls StackEffect
open StackAccept (handleRow_val)

set_option autoImplicit false

namespace NetAccept

open Classical in
noncomputable def anyTcpRow : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n remote from_ buffers options =>
      if other : ∃ row : U32, TcpSuits n buffers row.val ∧ ¬ TcpPicked n buffers [row.val] then
        ok (.Ok { h := { tag := 1#u64, row := other.choose } }, n)
      else nativeOpens.connect p toRemote toLocal n remote from_ buffers options }

open Classical in
noncomputable def anyUdpRow : OpenCalls :=
  { nativeOpens with
    bindUdp := fun p _ into n at_ buffers options =>
      if other : ∃ row : U32, (∃ sizes, UdpSuits n buffers row.val sizes) ∧ ¬ UdpPicked n buffers row.val then
        ok (.Ok { h := { tag := 1#u64, row := other.choose } }, n)
      else nativeOpens.bindUdp p into n at_ buffers options }

open Classical in
noncomputable def fewerRuns : OpenCalls :=
  { nativeOpens with
    connect := fun p _ _ toRemote toLocal n remote from_ buffers options =>
      if short : ∃ row : U32, TcpSuits n { buffers with early_runs := none } row.val ∧ ¬ TcpSuits n buffers row.val then
        ok (.Ok { h := { tag := 1#u64, row := short.choose } }, n)
      else nativeOpens.connect p toRemote toLocal n remote from_ buffers options }

private def six : Slice U8 := Slice.from (List.replicate 6 0#u8) (by scalar_tac)

/-- A network with two free rows for sockets with these buffers. -/
private theorem two_tcp_rows : ∃ (n : NetOf Net) (a b : U32), Reached n ∧ a ≠ b ∧ TcpSuits n loopbackTcpBuffers a.val ∧
    TcpSuits n loopbackTcpBuffers b.val := by
  obtain ⟨_, _, start, run, _⟩ := tcp_loopback_rearmed_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ 1#u32 zeros 80#u16 1024#u16
    (by decide) (by decide) (by decide) six six (by decide) (by decide)
  have reached := reached_on_address start run
  obtain ⟨entries, final, _, _, server, -⟩ := taken reached run.addServer
  have next : Reached (p := Net) { iface := { core := run.iface1 }, sockets := run.added₁ } :=
    ⟨_, _, ⟨start⟩, ⟨.cons (.setIpAddrs bareIpLoopbackCidrs true run.iface1 run.told run.setIpAddrs)
      (.cons (.addTcp _ _ _ run.addServer) (.nil _))⟩⟩
  obtain ⟨_, _, _, _, client, -⟩ := taken next run.addClient
  obtain ⟨read, e, as_ref, here, free, more, has⟩ := suited next run.addClient
  cases Library.ok_inj (server.left.symm.trans as_ref)
  -- The server's row is no longer free.
  have apart : run.server.row ≠ run.client.row := fun same => by
    have now_ := server.now
    rw [same, slice_getElem?_eq_val, handleRow_val, here] at now_
    rw [Option.some.inj now_] at free
    cases free
  refine ⟨_, _, _, reached, apart, suited reached run.addServer, entries, e, server.read, ?_, free, more, ?_⟩
  · rw [← here, ← handleRow_val run.client.row, ← slice_getElem?_eq_val, ← slice_getElem?_eq_val]
    exact (server.others _ fun same => apart (UScalar.eq_of_val_eq
      ((handleRow_val _).symm.trans ((congrArg UScalar.val same).symm.trans (handleRow_val _))))).symm
  · have rows := congrArg (·.tcp.host.rows) (add_tcp_keeps_rows Net.storage.tcpEntries rfl run.addServer)
    simp only [tcpMemoryOf, rows] at has
    exact has

theorem anyTcpRow_refuted : ¬ OpensMeet anyTcpRow := by
  intro meets
  obtain ⟨n, a, b, reached, apart, suitsA, suitsB⟩ := two_tcp_rows
  have other : ∃ row : U32, TcpSuits n loopbackTcpBuffers row.val ∧ ¬ TcpPicked n loopbackTcpBuffers [row.val] := by
    by_contra none_
    push Not at none_
    have first := (none_ a suitsA rfl _ (List.mem_singleton_self _)).2 b.val suitsB
      (by simpa using fun same => apart (UScalar.eq_of_val_eq same.symm))
    have second := (none_ b suitsB rfl _ (List.mem_singleton_self _)).2 a.val suitsA
      (by simpa using fun same => apart (UScalar.eq_of_val_eq same))
    dsimp only at first second
    omega
  obtain ⟨-, -, -, -, -, picked, -⟩ := meets.connects (toRemote := ⟨ok⟩) (toLocal := ⟨ok⟩) (options := StackAccept.newTcpOptions)
    (to_ := ⟨.V4 (Array.repeat 4#usize 1#u8), 80#u16⟩) (from_ := { address := none, port := .Number 1024#u16 })
    reached rfl rfl (dite_eq_left other)
  exact other.choose_spec.2 picked

/-- A network with a free row that holds eight runs of early data. -/
private theorem eight_runs : ∃ (n : NetOf Net) (row : U32), Reached n ∧ TcpSuits n loopbackTcpBuffers row.val ∧
    (tcpMemoryOf n row.val).early_runs = 8#usize := by
  obtain ⟨_, _, start, run, _, _, _, _, started, -⟩ := tcp_loopback_rearmed_runs ⟨⟨zeros⟩, ⟨zeros⟩⟩ ⟨zeros⟩ ⟨zeros⟩ 1#u32 zeros
    80#u16 1024#u16 (by decide) (by decide) (by decide) six six (by decide) (by decide)
  obtain ⟨_, add⟩ := run.adds
  have reached : Reached (p := Net) { iface := { core := _ }, sockets := _ } := ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩
  have suits := suited reached add
  refine ⟨_, _, reached, suits, ?_⟩
  obtain ⟨_, _, _, kept⟩ := reached.live
  obtain ⟨entries, e, read, here, -⟩ := suits
  rw [← handleRow_val, ← slice_getElem?_eq_val] at here
  obtain ⟨row, _, -, -, there⟩ := kept.tcp.seated.row entries read _ e here
  have host := (socket_set_new_fields start.socketsNew).tcpHostEq
  have sizes := (started.room _ row (host ▸ there)).sizes (host ▸ there)
  have told := TcpTop.buffer_sizes_eq_places Net.storage.tcpLayer there
  rw [host, show Tcp.buffer_sizes _ _ _ = _ from sizes] at told
  rw [tcpMemoryOf, ← handleRow_val]
  exact (congrArg (·.early_runs) (Option.some.inj (Library.ok_inj told))).symm

theorem fewerRuns_refuted : ¬ OpensMeet fewerRuns := by
  intro meets
  obtain ⟨n, row, reached, ⟨entries, e, read, here, free, more, memory, receive, send, -⟩, eight⟩ := eight_runs
  let nine : TcpBuffers := { loopbackTcpBuffers with early_runs := some 9#usize }
  have short : ∃ row : U32, TcpSuits n { nine with early_runs := none } row.val ∧ ¬ TcpSuits n nine row.val := by
    refine ⟨row, ⟨entries, e, read, here, free, more, memory, receive, send, nofun⟩, ?_⟩
    rintro ⟨_, _, -, -, -, -, -, -, -, enough⟩
    exact absurd (eight ▸ enough _ rfl) (by decide)
  obtain ⟨-, -, -, -, -, picked, -⟩ := meets.connects (toRemote := ⟨ok⟩) (toLocal := ⟨ok⟩) (options := StackAccept.newTcpOptions)
    (to_ := ⟨.V4 (Array.repeat 4#usize 1#u8), 80#u16⟩) (from_ := { address := none, port := .Number 1024#u16 })
    reached rfl rfl (dite_eq_left short)
  exact short.choose_spec.2 (picked rfl _ (List.mem_singleton_self _)).1

/-- A network with two free rows, each with two queues of one size. -/
private theorem two_udp_rows : ∃ (n : NetOf OwnedLoopbackNet) (sizes : _), Reached n ∧
    UdpSuits n ⟨0#usize, 0#usize⟩ (0#u32 : U32).val sizes ∧ UdpSuits n ⟨0#usize, 0#usize⟩ (1#u32 : U32).val sizes := by
  obtain ⟨fresh, make, _⟩ := bare_ip_loopback_interface StackEffect.sampleOwned_room StackEffect.sampleIp_room keys ports ipv4Ids
    ⟨0#u64⟩
  obtain ⟨ss, set⟩ := standard_owned_socket_constructor_at_mtu 0#u32 zeros zeros 0#u32
  obtain ⟨start⟩ := startOf make set
  obtain ⟨row, rows, -⟩ := standard_owned_udp_initial_rows set
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, entries, -⟩ := set
  obtain ⟨metas, _, places, -⟩ := OwnedLoopbackNet.storage.udpLayer.metas row.rx.meta
  obtain ⟨payload, _, octets, -⟩ := OwnedLoopbackNet.storage.udpLayer.payload row.rx.payload
  have suits (i : Usize) (two : i.val < 2) : UdpSuits (p := OwnedLoopbackNet) { iface := { core := fresh }, sockets := ss }
      ⟨0#usize, 0#usize⟩ i.val ⟨metas.len, payload.len⟩ := by
    refine ⟨_, .EMPTY, rfl, ?_, by simp only [sockets.UdpEntry.EMPTY]; decide, .inl (by simp only [sockets.UdpEntry.EMPTY]), ⟨i, rfl, ?_⟩, by simp, by simp⟩
    · rw [entries]
      interval_cases i.val <;> rfl
    · refine udpQueueSizes_iff.mpr ⟨row, ?_, UdpLayerSim.sizes_of_reads places octets⟩
      refine (SameVec.vec_row ss.udp.udp.rows i).trans ?_
      rw [rows]
      interval_cases i.val <;> rfl
  exact ⟨_, _, ⟨_, _, ⟨start⟩, ⟨.nil _⟩⟩, suits 0#usize (by decide), suits 1#usize (by decide)⟩

theorem anyUdpRow_refuted : ¬ OpensMeet anyUdpRow := by
  intro meets
  obtain ⟨n, sizes, reached, first, second⟩ := two_udp_rows
  have other : ∃ row : U32, (∃ sizes, UdpSuits n ⟨0#usize, 0#usize⟩ row.val sizes) ∧ ¬ UdpPicked n ⟨0#usize, 0#usize⟩ row.val := by
    refine ⟨1#u32, ⟨_, second⟩, fun picked => ?_⟩
    obtain ⟨held, ⟨_, _, _, _, _, _, ⟨_, at_, read⟩, _⟩, least⟩ := picked rfl
    obtain ⟨_, _, _, _, _, _, ⟨_, there, again⟩, _⟩ := second
    obtain rfl := UScalar.eq_of_val_eq (at_.trans there.symm)
    cases Library.ok_inj (read.symm.trans again)
    have := least 0 _ first (by decide)
    simp at this
  obtain ⟨-, -, -, picked, -⟩ := meets.binds (into := ⟨ok⟩) (at_ := { address := none, port := .Number 53#u16 })
    (options := StackAccept.newUdpOptions) reached (.inl rfl) rfl (dite_eq_left other)
  exact other.choose_spec.2 picked

end NetAccept
