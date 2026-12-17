import StackProofs.Top.Glue.PollEntrySocketArrivalRows

/-! Replay the fused frame through its native transport writebacks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {R MB : Usize} {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "SocketOps" => socketUpper tcp udp
local notation "Ip" => StackDriven.IpState R MB
local notation "Layers" => Joined R MB TM UM B G C O U P Rows Addr

private theorem error_taken_rows {before after : Socks} {i i' : Ip} {other : C} {now : U64}
    (same : RowsAgree TcpRows before.tcp.host.rows other)
    (run : error_taken SocketOps i before now = ok (i', after)) :
    ∃ written, error_taken SocketOps i (socketWithRows before other) now =
      ok (i', socketWithRows after written) ∧ RowsAgree TcpRows after.tcp.host.rows written := by
  unfold error_taken at run ⊢
  obtain ⟨⟨lesson, _⟩, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨kept, read'⟩ := socket_too_big_taken_rows (rows := other) read
  rw [read', Std.bind_ok, uncurry_apply_pair]
  cases lesson with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, rfl, kept.symm ▸ same⟩
  | some _ =>
    obtain ⟨_, path, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨other, by simp only [path, Std.bind_ok], kept.symm ▸ same⟩

private theorem deliver_ip_held_rows {before after : Socks} {i i' : Ip} {other : C} {now : U64}
    (tcpArrival : TcpArrivalRows tcp) (same : RowsAgree TcpRows before.tcp.host.rows other)
    (run : deliver_ip_held SocketOps i before now = ok (i', after)) :
    ∃ written, deliver_ip_held SocketOps i (socketWithRows before other) now =
      ok (i', socketWithRows after written) ∧ RowsAgree TcpRows after.tcp.host.rows written := by
  unfold deliver_ip_held at run ⊢
  obtain ⟨held, read, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨middle, refused⟩, offered, run⟩ := Library.bind_ok_inv run
  obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
  obtain ⟨_, released, run⟩ := Library.bind_ok_inv run
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
  rw [read, Std.bind_ok]
  suffices outcome : ∃ rows,
      (match (generalizing := false) held with
        | none => ok (socketWithRows before other, none)
        | some record => do
          let (o, upper) ← (SocketOps).arrive (socketWithRows before other) now record
          let o' ← match o with
            | none => ok none
            | some why => do
              let o'' ← (StackDriven.ipTakes R MB).held_refused i why
              ok (some o'')
          ok (upper, o')) = ok (socketWithRows middle rows, refused) ∧
      RowsAgree TcpRows middle.tcp.host.rows rows by
    obtain ⟨_, offered', agrees⟩ := outcome
    obtain ⟨written, learned', kept⟩ := error_taken_rows agrees learned
    refine ⟨written, ?_, kept⟩
    calc
      _ = _ := congrArg (fun (action : Result (Socks × _)) => do
        let (upper, refusal) ← action
        let (ip, upper) ← error_taken SocketOps i upper now
        let next ← fictionet_layer_ip.Ip.Insts.Fictionet_coreLayerHoldsOptionRefused.release
          (StackEffect.stackMem R MB) ip now refusal
        ok (next, upper)) offered'
      _ = _ := by
        simp only [Std.bind_tc_eq, Std.bind_ok]
        erw [learned', Std.bind_ok, released, Std.bind_ok]
  cases held with
  | none =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj offered
    exact ⟨other, rfl, same⟩
  | some record =>
    dsimp only
    obtain ⟨⟨refusal, _⟩, arrived, offered⟩ := Library.bind_ok_inv offered
    obtain ⟨_, refusedRead, offered⟩ := Library.bind_ok_inv offered
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj offered
    obtain ⟨written, arrived', kept⟩ := socket_arrive_rows same tcpArrival arrived
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp (socketWithRows before other)
      now record = _ at arrived'
    refine ⟨written, ?_, kept⟩
    rw [arrived', Std.bind_ok, uncurry_apply_pair]
    cases refusal with
    | none =>
      cases Library.ok_inj refusedRead
      dsimp only
      rw [Std.bind_ok]
    | some _ =>
      dsimp only at refusedRead ⊢
      erw [refusedRead, Std.bind_ok]

private theorem deliver_ip_packet_rows
    {before after : Socks} {i i' : Ip} {other : C} {now : U64} {answer packet}
    (rows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (same : RowsAgree TcpRows before.tcp.host.rows other)
    (run : deliver_ip_packet SocketOps i before now packet = ok (answer, i', after)) :
    ∃ written, deliver_ip_packet SocketOps i (socketWithRows before other) now packet =
      ok (answer, i', socketWithRows after written) ∧ RowsAgree TcpRows after.tcp.host.rows written := by
  unfold deliver_ip_packet at run ⊢
  obtain ⟨⟨disposition, _⟩, read, run⟩ := Library.bind_ok_inv run
  rw [read, Std.bind_ok, uncurry_apply_pair]
  cases disposition with
  | Done =>
    obtain ⟨_, unblocked, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, result⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    obtain ⟨written, replayed, kept⟩ := socket_unblocked_rows rows same unblocked
    exact ⟨written, by erw [replayed, Std.bind_ok], kept⟩
  | Up record =>
    dsimp only
    obtain ⟨error, errorRead, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨_, _⟩, arrived, run⟩ := Library.bind_ok_inv run
    obtain ⟨_, refused, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, arrived', agrees⟩ := socket_arrive_rows same tcpArrival arrived
    change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp (socketWithRows before other)
      now record = _ at arrived'
    erw [errorRead, Std.bind_ok, arrived', Std.bind_ok, uncurry_apply_pair, refused, Std.bind_ok]
    cases error with
    | false =>
      obtain ⟨rfl, result⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
      exact ⟨written, rfl, agrees⟩
    | true =>
      obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
      obtain ⟨rfl, result⟩ := Library.ok_pair_inj run
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
      obtain ⟨written, learned', kept⟩ := error_taken_rows agrees learned
      exact ⟨written, by erw [ite_eq_left rfl, learned', Std.bind_ok, uncurry_apply_pair], kept⟩
  | Held =>
    obtain ⟨⟨_, _⟩, delivered, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, result⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    obtain ⟨written, delivered', kept⟩ := deliver_ip_held_rows tcpArrival same delivered
    exact ⟨written, by simp only [delivered', Std.bind_ok, uncurry_apply_pair], kept⟩
  | Refused _ =>
    obtain ⟨rfl, result⟩ := Library.ok_pair_inj run
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj result
    exact ⟨other, rfl, same⟩

/-- Given TCP's row agreement for arrival, replay the fused frame with its
exact Link/IP outcome and the written TCP rows from the second view. -/
theorem deliver_frame_by_rows {stack next : Stack R MB} {before after : Socks}
    {other : C} {frame : Slice U8}
    (rows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (same : RowsAgree TcpRows before.tcp.host.rows other)
    (ran : Stack.deliver_frame SocketOps stack before frame = ok (next, after)) :
    ∃ written, Stack.deliver_frame SocketOps stack (socketWithRows before other) frame =
      ok (next, socketWithRows after written) ∧ RowsAgree TcpRows after.tcp.host.rows written := by
  unfold Stack.deliver_frame at ran ⊢
  obtain ⟨⟨disposition, received⟩, read, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨⟨middle, delivered⟩, handled, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨_, synced, ran⟩ := Library.bind_ok_inv ran
  obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj ran
  rw [read, Std.bind_ok, uncurry_apply_pair]
  suffices outcome : ∃ written,
      (match (generalizing := false) disposition with
        | .Done => Stack.link_took SocketOps { stack with link := received } (socketWithRows before other)
        | .Up packet => do
          let (o, i, upper) ← deliver_ip_packet SocketOps stack.ip (socketWithRows before other)
            stack.last_now packet
          match o with
          | none => ok ({ stack with link := received, ip := i }, upper)
          | some why => Stack.ip_refused SocketOps { stack with link := received, ip := i } upper stack.last_now why
        | .Held => do
          let upper ← (SocketOps).unblocked (socketWithRows before other)
          ok ({ stack with link := received }, upper)
        | .Refused _ => ok ({ stack with link := received }, socketWithRows before other)) =
        ok (middle, socketWithRows delivered written) ∧ RowsAgree TcpRows delivered.tcp.host.rows written by
    obtain ⟨written, replayed, kept⟩ := outcome
    refine ⟨written, ?_, kept⟩
    calc
      _ = _ := congrArg (fun (action : Result (Stack R MB × Socks)) => do
        let (stack, upper) ← action
        let final ← Stack.sync_link_due stack
        ok (final, upper)) replayed
      _ = _ := by simp only [Std.bind_tc_eq, Std.bind_ok, synced]
  cases disposition with
  | Done =>
    dsimp only
    unfold Stack.link_took at handled ⊢
    obtain ⟨_, ip, handled⟩ := Library.bind_ok_inv handled
    obtain ⟨_, unblocked, handled⟩ := Library.bind_ok_inv handled
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handled
    obtain ⟨written, unblocked', kept⟩ := socket_unblocked_rows rows same unblocked
    exact ⟨written, by erw [ip, Std.bind_ok, unblocked', Std.bind_ok], kept⟩
  | Up _ =>
    dsimp only
    obtain ⟨⟨answer, _, _⟩, run, handled⟩ := Library.bind_ok_inv handled
    obtain ⟨written, run', kept⟩ := deliver_ip_packet_rows rows tcpArrival same run
    simp only [run', Std.bind_ok, uncurry_apply_pair]
    cases answer with
    | none =>
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handled
      exact ⟨written, rfl, kept⟩
    | some _ =>
      dsimp only
      unfold Stack.ip_refused at handled ⊢
      obtain ⟨_, refuse, handled⟩ := Library.bind_ok_inv handled
      obtain ⟨_, unblocked, handled⟩ := Library.bind_ok_inv handled
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handled
      obtain ⟨written, unblocked', final⟩ := socket_unblocked_rows rows kept unblocked
      exact ⟨written, by erw [refuse, Std.bind_ok, unblocked', Std.bind_ok], final⟩
  | Held =>
    obtain ⟨_, unblocked, handled⟩ := Library.bind_ok_inv handled
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handled
    obtain ⟨written, unblocked', kept⟩ := socket_unblocked_rows rows same unblocked
    exact ⟨written, by erw [unblocked', Std.bind_ok], kept⟩
  | Refused _ =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj handled
    exact ⟨other, rfl, same⟩

/-- The actual fused frame corresponds to one joined arrival on the reached view. -/
theorem deliver_frame_joined_by_rows {joined : Layers}
    {s : iface.InterfaceOf R MB} {next : Stack R MB} {before after : Socks}
    {control : Control} {frame : Slice U8}
    (rows : RowsLawful TcpRows) (tcpArrival : TcpArrivalRows tcp)
    (entries : SliceLawful udp.coreconvertAsRefSelf_EntriesSliceUdpEntryInst
      udp.coreconvertAsMutSelf_EntriesSliceUdpEntryInst)
    (related : RelatedByRows TcpRows s before control joined)
    (quiet : before.tcp.host.too_big = none ∧ before.udp.udp.too_big = none)
    (run : Stack.deliver_frame SocketOps s.stack before frame = ok (next, after)) :
    ∃ answer final,
      StackGlue.ifaceArrive tcp.fictionet_layer_tcpmemoryMemoryInst
        udp.fictionet_layer_udpmemoryMemoryInst R MB joined s.stack.last_now { bytes := frame } =
          ok (answer, final) ∧
      RelatedByRows TcpRows { s with stack := next } after { control with holder := final.upper.holder } final ∧
      after.tcp.host.too_big = none ∧ after.udp.udp.too_big = none := by
  obtain ⟨written, replayed, kept⟩ := deliver_frame_by_rows rows tcpArrival related.1 run
  have start : Related s (socketWithRows before joined.upper.first.rows) control joined := related.2
  obtain ⟨answer, final, step, _, relation, _, _, _, afterQuiet⟩ :=
    deliver_frame_of_ok_sim tcp udp start (socket_dispatch_of_entries tcp udp entries) quiet replayed
  have rowView : final.upper.first.rows = written := congrArg (fun (view : Layers) => view.upper.first.rows) relation
  refine ⟨answer, final, step, ⟨rowView.symm ▸ kept, ?_⟩, afterQuiet⟩
  calc
    final = _ := relation
    _ = _ := by rw [rowView]; rfl

#print axioms deliver_frame_by_rows
#print axioms deliver_frame_joined_by_rows

end StackGlue.Poll
