import StackProofs.Top.Glue.PollEntryDrainRows

/-! Ingress transport dispatch with separate native TCP table writebacks. -/

open Aeneas Aeneas.Std Result fictionet_core fictionet_stack
open Machines.Storage

set_option autoImplicit false

namespace StackGlue.Poll

variable {TM UM TE UE B G C O U P Rows Addr : Type}
variable {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

local notation "Socks" => sockets.SocketSet TM UM TE B G C O UE U P Rows Addr
local notation "TcpRows" => tcp.fictionet_layer_tcpmemoryMemoryInst.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
local notation "SocketOps" => socketUpper tcp udp

private theorem udp_cold_socket_rows {s s' : Socks} {rows : C} {now answer record}
    (run : sockets.upper.SocketSet.arrive_udp_cold tcp udp s now record = ok (answer, s')) :
    s'.tcp.host.rows = s.tcp.host.rows ∧
      sockets.upper.SocketSet.arrive_udp_cold tcp udp (socketWithRows s rows) now record =
        ok (answer, socketWithRows s' rows) := by
  unfold sockets.upper.SocketSet.arrive_udp_cold at run ⊢
  obtain ⟨⟨arrived, _⟩, read, run⟩ := Library.bind_ok_inv run
  simp only [socketWithRows, read, Std.bind_ok, uncurry_apply_pair]
  cases arrived with
  | Done | Held | Refused =>
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, rfl⟩
  | Up notice =>
    cases notice <;> try (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩)
    obtain ⟨_, noted, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, by simp only [noted, Std.bind_ok]⟩

private theorem udp_socket_rows {s s' : Socks} {rows : C} {now answer record}
    (run : sockets.upper.SocketSet.arrive_udp tcp udp s now record = ok (answer, s')) :
    s'.tcp.host.rows = s.tcp.host.rows ∧
      sockets.upper.SocketSet.arrive_udp tcp udp (socketWithRows s rows) now record =
        ok (answer, socketWithRows s' rows) := by
  cases record with
  | ProbeDue => exact udp_cold_socket_rows (tcp := tcp) (udp := udp) run
  | Upward up =>
    cases up with
    | Error => exact udp_cold_socket_rows (tcp := tcp) (udp := udp) run
    | Transport _ packet =>
      unfold sockets.upper.SocketSet.arrive_udp at run ⊢
      dsimp only at run ⊢
      obtain ⟨⟨_, acquiring⟩, classified, run⟩ := Library.bind_ok_inv run
      rw [classified, Std.bind_ok, uncurry_apply_pair]
      cases acquiring with
      | true => exact udp_cold_socket_rows (tcp := tcp) (udp := udp) run
      | false =>
        obtain ⟨⟨arrived, _⟩, read, run⟩ := Library.bind_ok_inv run
        simp only [↓reduceIte, Bool.false_eq_true, socketWithRows, read, Std.bind_ok, uncurry_apply_pair]
        cases arrived <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨rfl, rfl⟩)

/-- A path-MTU lesson reads and clears the same notices without changing TCP rows. -/
theorem socket_too_big_taken_rows {s s' : Socks} {rows : C} {answer}
    (run : (SocketOps).too_big_taken s = ok (answer, s')) :
    s'.tcp.host.rows = s.tcp.host.rows ∧
      (SocketOps).too_big_taken (socketWithRows s rows) = ok (answer, socketWithRows s' rows) := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp s = _ at run
  change _ ∧ sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken tcp udp
    (socketWithRows s rows) = _
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.too_big_taken
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerLearnsTooBig.learned at run ⊢
  simp only [Std.bind_ok, uncurry_apply_pair] at run
  cases lesson : s.tcp.host.too_big with
  | none =>
    rw [lesson] at run
    obtain ⟨⟨_, _⟩, learned, run⟩ := Library.bind_ok_inv run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, by simp only [socketWithRows, Std.bind_ok, uncurry_apply_pair, lesson, learned]⟩
  | some _ =>
    rw [lesson] at run
    obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
    exact ⟨rfl, by simp only [socketWithRows, Std.bind_ok, uncurry_apply_pair, lesson]⟩

/-- Run each native TCP arrival on its own row table with the same observed answer. -/
def TcpArrivalRows (memory : sockets.TcpMemory TM TE B G C O) : Prop :=
  let mem := memory.fictionet_layer_tcpmemoryMemoryInst
  let rowOps := mem.fictionet_corelayerPlacesSelf_RowsConnInst.RowsInst
  let arrive :=
    fictionet_layer_tcp.Tcp.Insts.Fictionet_coreLayerTakesAUpDatagramSharedASliceU8ErroredSharedASliceU8NoticeTcpRowReportTcpErrorPortUnreachableDatagramSharedASliceU8TcpErrorNoUnitIpSendU32TupleSendRefusalTuple.arrive mem
  ∀ {native host : fictionet_layer_tcp.Tcp TM B G C O} {rows : C} {reply now record},
    RowsAgree rowOps native.rows rows → arrive native now record = ok (reply, host) →
    ∃ written, arrive { native with rows } now record = ok (reply, { host with rows := written }) ∧
      RowsAgree rowOps host.rows written

/-- The socket dispatcher preserves the answer and pointwise TCP row agreement.
Only the native TCP arrival branch needs the layer's arrival theorem. -/
theorem socket_arrive_rows {s s' : Socks} {other : C} {now answer record}
    (same : RowsAgree TcpRows s.tcp.host.rows other)
    (tcpArrival : TcpArrivalRows tcp)
    (run : (SocketOps).arrive s now record = ok (answer, s')) :
    ∃ written, (SocketOps).arrive (socketWithRows s other) now record =
      ok (answer, socketWithRows s' written) ∧ RowsAgree TcpRows s'.tcp.host.rows written := by
  change sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp s now record = _ at run
  change ∃ written, sockets.SocketSet.Insts.Fictionet_stackUpper.arrive tcp udp
    (socketWithRows s other) now record = _ ∧ _
  unfold sockets.SocketSet.Insts.Fictionet_stackUpper.arrive at run ⊢
  obtain ⟨number, protocol, run⟩ := Library.bind_ok_inv run
  rw [protocol, Std.bind_ok]
  by_cases isTcp : number = fictionet_layer_tcp.PROTOCOL
  · rw [ite_eq_left isTcp] at run ⊢
    unfold sockets.tcp.TcpSockets.mark_input at run ⊢
    simp only [Std.bind_ok, socketWithRows] at run ⊢
    obtain ⟨pending, waiting, run⟩ := Library.bind_ok_inv run
    rw [waiting, Std.bind_ok]
    obtain ⟨⟨arrived, _⟩, native, run⟩ := Library.bind_ok_inv run
    obtain ⟨written, wrote, kept⟩ := tcpArrival same native
    rw [wrote, Std.bind_ok, uncurry_apply_pair]
    cases arrived <;> (obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run; exact ⟨written, rfl, kept⟩)
  · rw [ite_eq_right isTcp] at run ⊢
    by_cases isUdp : number = fictionet_layer_udp.PROTOCOL
    · rw [ite_eq_left isUdp] at run ⊢
      obtain ⟨kept, wrote⟩ := udp_socket_rows (rows := other) run
      exact ⟨other, wrote, kept.symm ▸ same⟩
    · rw [ite_eq_right isUdp] at run ⊢
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj run
      exact ⟨other, rfl, same⟩

#print axioms socket_too_big_taken_rows
#print axioms socket_arrive_rows

end StackGlue.Poll
