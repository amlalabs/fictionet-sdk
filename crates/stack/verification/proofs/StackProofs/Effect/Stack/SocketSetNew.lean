import FictionetStack
import Library
import StackProofs.Effect.Sockets.MemoryMatches

/-! `SocketSet.new`, the one place proofs read it: when it answers a set, and which; and when it
answers `TooManyRows`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- `SocketSet.new` answers `ss` exactly when both entry tables fit their rows and are reset, both row counts fit
a handle, neither layer is in use, and the rows of each have the memory that their storage says. -/
theorem socketSet_new_ok_iff {id : U32} {host : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {layer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} :
    sockets.SocketSet.new tcp udp id (host, tcpEntries) (layer, udpEntries) = ok (.Ok ss) ↔
      ∃ tcp1 udp1 tcp2 udp2 tcpRows tcpTop udpRows udpTop,
        sockets.tcp.TcpSockets.new tcp id host tcpEntries = ok tcp1 ∧
        sockets.udp.UdpSockets.new udp id layer udpEntries = ok udp1 ∧
        sockets.tcp.TcpSockets.entries_match tcp tcp1 = ok (true, tcp2) ∧
        sockets.udp.UdpSockets.entries_match udp udp1 = ok (true, udp2) ∧
        sockets.tcp.TcpSockets.rows tcp tcp2 = ok tcpRows ∧ sockets.row_u32 tcpRows = ok (some tcpTop) ∧
        sockets.udp.UdpSockets.rows udp udp2 = ok udpRows ∧ sockets.row_u32 udpRows = ok (some udpTop) ∧
        fictionet_layer_tcp.stream.Tcp.in_use tcp.fictionet_layer_tcpmemoryMemoryInst tcp2.host = ok false ∧
        fictionet_layer_udp.Udp.in_use udp.fictionet_layer_udpmemoryMemoryInst udp2.udp = ok false ∧
        sockets.tcp.TcpSockets.memory_matches tcp tcp2 = ok true ∧
        sockets.udp.UdpSockets.memory_matches udp udp2 = ok true ∧
        ss = { tcp := tcp2, udp := udp2, config_gen := 0#u64, arrived_changed := false, udp_quiet := false } := by
  unfold sockets.SocketSet.new
  simp only [Std.uncurry_apply_pair]
  constructor
  · intro run
    obtain ⟨tcp1, tcpNew, run⟩ := Library.bind_ok_inv run
    obtain ⟨udp1, udpNew, run⟩ := Library.bind_ok_inv run
    obtain ⟨⟨tcpFits, tcp2⟩, tcpMatch, run⟩ := Library.bind_ok_inv run
    simp only [Std.uncurry_apply_pair] at run
    cases tcpFits with
    | false => cases Library.ok_inj run
    | true =>
      simp only [↓reduceIte] at run
      obtain ⟨⟨udpFits, udp2⟩, udpMatch, run⟩ := Library.bind_ok_inv run
      simp only [Std.uncurry_apply_pair] at run
      cases udpFits with
      | false => cases Library.ok_inj run
      | true =>
        simp only [↓reduceIte] at run
        obtain ⟨tcpRows, tcpCount, run⟩ := Library.bind_ok_inv run
        obtain ⟨tcpTop, tcpWidth, run⟩ := Library.bind_ok_inv run
        obtain ⟨udpRows, udpCount, run⟩ := Library.bind_ok_inv run
        obtain ⟨udpTop, udpWidth, run⟩ := Library.bind_ok_inv run
        cases tcpTop with
        | none => cases Library.ok_inj run
        | some tcpTop =>
          cases udpTop with
          | none => cases Library.ok_inj run
          | some udpTop =>
            simp only [core.option.Option.is_none, Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at run
            obtain ⟨tcpUsed, tcpFree, run⟩ := Library.bind_ok_inv run
            cases tcpUsed with
            | true => cases Library.ok_inj run
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at run
              obtain ⟨udpUsed, udpFree, run⟩ := Library.bind_ok_inv run
              cases udpUsed with
              | true => cases Library.ok_inj run
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte] at run
                obtain ⟨tcpMatches, tcpMemory, run⟩ := Library.bind_ok_inv run
                cases tcpMatches with
                | false => cases Library.ok_inj run
                | true =>
                  obtain ⟨udpMatches, udpMemory, run⟩ := Library.bind_ok_inv run
                  cases udpMatches with
                  | false => cases Library.ok_inj run
                  | true =>
                    exact ⟨tcp1, udp1, tcp2, udp2, tcpRows, tcpTop, udpRows, udpTop, tcpNew, udpNew, tcpMatch,
                      udpMatch, tcpCount, tcpWidth, udpCount, udpWidth, tcpFree, udpFree, tcpMemory, udpMemory,
                      (core.result.Result.Ok.inj (Library.ok_inj run)).symm⟩
  · rintro ⟨tcp1, udp1, tcp2, udp2, tcpRows, tcpTop, udpRows, udpTop, tcpNew, udpNew, tcpMatch, udpMatch, tcpCount,
      tcpWidth, udpCount, udpWidth, tcpFree, udpFree, tcpMemory, udpMemory, rfl⟩
    simp only [tcpNew, udpNew, tcpMatch, udpMatch, tcpCount, tcpWidth, udpCount, udpWidth, tcpFree, udpFree,
      tcpMemory, udpMemory, Std.bind_ok, Std.uncurry_apply_pair, core.option.Option.is_none,
      Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- The rows of a new set have the memory that their storage says. So where each UDP row keeps its own queues, each has
some. -/
theorem socketSet_new_memory {id : U32} {host : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {layer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr}
    (new : sockets.SocketSet.new tcp udp id (host, tcpEntries) (layer, udpEntries) = ok (.Ok ss)) :
    sockets.tcp.TcpSockets.memory_matches tcp ss.tcp = ok true ∧
      sockets.udp.UdpSockets.memory_matches udp ss.udp = ok true ∧
      (udp.AT_OPEN = ok false → ∃ rows,
        udp.fictionet_layer_udpmemoryMemoryInst.fictionet_corelayerRowsSelf_RowsSocketInst.count ss.udp.udp.rows = ok rows ∧
          ∀ row : Usize, row.val < rows.val → ∃ sizes, sizes ≠ .NONE ∧
            fictionet_layer_udp.Udp.queue_sizes udp.fictionet_layer_udpmemoryMemoryInst ss.udp.udp row =
              ok (some sizes)) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, tcpMemory, udpMemory, rfl⟩ := socketSet_new_ok_iff.mp new
  refine ⟨tcpMemory, udpMemory, fun keeps => ?_⟩
  obtain ⟨rows, counted, each⟩ := udp_memory_matches_iff.mp udpMemory
  refine ⟨rows, counted, fun row inside => ?_⟩
  obtain ⟨_, sizes, when_, held, some_⟩ := each row inside
  cases Library.ok_inj (keeps.symm.trans when_)
  refine ⟨sizes, ?_, held⟩
  rintro rfl
  simp [fictionet_layer_udp.memory.QueueSizes.none, fictionet_layer_udp.memory.QueueSizes.NONE] at some_

/-- `SocketSet.new` answers `TooManyRows` when both entry tables fit their rows and a row count does not fit a
handle. -/
theorem socketSet_new_too_many_rows {id : U32} {host : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {layer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE}
    {tcp1 udp1 tcp2 udp2 tcpRows tcpTop udpRows udpTop}
    (tcpNew : sockets.tcp.TcpSockets.new tcp id host tcpEntries = ok tcp1)
    (udpNew : sockets.udp.UdpSockets.new udp id layer udpEntries = ok udp1)
    (tcpMatch : sockets.tcp.TcpSockets.entries_match tcp tcp1 = ok (true, tcp2))
    (udpMatch : sockets.udp.UdpSockets.entries_match udp udp1 = ok (true, udp2))
    (tcpCount : sockets.tcp.TcpSockets.rows tcp tcp2 = ok tcpRows) (tcpWidth : sockets.row_u32 tcpRows = ok tcpTop)
    (udpCount : sockets.udp.UdpSockets.rows udp udp2 = ok udpRows) (udpWidth : sockets.row_u32 udpRows = ok udpTop)
    (over : tcpTop = none ∨ udpTop = none) :
    sockets.SocketSet.new tcp udp id (host, tcpEntries) (layer, udpEntries) = ok (.Err .TooManyRows) := by
  have either : (core.option.Option.is_none tcpTop || core.option.Option.is_none udpTop) = true := by
    rcases over with rfl | rfl <;> simp [core.option.Option.is_none]
  unfold sockets.SocketSet.new
  simp only [tcpNew, udpNew, tcpMatch, udpMatch, tcpCount, tcpWidth, udpCount, udpWidth, either, Std.bind_ok,
    Std.uncurry_apply_pair, ↓reduceIte]

end StackEffect
