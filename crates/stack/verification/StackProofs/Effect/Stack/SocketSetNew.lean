import FictionetStack
import Library

/-! `SocketSet.new`, the one place proofs read it: when it answers a set, and which; and when it
answers `TooManyRows`. -/

open Aeneas Aeneas.Std Result
open fictionet_stack

set_option autoImplicit false

namespace StackEffect

variable {TM UM TE UE B G C O U P Rows Addr : Type}
  {tcp : sockets.TcpMemory TM TE B G C O} {udp : sockets.UdpMemory UM UE U P Rows Addr}

/-- `SocketSet.new` answers `ss` exactly when both entry tables fit their rows and are reset, both row counts fit
a handle, neither layer is in use, and the capacities are those the layers tell. -/
theorem socketSet_new_ok_iff {id : U32} {host : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {layer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {ss : sockets.SocketSet TM UM TE B G C O UE U P Rows Addr} :
    sockets.SocketSet.new tcp udp id (host, tcpEntries) (layer, udpEntries) caps = ok (.Ok ss) ↔
      ∃ tcp1 udp1 tcp2 udp2 tcpRows tcpTop udpRows udpTop,
        sockets.tcp.TcpSockets.new tcp id host tcpEntries caps.tcp_receive caps.tcp_send = ok tcp1 ∧
        sockets.udp.UdpSockets.new udp id layer udpEntries caps.udp_entries caps.udp_payload = ok udp1 ∧
        sockets.tcp.TcpSockets.entries_match tcp tcp1 = ok (true, tcp2) ∧
        sockets.udp.UdpSockets.entries_match udp udp1 = ok (true, udp2) ∧
        sockets.tcp.TcpSockets.rows tcp tcp2 = ok tcpRows ∧ sockets.row_u32 tcpRows = ok (some tcpTop) ∧
        sockets.udp.UdpSockets.rows udp udp2 = ok udpRows ∧ sockets.row_u32 udpRows = ok (some udpTop) ∧
        fictionet_layer_tcp.stream.Tcp.in_use tcp.fictionet_layer_tcpmemoryMemoryInst tcp2.host = ok false ∧
        fictionet_layer_udp.Udp.in_use udp.fictionet_layer_udpmemoryMemoryInst udp2.udp = ok false ∧
        (∃ buffers queues,
          fictionet_layer_tcp.Tcp.buffer_sizes tcp.fictionet_layer_tcpmemoryMemoryInst tcp2.host = ok buffers ∧
          fictionet_layer_udp.Udp.impl.config udp.fictionet_layer_udpmemoryMemoryInst udp2.udp = ok queues ∧
          caps =
            { tcp_receive := buffers.receive_bytes, tcp_send := buffers.send_bytes,
              udp_entries := queues.entries, udp_payload := queues.payload_bytes }) ∧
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
                obtain ⟨buffers, tcpTold, run⟩ := Library.bind_ok_inv run
                obtain ⟨queues, udpTold, run⟩ := Library.bind_ok_inv run
                split at run
                · cases Library.ok_inj run
                rename_i same
                simp only [Bool.or_eq_true, bne_iff_ne, not_or, not_not] at same
                obtain ⟨⟨⟨receive, send⟩, entries⟩, payload⟩ := same
                exact ⟨tcp1, udp1, tcp2, udp2, tcpRows, tcpTop, udpRows, udpTop, tcpNew, udpNew, tcpMatch,
                  udpMatch, tcpCount, tcpWidth, udpCount, udpWidth, tcpFree, udpFree,
                  ⟨buffers, queues, tcpTold, udpTold, by rw [← receive, ← send, ← entries, ← payload]⟩,
                  (core.result.Result.Ok.inj (Library.ok_inj run)).symm⟩
  · rintro ⟨tcp1, udp1, tcp2, udp2, tcpRows, tcpTop, udpRows, udpTop, tcpNew, udpNew, tcpMatch, udpMatch, tcpCount,
      tcpWidth, udpCount, udpWidth, tcpFree, udpFree, ⟨buffers, queues, tcpTold, udpTold, rfl⟩, rfl⟩
    simp only [tcpNew, udpNew, tcpMatch, udpMatch, tcpCount, tcpWidth, udpCount, udpWidth, tcpFree, udpFree,
      tcpTold, udpTold, bne_self_eq_false, Std.bind_ok, Std.uncurry_apply_pair, core.option.Option.is_none,
      Option.isNone_some, Bool.or_self, Bool.false_eq_true, ↓reduceIte]

/-- `SocketSet.new` answers `TooManyRows` when both entry tables fit their rows and a row count does not fit a
handle. -/
theorem socketSet_new_too_many_rows {id : U32} {host : fictionet_layer_tcp.Tcp TM B G C O} {tcpEntries : TE}
    {layer : fictionet_layer_udp.Udp UM U P Rows Addr} {udpEntries : UE} {caps : sockets.Capacities}
    {tcp1 udp1 tcp2 udp2 tcpRows tcpTop udpRows udpTop}
    (tcpNew : sockets.tcp.TcpSockets.new tcp id host tcpEntries caps.tcp_receive caps.tcp_send = ok tcp1)
    (udpNew : sockets.udp.UdpSockets.new udp id layer udpEntries caps.udp_entries caps.udp_payload = ok udp1)
    (tcpMatch : sockets.tcp.TcpSockets.entries_match tcp tcp1 = ok (true, tcp2))
    (udpMatch : sockets.udp.UdpSockets.entries_match udp udp1 = ok (true, udp2))
    (tcpCount : sockets.tcp.TcpSockets.rows tcp tcp2 = ok tcpRows) (tcpWidth : sockets.row_u32 tcpRows = ok tcpTop)
    (udpCount : sockets.udp.UdpSockets.rows udp udp2 = ok udpRows) (udpWidth : sockets.row_u32 udpRows = ok udpTop)
    (over : tcpTop = none ∨ udpTop = none) :
    sockets.SocketSet.new tcp udp id (host, tcpEntries) (layer, udpEntries) caps = ok (.Err .TooManyRows) := by
  have either : (core.option.Option.is_none tcpTop || core.option.Option.is_none udpTop) = true := by
    rcases over with rfl | rfl <;> simp [core.option.Option.is_none]
  unfold sockets.SocketSet.new
  simp only [tcpNew, udpNew, tcpMatch, udpMatch, tcpCount, tcpWidth, udpCount, udpWidth, either, Std.bind_ok,
    Std.uncurry_apply_pair, ↓reduceIte]

end StackEffect
