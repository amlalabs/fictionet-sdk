import FictionetLayerTcp.Groups.icmp_Conn_hard_icmp_close
import Library

/-! A hard ICMP error restores a passive row or closes an active row. Both
paths refresh the cold mask. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect

variable {B E : Type}

inductive HardIcmpCloseRun
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row : conn.Conn B E) : conn.Conn B E → Prop
  | passive {listener after : conn.Conn B E}
      (opened : row.incarnation.opened = .Passive)
      (listen : arrive.Conn.listen_again bR bM eR eM row = ok listener)
      (refresh : conn.Conn.refresh_cold_mask bR bM eR eM listener = ok after) :
      HardIcmpCloseRun bR bM eR eM row after
  | active {closed after : conn.Conn B E} {sendBuffer recvBuffer : ring.Ring B} {early : assemble.Runs E}
      (opened : row.incarnation.opened = .Active)
      (close : arrive.Conn.close_row bR bM eR eM row = ok closed)
      (clearSend : ring.Ring.clear bR bM closed.send_buffer = ok sendBuffer)
      (clearRecv : ring.Ring.clear bR bM closed.recv_buffer = ok recvBuffer)
      (clearEarly : assemble.Runs.clear eR eM closed.early = ok early)
      (refresh : conn.Conn.refresh_cold_mask bR bM eR eM
        { closed with send_buffer := sendBuffer, recv_buffer := recvBuffer, early := early } = ok after) :
      HardIcmpCloseRun bR bM eR eM row after

theorem hard_icmp_close_effect
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (row after : conn.Conn B E) :
    icmp.Conn.hard_icmp_close bR bM eR eM row = ok after ↔
      HardIcmpCloseRun bR bM eR eM row after := by
  unfold icmp.Conn.hard_icmp_close
  cases opened : row.incarnation.opened with
  | Active =>
    have same : ({ row with incarnation.opened := .Active } : conn.Conn B E) = row := by rw [← opened]
    simp only [bind_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, same]
    constructor
    · intro run
      obtain ⟨cleared, clear, refresh⟩ := Library.bind_ok_inv run
      obtain ⟨closed, close, clear⟩ := Library.bind_ok_inv clear
      obtain ⟨sendBuffer, clearSend, clear⟩ := Library.bind_ok_inv clear
      obtain ⟨recvBuffer, clearRecv, clear⟩ := Library.bind_ok_inv clear
      obtain ⟨early, clearEarly, clear⟩ := Library.bind_ok_inv clear
      obtain rfl := Library.ok_inj clear
      exact .active (opened := opened) (close := close) (clearSend := clearSend)
        (clearRecv := clearRecv) (clearEarly := clearEarly) (refresh := refresh)
    · intro run
      match run with
      | .passive (opened := passive) .. => simp [opened] at passive
      | .active (close := close) (clearSend := clearSend) (clearRecv := clearRecv)
          (clearEarly := clearEarly) (refresh := refresh) .. =>
        simp only [close, clearSend, clearRecv, clearEarly, bind_ok, refresh]
  | Passive =>
    have same : ({ row with incarnation.opened := .Passive } : conn.Conn B E) = row := by rw [← opened]
    simp only [bind_ok, uncurry_apply_pair, ↓reduceIte, same]
    constructor
    · intro run
      obtain ⟨listener, listen, refresh⟩ := Library.bind_ok_inv run
      exact .passive (opened := opened) (listen := listen) (refresh := refresh)
    · intro run
      match run with
      | .active (opened := active) .. => simp [opened] at active
      | .passive (listen := listenRun) (refresh := refresh) .. =>
        simpa only [listenRun, bind_ok] using refresh

end TcpEffect
