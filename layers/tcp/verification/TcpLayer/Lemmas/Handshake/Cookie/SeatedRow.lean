import TcpLayer.Effect.Cookie.OpenCookieListener
import TcpLayer.Effect.User.SeatIss
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynStamps
import TcpLayer.Lemmas.Handshake.Listen.SynTrace.AcceptSynWithMtuShape
import TcpLayer.Lemmas.Frame.Outer.UserConnAcceptSynWithMtu

/-!
# The row a cookie confirmation seats

RFC 4987 §3.6: "the acknowledgement number (along with several other
fields) in the ACK that completes the handshake can be used to reconstruct
the state to be put into the TCB". `open_cookie_listener` seats it on a row
in LISTEN (`TcpEffect.OpenCookieListenerRun.seated`): the row accepts the
rebuilt <SYN> (`rebuiltSynSeg`: SEG.SEQ-1, SYN only, the confirmation's
window, the cookie's MSS and no other option), puts its window edge at
RCV.NXT, seats ISS at SEG.ACK-1 and marks the <SYN,ACK> as sent.

`seated_row`: what the seated row holds. It is SYN-RECEIVED with
ISS = SEG.ACK-1 (lifted by one cycle), SND.UNA = ISS,
SND.NXT = SND.MAX = ISS+1, SND.WL2 = ISS; IRS = SEG.SEQ-1 (lifted),
RCV.NXT = IRS+1 = the window edge, SND.WND = the confirmation's window,
SND.WL1 = IRS; no Timestamps, SACK or window scaling; nothing in its
buffers; its retransmission, persist, TIME-WAIT and ACK timers stopped.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerCookieSeated

open TcpEffect

variable {B E : Type}

/-- The fields of the row a cookie confirmation `sg` seats on the listener
`listener` for `ends` at `now`, at any device MTU `mtu` (the general path
confirms at the arrival's MTU, `take` at the stashed `cookie_ack_mtu`), read from `accept_syn` on the rebuilt <SYN>, `seat_iss` at
SEG.ACK-1 and the <SYN,ACK> marked sent. -/
theorem seated_row_with_mtu
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    {listener accepted seatedRow : conn.Conn B E} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu bR bM eR eM listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (rebuiltSynSeg sg) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss bR bM eR eM
      (cookieAnnounced accepted (cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent) :
    let c := cookieSynAckSent seatedRow sent
    c.incarnation.state = .SynReceived ∧
    c.incarnation.ends = ends ∧
    c.bound = listener.bound ∧
    c.generation = listener.generation ∧
    c.listener_port = listener.listener_port ∧
    c.now = now ∧
    c.incarnation.opened = listener.incarnation.opened ∧
    c.reopen = listener.reopen ∧
    c.incarnation.isn = .Seated ∧
    c.incarnation.ack_owed = cookieAckOwed accepted free ∧
    c.incarnation.send.iss.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 ∧
    c.incarnation.send.una = c.incarnation.send.iss ∧
    c.incarnation.send.next.val = c.incarnation.send.iss.val + 1 ∧
    c.incarnation.send.max = c.incarnation.send.next ∧
    c.incarnation.send.wl2 = c.incarnation.send.iss ∧
    c.incarnation.send.window.val = sg.window.val ∧
    c.incarnation.send.max_window.val = sg.window.val ∧
    c.incarnation.send.wl1 = c.incarnation.recv.irs ∧
    c.incarnation.send.fin = .None ∧
    c.incarnation.congestion.recover = c.incarnation.send.iss ∧
    c.incarnation.recv.irs.val = seq.CYCLE.val + (sg.seq.val + 4294967296 - 1) % 4294967296 ∧
    c.incarnation.recv.next.val = c.incarnation.recv.irs.val + 1 ∧
    c.incarnation.recv.edge = c.incarnation.recv.next ∧
    c.incarnation.recv.fin = false ∧
    c.incarnation.agreed.stamps = .Off ∧
    c.incarnation.agreed.sack = .Off ∧
    c.incarnation.agreed.scaling = .Off ∧
    c.incarnation.agreed.receive_shift.val = 0 ∧
    c.send_buffer.len = 0#usize ∧
    c.recv_buffer.len = 0#usize ∧
    c.early.len = 0#usize ∧
    c.sacked.len = 0#usize ∧
    c.incarnation.timers.retransmit = seq.FAR ∧
    c.incarnation.timers.persist = seq.FAR ∧
    c.incarnation.timers.time_wait = seq.FAR ∧
    c.incarnation.timers.ack = seq.FAR ∧
    c.incarnation.send_cold.urgent_active = false := by
  intro c
  have u32Size : UScalar.size UScalarTy.U32 = 4294967296 := by
    rw [UScalar.size_def, UScalarTy.U32_numBits_eq]; rfl
  obtain ⟨a1, ⟨run1, st, gen, hends, bnd, hnow, -, -, -, -, -, -, -, -, -, -, -, win, fin, -, -, sbl, irs, rnxt, -, -, -, rbl, -, el, rfin, -, sl, -, -, tr, tp, ttw, ta, -, -⟩,
      -, cold, maxw, wl1, -, opened, -, -, -⟩ :=
    TcpLayerTopHandshakeConnOps.accept_syn_with_mtu_full_spec bR bM eR eM lw listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (rebuiltSynSeg sg) ends now mtu
  obtain rfl := Library.ok_inj (run1.symm.trans acceptSyn)
  have stamps := TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_stamps bR bM eR eM lw listener a1
    (some peerMss) none .No (rebuiltSynSeg sg) ends now mtu listening acceptSyn
  obtain ⟨reopen, scaling, rshift, sack⟩ :=
    TcpLayerTopHandshakeListenSynTrace.accept_syn_with_mtu_shape bR bM eR eM lw listener a1
      (some peerMss) none .No (rebuiltSynSeg sg) ends now mtu acceptSyn
  have urgAct : a1.incarnation.send_cold.urgent_active = false := by
    change a1.send_cold.urgent_active = false
    rw [cold, conn.SendCold.EMPTY_eq]
  have binding : TcpLayerOuter.Has listener.bound listener.listener_port none a1 :=
    (TcpLayerOuter.user_Conn_accept_syn_with_mtu_out bR bM eR eM listener (some peerMss) none .No
      (rebuiltSynSeg sg) ends now mtu (m := none) ⟨rfl, rfl, fun _ h => nomatch h⟩).run a1 acceptSyn
  have quietUrgent : (cookieAnnounced a1 (cookieAckOwed a1 free)).incarnation.send_cold.urgent_active =
      false := urgAct
  cases (TcpEffect.seat_iss_effect bR bM eR eM _ _ _).mp seatIss with
  | urgent _ urgentActive _ => rw [quietUrgent] at urgentActive; cases urgentActive
  | @quiet start add _ =>
    have hstart : start.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 := by
      have hy := TcpLayerTopHandshakeConnOps.fromU64U32_val (core.num.U32.wrapping_sub sg.ack 1#u32)
      have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      obtain ⟨r, hr, hrv⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := seq.CYCLE) (y := core.convert.num.FromU64U32.from
          (core.num.U32.wrapping_sub sg.ack 1#u32)) (by scalar_tac))
      obtain rfl := Library.ok_inj (add.symm.trans hr)
      rw [hrv, hy, core.num.U32.wrapping_sub_val_eq, u32Size]
      have one : (1#u32 : U32).val = 1 := by simp
      omega
    have hsent : sent.val = start.val + 1 := by
      have hcyc : seq.CYCLE.val = 4294967296 := seq.CYCLE_val
      obtain ⟨r2, hr2, hr2v⟩ := TcpLayerAcceptable.ok_of_spec
        (UScalar.add_spec (x := start) (y := 1#u64) (by scalar_tac))
      have same : sent = r2 := Library.ok_inj (synAckEnd.symm.trans hr2)
      rw [same, hr2v]; rfl
    have hirs : a1.incarnation.recv.irs.val =
        seq.CYCLE.val + (sg.seq.val + 4294967296 - 1) % 4294967296 := by
      rw [irs]
      show seq.CYCLE.val + (core.num.U32.wrapping_sub sg.seq 1#u32).val = _
      rw [core.num.U32.wrapping_sub_val_eq, u32Size]
      have one : (1#u32 : U32).val = 1 := by simp
      omega
    have stOff : a1.incarnation.agreed.stamps = .Off := by
      cases h : a1.incarnation.agreed.stamps
      · rfl
      · have := stamps
        simp only [rebuiltSynSeg, Option.isSome_none, Bool.and_false] at this
        change (match a1.incarnation.agreed.stamps with | .On => true | .Off => false) = false at this
        rw [h] at this; cases this
    have scOff : a1.incarnation.agreed.scaling = .Off := by
      cases h : a1.incarnation.agreed.scaling
      · rfl
      · have := scaling.mp h; cases this
    refine ⟨st, hends, binding.1, gen, binding.2.1, hnow, opened, reopen, rfl, rfl, hstart, rfl,
      ?_, rfl, rfl, ?_, ?_, wl1, fin, rfl, hirs, ?_, rfl, rfin, stOff, sack, scOff, ?_, sbl, rbl, el, sl,
      tr, tp, ttw, ta, urgAct⟩
    · show sent.val = start.val + 1
      exact hsent
    · exact win
    · exact maxw
    · show a1.incarnation.recv.next.val = a1.incarnation.recv.irs.val + 1
      rw [rnxt, irs]
    · show a1.incarnation.agreed.receive_shift.val = 0
      exact rshift scOff

/-- `seated_row_with_mtu`, under the name the cookie path uses. -/
theorem seated_row
    (bR : core.convert.AsRef B (Slice U8)) (bM : core.convert.AsMut B (Slice U8))
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (lw : PoolProofs.Lawful bR bM)
    {listener accepted seatedRow : conn.Conn B E} {sg : arrive.Seg} {ends : conn.Ends}
    {now free sent : U64} {peerMss : U16} {mtu : U32}
    (listening : listener.incarnation.state = .Listen)
    (acceptSyn : user.Conn.accept_syn_with_mtu bR bM eR eM listener (some peerMss) none
      fictionet_proto_tcp.segment.Permitted.No (rebuiltSynSeg sg) ends now mtu = ok accepted)
    (seatIss : user.Conn.seat_iss bR bM eR eM
      (cookieAnnounced accepted (cookieAckOwed accepted free))
      (core.num.U32.wrapping_sub sg.ack 1#u32) = ok seatedRow)
    (synAckEnd : seatedRow.incarnation.send.iss + 1#u64 = ok sent) :
    let c := cookieSynAckSent seatedRow sent
    c.incarnation.state = .SynReceived ∧
    c.incarnation.ends = ends ∧
    c.bound = listener.bound ∧
    c.generation = listener.generation ∧
    c.listener_port = listener.listener_port ∧
    c.now = now ∧
    c.incarnation.opened = listener.incarnation.opened ∧
    c.reopen = listener.reopen ∧
    c.incarnation.isn = .Seated ∧
    c.incarnation.ack_owed = cookieAckOwed accepted free ∧
    c.incarnation.send.iss.val = seq.CYCLE.val + (sg.ack.val + 4294967296 - 1) % 4294967296 ∧
    c.incarnation.send.una = c.incarnation.send.iss ∧
    c.incarnation.send.next.val = c.incarnation.send.iss.val + 1 ∧
    c.incarnation.send.max = c.incarnation.send.next ∧
    c.incarnation.send.wl2 = c.incarnation.send.iss ∧
    c.incarnation.send.window.val = sg.window.val ∧
    c.incarnation.send.max_window.val = sg.window.val ∧
    c.incarnation.send.wl1 = c.incarnation.recv.irs ∧
    c.incarnation.send.fin = .None ∧
    c.incarnation.congestion.recover = c.incarnation.send.iss ∧
    c.incarnation.recv.irs.val = seq.CYCLE.val + (sg.seq.val + 4294967296 - 1) % 4294967296 ∧
    c.incarnation.recv.next.val = c.incarnation.recv.irs.val + 1 ∧
    c.incarnation.recv.edge = c.incarnation.recv.next ∧
    c.incarnation.recv.fin = false ∧
    c.incarnation.agreed.stamps = .Off ∧
    c.incarnation.agreed.sack = .Off ∧
    c.incarnation.agreed.scaling = .Off ∧
    c.incarnation.agreed.receive_shift.val = 0 ∧
    c.send_buffer.len = 0#usize ∧
    c.recv_buffer.len = 0#usize ∧
    c.early.len = 0#usize ∧
    c.sacked.len = 0#usize ∧
    c.incarnation.timers.retransmit = seq.FAR ∧
    c.incarnation.timers.persist = seq.FAR ∧
    c.incarnation.timers.time_wait = seq.FAR ∧
    c.incarnation.timers.ack = seq.FAR ∧
    c.incarnation.send_cold.urgent_active = false :=
  seated_row_with_mtu bR bM eR eM lw listening acceptSyn seatIss synAckEnd

end TcpLayerCookieSeated
