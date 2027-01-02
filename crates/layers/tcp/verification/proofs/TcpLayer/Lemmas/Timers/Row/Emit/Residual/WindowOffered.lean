import TcpLayer.Lemmas.Timers.Row.Emit.Residual.HackAllow
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.RcvSync
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.SentPostSpec.SentAckStep
import TcpLayer.Lemmas.Timers.Row.Emit.Residual.Touched.EmitTouchedStateSync

/-! # The receive window a row has offered, after a segment of its own -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv
open TcpLayerTopFrame (Fld Inc.appendOwn appendOwn_proto)
open TcpLayerTopRowReads (RowReads)
open TcpLayerTopTimersBurstHost (PreparedRowReady)
open TcpLayerTopTimersRowEmit (rowNet SentCorePreserved rowSendMore)
open TcpLayerTopTimersRowEmitInputs (emitSendLocal emitSendLocal_receiveState_snoc write_ports_rst_and_data
  build_window and_syn_ne_of_testBit)
open TcpLayerScoreboard (ok_inj)
set_option autoImplicit false

variable {deviceMtu : Aeneas.Std.U32}

namespace TcpLayerTopTimersRowEmitResidual

/-- The window field of a SYN is no smaller than the window kept, where a field can say it. -/
theorem window_field_syn_kept {B E : Type}
    {bR : core.convert.AsRef B (Slice U8)} {bM : core.convert.AsMut B (Slice U8)}
    (eR : core.convert.AsRef E (Slice assemble.Run)) (eM : core.convert.AsMut E (Slice assemble.Run))
    (c : conn.Conn B E) (flags : U8) (w : U16)
    (syn : flags.val.testBit 1 = true) (ring : RingSized c.recv_buffer)
    (kept : c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ 65535)
    (shift : c.incarnation.agreed.receive_shift.val ≤ 14)
    (edge : c.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (next : c.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    (field : output.Conn.window_field bR bM eR eM c flags = ok w) :
    c.incarnation.recv.edge.val - c.incarnation.recv.next.val ≤ w.val := by
  match (TcpEffect.window_field_effect bR bM eR eM c flags w).mp field with
  | .scaled (not_syn := none_) .. => exact absurd none_ (by simpa using and_syn_ne_of_testBit flags syn)
  | .syn (offered_ok := offered) (clamp_ok := clamp) .. =>
    obtain ⟨_, same, value⟩ := TcpLayerTopDataUser.window_offered_val eR eM c ring (by omega) shift next
    obtain rfl := ok_inj (same.symm.trans offered)
    have clamped := TcpEffect.min64_val clamp
    rw [show (65535#u64 : U64).val = 65535 from rfl, value] at clamped
    rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt (by change _ < 2 ^ 16; omega), clamped]
    have limit := seq.LIMIT_val
    unfold wndOf
    split_ifs <;> omega

variable {Bf Rn : Type}
  {bR : core.convert.AsRef Bf (Slice U8)} {bM : core.convert.AsMut Bf (Slice U8)}
  {eR : core.convert.AsRef Rn (Slice assemble.Run)} {eM : core.convert.AsMut Rn (Slice assemble.Run)}
  {lwB : PoolProofs.Lawful bR bM} {lwE : PoolProofs.Lawful eR eM}
  {l l' : List (CallsEv Msg)} {nm : Nat} {row row' : conn.Conn Bf Rn} {inc : Inc Msg}

/-- A row past SYN-SENT whose SYN has not gone is in SYN-RECEIVED. -/
theorem synReceived_of_unsent (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (reads : RowReads deviceMtu row inc)
    (live : HasFourTuple row.state) (past : row.state ≠ .SynSent) (una : row.send.una = row.send.iss)
    (unsent : row.send.max = row.send.iss)
    (una_iss : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing) :
    row.state = .SynReceived := by
  rcases una_iss una with syn | syn | closing
  · exact absurd syn past
  · exact syn
  · have some_ := rmi.fin_in_closing (by tauto)
    cases fin : row.send.fin with
    | None => exact absurd fin some_
    | Queued => exact absurd fin (rmi.syn_unacked_fin_sent live una closing)
    | Sent at_ =>
      have := reads.fin_past_iss live at_ fin
      rw [unsent] at this
      omega

/-- An ACK offers its own window, and RCV.WND grows to it or stays as offered before. -/
theorem window_offered_after_emit {b : output.Built} {len : Usize} {now end1 : U64} {out out' : Slice U8} {tx : Tx}
    {more : SendMore} (rmi : RowMatchesInc deviceMtu lwB lwE l nm row inc) (reads : RowReads deviceMtu row inc)
    (ready : PreparedRowReady bR bM eR eM row b len) (span : TcpLayerSegmentFin.PlanTextSpan row b.plan)
    (write : output.Conn.write bR bM eR eM row b out = ok (true, out'))
    (octets : Encodes (rowNet row.ends.network) tx.seg (tcpOcts out'.val))
    (flags : PlanFlagFacts row b.plan) (core : SentCorePreserved row row') (post : SentPost lwB row row' b now end1)
    (loc : tx.loc = emitSendLocal inc.agreed inc.proto row b.plan.seq tx.seg)
    (syn : tx.seg.header.flags.syn = b.plan.flags.val.testBit 1)
    (ack : tx.seg.header.flags.ack = true → tx.seg.header.ack = UInt32.ofNat row.incarnation.recv.next.val)
    (una_nxt : row.incarnation.send.una.val ≤ row.incarnation.send.next.val)
    (una_iss : row.send.una = row.send.iss →
      row.state = .SynSent ∨ row.state = .SynReceived ∨ row.state = .FinWait1 ∨ row.state = .Closing)
    (ring : RingSized row.recv_buffer) (shift : row.incarnation.agreed.receive_shift.val ≤ 14)
    (edge : row.incarnation.recv.edge.val < seq.LIMIT.val - 1)
    (next : row.incarnation.recv.next.val ≤ seq.LIMIT.val - 2)
    {v : IpVersion} {wanted : Nat} (agreed : AgreedOk v wanted inc.proto inc.agreed)
    (off : row.state ≠ .SynSent → row.agreed.scaling = .Off → row.agreed.receive_shift.val = 0)
    {net : Network} {cfg : LocalConfig} (events : ∀ pe ∈ withPrefix inc.proto, EventOk net cfg inc.agreed pe) :
    Fld.holds deviceMtu lwB lwE l' nm row' (Inc.appendOwn inc [.entry (.sent tx more)]) .window_offered := by
  dsimp only [Fld.holds, TcpLayerTopFrame.appendOwn_agreed]
  rw [show (Inc.appendOwn inc [.entry (.sent tx more)]).proto = inc.proto ++ [.sent tx] by rw [appendOwn_proto]; rfl]
  intro live' past'
  have live := core.hasFourTuple_iff.mp live'
  have past : row.state ≠ .SynSent := fun sent => past' (by
    rcases core.state_step with same | ⟨was, _⟩ | ⟨was, _⟩ | ⟨was, _⟩
    · exact same.trans sent
    all_goals exact absurd (was.symm.trans sent) (by simp))
  obtain ⟨-, -, reset, ack_bit, window, -⟩ :=
    write_ports_rst_and_data bR bM eR eM row b len out out' tx.seg ready span ⟨_, lwB.as_ref row.send_buffer.storage⟩ write octets
  have window : tx.seg.header.window.toNat = b.window.val := by rw [window, TcpSegmentRfc.u16_toNat]
  have bit := flags.ack_unless_synSent past
  have acks : tx.seg.header.flags.ack = true := ack_bit.trans bit
  obtain ⟨rs, state, at_, -⟩ := rmi.rcv_sync live past
  obtain ⟨-, -, -, -, -, -, -, -, -, scaled, unscaled⟩ := post.ack_set (and_ack_ne_zero_of_bit4 bit)
  have first : ourSyns inc.proto = [] → b.plan.flags.val.testBit 1 = true ∧
      row.incarnation.recv.edge.val - row.incarnation.recv.next.val ≤ b.window.val := by
    intro none_
    have unsent : row.send.max = row.send.iss := by
      refine UScalar.eq_of_val_eq (Nat.le_antisymm (Nat.le_of_not_lt fun gone => ?_)
        (ready.iss_una.trans (una_nxt.trans ready.next_max)))
      have sent := (rmi.snd_sync live gone).1
      rw [TcpLayerTopDataArriveRfcCore.sndState_iss_none_of_ourSyns_nil _ _ none_] at sent
      cases sent
    have high := ready.next_max.trans_eq (congrArg UScalar.val unsent)
    have received := synReceived_of_unsent rmi reads live past
      (UScalar.eq_of_val_eq (Nat.le_antisymm (una_nxt.trans high) ready.iss_una)) unsent una_iss
    have bit1 := ready.unsent_syn (UScalar.eq_of_val_eq (Nat.le_antisymm high ready.iss_next)) unsent
      fun wait => by cases received.symm.trans wait
    exact ⟨bit1, window_field_syn_kept eR eM row b.plan.flags b.window bit1 ring (reads.unsent_wnd received unsent) shift
      edge next (build_window bR bM eR eM row b.plan b ready.built_ok)⟩
  dsimp only [conn.Conn.recv]
  rw [core.recv_next_eq]
  refine (rmi.window_offered live past).sent (emitSendLocal_receiveState_snoc _ _ row b.plan.seq tx loc)
    (reset.trans flags.no_rst) (fun _ rs' is => ?_) (fun none_ => ?_) ?_
  · obtain rfl := Option.some.inj (state.symm.trans is)
    exact (ack acks).trans at_.symm
  · obtain ⟨bit1, kept⟩ := first none_
    have grown := unscaled fun zero => by simpa [(syn_fin_syn_eq _).mp zero] using and_syn_ne_of_testBit _ bit1
    exact ⟨syn.trans bit1, acks, by omega⟩
  · dsimp only [conn.Conn.recv]
    rcases is_syn : b.plan.flags.val.testBit 1 with _ | _
    · have some_ : ourSyns inc.proto ≠ [] := fun none_ => by simpa [is_syn] using (first none_).1
      have heard := TcpLayerTopCloseArriveTwSpec.receiveState_isSome_iff_peerSyn_of_valid
        (cfgOf := fun _ : Unit => cfg) (secret := ()) events
      rw [state] at heard
      have grown := scaled ((syn_fin_syn_eq _).mpr (by
        apply UScalar.eq_of_val_eq
        rw [UScalar.val_and, arrive.SYN_val, show (2 : Nat) = 2 ^ 1 from rfl, Nat.and_two_pow, is_syn]; rfl))
      have shifts := rcvShiftNow_eq_row rmi live past agreed (by simp [handshakeSeen, ← heard, some_]) (off past)
      dsimp only [conn.Conn.agreed] at shifts
      rw [show tx.seg.isSyn = false from syn.trans is_syn, shifts, window]
      simp only [Bool.false_eq_true, ite_false, acks, true_and]
      omega
    · have grown := unscaled fun zero => by simpa [(syn_fin_syn_eq _).mp zero] using and_syn_ne_of_testBit _ is_syn
      rw [show tx.seg.isSyn = true from syn.trans is_syn, window]
      simp only [ite_true, acks, true_and]
      omega

end TcpLayerTopTimersRowEmitResidual

#print axioms TcpLayerTopTimersRowEmitResidual.window_offered_after_emit
