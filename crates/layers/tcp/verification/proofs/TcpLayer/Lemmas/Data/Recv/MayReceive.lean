import TcpLayer.Effect.User.Receive
import TcpLayer.Lemmas.Data.Recv.LiveReceive
import TcpLayer.Lemmas.Data.Rfc.EndpointTraceUntimedSnocDataUser
import TcpLayer.Lemmas.Data.User.Helpers.DataUserPreservesSync

/-! # A live row whose data has not ended may answer a RECEIVE (RFC 9293 3.10.3) -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open Machines Machines.Calls
open TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv TcpLayerTopDataRfc TcpLayerTopDataKept TcpLayerTopDataUserHelpers

set_option autoImplicit false

namespace TcpLayerTopDataRecv

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : TcpHostConfig} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey} {deviceMtu : U32}
  {s s2 : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {h : List LayerEv} {now now1 at_ : U64}
  {nm : fictionet_interface_streams.tcp.TcpName} {cs : Nat → List (Inc Msg)} {row : conn.Conn Bf Rn}
  {init : List (Inc Msg)} {last : Inc Msg}

theorem LiveReceive.may_receive
    (C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs now1 at_ s2 row init last)
    (hready_cond : 0 < row.recv_buffer.len.val ∨ row.recv.fin = false) (net : Network)
    (hnet : network last.pair = some net) :
    connectionLive last.agreed (entries last.log) last.start.isReopened = true ∧
      ((peerFinSeq last.agreed (proj (entries last.log))).isNone = true ∨
        (receivedStream (entries last.log)).length < rcvdData last.agreed (proj (entries last.log))) := by
  have hrows := C.hrows
  have hslot := C.hslot
  have hmatch0 := C.hmatch0
  have hcl := C.hcl
  have noFin (unseen : peerSyn last.proto = none) : (peerFinSeq last.agreed last.proto).isNone = true := by
    rw [show peerFinSeq last.agreed last.proto = none from
      peerFinSeq_none_of_peerSyn_none _ _ (C.hlast_tr net hnet).events_ok unseen]
    rfl
  by_cases hpre : row.state = .Listen ∨ row.state = .SynSent
  · rcases hpre with hlis | hss
    · have hlive : connectionLive last.agreed (entries last.log) last.start.isReopened = true :=
        connectionLive_of_listening (hmatch0.listen_sync hlis).2.1
      have hps : peerSyn last.proto = none := by
        have hph := hmatch0.phase_eq; unfold rowPhase at hph; rw [hlis] at hph
        unfold phase at hph
        cases hps0 : peerSyn last.proto with
        | none => rfl
        | some _ =>
          have : (peerSyn last.proto).isSome = true := by rw [hps0]; rfl
          cases h1 : established last.agreed last.proto <;> cases h2 : (ourFinSeq last.proto).isSome <;>
            simp [h1, h2, this] at hph
      exact ⟨hlive, Or.inl (noFin hps)⟩
    · have hft : HasFourTuple row.state := by simp [HasFourTuple, hss]
      have hps : peerSyn last.proto = none := by
        have hph := hmatch0.phase_eq; unfold rowPhase at hph; rw [hss] at hph
        unfold phase at hph
        cases hps0 : peerSyn last.proto with
        | none => rfl
        | some _ =>
          have : (peerSyn last.proto).isSome = true := by rw [hps0]; rfl
          by_cases hlt : row.send.iss.val < row.send.max.val <;>
            (simp only [hlt, ↓reduceIte] at hph;
             cases h1 : established last.agreed last.proto <;> cases h2 : (ourFinSeq last.proto).isSome <;>
               simp [h1, h2, this] at hph)
      exact ⟨(hmatch0.live_sync hft).1, Or.inl (noFin hps)⟩
  · have hft : HasFourTuple row.state := by
      cases hst : row.state <;>
        first | exact absurd hst hcl | exact absurd (Or.inl hst) hpre | exact absurd (Or.inr hst) hpre | exact trivial
    have hne_ss : row.state ≠ .SynSent := fun h => hpre (Or.inr h)
    obtain ⟨_, _, _, _, _, hpf, _⟩ := hmatch0.rcv_sync hft hne_ss
    refine ⟨(hmatch0.live_sync hft).1, ?_⟩
    cases hrf : row.recv.fin with
    | false =>
      left
      show (peerFinSeq last.agreed last.proto).isNone = true
      rw [hrf] at hpf
      cases hp : peerFinSeq last.agreed last.proto with
      | none => rfl
      | some _ => rw [hp] at hpf; cases hpf
    | true =>
      right
      have hpos : 0 < row.recv_buffer.len.val := hready_cond.resolve_right (by rw [hrf]; simp)
      have hrb := (hmatch0.recv_buf_bytes hft hne_ss).1
      show (receivedStream (entries last.log)).length < rcvdData last.agreed last.proto
      omega

/-- A live row refuses a RECEIVE only when the peer closed and nothing is unread. -/
theorem LiveReceive.closing_of_refusal
    (C : LiveReceive mem laws config key cookieKey deviceMtu s l h now nm cs now1 at_ s2 row init last)
    {e : user.CallError} (refusal : TcpEffect.receiveRefusal row = some e) :
    e = .ConnectionClosing ∧ row.recv.fin = true ∧ row.recv_buffer.len.val = 0 := by
  unfold TcpEffect.receiveRefusal at refusal
  split at refusal
  · cases refusal
  · next none_ =>
    have empty : row.recv_buffer.len.val = 0 := Nat.eq_zero_of_not_pos none_
    unfold TcpEffect.receiveEnd at refusal
    split at refusal
    · next fin => exact ⟨(Option.some.inj refusal).symm, fin, empty⟩
    · have closing : (row.state = .Closing ∨ row.state = .LastAck ∨ row.state = .TimeWait) ∧ e = .ConnectionClosing := by
        have live : row.incarnation.state ≠ .Closed := C.hcl
        change (row.incarnation.state = _ ∨ row.incarnation.state = _ ∨ row.incarnation.state = _) ∧ _
        cases is : row.incarnation.state <;> rw [is] at refusal <;> simp_all
      have four : HasFourTuple row.state := by rcases closing.1 with is | is | is <;> simp [HasFourTuple, is]
      have notSynSent : row.state ≠ .SynSent := by rcases closing.1 with is | is | is <;> rw [is] <;> nofun
      obtain ⟨_, _, _, _, _, peer, _⟩ := C.hmatch0.rcv_sync four notSynSent
      have sent : (peerFinSeq last.agreed last.proto).isSome = true := by
        have sync := C.hmatch0.state_sync four
        rcases closing.1 with is | is | is <;> rw [is] at sync <;>
          simp only [timeWait, TcpProtoSpec.closing, lastAck, Bool.and_eq_true] at sync
        all_goals first | exact sync.2.1.1.2 | exact sync.2.2.1.2 | exact sync.1.2
      exact ⟨closing.2, by rw [sent] at peer; exact peer.symm, empty⟩

/-- A row that refuses no RECEIVE has octets unread, or the peer did not close. -/
theorem goesOn_of_refusal {row : conn.Conn Bf Rn} (accepts : TcpEffect.receiveRefusal row = none) :
    0 < row.recv_buffer.len.val ∨ row.recv.fin = false := by
  unfold TcpEffect.receiveRefusal at accepts
  split at accepts
  · next some_ => exact .inl some_
  · refine .inr (Bool.eq_false_iff.mpr fun fin => ?_)
    unfold TcpEffect.receiveEnd at accepts
    rw [ite_eq_left (show row.incarnation.recv.fin = true from fin)] at accepts
    cases accepts

end TcpLayerTopDataRecv
