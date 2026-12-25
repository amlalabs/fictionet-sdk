import TcpLayer.Lemmas.Late.SameSegments
import TcpLayer.Lemmas.NothingLeft.SameScale
import TcpLayer.Inv.TopInv.RowDefs.TextKept
import TcpLayer.Lemmas.Close.Arrive.Common.TimeWaitSendClean
import TcpLayer.Lemmas.Close.Spec.SlotEnds
import TcpLayer.Lemmas.Data.Send.SendDataIwKept
import TcpLayer.Lemmas.Row.Edge.Inside

/-! # Text that may go by the log may go by the row -/

open Aeneas Aeneas.Std Result fictionet_layer_tcp
open Machines Machines.Calls TcpProtoSpec TcpProtoSpec.HostForm TcpProtoSpec.HostCalls
open TcpLayerTopInv

set_option autoImplicit false

namespace TcpLayerNothingLeft

variable {M Bf Rn Rw Ow : Type} {mem : memory.Memory M Bf Rn Rw Ow} {laws : TcpStorageLaws mem}
  {config : memory.Config} {key : Std.Array U8 32#usize} {cookieKey : Option TcpCookieKey}
  {deviceMtu : U32} {s : Tcp M Bf Rn Rw Ow} {l : List (CallsEv Msg)} {own : Nat → List (Inc Msg)}

/-- With nothing in flight, all the text sent, and the FIN if it went, is acknowledged. -/
theorem all_sent_is_acked {net : Network} {cfg : LocalConfig} {a : Agreed} {tr : List (Entry Msg)}
    (shape : ShapeOk tr) (events : ∀ pe ∈ withPrefix (proj tr), EventOk net cfg a pe)
    (acked : (sndState a (proj tr)).synAcked = true)
    (idle : (sndState a (proj tr)).una = (sndState a (proj tr)).nxt) :
    sentNew a tr + (ourFinSeq (proj tr)).isSome.toNat = ackedStreamOffset a (proj tr) := by
  rcases TcpLayerTopDataSend.seqState_ackedStreamOffset tr shape events with
    ⟨none_, -, -, -⟩ | ⟨start, last, -, has, is⟩
  · have := (TcpLayerTopCloseRowEnd.synAcked_of_iss_none a (proj tr) none_).symm.trans acked
    cases this
  · have nxt := has.nxt
    have le := has.uLe
    have span := has.span
    have small : (ourFinSeq (proj tr)).isSome.toNat ≤ 1 := Bool.toNat_le _
    rw [acked, ite_eq_left rfl] at is
    have gap := TcpProtoSpec.SendStream.sub_pos_le start le (by omega)
    rw [← nxt, ← has.una, idle, UInt32.sub_self] at gap
    change 0 = _ at gap
    omega

/-- Two readings with the same events, sends and Window Scale have the same text queued, once all sent is acknowledged. -/
theorem queued_same {net₁ net₂ : Network} {cfg₁ cfg₂ : LocalConfig} {a₁ a₂ : Agreed} {tr₁ tr₂ : List (Entry Msg)}
    (shape₁ : ShapeOk tr₁) (shape₂ : ShapeOk tr₂) (events₁ : ∀ pe ∈ withPrefix (proj tr₁), EventOk net₁ cfg₁ a₁ pe)
    (events₂ : ∀ pe ∈ withPrefix (proj tr₂), EventOk net₂ cfg₂ a₂ pe) (same : proj tr₁ = proj tr₂)
    (scale : windowScaleSeen (proj tr₁) = true → a₁.sndShift = a₂.sndShift) (sends : sendStream tr₁ = sendStream tr₂)
    (acked : (sndState a₂ (proj tr₂)).synAcked = true)
    (idle : (sndState a₂ (proj tr₂)).una = (sndState a₂ (proj tr₂)).nxt) : queued a₁ tr₁ = queued a₂ tr₂ := by
  have there := all_sent_is_acked shape₂ events₂ acked idle
  rw [← same, ← sndState_same_shift scale] at acked idle
  have here := all_sent_is_acked shape₁ events₁ acked idle
  rw [(TcpLayerLate.SameProto.of_scale scale).acked, same] at here
  unfold queued written
  rw [sends]
  omega

/-- The row of a connection with nothing in flight whose queued text one of the rules lets go with SND.WND, in
the log's own terms: its text may go by the row's own numbers, and its window takes an octet unless the highest
edge the peer offered is not past SND.UNA. -/
theorem text_of_log (reads : HostReads (tcpLocalConfigOf config.receive_bytes deviceMtu) key 0 tcpEndpointConfig
      (toHostLog l) own (tcpCookieTags cookieKey))
    (rows : RowsInv mem laws config key cookieKey deviceMtu s own l) (notBefore : NotBeforeInv deviceMtu mem laws s own l)
    {i : Usize} {row : conn.Conn Bf Rn} {inc : Inc Msg}
    (active : ActiveRowInc deviceMtu mem laws s own l i row inc) (four : HasFourTuple row.state)
    (notSyn : row.state ≠ .SynSent)
    (acked : (sndState inc.agreed inc.proto).synAcked = true)
    (idle : (sndState inc.agreed inc.proto).una = (sndState inc.agreed inc.proto).nxt)
    (text : 0 < queued inc.agreed (entries inc.log))
    {base : UInt32} {window : Nat} (seen : peerAckWindow inc.agreed inc.proto = some (base, window)) (room : 0 < window)
    (rule : inc.agreed.sendMss ≤ min (queued inc.agreed (entries inc.log)) window ∨
      queued inc.agreed (entries inc.log) ≤ window ∨
      (sndState inc.agreed inc.proto).maxWnd ≤ 2 * min (queued inc.agreed (entries inc.log)) window) :
    row.send.iss.val < row.send.una.val ∧ row.send.una = row.send.max ∧ 0 < row.send_buffer.len.val ∧
      TextMayGo row ∧ (WindowShut row.send → ∃ edge, maxOfferedEdge inc.agreed inc.proto = some edge ∧
        lt32 (sndState inc.agreed inc.proto).una edge = false) := by
  have same := active.2.2.2
  have wf := (rows.slot_wf i row active.1).connected four
  have := wf.iss_le_una; have := wf.una_le_next; have := wf.next_le_max
  have sent : row.send.iss.val < row.send.max.val := by
    by_contra unsent
    have none_ := (same.unsent_syn_no_syns four (by omega)).1
    rw [sndState_synAcked_false_of_ourSyns_nil inc.agreed inc.proto none_] at acked
    cases acked
  obtain ⟨-, una, nxt, past, most, -⟩ := same.snd_sync four sent
  rw [acked] at past
  have past := of_decide_eq_true past.symm
  have all : row.send.una = row.send.max := by
    have bound := wf.send_room.1
    rw [una, nxt, TcpLayerArrive.ofNat32_eq] at idle
    exact UScalar.eq_of_val_eq (by omega)
  have len : queued inc.agreed (entries inc.log) = row.send_buffer.len.val := by
    have split_ := same.written_eq four
    have start : textStart row = row.send.max.val := by unfold textStart; rw [all] at past ⊢; omega
    unfold queued
    rw [start, max_self] at split_
    omega
  have live : row.state ≠ .TimeWait := fun waits => by
    have empty := congrArg UScalar.val (TcpLayerTopCloseArriveCommon.timeWait_send_clean reads rows notBefore active waits).2.2.1
    rw [← len] at empty
    exact absurd text (by rw [empty]; decide)
  unfold peerAckWindow at seen
  obtain ⟨last, set_, is⟩ := Option.map_eq_some_iff.mp seen
  have sync := same.edge_sync four live
  have wide : last.2.2 = window := congrArg Prod.snd is
  have taken : row.send.taken.val = window := (sync.taken_eq last set_).symm.trans wide
  have mss := (same.agreed_sync four notSyn).1
  rw [len] at rule text
  rw [most] at rule
  refine ⟨past, all, text, ?_, fun shut => ?_⟩
  · unfold TextMayGo
    rw [taken]
    exact rule.imp_left fun full => by omega
  · rw [una]
    exact sync.edge_of_shut set_ (by rw [wide]; exact room) shut

end TcpLayerNothingLeft
